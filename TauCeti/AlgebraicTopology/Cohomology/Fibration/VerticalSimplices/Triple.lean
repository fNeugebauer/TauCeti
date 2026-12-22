/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.VerticalSimplices.Comparison
public import TauCeti.AlgebraicTopology.Cohomology.Triple
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Triple

/-!
# The bicomplexes of vertical simplices of a triple of subsets of the base

Let `p : E → B` be a Serre fibration. For nested subsets `S'' ⊆ S' ⊆ S` of `B`, the bicomplexes of
vertical simplices of `p` over `(S, S')`, `(S, S'')` and `(S', S'')` form a short exact sequence. It
follows that the relation between the classes of the preimage of a pair and the classes of the pair
with values in the cohomology of the fibres, given by the ends of the zigzags
(`TauCeti.TopCat.fiberCohomologyGraph`), is compatible with the connecting maps of the triples
`(p⁻¹(S), p⁻¹(S'), p⁻¹(S''))` and `(S, S', S'')`.

## Main definitions

* `TopCat.Hom.verticalBicomplexTotalToOuter`, `TopCat.Hom.verticalBicomplexInnerToTotal`: the two
  maps of the short exact sequence of bicomplexes.
* `TauCeti.TopCat.restrictFiberIso`: the restriction to a smaller subset of an identification with
  the local system of the cohomology of the fibres.

## Main results

* `TauCeti.TopCat.δ_mem_fiberCohomologyGraph`: the connecting maps preserve the relation.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
-/

public section

noncomputable section

open CategoryTheory Convexity Topology TauCeti.LocalCoefficientSystem TopCat.Hom
open scoped Simplicial

universe u

namespace TauCeti.TopCat

variable {B : _root_.TopCat.{u}} {S' S : Set B} (h₂ : S' ⊆ S)

/-- The inclusion of a singular simplex of `S'` into `S`. -/
abbrev inclusionSimplex {i : ℕ} (σ : (TopCat.toSSet.obj (_root_.TopCat.of S')) _⦋i⦌) :
    (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i⦌ :=
  (TopCat.toSSet.map (_root_.TopCat.ofHom (ContinuousMap.inclusion h₂))).app _ σ

/-- The inclusion into `S` does not change the underlying simplex of `B`, by definition. The
statements which compare the lifts and the classes of the two simplices typecheck through this
equality and `TauCeti.TopCat.initialVertex_inclusionSimplex`. -/
lemma baseSimplex_inclusionSimplex {i : ℕ} (σ : (TopCat.toSSet.obj (_root_.TopCat.of S')) _⦋i⦌) :
    baseSimplex (inclusionSimplex h₂ σ) = baseSimplex σ := rfl

/-- The inclusion into `S` does not change the initial vertex, by definition. -/
lemma initialVertex_inclusionSimplex {i : ℕ}
    (σ : (TopCat.toSSet.obj (_root_.TopCat.of S')) _⦋i⦌) :
    initialVertex (inclusionSimplex h₂ σ) = ⟨Set.inclusion h₂ (initialVertex σ).as⟩ := rfl

end TauCeti.TopCat

open TauCeti TauCeti.TopCat

namespace TopCat.Hom

variable {E B : TopCat.{u}} (p : E ⟶ B) {S'' S' S : Set B} (h₁ : S'' ⊆ S') (h₂ : S' ⊆ S)
  {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- The triple of the spaces of vertical `q`-simplices over nested subsets of `B`. -/
abbrev verticalTriple (q : ℕ) : TopTriple.{u} :=
  .ofInclusions (X := p.verticalSimplices q)
    (Set.preimage_mono h₁ : p.verticalSimplicesProj q ⁻¹' S'' ⊆ p.verticalSimplicesProj q ⁻¹' S')
    (Set.preimage_mono h₂ : p.verticalSimplicesProj q ⁻¹' S' ⊆ p.verticalSimplicesProj q ⁻¹' S)

/-- The triple of the preimages of nested subsets of `B`. -/
abbrev preimageTriple : TopTriple.{u} :=
  .ofInclusions (Set.preimage_mono h₁ : p ⁻¹' S'' ⊆ p ⁻¹' S')
    (Set.preimage_mono h₂ : p ⁻¹' S' ⊆ p ⁻¹' S)

/-- Evaluation of the triple of the vertical zero-simplices at the vertex. -/
private def vertexTripleMap : p.verticalTriple h₁ h₂ 0 ⟶ p.preimageTriple h₁ h₂ :=
  TopTriple.homMk (TopCat.ofHom (p.vertexEval S'')) (TopCat.ofHom (p.vertexEval S'))
    (TopCat.ofHom (p.vertexEval S)) (inclusion_comp_vertexEval p h₁)
    (inclusion_comp_vertexEval p h₂)

/-- The morphism of bicomplexes of vertical simplices induced by maps of pairs which commute with
the vertical faces. -/
private def bicomplexHom {S₁' S₁ S₂' S₂ : Set B} (hS₁ : S₁' ⊆ S₁) (hS₂ : S₂' ⊆ S₂)
    (f : ∀ q, p.verticalPair hS₁ q ⟶ p.verticalPair hS₂ q)
    (hf : ∀ q (j : Fin (q + 2)), p.verticalPairMap hS₁ (StdSimplex.faceInclusion j) ≫ f q =
      f (q + 1) ≫ p.verticalPairMap hS₂ (StdSimplex.faceInclusion j)) :
    p.verticalBicomplex hS₂ M ⟶ p.verticalBicomplex hS₁ M :=
  have hd (q : ℕ) : TopPair.singularCochainComplexMap (f q) ≫
      p.verticalDifferential hS₁ M q (q + 1) =
        p.verticalDifferential hS₂ M q (q + 1) ≫ TopPair.singularCochainComplexMap (f (q + 1)) := by
    rw [verticalDifferential_succ, verticalDifferential_succ, Preadditive.comp_sum,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← TopPair.singularCochainComplexMap_comp,
      ← TopPair.singularCochainComplexMap_comp, hf]
  { f i :=
      { f q := (TopPair.singularCochainComplexMap (f q)).f i
        comm' q q' h := by
          obtain rfl : q + 1 = q' := h
          exact HomologicalComplex.congr_hom (hd q) i }
    comm' i i' _ := HomologicalComplex.hom_ext _ _ fun q ↦
      (TopPair.singularCochainComplexMap (f q)).comm i i' }

/-- Extension of cochains of the outer pair to the total pair, as a morphism of bicomplexes. -/
def verticalBicomplexTotalToOuter :
    p.verticalBicomplex h₂ M ⟶ p.verticalBicomplex (h₁.trans h₂) M :=
  -- On ambient spaces the map of pairs is the identity (`TopTriple.totalToOuter_app_fst`).
  bicomplexHom p M _ _ (fun q ↦ TopTriple.totalToOuter.app (p.verticalTriple h₁ h₂ q))
    fun q j ↦ TopPair.hom_ext_of_fst _ (by
      refine (congrArg (· ≫ 𝟙 _) (verticalPairMap_fst p (h₁.trans h₂) _)).trans
        (Eq.trans ?_ (congrArg (𝟙 _ ≫ ·) (verticalPairMap_fst p h₂ _)).symm)
      rfl)

/-- Restriction of cochains of the total pair to the inner pair, as a morphism of bicomplexes. -/
def verticalBicomplexInnerToTotal :
    p.verticalBicomplex (h₁.trans h₂) M ⟶ p.verticalBicomplex h₁ M :=
  -- On ambient spaces the map of pairs is the inclusion (`TopTriple.innerToTotal_app_fst`).
  bicomplexHom p M _ _ (fun q ↦ TopTriple.innerToTotal.app (p.verticalTriple h₁ h₂ q))
    fun q j ↦ TopPair.hom_ext_of_fst _ (by
      refine (congrArg (· ≫ (p.verticalTriple h₁ h₂ q).outerMap)
        (verticalPairMap_fst p h₁ _)).trans (Eq.trans ?_
          (congrArg ((p.verticalTriple h₁ h₂ (q + 1)).outerMap ≫ ·)
            (verticalPairMap_fst p (h₁.trans h₂) _)).symm)
      refine TopCat.hom_ext (ContinuousMap.ext fun h ↦ Subtype.ext (Subtype.ext ?_))
      exact (coe_verticalPrecomp_apply p S' _ h).trans
        (coe_verticalPrecomp_apply p S _ ((p.verticalTriple h₁ h₂ (q + 1)).outerMap h)).symm)

variable {M}

/-- In bidegree `(i, q)`, extension to the total pair is the pullback of the cochains of the pairs
of vertical `q`-simplices. -/
lemma verticalBicomplexTotalToOuter_f_f (i q : ℕ) :
    ((p.verticalBicomplexTotalToOuter h₁ h₂ M).f i).f q = (TopPair.singularCochainComplexMap
      (TopTriple.totalToOuter.app (p.verticalTriple h₁ h₂ q))).f i :=
  (rfl)

/-- In bidegree `(i, q)`, restriction to the inner pair is the pullback of the cochains of the pairs
of vertical `q`-simplices. -/
lemma verticalBicomplexInnerToTotal_f_f (i q : ℕ) :
    ((p.verticalBicomplexInnerToTotal h₁ h₂ M).f i).f q = (TopPair.singularCochainComplexMap
      (TopTriple.innerToTotal.app (p.verticalTriple h₁ h₂ q))).f i :=
  (rfl)

/-- Every cochain of the inner pair extends to the total pair. -/
lemma verticalBicomplexInnerToTotal_surjective (i q : ℕ) :
    Function.Surjective (((p.verticalBicomplexInnerToTotal h₁ h₂ M).f i).f q) :=
  ((p.verticalTriple h₁ h₂ q).shortExact_singularCochainComplexShortComplex
    (ModuleCat.of R R) R M).moduleCat_surjective_g_f i

/-- The slices of an extended cochain. -/
lemma verticalSlice_verticalBicomplexTotalToOuter {i q : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌) (w : p.verticalCochains h₂ M i q) :
    p.verticalSlice (h₁.trans h₂) σ (((p.verticalBicomplexTotalToOuter h₁ h₂ M).f i).f q w) =
      p.verticalSlice h₂ σ w :=
  TopCat.cochainValue_ext fun τ ↦ by
    rw [cochainValue_verticalSlice, cochainValue_verticalSlice]
    refine (TopPair.cochainValue_singularCochainComplexMap
      (TopTriple.totalToOuter.app (p.verticalTriple h₁ h₂ q)) (p.verticalPrism σ τ) w).trans ?_
    rw [TopTriple.totalToOuter_app_fst, CategoryTheory.Functor.map_id]
    -- The identity of the singular simplicial set fixes the prism, by definition.
    rfl

/-- The slices of a restricted cochain. -/
lemma verticalSlice_verticalBicomplexInnerToTotal {i q : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of S')) _⦋i⦌) (c : p.verticalCochains (h₁.trans h₂) M i q) :
    p.verticalSlice h₁ σ (((p.verticalBicomplexInnerToTotal h₁ h₂ M).f i).f q c) =
      p.verticalSlice (h₁.trans h₂) (inclusionSimplex h₂ σ) c :=
  TopCat.cochainValue_ext fun τ ↦ by
    refine (cochainValue_verticalSlice p h₁ σ _ τ).trans (Eq.trans ?_
      (cochainValue_verticalSlice p (h₁.trans h₂) (inclusionSimplex h₂ σ) c τ).symm)
    refine (TopPair.cochainValue_singularCochainComplexMap
      (TopTriple.innerToTotal.app (p.verticalTriple h₁ h₂ q)) (p.verticalPrism σ τ) c).trans ?_
    refine congrArg (TopPair.cochainValue · c) (toSSet_verticalSimplices_ext p fun v w ↦ ?_)
    exact (verticalPrism_apply p σ τ v w).trans
      (verticalPrism_apply p (inclusionSimplex h₂ σ) τ v w).symm

end TopCat.Hom

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {hp : serreFibrations p} {S'' S' S : Set B}
  {h₁ : S'' ⊆ S'} {h₂ : S' ⊆ S} {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
  {L : LocalCoefficientSystem.{u, u, u} R (_root_.TopCat.of S)}
  {t : ℕ} (e : L ≅ serreFiberCohomologyLocalSystemOn S R hp M t)

variable (h₂) in
/-- The restriction of an identification with the local system of the cohomology of the fibres to a
smaller subset of `B`. -/
def restrictFiberIso : (LocalCoefficientSystem.pullback
    (_root_.TopCat.ofHom (ContinuousMap.inclusion h₂)).hom).obj L ≅
      serreFiberCohomologyLocalSystemOn S' R hp M t :=
  (LocalCoefficientSystem.pullback _).mapIso e ≪≫
    ((LocalCoefficientSystem.pullbackCompIso (X := _root_.TopCat.of S') (Y := _root_.TopCat.of S)
      (ContinuousMap.inclusion h₂) (ContinuousMap.subtypeVal S)).app _).symm

/-- The components of the restricted identification. -/
@[simp] lemma restrictFiberIso_hom_app (x : FundamentalGroupoid (_root_.TopCat.of S')) :
    (restrictFiberIso h₂ e).hom.app x = e.hom.app ⟨Set.inclusion h₂ x.as⟩ :=
  -- The components of the comparison of iterated pullbacks are identities.
  (congrArg (e.hom.app ⟨Set.inclusion h₂ x.as⟩ ≫ ·)
    (LocalCoefficientSystem.pullbackCompIso_inv_app_app _ _ _ x)).trans (Category.comp_id _)

/-- Restriction to a subset does not change the classes on the spaces of lifts. -/
lemma liftsClass_restrictFiberIso_apply {i : ℕ}
    (σ : (TopCat.toSSet.obj (_root_.TopCat.of S')) _⦋i⦌) (x) :
    liftsClass (restrictFiberIso h₂ e) σ x = liftsClass e (inclusionSimplex h₂ σ) x := by
  have h (y) : fiberCohomologyObjIso (restrictFiberIso h₂ e) y =
      fiberCohomologyObjIso e ⟨Set.inclusion h₂ y.as⟩ :=
    Iso.ext ((fiberCohomologyObjIso_hom _ y).trans ((congrArg (· ≫ _)
      (restrictFiberIso_hom_app e y)).trans (fiberCohomologyObjIso_hom e _).symm))
  rw [liftsClass_apply, h]
  exact (liftsClass_apply e (inclusionSimplex h₂ σ) x).symm

variable {e}

/-- Extension to the total pair is compatible with fibre classes. -/
private lemma verticalBicomplexTotalToOuter_mem_fiberClassGraph_iff {i : ℕ}
    {w : p.verticalCochains h₂ M i t} {b : ((TopPair.ofInclusion h₂).directCochainComplex L).X i} :
    (((p.verticalBicomplexTotalToOuter h₁ h₂ M).f i).f t w,
      ((TopTriple.ofInclusions h₁ h₂).directCochainComplexTotalToOuter L).f i b) ∈
        fiberClassGraph e (h₁.trans h₂) i ↔ (w, b) ∈ fiberClassGraph e h₂ i := by
  refine mem_fiberClassGraph_iff.trans (Iff.trans (forall_congr' fun σ ↦ ?_)
    mem_fiberClassGraph_iff.symm)
  have h : liftsValue e (h₁.trans h₂) σ
      (((TopTriple.ofInclusions h₁ h₂).directCochainComplexTotalToOuter L).f i b) =
        liftsValue e h₂ σ b := by
    have hι := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      ((TopTriple.ofInclusions h₁ h₂).directCochainComplexTotalToOuter_comp_directCochainComplexι
        L) i) b
    refine (liftsValue_apply e _ σ _).trans (Eq.trans ?_ (liftsValue_apply e _ σ _).symm)
    exact congrArg (fun c ↦ liftsClass e σ (cochainComplexEval L i σ c)) hι
  rw [verticalSlice_verticalBicomplexTotalToOuter]
  exact h ▸ Iff.rfl

/-- Restriction to the inner pair is compatible with fibre classes. -/
private lemma verticalBicomplexInnerToTotal_mem_fiberClassGraph {i : ℕ}
    {c : p.verticalCochains (h₁.trans h₂) M i t}
    {b : ((TopPair.ofInclusion (h₁.trans h₂)).directCochainComplex L).X i}
    (h : (c, b) ∈ fiberClassGraph e (h₁.trans h₂) i) :
    (((p.verticalBicomplexInnerToTotal h₁ h₂ M).f i).f t c, (TopPair.directCochainComplexMap
      (TopTriple.innerToTotal.app (.ofInclusions h₁ h₂)) L).f i b) ∈
        fiberClassGraph (restrictFiberIso h₂ e) h₁ i := by
  refine mem_fiberClassGraph_iff.2 fun σ ↦ ?_
  have h' : liftsValue (restrictFiberIso h₂ e) h₁ σ ((TopPair.directCochainComplexMap
      (TopTriple.innerToTotal.app (.ofInclusions h₁ h₂)) L).f i b) =
        liftsValue e (h₁.trans h₂) (inclusionSimplex h₂ σ) b := by
    have hι := TopPair.directCochainComplexMap_f_comp_directCochainComplexι_f_apply
      (TopTriple.innerToTotal.app (.ofInclusions h₁ h₂)) L i b
    have heval := cochainComplexPullback_eval
      (_root_.TopCat.ofHom (ContinuousMap.inclusion h₂)) L i
        (((TopPair.ofInclusion (h₁.trans h₂)).directCochainComplexι L).f i b) σ
    refine (liftsValue_apply (restrictFiberIso h₂ e) _ σ _).trans
      (Eq.trans ?_ (liftsValue_apply e _ (inclusionSimplex h₂ σ) b).symm)
    refine (congrArg (fun c ↦ liftsClass (restrictFiberIso h₂ e) σ (cochainComplexEval _ i σ c))
      hι).trans ?_
    refine (liftsClass_restrictFiberIso_apply e σ _).trans ?_
    exact congrArg (liftsClass e (inclusionSimplex h₂ σ)) heval
  rw [verticalSlice_verticalBicomplexInnerToTotal, h']
  exact mem_fiberClassGraph_iff.1 h (inclusionSimplex h₂ σ)

/-- A vertical cocycle of the inner pair whose cochain of fibre classes is the restriction of `b`
extends to a vertical cocycle of the total pair with cochain of fibre classes `b`. -/
private lemma exists_verticalBicomplexInnerToTotal_eq_of_mem_fiberClassGraph {i : ℕ}
    {c : p.verticalCochains h₁ M i t}
    {b : ((TopPair.ofInclusion (h₁.trans h₂)).directCochainComplex L).X i}
    (h : (c, (TopPair.directCochainComplexMap
      (TopTriple.innerToTotal.app (.ofInclusions h₁ h₂)) L).f i b) ∈
        fiberClassGraph (restrictFiberIso h₂ e) h₁ i) :
    ∃ y, (y, b) ∈ fiberClassGraph e (h₁.trans h₂) i ∧
      ((p.verticalBicomplexInnerToTotal h₁ h₂ M).f i).f t y = c := by
  have hG := isVerticalClassGraph_fiberClassGraph e (h₁.trans h₂)
  obtain ⟨y, hy⟩ := hG.exists_left b
  have hyc := sub_mem h (verticalBicomplexInnerToTotal_mem_fiberClassGraph hy)
  rw [Prod.mk_sub_mk, sub_self] at hyc
  obtain ⟨x, hx⟩ := (isVerticalClassGraph_fiberClassGraph (restrictFiberIso h₂ e) h₁).mem_zero_iff.1
    hyc
  choose x' hx' using fun i q ↦
    verticalBicomplexInnerToTotal_surjective (M := M) p h₁ h₂ i q (x i q)
  refine ⟨y + (p.verticalBicomplex (h₁.trans h₂) M).fromBelow x' i t, ?_, ?_⟩
  · have hyx := add_mem hy (hG.mem_zero_iff.2 ⟨x', rfl⟩)
    rw [Prod.mk_add_mk, add_zero] at hyx
    exact hyx
  · rw [map_add, HomologicalComplex₂.f_f_fromBelow]
    simp only [hx']
    rw [← hx]
    exact add_sub_cancel _ _

/-- **The ends of zigzags are compatible with the connecting maps of triples.** For nested subsets
`S'' ⊆ S' ⊆ S`, if `α` and `β` are the ends of a zigzag over the inner pair `(S', S'')`, then their
images under the connecting maps of the triples `(p⁻¹(S), p⁻¹(S'), p⁻¹(S''))` and `(S, S', S'')` are
the ends of a zigzag over the outer pair `(S, S')`. -/
theorem δ_mem_fiberCohomologyGraph {m n : ℕ} (hm : n + t = m) {α β}
    (h : (α, β) ∈ fiberCohomologyGraph (restrictFiberIso h₂ e) h₁ m n) :
    ((p.preimageTriple h₁ h₂).singularCohomologyδ (ModuleCat.of R R) R M m (m + 1) rfl α,
      (TopTriple.ofInclusions h₁ h₂).directCohomologyδ L n (n + 1) rfl β) ∈
        fiberCohomologyGraph e h₂ (m + 1) (n + 1) := by
  let T := TopTriple.ofInclusions h₁ h₂
  have hG := isVerticalClassGraph_fiberClassGraph e (h₁.trans h₂)
  have hT := T.shortExact_directCochainComplexShortComplex L
  have hV (q : ℕ) := (p.verticalTriple h₁ h₂ q).shortExact_singularCochainComplexShortComplex
    (ModuleCat.of R R) R M
  obtain ⟨z, b, hz, hα, hb, hβ⟩ := mem_fiberCohomologyGraph_iff.1 h
  -- Lift the top end of the zigzag to a vertical cocycle with fibre classes `b'`.
  obtain ⟨b', rfl⟩ := hT.moduleCat_surjective_g_f n b
  obtain ⟨y, hy, hyz⟩ := exists_verticalBicomplexInnerToTotal_eq_of_mem_fiberClassGraph hb
  obtain ⟨z', w, hz'y, hz', hw, hwz⟩ := HomologicalComplex₂.exists_lift_of_mem_zigzag
    (p.verticalBicomplexTotalToOuter h₁ h₂ M) (p.verticalBicomplexInnerToTotal h₁ h₂ M)
    (fun i q ↦ (hV q).moduleCat_injective_f_f i) (fun i q ↦ (hV q).moduleCat_surjective_g_f i)
    (fun i q x h ↦ ((hV q).moduleCat_exact_f_f i x).1 h) hm hz y hyz
    (hG.exists_right_iff.1 ⟨_, hy⟩)
  rw [← hz'y] at hy
  obtain ⟨b₁, β₁, hb₁, hβ₁⟩ := exists_mem_fiberClassGraph_of_mem_zigzag e (hS := h₂) (n := n + 1)
    (by lia) hw
  -- The fibre classes of the new top end form the coboundary of `b'`.
  have hdb : (T.directCochainComplexTotalToOuter L).f (n + 1) b₁ =
      ((TopTriple.totalPair.obj T).directCochainComplex L).d n (n + 1) b' := by
    refine hG.eq_of_mem (verticalBicomplexTotalToOuter_mem_fiberClassGraph_iff.2 hb₁) ?_
    rw [hwz (n + 1) t (by lia), HomologicalComplex₂.totalD_apply,
      HomologicalComplex₂.fromLeft_succ,
      ← add_zero (((TopTriple.totalPair.obj T).directCochainComplex L).d n (n + 1) b')]
    exact add_mem (hG.d_mem hy) (hG.mem_zero_iff.2 ⟨z', rfl⟩)
  have hδβ : T.directCohomologyδ L n (n + 1) rfl β = β₁ :=
    (ConcreteCategory.congr_hom (T.directCohomologyδ_def L n (n + 1)) β).trans
      (hT.δ_eq_of_mem_moduleCatClassGraph n (n + 1) _ (x₂ := b') hβ hdb hβ₁)
  -- The new bottom end represents the image of `α` under the connecting map.
  obtain ⟨α₁, hα₁⟩ := (p.exists_mem_verticalClassGraph_iff h₂).2
    (HomologicalComplex₂.dh_eq_zero_of_mem_zigzag hw)
  have hδα : (p.verticalTriple h₁ h₂ 0).singularCohomologyδ (ModuleCat.of R R) R M m (m + 1) rfl
      (TopPair.singularCohomologyMap (p.vertexPairMap h₁) m α) = α₁ :=
    (hV 0).δ_eq_of_mem_moduleCatClassGraph m (m + 1) _ (x₂ := z' m 0)
      (hz' m 0 rfl ▸ hα) ((hwz (m + 1) 0 rfl).trans
        ((HomologicalComplex₂.totalD_succ_zero _ _ _).trans (verticalBicomplex_dh p _ _))) hα₁
  refine mem_fiberCohomologyGraph_iff.2 ⟨w, b₁, hw, ?_, hb₁, hδβ ▸ hβ₁⟩
  have hnat := ConcreteCategory.congr_hom (TopTriple.singularCohomologyδ_naturality
    (R := ModuleCat.of R R) (k := R) (M := M) (p.vertexTripleMap h₁ h₂) m (m + 1)) α
  have h₁' : TopTriple.innerPair.map (p.vertexTripleMap h₁ h₂) = p.vertexPairMap h₁ :=
    TopPair.hom_ext_of_fst _ (vertexPairMap_fst p h₁).symm
  have h₂' : TopTriple.outerPair.map (p.vertexTripleMap h₁ h₂) = p.vertexPairMap h₂ :=
    TopPair.hom_ext_of_fst _ (vertexPairMap_fst p h₂).symm
  rw [h₁', h₂'] at hnat
  exact (hnat.trans hδα) ▸ hα₁

end TauCeti.TopCat
