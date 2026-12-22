/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.VerticalSimplices.FiberClass

/-!
# The cohomology of a Serre fibration over a pair with cohomology in one degree

Let `p : E → B` be a Serre fibration, let `S' ⊆ S` be subsets of `B`, and suppose that the complexes
of the vertical cohomology modules of the bicomplex of vertical simplices of `p` over `(S, S')` are
exact outside the column `n`. This is the case when the cohomology of `(S, S')` with values in the
cohomology of the fibres is concentrated in degree `n`, as for two consecutive skeleta of a CW
complex. Then `Hⁿ⁺ᵗ(p⁻¹(S), p⁻¹(S'); R, M) ≅ Hⁿ(S, S'; Hᵗ(F; R, M))` for every `t`. The isomorphism
relates the two ends of the zigzags of the bicomplex, and it is described by its graph, which is
defined without the exactness assumption.

## Main definitions

* `TopCat.Hom.vertexPairMap`: evaluation of the vertical zero-simplices at the vertex, an
  isomorphism to the pair of the preimages.
* `TauCeti.TopCat.fiberCohomologyGraph`: the pairs of classes which are the ends of a zigzag.

## Main results

* `TauCeti.TopCat.exists_linearEquiv_fiberCohomologyGraph_eq_graph`: this relation is the graph of
  an isomorphism when there is exactness outside the column `n`.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II (with cubical chains).
-/

public section

noncomputable section

open CategoryTheory Convexity Topology TauCeti.LocalCoefficientSystem TopCat.Hom
open scoped Simplicial

universe u

open TauCeti

namespace TopCat.Hom

variable {E B : TopCat.{u}} (p : E ⟶ B) {S' S : Set B} (hS : S' ⊆ S)

/-- The preimage of the pair of nested subsets `S' ⊆ S` of `B` under a map `p : E → B`. -/
abbrev preimagePair : TopPair.{u} :=
  TopPair.ofInclusion (Set.preimage_mono hS : p ⁻¹' S' ⊆ p ⁻¹' S)

/-- Evaluation of the vertical zero-simplices over `S` at the vertex. -/
def vertexEval (S : Set B) : C(p.verticalSimplicesProj 0 ⁻¹' S, p ⁻¹' S) :=
  ⟨fun h ↦ ⟨h.val.val (.single 0), Set.mem_preimage.2
    (Set.mem_of_eq_of_mem (verticalSimplicesProj_apply p h.val _).symm h.property)⟩, by fun_prop⟩

/-- Evaluation at the vertex, as a point of `E`. -/
@[simp] lemma coe_vertexEval_apply (S : Set B) (h : p.verticalSimplicesProj 0 ⁻¹' S) :
    (p.vertexEval S h).val = h.val.val (.single 0) :=
  (rfl)

/-- The value at the vertex of a vertical zero-simplex over a point of `S'` lies over `S'`. -/
private lemma vertexEval_mem_preimage {S' : Set B} (h : p.verticalSimplicesProj 0 ⁻¹' S)
    (hh : h.val ∈ p.verticalSimplicesProj 0 ⁻¹' S') : (p.vertexEval S h).val ∈ p ⁻¹' S' :=
  (p.vertexEval S' ⟨h.val, hh⟩).property

/-- Evaluation at the vertex commutes with the inclusion of a smaller subset of `B`. -/
lemma inclusion_comp_vertexEval :
    TopCat.ofHom (ContinuousMap.inclusion (Set.preimage_mono hS :
        p.verticalSimplicesProj 0 ⁻¹' S' ⊆ p.verticalSimplicesProj 0 ⁻¹' S)) ≫
          TopCat.ofHom (p.vertexEval S) =
      TopCat.ofHom (p.vertexEval S') ≫ TopCat.ofHom (ContinuousMap.inclusion
        (Set.preimage_mono hS : p ⁻¹' S' ⊆ p ⁻¹' S)) :=
  -- Both composites send a vertical zero-simplex to its value at the vertex, by definition.
  (rfl)

/-- Evaluation of the pair of the vertical zero-simplices at the vertex. -/
def vertexPairMap : p.verticalPair hS 0 ⟶ p.preimagePair hS :=
  TopPair.ofInclusionMap _ _ (p.vertexEval S) (vertexEval_mem_preimage p)

/-- The map of ambient spaces of `TopCat.Hom.vertexPairMap`. -/
@[simp] lemma vertexPairMap_fst :
    TopPair.Hom.fst (p.vertexPairMap hS) = TopCat.ofHom (p.vertexEval S) :=
  TopPair.ofInclusionMap_fst _ _

/-- Evaluation at the vertex is an isomorphism from the pair of the vertical zero-simplices. -/
instance isIso_vertexPairMap : IsIso (p.vertexPairMap hS) := by
  let c (x : p ⁻¹' S) : p.verticalSimplices 0 := ⟨.const _ x.val, fun _ _ ↦ rfl⟩
  have hc (x) : p.verticalSimplicesProj 0 (c x) = p x.val :=
    verticalSimplicesProj_apply p _ (.single 0)
  let g : C(p ⁻¹' S, p.verticalSimplicesProj 0 ⁻¹' S) :=
    { toFun x := ⟨c x, Set.mem_preimage.2 (Set.mem_of_eq_of_mem (hc x) x.property)⟩
      continuous_toFun := by fun_prop }
  refine ⟨TopPair.ofInclusionMap _ _ g fun x hx ↦
    Set.mem_preimage.2 (Set.mem_of_eq_of_mem (hc x) hx), ?_, ?_⟩
  · rw [vertexPairMap, ← TopPair.ofInclusionMap_comp, ← TopPair.ofInclusionMap_id]
    congr 1
    refine ContinuousMap.ext fun h ↦ Subtype.ext (Subtype.ext (ContinuousMap.ext fun v ↦ ?_))
    exact congrArg h.val.val (Subsingleton.elim (α := StdSimplex ℝ (Fin 1)) _ _)
  · rw [vertexPairMap, ← TopPair.ofInclusionMap_comp, ← TopPair.ofInclusionMap_id]
    -- The value at the vertex of a constant simplex is the constant, by definition.
    rfl

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- Evaluation at the vertex induces isomorphisms on relative cohomology. -/
instance isIso_singularCohomologyMap_vertexPairMap (m : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (p.vertexPairMap hS) m) := by
  rw [← asIso_hom (p.vertexPairMap hS), ← TopPair.singularCohomologyMapIso_hom]
  infer_instance

end TopCat.Hom

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {hp : serreFibrations p}
  {R : Type u} [CommRing R] {M : ModuleCat.{u} R} {S' S : Set B}
  {L : LocalCoefficientSystem.{u, u, u} R (_root_.TopCat.of S)} {t : ℕ}
  (e : L ≅ serreFiberCohomologyLocalSystemOn S R hp M t) (hS : S' ⊆ S) {m n : ℕ}

/-- The pairs of a class of degree `m` of the preimage of `(S, S')` and of a class of degree `n` of
`(S, S')` with values in `L` which are the ends of a zigzag of the bicomplex of vertical
simplices. -/
def fiberCohomologyGraph (m n : ℕ) :
    Submodule R ((p.preimagePair hS).singularCohomology (ModuleCat.of R R) R M m ×
      (TopPair.ofInclusion hS).directCohomology L n) where
  carrier := {x | ∃ z b, z ∈ (p.verticalBicomplex hS M).zigzag m t ∧
    (z m 0, TopPair.singularCohomologyMap (p.vertexPairMap hS) m x.1) ∈
      p.verticalClassGraph hS m 0 ∧ (z n t, b) ∈ fiberClassGraph e hS n ∧
    (b, x.2) ∈ ((TopPair.ofInclusion hS).directCochainComplex L).moduleCatClassGraph n}
  zero_mem' := ⟨0, 0, zero_mem _, by
    rw [Prod.fst_zero, map_zero]; exact zero_mem _, zero_mem _, zero_mem _⟩
  add_mem' := by
    rintro x x' ⟨z, b, hz, h₀, h, hb⟩ ⟨z', b', hz', h₀', h', hb'⟩
    refine ⟨z + z', b + b', add_mem hz hz', ?_, add_mem h h', add_mem hb hb'⟩
    rw [Prod.fst_add, map_add]
    exact add_mem h₀ h₀'
  smul_mem' r x := by
    rintro ⟨z, b, hz, h₀, h, hb⟩
    refine ⟨r • z, r • b, Submodule.smul_mem _ r hz, ?_, Submodule.smul_mem _ r h,
      Submodule.smul_mem _ r hb⟩
    rw [Prod.smul_fst, map_smul]
    exact Submodule.smul_mem _ r h₀

variable {e hS}

/-- Membership in `TauCeti.TopCat.fiberCohomologyGraph`. -/
lemma mem_fiberCohomologyGraph_iff {α β} : (α, β) ∈ fiberCohomologyGraph e hS m n ↔
    ∃ z b, z ∈ (p.verticalBicomplex hS M).zigzag m t ∧
      (z m 0, TopPair.singularCohomologyMap (p.vertexPairMap hS) m α) ∈
        p.verticalClassGraph hS m 0 ∧ (z n t, b) ∈ fiberClassGraph e hS n ∧
      (b, β) ∈ ((TopPair.ofInclusion hS).directCochainComplex L).moduleCatClassGraph n :=
  Iff.rfl

/-- The ends of zigzags are natural in the identification with the local system of the cohomology of
the fibres. -/
lemma directCohomologyCoefficientMap_mem_fiberCohomologyGraph
    {L' : LocalCoefficientSystem.{u, u, u} R _}
    {e' : L' ≅ serreFiberCohomologyLocalSystemOn S R hp M t} (η : L ⟶ L') (hη : η ≫ e'.hom = e.hom)
    {α β} (h : (α, β) ∈ fiberCohomologyGraph e hS m n) :
    (α, (TopPair.ofInclusion hS).directCohomologyCoefficientMap η n β) ∈
      fiberCohomologyGraph e' hS m n := by
  obtain ⟨z, b, hz, hα, hb, hβ⟩ := mem_fiberCohomologyGraph_iff.1 h
  refine ⟨z, ((TopPair.ofInclusion hS).directCochainComplexCoefficientMap η).f n b, hz, hα,
    mem_fiberClassGraph_iff.2 fun σ ↦ ?_, HomologicalComplex.map_mem_moduleCatClassGraph _ hβ⟩
  have hη' (x) : η.app x ≫ (fiberCohomologyObjIso e' x).hom = (fiberCohomologyObjIso e x).hom := by
    rw [fiberCohomologyObjIso_hom, fiberCohomologyObjIso_hom, ← hη]
    exact (Category.assoc _ _ _).symm
  have h' : liftsValue e' hS σ (((TopPair.ofInclusion hS).directCochainComplexCoefficientMap
      η).f n b) = liftsValue e hS σ b := by
    rw [liftsValue_apply, liftsValue_apply,
      TopPair.directCochainComplexCoefficientMap_f_comp_directCochainComplexι_f_apply,
      cochainComplexCoefficientMap_eval, liftsClass_apply, liftsClass_apply]
    exact congrArg _ (ConcreteCategory.congr_hom (hη' _) _)
  rw [h']
  exact mem_fiberClassGraph_iff.1 hb σ

variable (e) in
/-- The top end of a zigzag has a class with values in `L`. -/
lemma exists_mem_fiberClassGraph_of_mem_zigzag (hm : n + t = m)
    {z : ∀ i q, p.verticalCochains hS M i q}
    (hz : z ∈ (p.verticalBicomplex hS M).zigzag m t) :
    ∃ b β, (z n t, b) ∈ fiberClassGraph e hS n ∧
      (b, β) ∈ ((TopPair.ofInclusion hS).directCochainComplex L).moduleCatClassGraph n := by
  have hG := isVerticalClassGraph_fiberClassGraph e hS
  obtain ⟨b, hb⟩ := hG.exists_right_iff.2 (HomologicalComplex₂.dv_eq_zero_of_mem_zigzag hm hz)
  obtain ⟨β, hβ⟩ := HomologicalComplex.exists_mem_moduleCatClassGraph_of_d_eq_zero (n + 1)
    (by simp) ((hG.d_eq_zero_iff hb).2 ⟨_, HomologicalComplex₂.dh_eq_fromBelow_of_mem_zigzag hm hz⟩)
  exact ⟨b, β, hb, hβ⟩

variable (hex : ∀ i q, i ≠ n → ((p.verticalBicomplex hS M).verticalHomology q).ExactAt i)
  (hm : n + t = m)

include hex hm

/-- Every class of the preimage of the pair starts a zigzag which ends at the column `n`. -/
private lemma exists_mem_fiberCohomologyGraph_left
    (α : (p.preimagePair hS).singularCohomology (ModuleCat.of R R) R M m) :
    ∃ β, (α, β) ∈ fiberCohomologyGraph e hS m n := by
  obtain ⟨a, ha⟩ := HomologicalComplex.exists_mem_moduleCatClassGraph
    (K := (p.verticalPair hS 0).singularCochainComplex (ModuleCat.of R R) R M) (n := m)
    (TopPair.singularCohomologyMap (p.vertexPairMap hS) m α)
  obtain ⟨z, b, hz, hzb⟩ := HomologicalComplex₂.exists_mem_zigzag_of_bottom
    (K := p.verticalBicomplex hS M) (m := m) (t := t)
    (fun i q _ ↦ p.exactAt_verticalHomology_flip_rowsSuccUp_verticalBicomplex hS i q)
    (fun i q h hq ↦ hex i q (by lia)) a
    ((p.exists_mem_verticalClassGraph_iff hS).1 ⟨_, ha⟩)
  obtain ⟨b', β, hb', hβ⟩ := exists_mem_fiberClassGraph_of_mem_zigzag e hm hz
  refine ⟨β, z, b', hz, ?_, hb', hβ⟩
  have h := add_mem ha ((HomologicalComplex₂.mem_moduleCatClassGraph_zero_iff_fromLeft
    (K := p.verticalBicomplex hS M) (i := m) (q := 0)).2 ⟨b, rfl⟩)
  rw [Prod.mk_add_mk, add_zero, ← hzb] at h
  exact h

/-- Every class of the pair with values in `L` ends a zigzag. -/
private lemma exists_mem_fiberCohomologyGraph_right
    (β : (TopPair.ofInclusion hS).directCohomology L n) :
    ∃ α, (α, β) ∈ fiberCohomologyGraph e hS m n := by
  obtain ⟨b, hb⟩ := HomologicalComplex.exists_mem_moduleCatClassGraph β
  have hG := isVerticalClassGraph_fiberClassGraph e hS
  obtain ⟨c, hc⟩ := hG.exists_left b
  obtain ⟨x, hx⟩ := (hG.d_eq_zero_iff hc).1
    (HomologicalComplex.d_eq_zero_of_mem_moduleCatClassGraph hb (n + 1))
  obtain ⟨z, hz, rfl⟩ := HomologicalComplex₂.exists_mem_zigzag_of_top
    (K := p.verticalBicomplex hS M) (m := m) (fun i q h hq ↦ hex i q (by lia)) c
    (hG.exists_right_iff.1 ⟨b, hc⟩) x hx
  obtain ⟨h, hh⟩ := (p.exists_mem_verticalClassGraph_iff hS).2
    (HomologicalComplex₂.dh_eq_zero_of_mem_zigzag hz)
  obtain ⟨α, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (p.vertexPairMap hS) m)).2 h
  exact ⟨α, z, b, hz, hh, hc, hb⟩

/-- One end of a zigzag has class zero exactly when the other does. -/
private lemma eq_zero_iff_of_mem_fiberCohomologyGraph {α β}
    (h : (α, β) ∈ fiberCohomologyGraph e hS m n) : α = 0 ↔ β = 0 := by
  have hG := isVerticalClassGraph_fiberClassGraph e hS
  obtain ⟨z, b, hz, hα, hb, hβ⟩ := h
  constructor
  · rintro rfl
    rw [map_zero] at hα
    obtain ⟨a, ha⟩ := (HomologicalComplex₂.mem_moduleCatClassGraph_zero_iff_fromLeft
      (K := p.verticalBicomplex hS M) (i := m) (q := 0)).1 hα
    obtain ⟨x, hx, hx'⟩ := HomologicalComplex₂.exists_eq_totalD_of_mem_zigzag hm
      (fun i q _ ↦ p.exactAt_verticalHomology_flip_rowsSuccUp_verticalBicomplex hS i q)
      (fun i q h hq ↦ hex i q (by lia)) hz a ha
    exact HomologicalComplex.eq_of_mem_moduleCatClassGraph hβ
      ((hG.mem_moduleCatClassGraph_zero_iff hb).2 ⟨x, x, hx',
        hx.trans (HomologicalComplex₂.totalD_apply _ _ _ _)⟩)
  · rintro rfl
    obtain ⟨y, x, -, hc⟩ := (hG.mem_moduleCatClassGraph_zero_iff hb).1 hβ
    refine (ConcreteCategory.bijective_of_isIso (TopPair.singularCohomologyMap
      (R := ModuleCat.of R R) (k := R) (M := M) (p.vertexPairMap hS) m)).1 ?_
    rw [map_zero]
    exact HomologicalComplex.eq_of_mem_moduleCatClassGraph hα
      ((HomologicalComplex₂.mem_moduleCatClassGraph_zero_iff_fromLeft
        (K := p.verticalBicomplex hS M) (i := m) (q := 0)).2
          (HomologicalComplex₂.exists_eq_fromLeft_of_mem_zigzag hm (fun i q h hq ↦ hex i q (by lia))
            hz y x hc))

variable (e) in
/-- **The cohomology of a fibration over a pair with cohomology in one degree.** Let `n + t = m`,
and suppose that the complexes of the vertical cohomology modules of the bicomplex of vertical
simplices over `(S, S')` are exact outside the column `n`. Then the ends of zigzags form the graph
of a linear equivalence from the cohomology of degree `m` of the preimage of the pair `(S, S')` to
its cohomology of degree `n` with values in `L`. -/
theorem exists_linearEquiv_fiberCohomologyGraph_eq_graph :
    ∃ θ : (p.preimagePair hS).singularCohomology (ModuleCat.of R R) R M m ≃ₗ[R]
      (TopPair.ofInclusion hS).directCohomology L n,
      fiberCohomologyGraph e hS m n = θ.toLinearMap.graph := by
  obtain ⟨θ, hθ⟩ := LinearMap.exists_linearEquiv_eq_graph
    (f := (fiberCohomologyGraph e hS m n).subtype)
    (fun α ↦ (exists_mem_fiberCohomologyGraph_left (e := e) hex hm α).elim
      fun β h ↦ ⟨⟨_, h⟩, rfl⟩)
    (fun β ↦ (exists_mem_fiberCohomologyGraph_right (e := e) hex hm β).elim
      fun α h ↦ ⟨⟨_, h⟩, rfl⟩)
    fun x y ↦ by
      have h : x.val.1 - y.val.1 = 0 ↔ x.val.2 - y.val.2 = 0 :=
        eq_zero_iff_of_mem_fiberCohomologyGraph hex hm (sub_mem x.property y.property)
      rwa [sub_eq_zero, sub_eq_zero] at h
  exact ⟨θ, (Submodule.range_subtype _).symm.trans hθ⟩

end TauCeti.TopCat
