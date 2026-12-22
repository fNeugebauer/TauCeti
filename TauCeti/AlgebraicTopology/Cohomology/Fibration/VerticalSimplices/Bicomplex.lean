/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import TauCeti.Algebra.Homology.TotalComplex.Zigzag
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.Algebra.Homology.HomologicalComplex.ExactAtMonoEpi
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import TauCeti.Topology.Homotopy.Contractible

/-!
# The bicomplex of vertical simplices of a map

A vertical `q`-simplex of a map `p : E → B` is a singular `q`-simplex of a fibre of `p`. These
simplices form a space over `B`. For nested subsets `S' ⊆ S` of `B`, the singular cochain
complexes of the pairs of the spaces of vertical `q`-simplices over `S` and `S'` form a cosimplicial
complex. The associated first-quadrant bicomplex has in bidegree `(i, q)` the singular `i`-cochains
of the pair of the vertical `q`-simplices. Its horizontal differential is the singular coboundary,
and its vertical differential is the alternating sum of the pullbacks along the faces of the
vertical simplices, with the sign `(-1)ⁱ` in the total complex.

The vertical zero-simplices are the points of `E`, so the bottom row is the cochain complex of the
pair of the preimages of `S` and `S'`. Since standard simplices are contractible, the vertical faces
all induce the same isomorphism on cohomology. So after taking horizontal cohomology the rows of
positive index form exact complexes in the vertical direction, and contribute nothing.

## Main definitions

* `TopCat.Hom.verticalSimplices`, `TopCat.Hom.verticalPair`: the space of the vertical
  `q`-simplices, and the pair of those over `S' ⊆ S`.
* `TopCat.Hom.verticalPairMap`: precomposition with a map between standard simplices.
* `TopCat.Hom.verticalBicomplex`: the bicomplex.

## Main results

* `TopCat.Hom.singularCohomologyMap_verticalPairMap_eq`,
  `TopCat.Hom.isIso_singularCohomologyMap_verticalPairMap`: all precompositions agree on
  cohomology, and they are isomorphisms.
* `TopCat.Hom.exactAt_verticalHomology_flip_rowsSuccUp_verticalBicomplex`: after taking horizontal
  cohomology, the rows of positive index form exact complexes in the vertical direction.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II (with cubical chains).
-/

public section

noncomputable section

open CategoryTheory Convexity Topology
open scoped Simplicial

universe u

open TauCeti TauCeti.TopCat

namespace TopCat.Hom

variable {E B : TopCat.{u}} (p : E ⟶ B)

/-! ### The spaces of vertical simplices -/

/-- The space of the vertical `q`-simplices of a map `p : E → B`: the maps `Δ^q → E` with constant
image in `B`. -/
abbrev verticalSimplices (q : ℕ) : TopCat.{u} :=
  TopCat.of {h : C(StdSimplex ℝ (Fin (q + 1)), E) // ∀ v w, p (h v) = p (h w)}

/-- The projection of a vertical simplex to `B`. -/
def verticalSimplicesProj (q : ℕ) : p.verticalSimplices q ⟶ B :=
  TopCat.ofHom ⟨fun h ↦ p (h.val (.single 0)), by fun_prop⟩

/-- The projection of a vertical simplex is the image of any of its points. -/
lemma verticalSimplicesProj_apply {q : ℕ} (h : p.verticalSimplices q)
    (v : StdSimplex ℝ (Fin (q + 1))) : p.verticalSimplicesProj q h = p (h.val v) :=
  h.property _ _

variable {S' S : Set B} (hS : S' ⊆ S)

/-- The pair of the vertical `q`-simplices over nested subsets `S' ⊆ S` of `B`. -/
abbrev verticalPair (q : ℕ) : TopPair.{u} :=
  TopPair.ofInclusion (X := p.verticalSimplices q)
    (Set.preimage_mono hS : p.verticalSimplicesProj q ⁻¹' S' ⊆ p.verticalSimplicesProj q ⁻¹' S)

variable {q r : ℕ}

/-- Precomposition of the vertical simplices over a subset with a map between standard
simplices. -/
def verticalPrecomp (S : Set B) (φ : C(StdSimplex ℝ (Fin (r + 1)), StdSimplex ℝ (Fin (q + 1)))) :
    C(p.verticalSimplicesProj q ⁻¹' S, p.verticalSimplicesProj r ⁻¹' S) where
  toFun h := ⟨⟨h.val.val.comp φ, fun _ _ ↦ h.val.property _ _⟩, by
    rw [Set.mem_preimage, verticalSimplicesProj_apply p _ (.single 0)]
    exact (verticalSimplicesProj_apply p h.val _) ▸ h.property⟩
  continuous_toFun := by fun_prop

/-- Precomposition of a vertical simplex, as a map to `E`. -/
@[simp] lemma coe_verticalPrecomp_apply (S : Set B)
    (φ : C(StdSimplex ℝ (Fin (r + 1)), StdSimplex ℝ (Fin (q + 1))))
    (h : p.verticalSimplicesProj q ⁻¹' S) :
    (p.verticalPrecomp S φ h).val.val = h.val.val.comp φ :=
  (rfl)

/-- Precomposition of the pair of vertical simplices with a map between standard simplices. -/
def verticalPairMap (φ : C(StdSimplex ℝ (Fin (r + 1)), StdSimplex ℝ (Fin (q + 1)))) :
    p.verticalPair hS q ⟶ p.verticalPair hS r :=
  TopPair.ofInclusionMap _ _ (p.verticalPrecomp S φ) fun h hh ↦
    (p.verticalPrecomp S' φ ⟨h.val, hh⟩).property

/-- The map of ambient spaces of `TopCat.Hom.verticalPairMap`. -/
@[simp] lemma verticalPairMap_fst (φ : C(StdSimplex ℝ (Fin (r + 1)), StdSimplex ℝ (Fin (q + 1)))) :
    TopPair.Hom.fst (p.verticalPairMap hS φ) = TopCat.ofHom (p.verticalPrecomp S φ) :=
  TopPair.ofInclusionMap_fst _ _

/-- Precomposition with the identity is the identity. -/
@[simp] lemma verticalPairMap_id : p.verticalPairMap hS (.id (StdSimplex ℝ (Fin (q + 1)))) = 𝟙 _ :=
  TopPair.ofInclusionMap_id

/-- Precomposition is compatible with composition. -/
lemma verticalPairMap_comp {s : ℕ}
    (φ : C(StdSimplex ℝ (Fin (r + 1)), StdSimplex ℝ (Fin (q + 1))))
    (ψ : C(StdSimplex ℝ (Fin (s + 1)), StdSimplex ℝ (Fin (r + 1)))) :
    p.verticalPairMap hS φ ≫ p.verticalPairMap hS ψ = p.verticalPairMap hS (φ.comp ψ) :=
  (TopPair.ofInclusionMap_comp _ _ _ _ _).symm

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- Any two maps between standard simplices induce the same map on the cohomology of the pairs of
vertical simplices: they are homotopic, and precomposition with a homotopy preserves the
projection to `B`. -/
theorem singularCohomologyMap_verticalPairMap_eq
    (φ ψ : C(StdSimplex ℝ (Fin (r + 1)), StdSimplex ℝ (Fin (q + 1)))) (i : ℕ) :
    TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (p.verticalPairMap hS φ) i = TopPair.singularCohomologyMap (p.verticalPairMap hS ψ) i := by
  obtain ⟨F⟩ := φ.homotopic_of_contractibleSpace ψ
  have hproj (s : unitInterval) (x : p.verticalSimplicesProj q ⁻¹' S) :
      p.verticalSimplicesProj r (p.verticalPrecomp S (F.curry s) x).val =
        p.verticalSimplicesProj q x.val := by
    rw [verticalSimplicesProj_apply p _ (.single 0), coe_verticalPrecomp_apply]
    exact (verticalSimplicesProj_apply p x.val _).symm
  let G : (p.verticalPrecomp S φ).Homotopy (p.verticalPrecomp S ψ) :=
    { toFun x := p.verticalPrecomp S (F.curry x.1) x.2
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        have h : Continuous fun x : (unitInterval × (p.verticalSimplicesProj q ⁻¹' S)) ×
            StdSimplex ℝ (Fin (r + 1)) ↦ x.1.2.val.val (F (x.1.1, x.2)) := by fun_prop
        exact ContinuousMap.continuous_of_continuous_uncurry _ h
      map_zero_left x := Subtype.ext (Subtype.ext (by ext; simp))
      map_one_left x := Subtype.ext (Subtype.ext (by ext; simp)) }
  exact TopPair.Homotopy.congr_singularCohomologyMap (TopPair.ofInclusionHomotopy G
    fun s x hx ↦ Set.mem_preimage.2 (hproj s x ▸ hx)) _ _ _ i

/-- A map between standard simplices induces an isomorphism on the cohomology of the pairs of
vertical simplices. -/
theorem isIso_singularCohomologyMap_verticalPairMap
    (φ : C(StdSimplex ℝ (Fin (r + 1)), StdSimplex ℝ (Fin (q + 1)))) (i : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (p.verticalPairMap hS φ) i) := by
  let ψ : C(StdSimplex ℝ (Fin (q + 1)), StdSimplex ℝ (Fin (r + 1))) := .const _ (.single 0)
  refine ⟨TopPair.singularCohomologyMap (p.verticalPairMap hS ψ) i, ?_, ?_⟩ <;>
  · rw [← TopPair.singularCohomologyMap_comp, verticalPairMap_comp,
      singularCohomologyMap_verticalPairMap_eq p hS M _ (.id _), verticalPairMap_id,
      TopPair.singularCohomologyMap_id]

/-! ### The bicomplex -/

/-- The cosimplicial complex of the singular cochains of the pairs of vertical simplices. -/
private def verticalCosimplicialCochainComplex :
    CosimplicialObject (CochainComplex (ModuleCat.{u} R) ℕ) where
  obj n := (p.verticalPair hS n.len).singularCochainComplex (ModuleCat.of R R) R M
  map f := TopPair.singularCochainComplexMap
    (p.verticalPairMap hS ⟨StdSimplex.map f.toOrderHom, by fun_prop⟩)
  map_id n := by
    rw [← TopPair.singularCochainComplexMap_id, ← verticalPairMap_id]
    congr 2
    exact ContinuousMap.ext fun x ↦ StdSimplex.map_id x
  map_comp f g := by
    rw [← TopPair.singularCochainComplexMap_comp, verticalPairMap_comp]
    congr 2
    exact ContinuousMap.ext fun x ↦ StdSimplex.map_comp x f.toOrderHom g.toOrderHom

/-- The vertical differential, without sign, as a morphism between the horizontal complexes: the
differential of the alternating coface complex of the cosimplicial complex of the singular cochains
of the pairs of vertical simplices. -/
@[irreducible]
def verticalDifferential (q q' : ℕ) :
    (p.verticalPair hS q).singularCochainComplex (ModuleCat.of R R) R M ⟶
      (p.verticalPair hS q').singularCochainComplex (ModuleCat.of R R) R M :=
  ((AlgebraicTopology.alternatingCofaceMapComplex _).obj
    (p.verticalCosimplicialCochainComplex hS M)).d q q'

/-- The vertical differential is the alternating sum of the pullbacks along the faces of the
vertical simplices. -/
lemma verticalDifferential_succ (q : ℕ) :
    p.verticalDifferential hS M q (q + 1) = ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
      TopPair.singularCochainComplexMap (p.verticalPairMap hS (StdSimplex.faceInclusion j)) := by
  unfold verticalDifferential
  exact (CochainComplex.of_d (fun n ↦ (p.verticalCosimplicialCochainComplex hS M).obj ⦋n⦌)
    _ q).trans <| Finset.sum_congr rfl fun j _ ↦ congrArg (fun φ ↦ (-1 : ℤ) ^ (j : ℕ) •
      TopPair.singularCochainComplexMap (p.verticalPairMap hS φ)) <|
        ContinuousMap.ext fun x ↦ (StdSimplex.faceInclusion_apply j x).symm

/-- The vertical differential raises the degree by one. -/
lemma verticalDifferential_eq_zero {q q' : ℕ} (h : ¬ (ComplexShape.up ℕ).Rel q q') :
    p.verticalDifferential hS M q q' = 0 := by
  unfold verticalDifferential
  exact HomologicalComplex.shape _ _ _ h

/-- The vertical differential squares to zero. -/
@[reassoc (attr := simp)]
lemma verticalDifferential_comp_verticalDifferential (q q' q'' : ℕ) :
    p.verticalDifferential hS M q q' ≫ p.verticalDifferential hS M q' q'' = 0 := by
  unfold verticalDifferential
  exact HomologicalComplex.d_comp_d _ _ _ _

/-- **The bicomplex of vertical simplices** of a map `p : E → B` over nested subsets `S' ⊆ S` of
`B`: in bidegree `(i, q)`, the singular `i`-cochains of the pair of the spaces of vertical
`q`-simplices over `S` and `S'`. -/
abbrev verticalBicomplex :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ) where
  X i :=
    { X q := ((p.verticalPair hS q).singularCochainComplex (ModuleCat.of R R) R M).X i
      d q q' := (p.verticalDifferential hS M q q').f i
      shape q q' h := by rw [p.verticalDifferential_eq_zero hS M h, HomologicalComplex.zero_f]
      d_comp_d' q q' q'' _ _ := by
        rw [← HomologicalComplex.comp_f, verticalDifferential_comp_verticalDifferential,
          HomologicalComplex.zero_f] }
  d i i' :=
    { f q := ((p.verticalPair hS q).singularCochainComplex (ModuleCat.of R R) R M).d i i'
      comm' q q' _ := ((p.verticalDifferential hS M q q').comm i i').symm }
  shape i i' h := HomologicalComplex.hom_ext _ _ fun q ↦
    ((p.verticalPair hS q).singularCochainComplex (ModuleCat.of R R) R M).shape i i' h
  d_comp_d' i i' i'' _ _ := HomologicalComplex.hom_ext _ _ fun q ↦
    ((p.verticalPair hS q).singularCochainComplex (ModuleCat.of R R) R M).d_comp_d i i' i''

/-- The module of `TopCat.Hom.verticalBicomplex` in bidegree `(i, q)`: the singular `i`-cochains of
the pair of the vertical `q`-simplices. -/
abbrev verticalCochains (i q : ℕ) : Type u := ((p.verticalBicomplex hS M).X i).X q

variable {M} {i q : ℕ}

/-- The horizontal differential is the coboundary of the pair of vertical simplices. -/
lemma verticalBicomplex_dh (c : p.verticalCochains hS M i q) :
    (p.verticalBicomplex hS M).dh i q c =
      ((p.verticalPair hS q).singularCochainComplex (ModuleCat.of R R) R M).d i (i + 1) c :=
  (p.verticalBicomplex hS M).dh_apply c

/-- The vertical differential, `(-1)ⁱ` times the alternating sum of the pullbacks along the faces of
the vertical simplices. -/
lemma verticalBicomplex_dv (c : p.verticalCochains hS M i q) :
    (p.verticalBicomplex hS M).dv i q c =
      ((-1 : ℤ) ^ i • (∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • (TopPair.singularCochainComplexMap
        (p.verticalPairMap hS (StdSimplex.faceInclusion j))).f i c) :
          p.verticalCochains hS M i (q + 1)) := by
  refine ((p.verticalBicomplex hS M).dv_apply c).trans (congrArg _ ?_)
  refine (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (p.verticalDifferential_succ hS M q) i) c).trans ?_
  rw [HomologicalComplex.sum_f]
  exact (LinearMap.congr_fun (ModuleCat.hom_sum _ _) c).trans (LinearMap.sum_apply _ _ _)

/-! ### The rows -/

/-- The graph of the class map of the pair of the vertical `q`-simplices: the pairs of a horizontal
cocycle and of its class. -/
abbrev verticalClassGraph (i q : ℕ) : Submodule R (p.verticalCochains hS M i q ×
    (p.verticalPair hS q).singularCohomology (ModuleCat.of R R) R M i) :=
  ((p.verticalPair hS q).singularCochainComplex (ModuleCat.of R R) R M).moduleCatClassGraph i

/-- The cochains of the pair of the vertical `q`-simplices which have a class are the horizontal
cocycles. -/
lemma exists_mem_verticalClassGraph_iff {c : p.verticalCochains hS M i q} :
    (∃ α, (c, α) ∈ p.verticalClassGraph hS i q) ↔ (p.verticalBicomplex hS M).dh i q c = 0 := by
  let K := (p.verticalPair hS q).singularCochainComplex (ModuleCat.of R R) R M
  rw [verticalBicomplex_dh]
  exact ⟨fun ⟨_, h⟩ ↦ K.d_eq_zero_of_mem_moduleCatClassGraph h _, fun h ↦
    K.exists_mem_moduleCatClassGraph_of_d_eq_zero (i + 1) (CochainComplex.next ℕ i) h⟩

/-- The vertical differential from a row of odd index induces an isomorphism on the horizontal
cohomology: there it is an alternating sum of an odd number of copies of one isomorphism. -/
private lemma isIso_homologyMap_verticalDifferential (hq : Odd q) (i : ℕ) :
    IsIso (HomologicalComplex.homologyMap (p.verticalDifferential hS M q (q + 1)) i) := by
  let φ : C(StdSimplex ℝ (Fin (q + 1)), StdSimplex ℝ (Fin (q + 1 + 1))) := .const _ (.single 0)
  have h (j : Fin (q + 2)) : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R)
      (ComplexShape.up ℕ) i).map ((-1 : ℤ) ^ (j : ℕ) • TopPair.singularCochainComplexMap
        (R := ModuleCat.of R R) (k := R) (M := M)
          (p.verticalPairMap hS (StdSimplex.faceInclusion j))) =
        (-1 : ℤ) ^ (j : ℕ) • TopPair.singularCohomologyMap (p.verticalPairMap hS φ) i := by
    rw [Functor.map_zsmul, p.singularCohomologyMap_verticalPairMap_eq hS M φ
      (StdSimplex.faceInclusion j)]
    -- The homology functor sends a pullback of cochains to the map on cohomology by definition.
    rfl
  have hsum := (Functor.map_sum _ _ Finset.univ).trans (Finset.sum_congr rfl fun j _ ↦ h j)
  rw [← Finset.sum_smul, Fin.sum_neg_one_pow, ite_eq_right (by grind), one_smul,
    ← verticalDifferential_succ] at hsum
  exact (congrArg (IsIso ·) hsum).mpr (p.isIso_singularCohomologyMap_verticalPairMap hS M φ i)

/-- **The rows of positive index of the bicomplex of vertical simplices do not contribute.** After
taking horizontal cohomology, the rows of positive index form exact complexes in the vertical
direction: their differentials are alternately zero and an isomorphism. -/
theorem exactAt_verticalHomology_flip_rowsSuccUp_verticalBicomplex (i q : ℕ) :
    ((p.verticalBicomplex hS M).rowsSuccUp.flip.verticalHomology i).ExactAt q :=
  -- The differential of this complex from `r` to `r + 1` is, by definition, the map induced on
  -- cohomology by the vertical differential from the row `r + 1`.
  CochainComplex.exactAt_of_forall_even_isIso_d _ (fun r hr ↦
    p.isIso_homologyMap_verticalDifferential hS (q := r + 1) hr.add_one i) q

end TopCat.Hom
