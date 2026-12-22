/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.SerreLocalSystem
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.VerticalSimplices.Prism
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Relative

/-!
# The fibre classes of the vertical cocycles

Let `p : E → B` be a Serre fibration. A cochain of bidegree `(i, t)` of the bicomplex of vertical
simplices of `p` amounts to a family of `t`-cochains of the spaces of lifts to `E` of the singular
`i`-simplices `σ` of `B`, its slices (`TopCat.Hom.verticalSlice`). The slices of a vertical cocycle
are cocycles. Evaluation at the initial vertex of `σ` is a weak homotopy equivalence from the space
of lifts of `σ` to a fibre, so a vertical cocycle has an `i`-cochain of *fibre classes*, with values
in the local system of the degree-`t` cohomology of the fibres. This file shows that this identifies
the complex of the vertical cohomology modules of the bicomplex with the complex of the cochains
with values in this local system. The transport of the local system, which enters in the zeroth
face, comes from the homotopy which moves the evaluation point along an edge of `σ`.

The local system is any system `L` on a subset `S` of the base with an isomorphism to the local
system of the cohomology of the fibres, so that the results apply to restrictions to subsets.

## Main definitions

* `TauCeti.TopCat.fiberCohomologyObjIso`: the values of the local system, read as the cohomology of
  the fibres.
* `TauCeti.TopCat.liftsClass`: the values of the local system, read as classes on the spaces of
  lifts of the singular simplices.
* `TauCeti.TopCat.fiberClassGraph`: the pairs of a vertical cocycle and of its cochain of fibre
  classes.

## Main results

* `TauCeti.TopCat.isVerticalClassGraph_fiberClassGraph`: the complex of the vertical cohomology
  modules is that of the cochains with values in the local system.
* `TauCeti.TopCat.exactAt_verticalHomology_verticalBicomplex`: it is exact at `i` when the
  cohomology of the pair with values in the local system vanishes in degree `i`.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II (with cubical chains).
-/

public section

noncomputable section

open CategoryTheory Convexity Topology TauCeti.LocalCoefficientSystem
open scoped Simplicial

universe u

namespace TauCeti.TopCat

open TopCat.Hom

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {hp : serreFibrations p}
  {R : Type u} [CommRing R] {M : ModuleCat.{u} R} {S : Set B}
  {L : LocalCoefficientSystem.{u, u, u} R (_root_.TopCat.of S)} {t : ℕ}
  (e : L ≅ serreFiberCohomologyLocalSystemOn S R hp M t) {i : ℕ}

/-- The value at a point `x` of `S` of a local system `L` identified with the local system of the
cohomology of the fibres is the cohomology of the fibre over `x`. -/
def fiberCohomologyObjIso (x : FundamentalGroupoid (_root_.TopCat.of S)) :
    L.obj x ≅ (p.fiber x.as.val).singularCohomology (ModuleCat.of R R) R M t :=
  e.app x ≪≫ serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M t ⟨x.as.val⟩

/-- The definition of `TauCeti.TopCat.fiberCohomologyObjIso`. -/
lemma fiberCohomologyObjIso_hom (x : FundamentalGroupoid (_root_.TopCat.of S)) :
    (fiberCohomologyObjIso e x).hom = e.hom.app x ≫
      (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M t ⟨x.as.val⟩).hom :=
  (rfl)

/-- `TauCeti.TopCat.fiberCohomologyObjIso` carries transport in `L` to transport in the
cohomology of the fibres. -/
@[reassoc]
lemma map_mk_comp_fiberCohomologyObjIso_hom {x y : FundamentalGroupoid (_root_.TopCat.of S)}
    (γ : Path x.as y.as) : L.map (Path.Homotopic.Quotient.mk γ) ≫ (fiberCohomologyObjIso e y).hom =
      (fiberCohomologyObjIso e x).hom ≫ fiberCohomologyTransport hp (ModuleCat.of R R) R M t
        (γ.map continuous_subtypeVal) := by
  rw [fiberCohomologyObjIso_hom, fiberCohomologyObjIso_hom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (e.hom.naturality (Path.Homotopic.Quotient.mk γ))).trans ((Category.assoc _ _ _).trans
      ((congrArg (e.hom.app x ≫ ·) ?_).trans (Category.assoc _ _ _).symm)))
  -- The pullback of a local system evaluates on the class of a path by definition.
  refine (congrArg (· ≫ _) (serreFiberCohomologyLocalSystem_map_mk hp (ModuleCat.of R R) R M t
    (b₀ := ⟨x.as.val⟩) (b₁ := ⟨y.as.val⟩) (γ.map continuous_subtypeVal))).trans ?_
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- The two sides differ only in the presentation of the points of `S` as points of `B`.
  rfl

/-- The value of `L` at the initial vertex of a singular simplex `σ` of `S`, read as the degree-`t`
cohomology of the space of lifts of `σ`, through evaluation of the lifts at the initial vertex. -/
def liftsClass (σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i⦌) :
    L.obj (initialVertex σ) ⟶
      (p.lifts (baseSimplex σ)).singularCohomology (ModuleCat.of R R) R M t :=
  (fiberCohomologyObjIso e (initialVertex σ)).hom ≫ _root_.TopCat.singularCohomologyMap
    (p.liftsEval (baseSimplex σ) (baseSimplex_single_zero σ)) t

/-- The definition of `TauCeti.TopCat.liftsClass`, on elements. -/
lemma liftsClass_apply (σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i⦌)
    (x : L.obj (initialVertex σ)) :
    liftsClass e σ x = _root_.TopCat.singularCohomologyMap
      (p.liftsEval (baseSimplex σ) (baseSimplex_single_zero σ)) t
        ((fiberCohomologyObjIso e (initialVertex σ)).hom x) :=
  (rfl)

/-- Evaluation of the lifts at the initial vertex is a weak homotopy equivalence, so a value of `L`
is determined by its class on the space of lifts. -/
instance isIso_liftsClass (σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i⦌) :
    IsIso (liftsClass e σ) := by
  have := (isWeakHomotopyEquivalence_liftsEval hp (baseSimplex σ)
    (baseSimplex_single_zero σ)).isIso_singularCohomologyMap (ModuleCat.of R R) R M t
  rw [TopCat.ofHom_hom] at this
  rw [liftsClass]
  infer_instance

/-- Reading the values of `L` as classes on the spaces of lifts carries the transport of `L` from
the initial vertex of a face of `σ` to the initial vertex of `σ` to restriction of the lifts to
that face. -/
lemma map_vertexTransport_comp_liftsClass
    (σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i + 1⦌) (j : Fin (i + 2)) :
    L.map (inv (vertexTransport (SimplexCategory.δ j).op σ)) ≫ liftsClass e σ =
      liftsClass e ((TopCat.toSSet.obj _).δ j σ) ≫
        _root_.TopCat.singularCohomologyMap (p.liftsFace σ j) t := by
  let q : Path (SimplexCategory.toTop.{u}.map (SimplexCategory.δ j)
      (SimplexCategory.toTopInitialVertex ⦋i⦌)) (SimplexCategory.toTopInitialVertex ⦋i + 1⦌) :=
    PathConnectedSpace.somePath _ _
  rw [inv_vertexTransport]
  refine (congrArg (fun γ ↦ L.map γ ≫ liftsClass e σ) (pathTransport_eq_mk σ q)).trans ?_
  rw [liftsClass, liftsClass, ← Category.assoc]
  refine (congrArg (· ≫ _) (map_mk_comp_fiberCohomologyObjIso_hom e _)).trans ?_
  rw [Category.assoc, Category.assoc, ← _root_.TopCat.singularCohomologyMap_comp]
  refine congrArg (_ ≫ ·) ?_
  let H : C(unitInterval × p.lifts (baseSimplex σ), E) :=
    ⟨fun x ↦ x.2.val (q x.1).down, Continuous.eval (continuous_subtypeVal.comp continuous_snd)
      (continuous_uliftDown.comp (q.continuous.comp continuous_fst))⟩
  have hv : (SimplexCategory.toTop.{u}.map (SimplexCategory.δ j)
      (SimplexCategory.toTopInitialVertex ⦋i⦌)).down = .map j.succAbove (.single 0) := by
    rw [SimplexCategory.toTop_map_toTopInitialVertex_down, StdSimplex.map_single]
    -- The face `δ j` is the map `j.succAbove` on vertices, by definition.
    rfl
  refine fiberCohomologyTransport_comp_singularCohomologyMap hp (ModuleCat.of R R) R M t
    ((q.map (TopCat.simplexMap σ).continuous).map continuous_subtypeVal) _ _ H
    (fun r x ↦ DFunLike.congr_fun x.property (q r).down) (fun x ↦ ?_) (fun x ↦ ?_)
  · refine (congrArg (fun z ↦ x.val z.down) q.source).trans ((congrArg x.val hv).trans ?_)
    exact ((coe_liftsEval_apply p _ (baseSimplex_single_zero _) (p.liftsFace σ j x)).trans
      (coe_liftsFace_apply p σ j x _)).symm
  · refine (congrArg (fun z ↦ x.val z.down) q.target).trans ((congrArg x.val
      (SimplexCategory.toTopInitialVertex_down _)).trans ?_)
    exact (coe_liftsEval_apply p _ (baseSimplex_single_zero σ) x).symm

variable {S' : Set B} (hS : S' ⊆ S)

/-- The value of a relative cochain with values in `L`, read as a class on the space of lifts. -/
def liftsValue (σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i⦌) :
    ((TopPair.ofInclusion hS).directCochainComplex L).X i →ₗ[R]
      (p.lifts (baseSimplex σ)).singularCohomology (ModuleCat.of R R) R M t :=
  (liftsClass e σ).hom ∘ₗ cochainComplexEval L i σ ∘ₗ
    (((TopPair.ofInclusion hS).directCochainComplexι L).f i).hom

/-- The definition of `TauCeti.TopCat.liftsValue`, on elements. -/
lemma liftsValue_apply (σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i⦌)
    (b : ((TopPair.ofInclusion hS).directCochainComplex L).X i) :
    liftsValue e hS σ b = liftsClass e σ
      (cochainComplexEval L i σ (((TopPair.ofInclusion hS).directCochainComplexι L).f i b)) :=
  (rfl)

/-- A relative cochain with values in `L` is determined by its values. -/
lemma liftsValue_ext {b b' : ((TopPair.ofInclusion hS).directCochainComplex L).X i}
    (h : ∀ σ, liftsValue e hS σ b = liftsValue e hS σ b') : b = b' :=
  (TopPair.ofInclusion hS).directCochainComplexι_f_injective L i <| cochainComplex_ext L fun σ ↦
    (ConcreteCategory.bijective_of_isIso (liftsClass e σ)).1 (h σ)

/-- The values of a relative cochain with values in `L` may be prescribed, subject to vanishing on
the simplices of `S'`. -/
lemma exists_liftsValue_eq (v : ∀ σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i⦌,
      (p.lifts (baseSimplex σ)).singularCohomology (ModuleCat.of R R) R M t)
    (hv : ∀ σ, Set.range (baseSimplex σ) ⊆ S' → v σ = 0) :
    ∃ b : ((TopPair.ofInclusion hS).directCochainComplex L).X i,
      ∀ σ, liftsValue e hS σ b = v σ := by
  choose w hw using fun σ ↦ (ConcreteCategory.bijective_of_isIso (liftsClass e σ)).2 (v σ)
  obtain ⟨b, hb⟩ := ((TopPair.ofInclusion hS).exists_directCochainComplexι_f_apply_eq_iff L i
    ((cochainComplexXIso L i).inv w)).2 fun σ ↦ by
      rw [cochainComplexXIso_inv_eval]
      refine (ConcreteCategory.bijective_of_isIso (liftsClass e _)).1 ?_
      rw [hw, map_zero]
      exact hv _ ((range_baseSimplex_subset_iff hS _).2 ⟨σ, rfl⟩)
  exact ⟨b, fun σ ↦ by rw [liftsValue_apply, hb, cochainComplexXIso_inv_eval, hw]⟩

/-- The values of a relative cochain with values in `L` on the simplices of `S'` vanish. -/
lemma liftsValue_eq_zero {σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i⦌}
    (hσ : Set.range (baseSimplex σ) ⊆ S')
    (b : ((TopPair.ofInclusion hS).directCochainComplex L).X i) : liftsValue e hS σ b = 0 := by
  obtain ⟨σ, rfl⟩ := (range_baseSimplex_subset_iff hS σ).1 hσ
  rw [liftsValue_apply, ((TopPair.ofInclusion hS).exists_directCochainComplexι_f_apply_eq_iff L i
    _).1 ⟨b, rfl⟩, map_zero]

/-- The values of a coboundary with values in `L`. -/
lemma liftsValue_d (σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i + 1⦌)
    (b : ((TopPair.ofInclusion hS).directCochainComplex L).X i) :
    liftsValue e hS σ (((TopPair.ofInclusion hS).directCochainComplex L).d i (i + 1) b) =
      ∑ j : Fin (i + 2), (-1 : ℤ) ^ (j : ℕ) • _root_.TopCat.singularCohomologyMap
        (p.liftsFace σ j) t (liftsValue e hS ((TopCat.toSSet.obj _).δ j σ) b) := by
  rw [liftsValue_apply, ← HomologicalComplex.Hom.comm_apply, cochainComplex_d_eval, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul]
  exact congrArg _ (ConcreteCategory.congr_hom (map_vertexTransport_comp_liftsClass e σ j) _)

/-- The pairs `(c, b)` of a vertical cocycle `c`, of bidegree `(i, t)`, and the relative
`i`-cochain `b` with values in `L` formed of the classes of its slices. -/
def fiberClassGraph (i : ℕ) : Submodule R (p.verticalCochains hS M i t ×
    ((TopPair.ofInclusion hS).directCochainComplex L).X i) :=
  ⨅ σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i⦌,
    (((p.lifts (baseSimplex σ)).singularCochainComplex (ModuleCat.of R R) R M).moduleCatClassGraph
      t).comap ((p.verticalSlice hS σ).prodMap (liftsValue e hS σ))

variable {e hS} {c : p.verticalCochains hS M i t}
  {b : ((TopPair.ofInclusion hS).directCochainComplex L).X i}

/-- Membership in `TauCeti.TopCat.fiberClassGraph`, slice by slice. -/
lemma mem_fiberClassGraph_iff : (c, b) ∈ fiberClassGraph e hS i ↔ ∀ σ,
    (p.verticalSlice hS σ c, liftsValue e hS σ b) ∈
      ((p.lifts (baseSimplex σ)).singularCochainComplex (ModuleCat.of R R) R M).moduleCatClassGraph
        t := by
  simp [fiberClassGraph]

/-- The vertical cocycles with zero fibre classes are the vertical coboundaries. -/
private lemma mem_fiberClassGraph_zero_iff : (c, 0) ∈ fiberClassGraph e hS i ↔
    ∃ x, c = (p.verticalBicomplex hS M).fromBelow x i t := by
  simp only [mem_fiberClassGraph_iff, map_zero]
  rcases t with _ | t
  · simp only [CochainComplex.mem_moduleCatClassGraph_zero_zero_iff]
    refine ⟨fun h ↦ ⟨0, verticalSlice_ext p hS fun σ ↦ by
      rw [h σ, HomologicalComplex₂.fromBelow_zero, map_zero]⟩, ?_⟩
    rintro ⟨x, rfl⟩ σ
    rw [HomologicalComplex₂.fromBelow_zero, map_zero]
  · simp only [CochainComplex.mem_moduleCatClassGraph_succ_zero_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · choose y hy using h
      obtain ⟨x, hx⟩ := exists_verticalSlice_eq p hS fun σ ↦ (-1 : ℤ) ^ i • y σ
      refine ⟨(p.verticalBicomplex hS M).singleFamily i t x, verticalSlice_ext p hS fun σ ↦ ?_⟩
      rw [HomologicalComplex₂.fromBelow_succ, HomologicalComplex₂.singleFamily_eq_same,
        verticalSlice_dv]
      by_cases hσ : Set.range (baseSimplex σ) ⊆ S'
      · rw [verticalSlice_eq_zero p hS hσ, verticalSlice_eq_zero p hS hσ, map_zero, smul_zero]
      · rw [hx σ hσ, map_zsmul, hy, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    · rintro ⟨x, rfl⟩ σ
      refine ⟨(-1 : ℤ) ^ i • p.verticalSlice hS σ (x i t), ?_⟩
      rw [map_zsmul, ← verticalSlice_dv, HomologicalComplex₂.fromBelow_succ]

variable (e hS) in
/-- **Fibre classes describe the complex of the vertical cohomology modules in degree `t` of the
bicomplex of vertical simplices**: it is the complex of the relative cochains with values in `L`.
The vertical cocycles have a unique cochain of fibre classes, every cochain arises, the vertical
coboundaries are the vertical cocycles with zero fibre classes, and the horizontal differential
induces the coboundary with values in `L`. -/
theorem isVerticalClassGraph_fiberClassGraph :
    (p.verticalBicomplex hS M).IsVerticalClassGraph t (fiberClassGraph e hS) where
  exists_right_iff {i c} := by
    rw [dv_verticalBicomplex_eq_zero_iff]
    refine ⟨fun ⟨_, h⟩ σ ↦
      HomologicalComplex.d_eq_zero_of_mem_moduleCatClassGraph (mem_fiberClassGraph_iff.1 h σ) _,
      fun hc ↦ ?_⟩
    choose v hv using fun σ ↦ HomologicalComplex.exists_mem_moduleCatClassGraph_of_d_eq_zero
      (t + 1) (by simp) (hc σ)
    obtain ⟨b, hb⟩ := exists_liftsValue_eq e hS v fun σ hσ ↦
      HomologicalComplex.eq_of_mem_moduleCatClassGraph (hv σ) (by
        rw [verticalSlice_eq_zero p hS hσ]; exact zero_mem _)
    exact ⟨b, mem_fiberClassGraph_iff.2 fun σ ↦ by rw [hb]; exact hv σ⟩
  exists_left {i} b := by
    choose f hf using fun σ ↦ HomologicalComplex.exists_mem_moduleCatClassGraph
      (liftsValue e hS σ b)
    obtain ⟨c, hc⟩ := exists_verticalSlice_eq p hS f
    refine ⟨c, mem_fiberClassGraph_iff.2 fun σ ↦ ?_⟩
    by_cases hσ : Set.range (baseSimplex σ) ⊆ S'
    · rw [verticalSlice_eq_zero p hS hσ, liftsValue_eq_zero e hS hσ]
      exact zero_mem _
    · exact (hc σ hσ).symm ▸ hf σ
  eq_of_mem h h' := liftsValue_ext e hS fun σ ↦ HomologicalComplex.eq_of_mem_moduleCatClassGraph
    (mem_fiberClassGraph_iff.1 h σ) (mem_fiberClassGraph_iff.1 h' σ)
  mem_zero_iff := mem_fiberClassGraph_zero_iff
  d_mem h := by
    refine mem_fiberClassGraph_iff.2 fun σ ↦ ?_
    rw [verticalSlice_dh, liftsValue_d, prod_mk_sum]
    exact sum_mem fun j _ ↦ zsmul_mem
      (HomologicalComplex.map_mem_moduleCatClassGraph _ (mem_fiberClassGraph_iff.1 h _)) _

variable (e hS) in
include e in
/-- The complex of the vertical cohomology modules in degree `t` of the bicomplex of vertical
simplices is exact at `i` when the cohomology of the pair `(S, S')` with values in the local system
of the degree-`t` cohomology of the fibres vanishes in degree `i`. -/
theorem exactAt_verticalHomology_verticalBicomplex
    (h : Limits.IsZero ((TopPair.ofInclusion hS).directCohomology L i)) :
    ((p.verticalBicomplex hS M).verticalHomology t).ExactAt i :=
  (HomologicalComplex₂.isVerticalClassGraph_moduleCatClassGraph t).exactAt_iff.2
    ((isVerticalClassGraph_fiberClassGraph e hS).exactAt_iff.1
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 h))

end TauCeti.TopCat
