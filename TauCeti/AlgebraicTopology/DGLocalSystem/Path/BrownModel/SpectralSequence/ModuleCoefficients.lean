/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Coefficients.RTensor
public import TauCeti.AlgebraicTopology.DGLocalSystem.Fibration
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Homology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Coefficients
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Augmentation

/-!
# Brown's theorem on spectral sequences with coefficients in a module

Let `C ⊆ B` be a relative CW complex, `M` a Brown model at `b` (`TauCeti.BrownModel`) whose
generators of index `n` go to chains over the `n`-skeleton of `C`, `p : E → B` a continuous map and
`N` a module over the commutative ground ring `R`. This file proves that the index spectral sequence
of the twisted complex of `M` with coefficients in the DG local system `C_*(F'_b) ⊗[R] N`, the
chains on the fibre of the Moore-path replacement `E' → B` of `p` with coefficients in `N`, is the
spectral sequence of the singular chains of `E'` with coefficients in `N`, filtered by the preimages
of the skeleta of `C`.

The comparison is `Ψ ⊗ N`, for the fibration comparison `Ψ : C_*(F'_b) ⊗ K → C_*(E')` over `R`
(`TauCeti.BrownModel.fibrationComparisonCochainMap`), between the twisted complex with coefficients
in `C_*(F'_b) ⊗[R] N`
(`TauCeti.RowFiniteTwistingCocycle.coefficientCochainComplexRTensorIso`) and the cubical chains of
`E'` with coefficients in `N`, followed by the comparison of the latter with singular chains
(`TauCeti.cubicalTensorToSingularExtend`). On every stage of the filtrations `Ψ` is a
quasi-isomorphism between complexes which are bounded above, with flat terms, so its tensor product
with `N` is a quasi-isomorphism on that stage as well.

## Main definitions

* `TauCeti.BrownModel.fibrationComparisonTensorCochainMap M p N`: the comparison with coefficients
  in `N`, as a cochain map.
* `TauCeti.BrownModel.fibrationComparisonTensorFiltrationMap`: the morphism of filtrations it
  induces.
* `TauCeti.BrownModel.filteredSpaceSpectralSequenceMap`: the morphism it induces from the index
  spectral sequence to the spectral sequence of the singular chains with coefficients in `N`.
* `TauCeti.brownModelFilteredSpaceSpectralSequenceIso`: for Brown's model of a CW complex, the
  isomorphism of spectral sequences.

## Main results

* `TauCeti.BrownModel.nonneg_ind_of_isStageBoundary`: the generators of a Brown model that satisfies
  the stage condition have nonnegative index, outside degenerate cases.
* `TauCeti.BrownModel.quasiIso_fibrationComparisonTensorFiltrationMap_app`: the comparison with
  coefficients in `N` is a quasi-isomorphism on every stage when the one over `R` is.
* `TauCeti.BrownModel.isIso_filteredSpaceSpectralSequenceMap`: it then induces an isomorphism of
  spectral sequences.
* `TauCeti.BrownModel.filteredSpaceSpectralSequenceMap_naturality`: the comparison of spectral
  sequences is natural in maps over `B` and in the module `N`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Set Topology Topology.RelCWComplex

namespace TauCeti

open MooreReplacement

universe u

/-- The normalized cubical chains of a space, reindexed as a cochain complex in nonpositive degrees,
are K-flat: they are bounded above and their terms are projective. -/
private theorem isKFlat_normalizedCubicalChainComplex_extend (R : Type u) [CommRing R]
    (X : TopCat.{u}) :
    CochainComplex.IsKFlat (((normalizedCubicalChainComplex R).obj X).extend
      ComplexShape.embeddingDownNat) := by
  have h (n : ℤ) : Module.Flat R ((((normalizedCubicalChainComplex R).obj X).extend
      ComplexShape.embeddingDownNat).X n) := by
    by_cases hn : ∃ i, ComplexShape.embeddingDownNat.f i = n
    · obtain ⟨i, hi⟩ := hn
      exact Module.Flat.of_linearEquiv (((normalizedCubicalChainComplex R).obj X).extendXIso
        ComplexShape.embeddingDownNat hi).toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero (((normalizedCubicalChainComplex R).obj X
        ).isZero_extend_X ComplexShape.embeddingDownNat n (not_exists.1 hn))
      infer_instance
  exact CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat _ 0 h

namespace BrownModel

variable {E E'' B : Type u} [TopologicalSpace E] [TopologicalSpace E''] [TopologicalSpace B]
  {b : B} {H : Type*} {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}

/-- **The fibration comparison with coefficients in a module `N`**, as a cochain map from the
twisted complex of a Brown model `M` with coefficients in the DG local system `C_*(F'_b) ⊗[R] N` to
the singular chains with coefficients in `N` of the total space `E'` of the Moore-path replacement
of `p`, reindexed as a cochain complex in nonpositive degrees: the fibration comparison over `R`,
tensored with `N`, followed by the comparison of cubical and simplicial chains. -/
def fibrationComparisonTensorCochainMap (M : BrownModel B b H R P ind) (p : C(E, B))
    (N : ModuleCat.{u} R) :
    M.cocycle.coefficientCochainComplex
        ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R).rTensor N) ⟶
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj N).obj
        (TopCat.of (MooreReplacement p))).extend ComplexShape.embeddingDownNat :=
  (M.cocycle.coefficientCochainComplexRTensorIso _ N).inv ≫
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).map (M.fibrationComparisonCochainMap p) ≫
      cubicalTensorToSingularExtend R N _

/-- The fibration comparison with coefficients in `N`, read on the tensor product with `N` of the
twisted complex with coefficients in `C_*(F'_b)`. -/
@[reassoc]
theorem coefficientCochainComplexRTensorIso_hom_comp_fibrationComparisonTensorCochainMap
    (M : BrownModel B b H R P ind) (p : C(E, B)) (N : ModuleCat.{u} R) :
    (M.cocycle.coefficientCochainComplexRTensorIso _ N).hom ≫
        M.fibrationComparisonTensorCochainMap p N =
      ((tensorRight N).mapHomologicalComplex (.up ℤ)).map (M.fibrationComparisonCochainMap p) ≫
        cubicalTensorToSingularExtend R N _ := by
  rw [fibrationComparisonTensorCochainMap, Iso.hom_inv_id_assoc]

/-- **Naturality of the fibration comparison with coefficients in a module**, in maps `h : E → E''`
over `B` and in linear maps `ψ : N ⟶ N'`: the comparison of `p''` with coefficients in `N'` on the
coefficients pushed forward along `C_*(F'_b) ⊗[R] N → C_*(F''_b) ⊗[R] N'` is the comparison of `p`
with coefficients in `N`, followed by the maps of singular chains induced by `ψ` and by the map
`TauCeti.MooreReplacement.mapOver h hh` of the total spaces of the Moore-path replacements. -/
theorem fibrationComparisonTensorCochainMap_naturality (M : BrownModel B b H R P ind)
    {p : C(E, B)} {p'' : C(E'', B)} (h : C(E, E'')) (hh : p''.comp h = p) {N N' : ModuleCat.{u} R}
    (ψ : N ⟶ N') :
    M.fibrationComparisonTensorCochainMap p N ≫
        HomologicalComplex.extendMap (((singularChainComplexFunctor (ModuleCat.{u} R)).map ψ).app
          (TopCat.of (MooreReplacement p))) _ ≫
        HomologicalComplex.extendMap (((singularChainComplexFunctor (ModuleCat.{u} R)).obj N').map
          (TopCat.ofHom (mapOver h hh))) _ =
      M.cocycle.coefficientCochainComplexMap _ _
          ((fibrationLocalSystemMap R h hh).rTensorMap ψ.hom) ≫
        M.fibrationComparisonTensorCochainMap p'' N' := by
  rw [← cancel_epi (M.cocycle.coefficientCochainComplexRTensorIso
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) N).hom,
    coefficientCochainComplexRTensorIso_hom_comp_fibrationComparisonTensorCochainMap_assoc,
    RowFiniteTwistingCocycle.coefficientCochainComplexRTensorIso_hom_naturality_assoc,
    coefficientCochainComplexRTensorIso_hom_comp_fibrationComparisonTensorCochainMap,
    cubicalTensorToSingularExtend_naturality_coefficient_assoc,
    ← cubicalTensorToSingularExtend_naturality]
  -- Move the change of coefficients `ψ` across the maps of complexes over `R`.
  rw [map_tensorRight_mapHomologicalComplex_comp_whisker_assoc,
    map_tensorRight_mapHomologicalComplex_comp_whisker_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, coefficientCochainComplexMap_comp_fibrationComparisonCochainMap]

section Filtration

variable [T2Space B] {C D : Set B} [RelCWComplex C D] (M : BrownModel B b H R P ind)
  (p : C(E, B)) (N : ModuleCat.{u} R)
  (hM : ∀ x, M.comparison x ∈ pathFromChainSkeleton b C H R (ind x))
  (hm : ∀ x y, ind x ≤ ind y → M.cocycle.m x y = 0)

/-- The fibration comparison over `R` on the stage `q`, between the complexes representing the
stages of the two filtrations. -/
private def stageMap (q : ℤ) :
    M.cocycle.indexCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) hm q ⟶
      ((normalizedCubicalChainComplex R).obj
        (TopCat.of (preimageSkeleton C (endpoint p) q))).extend ComplexShape.embeddingDownNat :=
  (M.cocycle.indexFiltrationFunctorObjIso _ hm q).inv ≫
    (M.fibrationComparisonFiltrationMap p hM hm).app q ≫
      (CochainComplex.filtrationFunctorObjIsoOfEqMk _ _
        (chainFiltrationι (normalizedCubicalChainComplex R) (Y := TopCat.of (MooreReplacement p))
          (preimageSkeleton C (endpoint p)) q) (chainFiltration_def _ _ q)).hom

private theorem stageMap_comp_chainFiltrationι (q : ℤ) :
    stageMap M p hM hm q ≫
        chainFiltrationι (normalizedCubicalChainComplex R) (Y := TopCat.of (MooreReplacement p))
          (preimageSkeleton C (endpoint p)) q =
      M.cocycle.indexCochainComplexι _ hm q ≫ M.fibrationComparisonCochainMap p := by
  rw [stageMap, Category.assoc, Category.assoc,
    CochainComplex.filtrationFunctorObjIsoOfEqMk_hom_comp,
    CochainComplex.filtrationFunctorMap_app_comp, Iso.inv_comp_eq]
  exact (M.cocycle.indexFiltrationFunctorObjIso_hom_comp_ι_assoc _ hm q _).symm

/-- The fibration comparison with coefficients in `N` on the stage `q`, between the complexes
representing the stages of the two filtrations. -/
private def stageTensorMap (q : ℤ) :
    M.cocycle.indexCochainComplex
        ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R).rTensor N) hm q ⟶
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj N).obj
        (TopCat.of (preimageSkeleton C (endpoint p) q))).extend ComplexShape.embeddingDownNat :=
  (M.cocycle.indexCochainComplexRTensorIso _ N hm q).inv ≫
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).map (stageMap M p hM hm q) ≫
      cubicalTensorToSingularExtend R N _

private theorem stageTensorMap_comp_chainFiltrationι (q : ℤ) :
    stageTensorMap M p N hM hm q ≫
        chainFiltrationι ((singularChainComplexFunctor (ModuleCat.{u} R)).obj N)
          (Y := TopCat.of (MooreReplacement p)) (preimageSkeleton C (endpoint p)) q =
      M.cocycle.indexCochainComplexι _ hm q ≫ M.fibrationComparisonTensorCochainMap p N := by
  rw [stageTensorMap, Category.assoc, Category.assoc, Iso.inv_comp_eq,
    ← RowFiniteTwistingCocycle.map_indexCochainComplexι_comp_rTensorIso_hom_assoc,
    coefficientCochainComplexRTensorIso_hom_comp_fibrationComparisonTensorCochainMap,
    ← Functor.map_comp_assoc, ← stageMap_comp_chainFiltrationι M p hM hm q, chainFiltrationι_def,
    chainFiltrationι_def, Functor.map_comp_assoc]
  exact congrArg (_ ≫ ·) (cubicalTensorToSingularExtend_naturality N _).symm

include hM in
/-- **The fibration comparison with coefficients in `N` preserves the skeletal filtrations.** -/
theorem factors_chainFiltration_fibrationComparisonTensorCochainMap (q : ℤ) :
    (chainFiltration ((singularChainComplexFunctor (ModuleCat.{u} R)).obj N)
        (Y := TopCat.of (MooreReplacement p)) (preimageSkeleton C (endpoint p)) q).Factors
      ((M.cocycle.indexSubobject
          ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R).rTensor N)
          hm q).arrow ≫ M.fibrationComparisonTensorCochainMap p N) := by
  rw [RowFiniteTwistingCocycle.indexSubobject_eq_mk, chainFiltration_def]
  exact (Subobject.mk_factors_iff _ _).2 ⟨(Subobject.underlyingIso _).hom ≫
    stageTensorMap M p N hM hm q, (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (stageTensorMap_comp_chainFiltrationι M p N hM hm q)).trans
        (Subobject.underlyingIso_hom_comp_eq_mk_assoc _ _)⟩

/-- The morphism of filtration functors induced by the fibration comparison with coefficients in a
module `N`, from the index filtration of the twisted complex with coefficients in
`C_*(F'_b) ⊗[R] N` to the filtration of the singular chains of `E'` with coefficients in `N` by the
preimages of the skeleta of `C`. -/
abbrev fibrationComparisonTensorFiltrationMap :
    M.cocycle.indexFiltrationFunctor
        ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R).rTensor N) hm ⟶
      CochainComplex.filtrationFunctor _ (monotone_chainFiltration
        ((singularChainComplexFunctor (ModuleCat.{u} R)).obj N)
        (Y := TopCat.of (MooreReplacement p)) (monotone_preimageSkeleton (C := C) (endpoint p))) :=
  CochainComplex.filtrationFunctorMap _ _ (M.fibrationComparisonTensorCochainMap p N)
    (M.factors_chainFiltration_fibrationComparisonTensorCochainMap p N hM hm)

private theorem fibrationComparisonTensorFiltrationMap_app_comp (q : ℤ) :
    (M.fibrationComparisonTensorFiltrationMap p N hM hm).app q ≫
        (CochainComplex.filtrationFunctorObjIsoOfEqMk _ _
          (chainFiltrationι ((singularChainComplexFunctor (ModuleCat.{u} R)).obj N)
            (Y := TopCat.of (MooreReplacement p)) (preimageSkeleton C (endpoint p)) q)
          (chainFiltration_def _ _ q)).hom =
      (M.cocycle.indexFiltrationFunctorObjIso _ hm q).hom ≫ stageTensorMap M p N hM hm q := by
  refine (cancel_mono (chainFiltrationι ((singularChainComplexFunctor (ModuleCat.{u} R)).obj N)
    (Y := TopCat.of (MooreReplacement p)) (preimageSkeleton C (endpoint p)) q)).1 ?_
  rw [Category.assoc, CochainComplex.filtrationFunctorObjIsoOfEqMk_hom_comp,
    CochainComplex.filtrationFunctorMap_app_comp, Category.assoc,
    stageTensorMap_comp_chainFiltrationι]
  exact (M.cocycle.indexFiltrationFunctorObjIso_hom_comp_ι_assoc _ hm q _).symm

include hM hm in
/-- **The generators of a Brown model that satisfies the stage condition have nonnegative index**,
unless the fibre `F'_b` is empty or the ground ring is trivial. A generator `x` of negative index
would make `[y] ⊗ x`, for a point `y` of `F'_b`, a relative cycle modulo the stage below, over the
same part of `E'`, so that `[y]` would be a boundary. -/
theorem nonneg_ind_of_isStageBoundary [Nontrivial R] [Nonempty (Fiber p b)]
    (hstage : ∀ q : ℤ, M.IsStageBoundary C p q) (x : P) : 0 ≤ ind x := by
  by_contra! hx
  obtain ⟨y⟩ := ‹Nonempty (Fiber p b)›
  let hD := cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R
  let c : cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R :=
    cubicalChainModuleLof _ _ R 0 (NormalizedCubicalChain.ofCube _ R (.const _ y))
  have hs : Finsupp.single x c ∈ rowFiniteIndexFiltration (R := R) ind (ind x) :=
    (mem_rowFiniteIndexFiltration_iff ind).2 fun z hz ↦
      Finsupp.single_eq_of_ne fun h ↦ hz.ne (h ▸ rfl)
  have hskel : preimageSkeleton C (endpoint p) (ind x - 1) =
      preimageSkeleton C (endpoint p) (ind x) := by
    rw [preimageSkeleton_of_neg _ hx, preimageSkeleton_of_neg _ (by lia)]
  have hw := M.fibrationComparison_mem_cubicalChainModuleSupportedIn p hM hs
  have hDs := M.cocycle.coefficientDifferential_single_sub_mem hD hm x c
  rw [cubicalChainModuleDifferential_lof_zero, Finsupp.single_zero, sub_zero] at hDs
  -- The differential of `[y] ⊗ x` lies in the stage below, where it is a boundary.
  obtain ⟨u, hu, w, hw', hdu, huw⟩ := (M.isStageBoundary_iff C p).1 (hstage (ind x - 1)) _ hDs
    (M.fibrationComparison p (Finsupp.single x c)) (hskel ▸ hw)
    (M.cocycle.coefficientDifferential_sq_zero hD _)
    (M.fibrationComparison_coefficientDifferential p _)
  have hu' := rowFiniteIndexFiltration_mono ind (sub_le_self (ind x) zero_le_one) hu
  -- So `[y] ⊗ x` differs from a cycle, which is a boundary in its own stage, by an element below.
  obtain ⟨v, hv, -, -, hdv, -⟩ := (M.isStageBoundary_iff C p).1 (hstage (ind x))
    (Finsupp.single x c - u) (sub_mem hs hu') w (hskel ▸ hw') (by rw [map_sub, hdu, sub_self])
    (by rw [map_sub, ← huw, add_sub_cancel_left])
  have h := DFunLike.congr_fun hdv x
  rw [M.cocycle.coefficientDifferential_apply_of_eq hD hm hv rfl, sub_apply,
    Finsupp.single_eq_same, (mem_rowFiniteIndexFiltration_iff ind).1 hu x (by lia), sub_zero] at h
  simpa [c] using congrArg (cubicalChainModuleAugmentation _ (MooreLoopSpace B b) R) h

include hM in
/-- The stages of the index filtration are bounded above when the stage condition holds. -/
private theorem isStrictlyLE_indexCochainComplex_of_isStageBoundary
    (hstage : ∀ q : ℤ, M.IsStageBoundary C p q) (q : ℤ) :
    (M.cocycle.indexCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) hm q).IsStrictlyLE
        0 := by
  rcases subsingleton_or_nontrivial (cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) with
    h | h
  · refine (CochainComplex.isStrictlyLE_iff _ _).2 fun n _ ↦ ?_
    have := (M.cocycle.indexCochainComplexXEquiv (cubicalChainModule_isDGRightModule (Fiber p b)
      (MooreLoopSpace B b) R) hm q n).toEquiv.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  · have : Nontrivial R :=
      Module.nontrivial R (cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
    have : Nonempty (Fiber p b) := by
      by_contra! hF
      exact not_subsingleton (cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) inferInstance
    simpa using M.cocycle.isStrictlyLE_indexCochainComplex (cubicalChainModule_isDGRightModule
      (Fiber p b) (MooreLoopSpace B b) R) hm (fun _ ↦ cubicalChainModuleGrading_eq_bot)
        (M.nonneg_ind_of_isStageBoundary p hM hm hstage) q

/-- **The fibration comparison with coefficients in a module is a quasi-isomorphism on every
stage.** If the fibration comparison over the ground ring satisfies the stage condition
`TauCeti.BrownModel.IsStageBoundary` at every stage, then for every module `N` the comparison with
coefficients in `N` is a quasi-isomorphism on every stage. -/
theorem quasiIso_fibrationComparisonTensorFiltrationMap_app
    (hstage : ∀ q : ℤ, M.IsStageBoundary C p q) (q : ℤ) :
    QuasiIso ((M.fibrationComparisonTensorFiltrationMap p N hM hm).app q) := by
  have := M.quasiIso_fibrationComparisonFiltrationMap_app p hM hm hstage q
  -- Both sides of the comparison at the stage `q` are bounded above with flat terms.
  have h₁ : (M.cocycle.indexCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) hm q).IsKFlat :=
    have := isStrictlyLE_indexCochainComplex_of_isStageBoundary M p hM hm hstage q
    CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat _ 0 fun n ↦
      M.cocycle.flat_indexCochainComplex_X _ hm q n
  have h₂ := isKFlat_normalizedCubicalChainComplex_extend R
    (TopCat.of (preimageSkeleton C (endpoint p) q))
  have h₃ : QuasiIso (stageMap M p hM hm q) := by
    unfold stageMap
    infer_instance
  have h₄ : QuasiIso (((tensorRight N).mapHomologicalComplex (.up ℤ)).map
      (stageMap M p hM hm q)) :=
    CochainComplex.quasiIso_mapHomologicalComplex_tensorRight_of_isKFlat N _
  have h₅ : QuasiIso (stageTensorMap M p N hM hm q) :=
    have := quasiIso_comp (((tensorRight N).mapHomologicalComplex (.up ℤ)).map
      (stageMap M p hM hm q)) (cubicalTensorToSingularExtend R N _)
    quasiIso_comp _ _
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk _ _
    (fibrationComparisonTensorFiltrationMap_app_comp M p N hM hm q).symm)).2 h₅

/-- **The morphism of spectral sequences induced by the fibration comparison with coefficients in a
module `N`**, from the index spectral sequence of the twisted complex with coefficients in
`C_*(F'_b) ⊗[R] N` to the spectral sequence of the singular chains of `E'` with coefficients in `N`,
filtered by the preimages of the skeleta of `C`. -/
def filteredSpaceSpectralSequenceMap :
    M.cocycle.indexSpectralSequence
        ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R).rTensor N) hm ⟶
      filteredSpaceSpectralSequence N
        (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p))) :=
  Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
    (CochainComplex.spectralObjectMap (M.fibrationComparisonTensorFiltrationMap p N hM hm))

/-- `TauCeti.BrownModel.filteredSpaceSpectralSequenceMap` is the morphism of spectral sequences of
the morphism of filtration functors induced by the fibration comparison with coefficients in `N`. -/
theorem filteredSpaceSpectralSequenceMap_def :
    M.filteredSpaceSpectralSequenceMap p N hM hm =
      Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
        (CochainComplex.spectralObjectMap (M.fibrationComparisonTensorFiltrationMap p N hM hm)) :=
  (rfl)

/-- **The index spectral sequence with coefficients in a module is the spectral sequence of the
singular chains** of the Moore-path replacement with coefficients in this module, on every page from
the first one on, as soon as the fibration comparison over the ground ring satisfies the stage
condition at every stage. -/
theorem isIso_filteredSpaceSpectralSequenceMap (hstage : ∀ q : ℤ, M.IsStageBoundary C p q) :
    IsIso (M.filteredSpaceSpectralSequenceMap p N hM hm) :=
  SpectralSequence.Hom.isIso_of_isIso_hom_f _ fun pq ↦
    CochainComplex.isIso_spectralSequenceMap_hom_f_of_quasiIso _
      (M.quasiIso_fibrationComparisonTensorFiltrationMap_app p N hM hm hstage) 2 le_rfl pq

variable {N} {N' : ModuleCat.{u} R}

/-- **The comparison of spectral sequences with coefficients in a module is natural** in maps
`h : E → E''` over `B` and in linear maps `ψ : N ⟶ N'`. -/
@[reassoc]
theorem filteredSpaceSpectralSequenceMap_naturality {p : C(E, B)} {p'' : C(E'', B)} (h : C(E, E''))
    (hh : p''.comp h = p) (ψ : N ⟶ N') :
    M.filteredSpaceSpectralSequenceMap p N hM hm ≫
        filteredSpaceSpectralSequenceCoefficientMap
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p))) ψ ≫
        TauCeti.filteredSpaceSpectralSequenceMap N'
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p)))
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p'')))
          (TopCat.ofHom (mapOver h hh))
          (mapsTo_preimageSkeleton (TopCat.ofHom (mapOver h hh)) fun x ↦
            DFunLike.congr_fun (endpoint_comp_mapOver h hh) x) =
      M.cocycle.indexSpectralSequenceCoefficientMap _ _ hm
          ((fibrationLocalSystemMap R h hh).rTensorMap ψ.hom) ≫
        M.filteredSpaceSpectralSequenceMap p'' N' hM hm := by
  have key := M.fibrationComparisonTensorCochainMap_naturality h hh ψ
  rw [filteredSpaceSpectralSequenceMap_def, filteredSpaceSpectralSequenceMap_def,
    filteredSpaceSpectralSequenceCoefficientMap_def, TauCeti.filteredSpaceSpectralSequenceMap_def,
    RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_eq,
    ← Abelian.SpectralObject.spectralSequenceMap_comp,
    ← Abelian.SpectralObject.spectralSequenceMap_comp,
    ← Abelian.SpectralObject.spectralSequenceMap_comp, ← CochainComplex.spectralObjectMap_comp,
    ← CochainComplex.spectralObjectMap_comp, ← CochainComplex.spectralObjectMap_comp]
  congr 2
  ext a : 2
  rw [← cancel_mono (CochainComplex.filtrationFunctorArrow _ _ a)]
  dsimp only [fibrationComparisonTensorFiltrationMap]
  simp only [TopCat.hom_ofHom, NatTrans.comp_app, Category.assoc, chainFiltrationMap_app_comp,
    NatTrans.id_app, Category.comp_id, filteredSpaceCoefficientFiltrationMap_app_comp_assoc,
    CochainComplex.filtrationFunctorArrow, CochainComplex.filtrationFunctorMap_app_comp_assoc,
    CochainComplex.filtrationFunctorMap_app_comp,
    RowFiniteTwistingCocycle.indexFiltrationCoefficientMap_app_comp_assoc, key]

end Filtration

end BrownModel

/-! ### Brown's model of a CW complex -/

section Brown

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] {H : Type*} {R : Type u} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
  (p : C(E, B)) (N : ModuleCat.{u} R)

/-- **Brown's theorem on spectral sequences with coefficients in a module.** Let `C ⊆ B` be a CW
complex containing the path component of `b`, `p : E → B` a continuous map and `N` an `R`-module.
For Brown's model of `C`, the fibration comparison induces an isomorphism from the index spectral
sequence of the twisted complex with coefficients in `C_*(F'_b) ⊗[R] N` to the spectral sequence of
the singular chains of `E'` with coefficients in `N`, filtered by the preimages of the skeleta of
`C` under the end point map `E' → B`. -/
theorem isIso_brownModel_filteredSpaceSpectralSequenceMap :
    IsIso ((brownModel H R τ hC).filteredSpaceSpectralSequenceMap p N
      (brownModel_comparison_mem_pathFromChainSkeleton τ hC)
      (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h)) :=
  BrownModel.isIso_filteredSpaceSpectralSequenceMap _ p N _ _ fun q ↦
    (BrownModel.isStageBoundary_iff C _ p).2
      fun _ hu _ hw hdu huw ↦
        exists_mem_rowFiniteIndexFiltration_and_brownModel_fibrationComparison_add_eq τ hC p q hu
          hw hdu huw

/-- **The index spectral sequence of Brown's model with coefficients in a module** is the spectral
sequence of the singular chains of the Moore-path replacement `E'` of `p` with coefficients in this
module, filtered by the preimages of the skeleta of `C`. -/
def brownModelFilteredSpaceSpectralSequenceIso :
    (brownModel H R τ hC).cocycle.indexSpectralSequence
        ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R).rTensor N)
        (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h) ≅
      filteredSpaceSpectralSequence N
        (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p))) :=
  haveI := isIso_brownModel_filteredSpaceSpectralSequenceMap (H := H) (R := R) τ hC p N
  asIso ((brownModel H R τ hC).filteredSpaceSpectralSequenceMap p N
    (brownModel_comparison_mem_pathFromChainSkeleton τ hC)
    (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h))

/-- The isomorphism `TauCeti.brownModelFilteredSpaceSpectralSequenceIso` is the morphism of spectral
sequences induced by the fibration comparison with coefficients in `N`. -/
@[simp]
theorem brownModelFilteredSpaceSpectralSequenceIso_hom :
    (brownModelFilteredSpaceSpectralSequenceIso (H := H) (R := R) τ hC p N).hom =
      (brownModel H R τ hC).filteredSpaceSpectralSequenceMap p N
        (brownModel_comparison_mem_pathFromChainSkeleton τ hC)
        (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h) :=
  (rfl)

end Brown

end TauCeti
