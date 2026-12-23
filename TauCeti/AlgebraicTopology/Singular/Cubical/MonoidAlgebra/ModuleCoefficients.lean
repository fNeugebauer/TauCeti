/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.RTensor.CochainComplex
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CochainComplex
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Cohomology

/-!
# Cubical chains with coefficients in a module as a DG module

Let `Y` be a space with a right action of a topological monoid `G`, `R` a commutative ring and `N`
an `R`-module. The normalized cubical chains of `Y` over `R` form a DG right module over the cubical
chains of `G`, so their tensor product with `N` does too (`TauCeti.IsDGRightModule.rTensor`). This
file identifies the piece of degree `-n` of its cohomology with the singular homology `H_n(Y; N)` of
`Y` with coefficients in `N` (`TauCeti.cubicalChainModuleRTensorCohomologyEquiv`). The
identification comes from a quasi-isomorphism from the cochain complex of the DG module to the
singular chains of `Y` with coefficients in `N`, reindexed as a cochain complex
(`TauCeti.cubicalChainModuleRTensorToSingular`), which is the comparison of cubical and simplicial
chains of `TauCeti.cubicalTensorToSingularExtend`. Under it, the class of the point chain `[g]` of a
point `g` of `G` acts as the map induced on `H_n(Y; N)` by the action of `g`, and the morphisms of
DG modules induced by an equivariant map and a linear map of coefficient modules act by the maps
they induce on singular homology.

For the coefficients `N = R`, the cohomology of the module of cubical chains itself is identified
with cubical homology in `TauCeti.cubicalChainModuleCohomologyEquiv`.

## Main definitions

* `TauCeti.cubicalChainModuleRTensorToSingular`: the quasi-isomorphism to singular chains with
  coefficients in `N`.
* `TauCeti.cubicalChainModuleRTensorCohomologyEquiv`: the identification of the cohomology of degree
  `-n` with `H_n(Y; N)`.

## Main results

* `TauCeti.op_cubicalChainPoint_smul_cubicalChainModuleRTensorCohomologyEquiv`: a point chain acts
  as the map induced on singular homology by the action of the point.
* `TauCeti.cohomologyMap_rTensorMap_cubicalChainModuleRTensorCohomologyEquiv`: the identification
  is natural in equivariant maps and in the module of coefficients.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter II (normalized cubical
  chains).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace TauCeti

universe u

variable (Y : Type u) [TopologicalSpace Y] (G : Type*) [Monoid G] [TopologicalSpace G]
  [ContinuousMul G] [MulAction Gᵐᵒᵖ Y] [ContinuousSMul Gᵐᵒᵖ Y] {R : Type u} [CommRing R]
  (N : ModuleCat.{u} R)

/-- **From cubical chains with coefficients in `N` to singular chains with coefficients in `N`**:
the cochain map from the cochain complex of the DG module `C_*^□(Y; R) ⊗[R] N` to the singular
chains of `Y` with coefficients in `N`, reindexed along `n ↦ -n`. It is the comparison of cubical
and simplicial chains. -/
def cubicalChainModuleRTensorToSingular :
    ((cubicalChainModule_isDGRightModule Y G R).rTensor N).toCochainComplex ⟶
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj N).obj (TopCat.of Y)).extend
        ComplexShape.embeddingDownNat :=
  ((cubicalChainModule_isDGRightModule Y G R).toCochainComplexRTensorIso N).inv ≫
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).map
        (cubicalChainModuleCochainComplexIso Y G R).hom ≫
      cubicalTensorToSingularExtend R N (TopCat.of Y)

/-- The comparison with singular chains is a quasi-isomorphism. -/
instance quasiIso_cubicalChainModuleRTensorToSingular :
    QuasiIso (cubicalChainModuleRTensorToSingular Y G N) := by
  have : QuasiIso (((tensorRight N).mapHomologicalComplex (.up ℤ)).map
      (cubicalChainModuleCochainComplexIso Y G R).hom ≫
        cubicalTensorToSingularExtend R N (TopCat.of Y)) := quasiIso_comp _ _
  exact quasiIso_comp _ _

variable {Y N} {Y' : Type u} [TopologicalSpace Y'] [MulAction Gᵐᵒᵖ Y'] [ContinuousSMul Gᵐᵒᵖ Y']
  {N' : ModuleCat.{u} R}

/-- **Naturality of the comparison with singular chains**, in continuous maps, equivariant or not,
and in the module of coefficients. -/
theorem cubicalChainModuleRTensorToSingular_naturality (f : C(Y, Y')) (ψ : N ⟶ N') :
    gradedCochainComplexHom
        (TensorProduct.map (cubicalChainModuleLinearMap (G := G) (G' := G) R f) ψ.hom)
        (isHomogeneous_map_decomposeTensor (cubicalChainModuleLinearMap_isHomogeneous f) ψ.hom)
        (rTensor_map_apply_of_mem_decomposeTensor
          (fun _ x ↦ cubicalChainModuleDifferential_linearMap f (x : cubicalChainModule Y G R))
          ψ.hom) ≫
        cubicalChainModuleRTensorToSingular Y' G N' =
      cubicalChainModuleRTensorToSingular Y G N ≫
        HomologicalComplex.extendMap
          (((singularChainComplexFunctor (ModuleCat.{u} R)).map ψ).app (TopCat.of Y) ≫
            ((singularChainComplexFunctor (ModuleCat.{u} R)).obj N').map (TopCat.ofHom f)) _ := by
  have h := (cubicalChainModule_isDGRightModule Y G R).toCochainComplexRTensorIso_hom_naturality
    (cubicalChainModule_isDGRightModule Y' G R) (cubicalChainModuleLinearMap R f)
    (cubicalChainModuleLinearMap_isHomogeneous f)
    (fun _ x ↦ cubicalChainModuleDifferential_linearMap f (x : cubicalChainModule Y G R)) ψ
  rw [← cancel_epi ((cubicalChainModule_isDGRightModule Y G R).toCochainComplexRTensorIso N).hom,
    ← Category.assoc, h, cubicalChainModuleRTensorToSingular, cubicalChainModuleRTensorToSingular]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hf := congrArg ((tensorRight N).mapHomologicalComplex (.up ℤ)).map
    (cubicalChainModuleCochainComplexHom_comp_cubicalChainModuleCochainComplexIso_hom
      (G := G) (G' := G) (R := R) f)
  rw [Functor.map_comp, Functor.map_comp] at hf
  rw [HomologicalComplex.extendMap_comp,
    reassoc_of% cubicalTensorToSingularExtend_naturality_coefficient ψ (TopCat.of Y),
    ← cubicalTensorToSingularExtend_naturality N' (TopCat.ofHom f)]
  -- Move the change of coefficients to the right, across the maps induced by `f`.
  rw [← map_tensorRight_mapHomologicalComplex_comp_whisker_assoc, reassoc_of% hf,
    map_tensorRight_mapHomologicalComplex_comp_whisker_assoc]

variable (Y N) in
/-- The isomorphism on homology of the comparison with singular chains, read in the homological
degree `n`. -/
private def homologyIsoSingular (n : ℕ) :
    ((cubicalChainModule_isDGRightModule Y G R).rTensor N).toCochainComplex.homology (-(n : ℤ)) ≅
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj N).obj (TopCat.of Y)).homology n :=
  asIso (HomologicalComplex.homologyMap (cubicalChainModuleRTensorToSingular Y G N) (-(n : ℤ))) ≪≫
    (((singularChainComplexFunctor (ModuleCat.{u} R)).obj N).obj (TopCat.of Y)).extendHomologyIso
      ComplexShape.embeddingDownNat (j := n) (j' := -(n : ℤ)) rfl

/-- `homologyIsoSingular` is natural in continuous maps and in the module of coefficients. -/
private theorem homologyIsoSingular_hom_naturality (f : C(Y, Y')) (ψ : N ⟶ N') (n : ℕ) :
    HomologicalComplex.homologyMap (gradedCochainComplexHom
        (TensorProduct.map (cubicalChainModuleLinearMap (G := G) (G' := G) R f) ψ.hom)
        (isHomogeneous_map_decomposeTensor (cubicalChainModuleLinearMap_isHomogeneous f) ψ.hom)
        (rTensor_map_apply_of_mem_decomposeTensor
          (fun _ x ↦ cubicalChainModuleDifferential_linearMap f (x : cubicalChainModule Y G R))
          ψ.hom)) (-(n : ℤ)) ≫ (homologyIsoSingular Y' G N' n).hom =
      (homologyIsoSingular Y G N n).hom ≫ HomologicalComplex.homologyMap
        (((singularChainComplexFunctor (ModuleCat.{u} R)).map ψ).app (TopCat.of Y) ≫
          ((singularChainComplexFunctor (ModuleCat.{u} R)).obj N').map (TopCat.ofHom f)) n := by
  rw [homologyIsoSingular, homologyIsoSingular, Iso.trans_hom, Iso.trans_hom, asIso_hom, asIso_hom,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    cubicalChainModuleRTensorToSingular_naturality, HomologicalComplex.homologyMap_comp,
    Category.assoc, HomologicalComplex.extendHomologyIso_hom_naturality, Category.assoc]

variable (Y N) in
/-- **The cohomology of cubical chains with coefficients in a module is singular homology**: for a
space `Y` with a right action of a topological monoid `G`, the piece of degree `-n` of the
cohomology of the DG module `C_*^□(Y; R) ⊗[R] N` is the singular homology `H_n(Y; N)` with
coefficients in `N`. It is induced by the quasi-isomorphism
`TauCeti.cubicalChainModuleRTensorToSingular`. -/
def cubicalChainModuleRTensorCohomologyEquiv (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj N).obj (TopCat.of Y) ≃ₗ[R]
      ((cubicalChainModule_isDGRightModule Y G R).rTensor N).cohomologyGrading (-(n : ℤ)) :=
  (homologyIsoSingular Y G N n).symm.toLinearEquiv ≪≫ₗ
    ((cubicalChainModule_isDGRightModule Y G R).rTensor N).toCochainComplexHomologyEquiv _

private theorem cubicalChainModuleRTensorCohomologyEquiv_homologyIsoSingular_hom (n : ℕ)
    (y : ((cubicalChainModule_isDGRightModule Y G R).rTensor N).toCochainComplex.homology
      (-(n : ℤ))) :
    cubicalChainModuleRTensorCohomologyEquiv Y G N n ((homologyIsoSingular Y G N n).hom y) =
      ((cubicalChainModule_isDGRightModule Y G R).rTensor N).toCochainComplexHomologyEquiv _ y :=
  congrArg _ ((homologyIsoSingular Y G N n).hom_inv_id_apply y)

variable {G}

/-- **A point acts on homology by its action map**: under the identification
`TauCeti.cubicalChainModuleRTensorCohomologyEquiv`, the class of the point chain `[g]` acts on the
cohomology of the DG module `C_*^□(Y; R) ⊗[R] N` as the map induced on `H_n(Y; N)` by any map `f`
with `f y = y · g`, such as the action of `g`. -/
theorem op_cubicalChainPoint_smul_cubicalChainModuleRTensorCohomologyEquiv (g : G) (f : C(Y, Y))
    (hf : ∀ y, f y = MulOpposite.op g • y) {n : ℕ}
    (x : ((singularHomologyFunctor (ModuleCat.{u} R) n).obj N).obj (TopCat.of Y)) :
    MulOpposite.op (⟨cubicalChainPoint G R g, (cubicalChain_isDGAlgebra G R).mem_cycles.mpr
        (cubicalChainDifferential_cubicalChainPoint g)⟩ : (cubicalChain_isDGAlgebra G R).cycles) •
        (cubicalChainModuleRTensorCohomologyEquiv Y G N n x :
          ((cubicalChainModule_isDGRightModule Y G R).rTensor N).Cohomology) =
      cubicalChainModuleRTensorCohomologyEquiv Y G N n
        (((singularHomologyFunctor (ModuleCat.{u} R) n).obj N).map (TopCat.ofHom f) x) := by
  obtain ⟨y, rfl⟩ := (homologyIsoSingular Y G N n).toLinearEquiv.surjective x
  have key := ConcreteCategory.congr_hom (homologyIsoSingular_hom_naturality G f (𝟙 N) n) y
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at key
  -- The maps of `singularHomologyFunctor` are by definition the maps induced on homology.
  refine Eq.trans ?_ (congrArg (fun z ↦ (cubicalChainModuleRTensorCohomologyEquiv Y G N n z :
    ((cubicalChainModule_isDGRightModule Y G R).rTensor N).Cohomology)) key)
  rw [Iso.toLinearEquiv_apply, cubicalChainModuleRTensorCohomologyEquiv_homologyIsoSingular_hom,
    cubicalChainModuleRTensorCohomologyEquiv_homologyIsoSingular_hom]
  refine IsDGRightModule.op_smul_toCochainComplexHomologyEquiv _ _ _ _ (fun z ↦ ?_) _ y
  induction z using TensorProduct.inductionOn with
  | tmul c t =>
    rw [TensorProduct.smul_tmul', op_cubicalChainPoint_smul_eq_cubicalChainModuleLinearMap g f hf,
      TensorProduct.map_tmul]
    rfl
  | add z w hz hw => rw [smul_add, hz, hw, map_add]

/-- **The identification with singular homology is natural** in equivariant maps `f : Y → Y'` and in
linear maps `ψ : N ⟶ N'` of coefficient modules: under
`TauCeti.cubicalChainModuleRTensorCohomologyEquiv`, the map induced on cohomology by the morphism
`f ⊗ ψ` of DG modules is the map induced by `ψ` and `f` on singular homology. -/
theorem cohomologyMap_rTensorMap_cubicalChainModuleRTensorCohomologyEquiv (f : C(Y, Y'))
    (hf : ∀ (g : G) (y : Y), f (MulOpposite.op g • y) = MulOpposite.op g • f y) (ψ : N ⟶ N') {n : ℕ}
    (x : ((singularHomologyFunctor (ModuleCat.{u} R) n).obj N).obj (TopCat.of Y)) :
    (DGRightModuleHom.rTensorMap (cubicalChainModuleMap R f hf) ψ.hom).cohomologyMap
        (cubicalChainModuleRTensorCohomologyEquiv Y G N n x :
          ((cubicalChainModule_isDGRightModule Y G R).rTensor N).Cohomology) =
      cubicalChainModuleRTensorCohomologyEquiv Y' G N' n
        (((singularHomologyFunctor (ModuleCat.{u} R) n).obj N').map (TopCat.ofHom f)
          (((singularHomologyFunctor (ModuleCat.{u} R) n).map ψ).app (TopCat.of Y) x)) := by
  obtain ⟨y, rfl⟩ := (homologyIsoSingular Y G N n).toLinearEquiv.surjective x
  have key := ConcreteCategory.congr_hom (homologyIsoSingular_hom_naturality G f ψ n) y
  rw [HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at key
  -- The maps of `singularHomologyFunctor` are by definition the maps induced on homology.
  refine Eq.trans ?_ (congrArg (fun z ↦ (cubicalChainModuleRTensorCohomologyEquiv Y' G N' n z :
    ((cubicalChainModule_isDGRightModule Y' G R).rTensor N').Cohomology)) key)
  rw [Iso.toLinearEquiv_apply, cubicalChainModuleRTensorCohomologyEquiv_homologyIsoSingular_hom,
    cubicalChainModuleRTensorCohomologyEquiv_homologyIsoSingular_hom]
  have hφ : (DGRightModuleHom.rTensorMap (cubicalChainModuleMap R f hf) ψ.hom
      ).toLinearMap.restrictScalars R =
        TensorProduct.map (cubicalChainModuleLinearMap (G := G) (G' := G) R f) ψ.hom :=
    (DGRightModuleHom.restrictScalars_rTensorMap _ _).trans
      (congrArg (TensorProduct.map · ψ.hom) (LinearMap.ext (cubicalChainModuleMap_apply f hf)))
  refine (IsDGRightModule.toCochainComplexHomologyEquiv_homologyMap _
    (DGRightModuleHom.rTensorMap (cubicalChainModuleMap R f hf) ψ.hom) _ y).symm.trans ?_
  simp only [hφ]

end TauCeti
