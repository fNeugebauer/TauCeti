/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Fibration
public import TauCeti.AlgebraicTopology.DGLocalSystem.Homology
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ModuleCoefficients
public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
public import TauCeti.Topology.Homotopy.SerreFibration.MooreReplacement
public import TauCeti.Topology.PathSpace.Moore.Replacement.EndpointFiber

/-!
# Fibre homology with coefficients in a module as a representation of the fundamental group

Let `p : E ⟶ B` be a Serre fibration, `b` a point of `B`, `R` a commutative ring and `N` an
`R`-module. The DG local system of `p` at `b` is the DG module `C_*(F'_b)` of cubical chains of the
fibre `F'_b` of the Moore-path replacement of `p`, with the action of the Moore loops at `b`. This
file identifies the piece of degree `-n` of the cohomology of the DG local system
`C_*(F'_b) ⊗[R] N` with the homology `H_n(p⁻¹(b); N)` of the fibre of `p`, together with the actions
of `π₁(B, b)` on both sides
(`TauCeti.TopCat.serreFiberLocalSystemRTensorCohomologyRepresentationEquiv`): on fibre homology it
is the monodromy of the local system `TauCeti.TopCat.serreFiberLocalSystem`.

The identification is induced by the inclusion `p⁻¹(b) → F'_b`, a weak homotopy equivalence
(`TauCeti.TopCat.isWeakHomotopyEquivalence_preimageFiberIncl`). A Serre fibration need not have a
lifting function, so transport is only defined on the homology of its fibres. It is natural in maps
of fibrations, and in the Moore-path replacement transport along a loop is homotopic to the action
of the loop, so the inclusion carries transport along a loop to its action
(`TauCeti.TopCat.fiberHomologyTransport_comp_map_preimageFiberIncl`).

For a Hurewicz fibration and `N = R`, and cubical instead of simplicial homology of the fibre, the
corresponding identification is `TauCeti.fiberLocalSystemCohomologyRepresentationEquiv`.

## Main definitions

* `TauCeti.TopCat.serreFiberLocalSystemRTensorCohomologyEquiv`: the identification of
  `H_n(p⁻¹(b); N)` with the cohomology of degree `-n` of `C_*(F'_b) ⊗[R] N`.
* `TauCeti.TopCat.serreFiberLocalSystemRTensorCohomologyRepresentationEquiv`: it is an isomorphism
  of representations of `π₁(B, b)`.

## Main results

* `TauCeti.TopCat.isWeakHomotopyEquivalence_preimageFiberIncl`: the fibre of a Serre fibration is
  weakly equivalent to the fibre `F'_b`.
* `TauCeti.TopCat.fiberHomologyTransport_comp_map_preimageFiberIncl`: under the inclusion of the
  fibre into `F'_b`, transport along a loop is the action of the loop.
* `TauCeti.TopCat.cohomologyMap_rTensorMap_serreFiberLocalSystemRTensorCohomologyEquiv`: the
  identification is natural in maps over `B` and in the module `N`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and Theorem 7.2.1.
* A. Hatcher, *Algebraic Topology*, Proposition 4.65.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology

universe u

namespace TauCeti.TopCat

open MooreReplacement MooreLiftingFunction

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B}

/-- The fibre over `b` of the end point map of the Moore-path replacement, as the fibre `F'_b`. -/
private def endpointFiberIso (p : E ⟶ B) (b : B) :
    (_root_.TopCat.ofHom (endpoint p.hom)).fiber b ≅ _root_.TopCat.of (Fiber p.hom b) :=
  (_root_.TopCat.isoOfHomeo (X := _root_.TopCat.of (Fiber p.hom b))
    (Y := _root_.TopCat.of (endpoint p.hom ⁻¹' {b}))
      (Fiber.homeomorphPreimageEndpoint p.hom b)).symm

private theorem endpointFiberIso_hom (p : E ⟶ B) (b : B) :
    (endpointFiberIso p b).hom =
      _root_.TopCat.ofHom (Fiber.homeomorphPreimageEndpoint p.hom b).symm.toContinuousMap :=
  rfl

/-- The inclusion of the fibre `p⁻¹(b)` into the fibre `F'_b` of the Moore-path replacement is the
map of fibres over `b` induced by the inclusion `E → E'`. -/
private theorem preimageMap_incl_comp_endpointFiberIso_hom (p : E ⟶ B) (b : B) :
    (_root_.TopCat.ofHom (incl p.hom)).preimageMap (p' := _root_.TopCat.ofHom (endpoint p.hom))
        (_root_.TopCat.hom_ext (endpoint_comp_incl p.hom)) {b} ≫ (endpointFiberIso p b).hom =
      _root_.TopCat.ofHom (preimageFiberIncl p.hom b) := by
  refine _root_.TopCat.ext fun e ↦ Fiber.ext ?_
  exact (Fiber.val_homeomorphPreimageEndpoint_symm_apply p.hom b _).trans
    ((_root_.TopCat.Hom.coe_preimageMap_apply _ _ {b} e).trans (val_preimageFiberIncl b e).symm)

/-- **The fibre of a Serre fibration is weakly equivalent to the fibre of its Moore-path
replacement**: the inclusion `f ↦ (f, const)` of `p⁻¹(b)` into `F'_b` is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquivalence_preimageFiberIncl (hp : serreFibrations p) (b : B) :
    (preimageFiberIncl p.hom b).IsWeakHomotopyEquivalence := by
  have h := (Fiber.homeomorphPreimageEndpoint p.hom b).symm.toHomotopyEquiv
    |>.isWeakHomotopyEquivalence.comp
      (isWeakHomotopyEquivalence_preimageMap_mooreReplacementIncl hp b)
  convert h using 1
  exact congrArg _root_.TopCat.Hom.hom (preimageMap_incl_comp_endpointFiberIso_hom p b).symm

/-- In the Moore-path replacement, transport along a loop is homotopic to the action of the Moore
loop, so the two agree on homology. -/
private theorem fiberHomologyTransport_endpoint_comp_map_endpointFiberIso_hom {R : Type u}
    [CommRing R] (N : ModuleCat.{u} R) {b : B} (γ : Path b b) (n : ℕ) :
    fiberHomologyTransport (mem_serreFibrations_endpoint p.hom) N n γ ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj N).map (endpointFiberIso p b).hom =
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj N).map (endpointFiberIso p b).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj N).map
          (_root_.TopCat.ofHom (Fiber.actLoop γ.toMooreLoop)) := by
  obtain ⟨Λ⟩ := (isHurewiczFibration_endpoint p.hom).nonempty_liftingFunction
  have h : (fiberTransport (p := _root_.TopCat.ofHom (endpoint p.hom)) Λ γ ≫
      (endpointFiberIso p b).hom).hom.Homotopic
        ((endpointFiberIso p b).hom ≫ _root_.TopCat.ofHom (Fiber.actLoop γ.toMooreLoop)).hom := by
    rw [_root_.TopCat.hom_comp, _root_.TopCat.hom_comp, fiberTransport_hom, endpointFiberIso_hom]
    exact (Λ.actLoop_comp_homeomorphPreimageEndpoint_symm_homotopic γ).symm
  obtain ⟨F⟩ := h
  rw [fiberHomologyTransport_eq_singularHomologyMap_fiberTransport _ N n Λ, ← Functor.map_comp,
    ← Functor.map_comp]
  exact _root_.TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor F N n

variable (hp : serreFibrations p) {R : Type u} [CommRing R] (N : ModuleCat.{u} R)

/-- **Transport along a loop is the action of the loop on the Moore fibre.** For a Serre fibration
`p` and a loop `γ` at `b`, transport along `γ` on the homology of the fibre `p⁻¹(b)`, followed by
the map induced by the inclusion of `p⁻¹(b)` into the fibre `F'_b` of the Moore-path replacement, is
the map induced by the inclusion followed by the action of the Moore loop of `γ` on `F'_b`. -/
theorem fiberHomologyTransport_comp_map_preimageFiberIncl {b : B} (γ : Path b b) (n : ℕ) :
    fiberHomologyTransport hp N n γ ≫ ((singularHomologyFunctor (ModuleCat.{u} R) n).obj N).map
        (_root_.TopCat.ofHom (preimageFiberIncl p.hom b)) =
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj N).map
          (_root_.TopCat.ofHom (preimageFiberIncl p.hom b)) ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj N).map
          (_root_.TopCat.ofHom (Fiber.actLoop γ.toMooreLoop)) := by
  set H := (singularHomologyFunctor (ModuleCat.{u} R) n).obj N
  have hf : _root_.TopCat.ofHom (incl p.hom) ≫ _root_.TopCat.ofHom (endpoint p.hom) = p :=
    _root_.TopCat.hom_ext (endpoint_comp_incl p.hom)
  let sq : CommSq (_root_.TopCat.ofHom (incl p.hom)) p (_root_.TopCat.ofHom (endpoint p.hom))
      (𝟙 B) := ⟨hf.trans (Category.comp_id p).symm⟩
  -- Transport is natural in the inclusion of `p` into its Moore-path replacement.
  have h₁ : fiberHomologyTransport hp N n γ ≫
      H.map ((_root_.TopCat.ofHom (incl p.hom)).preimageMap hf {b}) =
      H.map ((_root_.TopCat.ofHom (incl p.hom)).preimageMap hf {b}) ≫
        fiberHomologyTransport (mem_serreFibrations_endpoint p.hom) N n γ := by
    have h := fiberHomologyTransport_naturality hp N n sq (mem_serreFibrations_endpoint p.hom) γ
    rw [sq.fiberMap_eq_preimageMap hf b] at h
    exact h
  rw [← preimageMap_incl_comp_endpointFiberIso_hom, Functor.map_comp, reassoc_of% h₁,
    fiberHomologyTransport_endpoint_comp_map_endpointFiberIso_hom,
    Category.assoc]

/-- **The homology of the fibre with coefficients in a module, as the cohomology of a DG local
system**: for a Serre fibration `p` and a module `N`, the value at `b` of the local system of fibre
homology `H_n(p⁻¹(b); N)`, identified with the cohomology of degree `-n` of the DG local system
`C_*(F'_b) ⊗[R] N` through the inclusion of `p⁻¹(b)` into `F'_b`. -/
def serreFiberLocalSystemRTensorCohomologyEquiv (b : B) (n : ℕ) :
    (serreFiberLocalSystem hp N n).obj (FundamentalGroupoid.mk b) ≃ₗ[R]
      ((cubicalChainModule_isDGRightModule (Fiber p.hom b) (MooreLoopSpace B b) R).rTensor
        N).cohomologyGrading (-(n : ℤ)) :=
  haveI := (isWeakHomotopyEquivalence_preimageFiberIncl hp b).isIso_singularHomologyMap N n
  (serreFiberLocalSystemObjIso hp N n (FundamentalGroupoid.mk b) ≪≫
    asIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj N).map
      (_root_.TopCat.ofHom (preimageFiberIncl p.hom b)))).toLinearEquiv ≪≫ₗ
    cubicalChainModuleRTensorCohomologyEquiv (Fiber p.hom b) (MooreLoopSpace B b) N n

/-- The identification `TauCeti.TopCat.serreFiberLocalSystemRTensorCohomologyEquiv` is induced by
the inclusion of the fibre `p⁻¹(b)` into the fibre `F'_b` of the Moore-path replacement, followed by
the identification of `H_n(F'_b; N)` with the cohomology of `C_*(F'_b) ⊗[R] N`. -/
theorem serreFiberLocalSystemRTensorCohomologyEquiv_apply (b : B) {n : ℕ}
    (x : (serreFiberLocalSystem hp N n).obj (FundamentalGroupoid.mk b)) :
    serreFiberLocalSystemRTensorCohomologyEquiv hp N b n x =
      cubicalChainModuleRTensorCohomologyEquiv (Fiber p.hom b) (MooreLoopSpace B b) N n
        (((singularHomologyFunctor (ModuleCat.{u} R) n).obj N).map
          (_root_.TopCat.ofHom (preimageFiberIncl p.hom b))
            ((serreFiberLocalSystemObjIso hp N n (FundamentalGroupoid.mk b)).hom x)) := by
  rw [serreFiberLocalSystemRTensorCohomologyEquiv, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, Iso.trans_hom, asIso_hom, ConcreteCategory.comp_apply]

/-- **The monodromy of the DG local system `C_*(F'_b) ⊗[R] N` is transport on fibre homology.**
Under `TauCeti.TopCat.serreFiberLocalSystemRTensorCohomologyEquiv`, the action of a class
`g ∈ π₁(B, b)` on the cohomology of the DG local system is its action on the local system of fibre
homology. -/
theorem serreFiberLocalSystemRTensorCohomologyEquiv_map (b : B) {n : ℕ} (g : FundamentalGroup B b)
    (x : (serreFiberLocalSystem hp N n).obj (FundamentalGroupoid.mk b)) :
    (serreFiberLocalSystemRTensorCohomologyEquiv hp N b n
        ((serreFiberLocalSystem hp N n).map g.asHom x) :
        ((cubicalChainModule_isDGRightModule (Fiber p.hom b) (MooreLoopSpace B b) R).rTensor
          N).Cohomology) =
      ((cubicalChainModule_isDGRightModule (Fiber p.hom b) (MooreLoopSpace B b) R).rTensor
        N).cohomologyRepresentation g (serreFiberLocalSystemRTensorCohomologyEquiv hp N b n x) := by
  obtain ⟨γ, hγ⟩ : ∃ γ : Path b b, Path.Homotopic.Quotient.mk γ = g.asHom :=
    Path.Homotopic.Quotient.mk_surjective g.asHom
  -- The class `g` is the inverse of the class of the Moore loop of `γ`.
  have hg : g = (MooreLoopSpace.fundamentalGroupHom b γ.toMooreLoop)⁻¹ := by
    rw [MooreLoopSpace.fundamentalGroupHom_toMooreLoop, inv_inv]
    exact congrArg FundamentalGroup.fromPath hγ.symm
  have key := ConcreteCategory.congr_hom
    (fiberHomologyTransport_comp_map_preimageFiberIncl hp N γ n)
    ((serreFiberLocalSystemObjIso hp N n (FundamentalGroupoid.mk b)).hom x)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at key
  rw [← hγ, serreFiberLocalSystem_map_mk, serreFiberLocalSystemRTensorCohomologyEquiv_apply,
    serreFiberLocalSystemRTensorCohomologyEquiv_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, key, hg,
    IsDGRightModule.cohomologyRepresentation_fundamentalGroupHom_inv_apply,
    op_cubicalChainPoint_smul_cubicalChainModuleRTensorCohomologyEquiv γ.toMooreLoop
      (Fiber.actLoop γ.toMooreLoop) fun y ↦
        (Fiber.actLoop_apply _ y).trans (Fiber.op_smul_eq_act y _).symm]

/-- **The homology of the DG local system `C_*(F'_b) ⊗[R] N` in degree `-n` is the monodromy
representation of fibre homology with coefficients in `N`.** The identification
`TauCeti.TopCat.serreFiberLocalSystemRTensorCohomologyEquiv` is an isomorphism of representations of
`π₁(B, b)`, from the monodromy representation of the local system of fibre homology. The cohomology
of the DG local system is read in a cohomological degree `k` equal to `-n`: the second page of an
index spectral sequence has its coefficients in degrees that are equal to `-n` without being
syntactically so. -/
def serreFiberLocalSystemRTensorCohomologyRepresentationEquiv (b : B) (n : ℕ) {k : ℤ}
    (hk : k = -(n : ℤ)) :
    ((serreFiberLocalSystem hp N n).monodromyRepresentation b).Equiv
      (((cubicalChainModule_isDGRightModule (Fiber p.hom b) (MooreLoopSpace B b) R).rTensor
        N).cohomologyGradingRepresentation k) :=
  .mk (serreFiberLocalSystemRTensorCohomologyEquiv hp N b n ≪≫ₗ LinearEquiv.ofEq _ _ (by rw [hk]))
    fun g ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        LocalCoefficientSystem.monodromyRepresentation_apply,
        IsDGRightModule.coe_cohomologyGradingRepresentation_apply]
      exact serreFiberLocalSystemRTensorCohomologyEquiv_map hp N b g x

/-- The isomorphism `TauCeti.TopCat.serreFiberLocalSystemRTensorCohomologyRepresentationEquiv` sends
a class of fibre homology to its image under
`TauCeti.TopCat.serreFiberLocalSystemRTensorCohomologyEquiv`, whatever the degree in which that
image is read. -/
@[simp]
theorem coe_serreFiberLocalSystemRTensorCohomologyRepresentationEquiv_apply (b : B) (n : ℕ) {k : ℤ}
    (hk : k = -(n : ℤ)) (x : (serreFiberLocalSystem hp N n).obj (FundamentalGroupoid.mk b)) :
    (serreFiberLocalSystemRTensorCohomologyRepresentationEquiv hp N b n hk x :
        ((cubicalChainModule_isDGRightModule (Fiber p.hom b) (MooreLoopSpace B b) R).rTensor
          N).Cohomology) =
      serreFiberLocalSystemRTensorCohomologyEquiv hp N b n x :=
  (rfl)

variable {N} {N' : ModuleCat.{u} R} {E' : _root_.TopCat.{u}} {p' : E' ⟶ B}
  (hp' : serreFibrations p') {f : E ⟶ E'}

/-- **The identification of fibre homology with the cohomology of the DG local system is natural**
in maps `f` over `B` between Serre fibrations and in the module of coefficients: the map induced on
fibre homology by `ψ : N ⟶ N'` and by `f` is the map induced on cohomology by the morphism of DG
local systems `C_*(F'_b) ⊗[R] N → C_*(F''_b) ⊗[R] N'` of `f` and `ψ`. -/
theorem cohomologyMap_rTensorMap_serreFiberLocalSystemRTensorCohomologyEquiv (hf : f ≫ p' = p)
    (ψ : N ⟶ N') (b : B) {n : ℕ}
    (x : (serreFiberLocalSystem hp N n).obj (FundamentalGroupoid.mk b)) :
    (DGRightModuleHom.rTensorMap (fibrationLocalSystemMap (b := b) R f.hom
        (congrArg _root_.TopCat.Hom.hom hf)) ψ.hom).cohomologyMap
        (serreFiberLocalSystemRTensorCohomologyEquiv hp N b n x :
          ((cubicalChainModule_isDGRightModule (Fiber p.hom b) (MooreLoopSpace B b) R).rTensor
            N).Cohomology) =
      serreFiberLocalSystemRTensorCohomologyEquiv hp' N' b n
        ((serreFiberLocalSystemMapCoeff hp N n ψ ≫ serreFiberLocalSystemMapOver hp hp' N' hf n).app
          (FundamentalGroupoid.mk b) x) := by
  have hh : p'.hom.comp f.hom = p.hom := congrArg _root_.TopCat.Hom.hom hf
  -- The morphism of DG local systems is the push-forward of chains along the map of Moore fibres.
  have hmap : fibrationLocalSystemMap R (b := b) f.hom hh =
      cubicalChainModuleMap R (Fiber.map f.hom hh) fun ω y ↦ Fiber.map_act f.hom hh y ω := by
    ext y
    rw [fibrationLocalSystemMap_apply, cubicalChainModuleMap_apply]
  -- The map of Moore fibres extends the map of fibres.
  have hincl : f.preimageMap hf {b} ≫ _root_.TopCat.ofHom (preimageFiberIncl p'.hom b) =
      _root_.TopCat.ofHom (preimageFiberIncl p.hom b) ≫
        _root_.TopCat.ofHom (Fiber.map f.hom hh) := by
    refine _root_.TopCat.ext fun e ↦ Fiber.ext ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    simp only [_root_.TopCat.hom_ofHom, val_preimageFiberIncl, Fiber.val_map]
    rw [_root_.TopCat.Hom.coe_preimageMap_apply]
    exact (DFunLike.congr_fun (mapOver_comp_incl f.hom hh) e.val).symm
  have hH := congrArg ((singularHomologyFunctor (ModuleCat.{u} R) n).obj N').map hincl
  rw [Functor.map_comp, Functor.map_comp] at hH
  have hψ := ((singularHomologyFunctor (ModuleCat.{u} R) n).map ψ).naturality
    (_root_.TopCat.ofHom (preimageFiberIncl p.hom b))
  rw [serreFiberLocalSystemRTensorCohomologyEquiv_apply,
    serreFiberLocalSystemRTensorCohomologyEquiv_apply, hmap]
  refine (cohomologyMap_rTensorMap_cubicalChainModuleRTensorCohomologyEquiv (Fiber.map f.hom hh)
    (fun ω y ↦ Fiber.map_act f.hom hh y ω) ψ _).trans ?_
  refine congrArg (fun z ↦ (cubicalChainModuleRTensorCohomologyEquiv (Fiber p'.hom b)
    (MooreLoopSpace B b) N' n z : ((cubicalChainModule_isDGRightModule (Fiber p'.hom b)
      (MooreLoopSpace B b) R).rTensor N').Cohomology)) ?_
  simp only [← ConcreteCategory.comp_apply]
  refine ConcreteCategory.congr_hom ?_ x
  rw [NatTrans.comp_app, serreFiberLocalSystemMapCoeff_app, serreFiberLocalSystemMapOver_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp]
  rw [hH, reassoc_of% hψ]

end TauCeti.TopCat
