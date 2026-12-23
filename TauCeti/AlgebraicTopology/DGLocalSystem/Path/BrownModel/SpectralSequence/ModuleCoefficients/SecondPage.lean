/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomology.ModuleCoefficients
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.ModuleCoefficients
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.SecondPage
public import TauCeti.AlgebraicTopology.Singular.Fibration.WeakEquivalence

/-!
# The second page of the Serre spectral sequence with coefficients in a module

Let `p : E → B` be a Serre fibration, `C ⊆ B` a CW complex containing the path component of a point
`b`, and `N` a module over a commutative ring `R`. The filtration of the singular chains of `E` with
coefficients in `N` by the preimages of the skeleta of `C` has a spectral sequence, the Serre
spectral sequence of `p` with coefficients in `N`. This file identifies its second page, in every
column `n ≥ 0` and every row `q ≥ 0`:

`E²_{n,q} ≅ H_n(C; H_q(F; N)|_C)`,

with coefficients in the local system `b' ↦ H_q(p⁻¹(b'); N)` of fibre homology with path transport
as its monodromy, `TauCeti.TopCat.serreFiberLocalSystem`. The isomorphism is
`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients`, and it is
natural in maps of Serre fibrations over `B` and in the module `N` (its `_hom_naturality`). The
case `N = R` is `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`.

The proof tensors Brown's comparison with `N`: the inclusion `E → E'` into the Moore-path
replacement of `p` induces an isomorphism of spectral sequences, and the spectral sequence of `E'`
is the index spectral sequence of the twisted complex of Brown's model of `C` with coefficients in
the DG local system `C_*(F'_b) ⊗[R] N` (`TauCeti.brownModelFilteredSpaceSpectralSequenceIso`). The
second page of the latter is the homology of the classical complex of Brown's cocycle on the
cohomology of `C_*(F'_b) ⊗[R] N`, a representation of `π₁(B, b)` identified with the monodromy of
fibre homology in `TauCeti.TopCat.serreFiberLocalSystemRTensorCohomologyRepresentationEquiv`, so it
is the cellular homology of `C` with these coefficients.

## Main definitions

* `TauCeti.brownModelFibrationFilteredSpaceSpectralSequenceIso`: the index spectral sequence of
  Brown's model with coefficients in `C_*(F'_b) ⊗[R] N` is the Serre spectral sequence of `p` with
  coefficients in `N`.
* `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients`: the second
  page of the Serre spectral sequence with coefficients in a module, as homology with local
  coefficients.

## Main results

* `TauCeti.brownModelFibrationFilteredSpaceSpectralSequenceIso_hom_naturality`,
  `serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients_hom_naturality`: the
  isomorphisms are natural in maps of Serre fibrations over `B` and in the module.
* `serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients_hom_naturality_coefficient`,
  `serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients_hom_naturality_over`: the
  special cases of a change of module and of a map over `B`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 5.1.
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti

open MooreReplacement TauCeti.TopCat

universe u

/-! ### The inclusion into the Moore-path replacement -/

section Inclusion

variable {E E'' B : Type u} [TopologicalSpace E] [TopologicalSpace E''] [TopologicalSpace B]
  [T2Space B] (C : Set B) {D : Set B} [RelCWComplex C D] {R : Type u} [CommRing R] {p : C(E, B)}
  {p'' : C(E'', B)}

/-- The morphism of spectral sequences of the preimages of the skeleta of `C` induced by a map `h`
over `B`, on singular chains with coefficients in `N`. -/
private abbrev overMap (N : ModuleCat.{u} R) (h : C(E, E'')) (hh : p''.comp h = p) :
    filteredSpaceSpectralSequence N (monotone_preimageSkeleton (C := C) (TopCat.ofHom p)) ⟶
      filteredSpaceSpectralSequence N (monotone_preimageSkeleton (C := C) (TopCat.ofHom p'')) :=
  filteredSpaceSpectralSequenceMap N _ _ (TopCat.ofHom h)
    (mapsTo_preimageSkeleton (TopCat.ofHom h) fun x ↦ DFunLike.congr_fun hh x)

/-- **The Serre spectral sequence of a Serre fibration with coefficients in a module is that of its
Moore-path replacement**: the inclusion `E → E'` induces an isomorphism, since it is a weak homotopy
equivalence on every fibre. -/
theorem isIso_filteredSpaceSpectralSequenceMap_mooreReplacementIncl
    (hp : serreFibrations (TopCat.ofHom p)) (N : ModuleCat.{u} R) :
    IsIso (filteredSpaceSpectralSequenceMap N
      (monotone_preimageSkeleton (C := C) (TopCat.ofHom p))
      (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p))) (TopCat.ofHom (incl p))
      (mapsTo_preimageSkeleton (TopCat.ofHom (incl p)) fun x ↦
        DFunLike.congr_fun (endpoint_comp_incl p) x)) :=
  isIso_filteredSpaceSpectralSequenceMap_preimageSkeleton hp (mem_serreFibrations_endpoint p)
    (TopCat.hom_ext (endpoint_comp_incl p))
    (fun b _ ↦ isWeakHomotopyEquivalence_preimageMap_mooreReplacementIncl hp b) N

private theorem overMap_comp_overMap_incl (N : ModuleCat.{u} R) (h : C(E, E''))
    (hh : p''.comp h = p) :
    overMap C N h hh ≫ overMap C N (incl p'') (endpoint_comp_incl p'') =
      overMap C N (incl p) (endpoint_comp_incl p) ≫
        overMap C N (mapOver h hh) (endpoint_comp_mapOver h hh) := by
  rw [← filteredSpaceSpectralSequenceMap_comp, ← filteredSpaceSpectralSequenceMap_comp]
  · congr 1
    rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp, mapOver_comp_incl]
  all_goals exact fun q x hx ↦ by simpa [mem_preimageSkeleton_iff, ← hh] using hx

end Inclusion

/-! ### Brown's model of a CW complex and the second page -/

variable {E E'' B : Type u} [TopologicalSpace E] [TopologicalSpace E''] [TopologicalSpace B]
  [T2Space B] {b : B} {C : Set B} [CWComplex C] {H : Type*} {R : Type u} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
  {p : C(E, B)} {p'' : C(E'', B)}

/-- **Brown's theorem on spectral sequences for a Serre fibration, with coefficients in a module.**
Let `C ⊆ B` be a CW complex containing the path component of `b`, `p : E → B` a Serre fibration and
`N` an `R`-module. For Brown's model of `C`, the index spectral sequence of the twisted complex with
coefficients in the DG local system `C_*(F'_b) ⊗[R] N`, for the fibre `F'_b` of the Moore-path
replacement of `p`, is isomorphic to the spectral sequence of the singular chains of `E` with
coefficients in `N`, filtered by the preimages of the skeleta of `C`: the Serre spectral sequence of
`p` with coefficients in `N`. -/
def brownModelFibrationFilteredSpaceSpectralSequenceIso (hp : serreFibrations (TopCat.ofHom p))
    (N : ModuleCat.{u} R) :
    (brownModel H R τ hC).cocycle.indexSpectralSequence
        ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R).rTensor N)
        (fun _ _ h ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le h) ≅
      filteredSpaceSpectralSequence N (monotone_preimageSkeleton (C := C) (TopCat.ofHom p)) :=
  haveI := isIso_filteredSpaceSpectralSequenceMap_mooreReplacementIncl C hp N
  brownModelFilteredSpaceSpectralSequenceIso τ hC p N ≪≫
    (asIso (overMap C N (incl p) (endpoint_comp_incl p))).symm

/-- **The characteristic square of
`TauCeti.brownModelFibrationFilteredSpaceSpectralSequenceIso`.** Followed by the morphism of
spectral sequences induced by the inclusion `E → E'` of `p` into its Moore-path replacement, the
isomorphism is the one of `TauCeti.brownModelFilteredSpaceSpectralSequenceIso`, induced by the
fibration comparison with coefficients in `N`. -/
@[reassoc (attr := simp)]
theorem brownModelFibrationFilteredSpaceSpectralSequenceIso_hom_comp
    (hp : serreFibrations (TopCat.ofHom p)) (N : ModuleCat.{u} R) :
    (brownModelFibrationFilteredSpaceSpectralSequenceIso (H := H) τ hC hp N).hom ≫
        filteredSpaceSpectralSequenceMap N
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom p))
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p))) (TopCat.ofHom (incl p))
          (mapsTo_preimageSkeleton (TopCat.ofHom (incl p)) fun x ↦
            DFunLike.congr_fun (endpoint_comp_incl p) x) =
      (brownModelFilteredSpaceSpectralSequenceIso τ hC p N).hom := by
  simp [brownModelFibrationFilteredSpaceSpectralSequenceIso]

/-- **Brown's theorem on spectral sequences with coefficients in a module is natural** in maps
`h : E → E''` over `B` between Serre fibrations and in linear maps `ψ : N ⟶ N'`: the isomorphisms
`TauCeti.brownModelFibrationFilteredSpaceSpectralSequenceIso` carry the morphism of index spectral
sequences induced by `C_*(F'_b) ⊗[R] N → C_*(F''_b) ⊗[R] N'` to the morphism of Serre spectral
sequences induced by `ψ` and `h`. -/
@[reassoc]
theorem brownModelFibrationFilteredSpaceSpectralSequenceIso_hom_naturality
    (hp : serreFibrations (TopCat.ofHom p)) (hp'' : serreFibrations (TopCat.ofHom p''))
    (h : C(E, E'')) (hh : p''.comp h = p) {N N' : ModuleCat.{u} R} (ψ : N ⟶ N') :
    (brownModelFibrationFilteredSpaceSpectralSequenceIso (H := H) τ hC hp N).hom ≫
        filteredSpaceSpectralSequenceCoefficientMap
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom p)) ψ ≫
        filteredSpaceSpectralSequenceMap N'
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom p))
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom p'')) (TopCat.ofHom h)
          (mapsTo_preimageSkeleton (TopCat.ofHom h) fun x ↦ DFunLike.congr_fun hh x) =
      (brownModel H R τ hC).cocycle.indexSpectralSequenceCoefficientMap _ _
          (fun _ _ hle ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le hle)
          ((fibrationLocalSystemMap R h hh).rTensorMap ψ.hom) ≫
        (brownModelFibrationFilteredSpaceSpectralSequenceIso τ hC hp'' N').hom := by
  have := isIso_filteredSpaceSpectralSequenceMap_mooreReplacementIncl C hp'' N'
  rw [← cancel_mono (overMap C N' (incl p'') (endpoint_comp_incl p''))]
  simp only [Category.assoc]
  rw [overMap_comp_overMap_incl C N' h hh,
    ← filteredSpaceSpectralSequenceMap_comp_filteredSpaceSpectralSequenceCoefficientMap_assoc,
    brownModelFibrationFilteredSpaceSpectralSequenceIso_hom_comp_assoc,
    brownModelFibrationFilteredSpaceSpectralSequenceIso_hom_comp,
    brownModelFilteredSpaceSpectralSequenceIso_hom, brownModelFilteredSpaceSpectralSequenceIso_hom]
  exact (brownModel H R τ hC).filteredSpaceSpectralSequenceMap_naturality _ _ h hh ψ

namespace TopCat

/-- **The second page of the Serre spectral sequence with coefficients in a module, as homology with
local coefficients**, for a Serre fibration over a CW base in every column and every row. Let
`p : E → B` be a Serre fibration, `C ⊆ B` a CW complex containing the path component of `b`, with
Moore paths `τ` from `b` to the centres of the cells, and `N` an `R`-module. For `n q : ℕ`, the
object of the second page (Mathlib's page `3`) of the spectral sequence of the singular chains of
`E` with coefficients in `N`, filtered by the preimages of the skeleta of `C`, at the position
`pq.2 = n - 1`, `pq.1 + pq.2 = -(q + n)`, which is the classical `E²_{n,q}`, is the singular
homology `H_n(C; H_q(F; N)|_C)` of `C` with coefficients in the restriction to `C` of the local
system of fibre homology `b' ↦ H_q(p⁻¹(b'); N)`. -/
def serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients
    (hp : serreFibrations (TopCat.ofHom p)) (N : ModuleCat.{u} R) (n q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((filteredSpaceSpectralSequence N
        (monotone_preimageSkeleton (C := C) (TopCat.ofHom p))).page 3).X pq ≅
      (complexBasePair C).twistedHomology ((LocalCoefficientSystem.pullback (X := TopCat.of C)
        (ContinuousMap.subtypeVal C)).obj (serreFiberLocalSystem hp N q)) n :=
  ((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ pq).mapIso
      (brownModelFibrationFilteredSpaceSpectralSequenceIso (H := PUnit.{1}) τ hC hp N).symm ≪≫
    RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology _ _ pq.1 pq.2 ≪≫
    brownModelTwistedCellularHomologyIso (X := TopCat.of B) τ PUnit.{1} hC _
      (pq.1 + 2 * pq.2 + 1)
      (serreFiberLocalSystemRTensorCohomologyRepresentationEquiv hp N b q (by lia)) n (pq.2 + 1)
      (by lia) ≪≫
    twistedCellularSingularHomologyIso C _ n

/-- `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients` is the
composite, on the second page, of the inverse of Brown's isomorphism
`TauCeti.brownModelFibrationFilteredSpaceSpectralSequenceIso`, of the identification of the second
page of the index spectral sequence with the homology of the classical complex of Brown's cocycle,
of the identification `TauCeti.brownModelTwistedCellularHomologyIso` of the latter with cellular
homology, and of the comparison of cellular with singular homology. -/
theorem serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients_eq
    (hp : serreFibrations (TopCat.ofHom p)) (N : ModuleCat.{u} R) (n q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients τ hC hp N n q pq hb ha =
      ((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ pq).mapIso
          (brownModelFibrationFilteredSpaceSpectralSequenceIso (H := PUnit.{1}) τ hC hp N).symm ≪≫
        RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology _ _ pq.1 pq.2 ≪≫
        brownModelTwistedCellularHomologyIso (X := TopCat.of B) τ PUnit.{1} hC _
          (pq.1 + 2 * pq.2 + 1)
          (serreFiberLocalSystemRTensorCohomologyRepresentationEquiv hp N b q (by lia)) n
          (pq.2 + 1) (by lia) ≪≫
        twistedCellularSingularHomologyIso C _ n :=
  (rfl)

omit [T2Space B] in
/-- At `b`, the morphism of local systems of fibre homology induced by `ψ` and `h` corresponds to
the map induced on the cohomology of the DG local systems. -/
private theorem mapCoeff_comp_mapOver_app_symm (hp : serreFibrations (TopCat.ofHom p))
    (hp'' : serreFibrations (TopCat.ofHom p'')) (h : C(E, E'')) (hh : p''.comp h = p)
    {N N' : ModuleCat.{u} R} (ψ : N ⟶ N') (q : ℕ) {k : ℤ} (hk : k = -(q : ℤ))
    (v : ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R).rTensor
      N).cohomologyGrading k) :
    (serreFiberLocalSystemMapCoeff hp N q ψ ≫
        serreFiberLocalSystemMapOver hp hp'' N' (f := TopCat.ofHom h) (TopCat.hom_ext hh) q).app
        (FundamentalGroupoid.mk b)
        ((serreFiberLocalSystemRTensorCohomologyRepresentationEquiv hp N b q hk).symm v) =
      (serreFiberLocalSystemRTensorCohomologyRepresentationEquiv hp'' N' b q hk).symm
        (((fibrationLocalSystemMap (b := b) R h hh).rTensorMap ψ.hom).cohomologyGradingMap k
          v) := by
  apply EquivLike.injective (serreFiberLocalSystemRTensorCohomologyRepresentationEquiv hp'' N' b q
    hk)
  rw [Representation.Equiv.apply_symm_apply]
  refine Subtype.ext ?_
  rw [coe_serreFiberLocalSystemRTensorCohomologyRepresentationEquiv_apply,
    DGRightModuleHom.coe_cohomologyGradingMap_apply]
  refine (cohomologyMap_rTensorMap_serreFiberLocalSystemRTensorCohomologyEquiv hp hp''
    (TopCat.hom_ext hh) ψ b _).symm.trans (congrArg _ ?_)
  rw [← coe_serreFiberLocalSystemRTensorCohomologyRepresentationEquiv_apply hp N b q hk,
    Representation.Equiv.apply_symm_apply]

/-- **The identification of the second page is natural in maps over the base and in the module.**
Let `h : E → E''` be a map over `B` between Serre fibrations `p` and `p''`, and `ψ : N ⟶ N'` a
linear map. The identifications `E²_{n,q} ≅ H_n(C; H_q(F; N)|_C)` of
`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients` carry the
morphism of Serre spectral sequences induced by `ψ` and `h` to the change of coefficients along the
morphism of local systems of fibre homology which acts on the fibre over each point `b'` by the map
`H_q(p⁻¹(b'); N) ⟶ H_q(p''⁻¹(b'); N')` induced by `ψ` and `h`. -/
@[reassoc]
theorem serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients_hom_naturality
    (hp : serreFibrations (TopCat.ofHom p)) (hp'' : serreFibrations (TopCat.ofHom p''))
    (h : C(E, E'')) (hh : p''.comp h = p) {N N' : ModuleCat.{u} R} (ψ : N ⟶ N') (n q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((filteredSpaceSpectralSequenceCoefficientMap
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom p)) ψ ≫
        filteredSpaceSpectralSequenceMap N'
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom p))
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom p'')) (TopCat.ofHom h)
          (mapsTo_preimageSkeleton (TopCat.ofHom h) fun x ↦
            DFunLike.congr_fun hh x)).hom 3 (Int.le.intro 1 rfl)).f pq ≫
        (serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients τ hC hp'' N' n q
          pq hb ha).hom =
      (serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients τ hC hp N n q
        pq hb ha).hom ≫
        (complexBasePair C).twistedHomologyCoefficientMap
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map
            (serreFiberLocalSystemMapCoeff hp N q ψ ≫
              serreFiberLocalSystemMapOver hp hp'' N' (f := TopCat.ofHom h) (TopCat.hom_ext hh) q))
          n := by
  obtain ⟨i, j⟩ := pq
  -- On spectral sequences, move the map across the inverses of Brown's isomorphisms.
  have key := (brownModelFibrationFilteredSpaceSpectralSequenceIso (H := PUnit.{1}) τ hC hp N).inv
    ≫= brownModelFibrationFilteredSpaceSpectralSequenceIso_hom_naturality_assoc (H := PUnit.{1}) τ
      hC hp hp'' h hh ψ
      (brownModelFibrationFilteredSpaceSpectralSequenceIso (H := PUnit.{1}) τ hC hp'' N').inv
  rw [Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at key
  have key3 := congrArg (fun φ ↦ (φ.hom 3).f (i, j)) key
  simp only [SpectralSequence.comp_hom, HomologicalComplex.comp_f] at key3
  rw [serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients_eq,
    serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients_eq]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.comp_map,
    SpectralSequence.pageFunctor_map, HomologicalComplex.eval_map, SpectralSequence.comp_hom,
    HomologicalComplex.comp_f, Category.assoc]
  rw [reassoc_of% key3, reassoc_of%
      ((brownModel PUnit.{1} R τ hC).cocycle
        |>.indexSpectralSequenceCoefficientMap_hom_three_f_comp_secondPageXIsoCohomology_hom _ _ _
          ((fibrationLocalSystemMap R h hh).rTensorMap ψ.hom) i j),
    brownModelTwistedCellularHomologyIso_hom_naturality_assoc (X := TopCat.of B) τ PUnit.{1} hC _
      _ _ _ _ _ (mapCoeff_comp_mapOver_app_symm hp hp'' h hh ψ q (by lia)),
    twistedCellularSingularHomologyIso_hom_naturality_coefficient]

/-- **The identification of the second page is natural in the module of coefficients**: for a linear
map `ψ : N ⟶ N'`, the morphism of Serre spectral sequences of `p` induced by `ψ` is, on the second
page, the change of coefficients along the morphism of local systems
`TauCeti.TopCat.serreFiberLocalSystemMapCoeff` induced by `ψ`. -/
@[reassoc]
theorem
    serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients_hom_naturality_coefficient
    (hp : serreFibrations (TopCat.ofHom p)) {N N' : ModuleCat.{u} R} (ψ : N ⟶ N') (n q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((filteredSpaceSpectralSequenceCoefficientMap
        (monotone_preimageSkeleton (C := C) (TopCat.ofHom p)) ψ).hom 3 (Int.le.intro 1 rfl)).f pq ≫
        (serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients τ hC hp N' n q
          pq hb ha).hom =
      (serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients τ hC hp N n q
        pq hb ha).hom ≫
        (complexBasePair C).twistedHomologyCoefficientMap
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map
            (serreFiberLocalSystemMapCoeff hp N q ψ)) n := by
  have h := serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients_hom_naturality τ hC
    hp hp (.id E) (ContinuousMap.comp_id p) ψ n q pq hb ha
  simp only [TopCat.ofHom_id] at h
  rwa [filteredSpaceSpectralSequenceMap_id, Category.comp_id, serreFiberLocalSystemMapOver_id,
    Category.comp_id] at h

/-- **The identification of the second page is natural in maps over the base**, for coefficients in
a fixed module: for a map `h : E → E''` over `B` between Serre fibrations, the morphism of Serre
spectral sequences with coefficients in `N` induced by `h` is, on the second page, the change of
coefficients along the morphism of local systems
`TauCeti.TopCat.serreFiberLocalSystemMapOver` induced by `h`. -/
@[reassoc]
theorem serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients_hom_naturality_over
    (hp : serreFibrations (TopCat.ofHom p)) (hp'' : serreFibrations (TopCat.ofHom p''))
    (h : C(E, E'')) (hh : p''.comp h = p) (N : ModuleCat.{u} R) (n q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((filteredSpaceSpectralSequenceMap N
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom p))
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom p'')) (TopCat.ofHom h)
          (mapsTo_preimageSkeleton (TopCat.ofHom h) fun x ↦
            DFunLike.congr_fun hh x)).hom 3 (Int.le.intro 1 rfl)).f pq ≫
        (serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients τ hC hp'' N n q
          pq hb ha).hom =
      (serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients τ hC hp N n q
        pq hb ha).hom ≫
        (complexBasePair C).twistedHomologyCoefficientMap
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map
            (serreFiberLocalSystemMapOver hp hp'' N (f := TopCat.ofHom h) (TopCat.hom_ext hh) q))
          n := by
  have key := serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients_hom_naturality τ hC
    hp hp'' h hh (𝟙 N) n q pq hb ha
  rwa [filteredSpaceSpectralSequenceCoefficientMap_id, Category.id_comp,
    serreFiberLocalSystemMapCoeff_id, Category.id_comp] at key

end TopCat

end TauCeti
