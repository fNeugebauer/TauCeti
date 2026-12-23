/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.ArbitraryBase
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Sigma
public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase.PathComponent

/-!
# The cohomological Serre spectral sequence over the path components of an arbitrary base

Let `p : E ⟶ B` be a map to an arbitrary space `B`, which need not be path connected. Its
cohomological Serre spectral sequence `TopCat.Hom.arbitraryBaseSerreCohomologySpectralSequence` is
the one of the pullback of `p` to the CW approximation `ΓB` of `B`, the disjoint union, over the
path components `c` of `B`, of the CW approximations `Γ_c` built from the points `Quotient.out c`.
This file shows that it is the product, over the path components `c` of `B`, of the cohomological
Serre spectral sequences of the pullbacks of `p` along the approximations `Γ_c ⟶ B` of the single
components (`TauCeti.TopCat.isLimitFanArbitraryBaseSerreCohomologySpectralSequencePathComponent`).
In particular every page is the product of the corresponding pages over the path components, since
the page functors preserve products
(`CategoryTheory.SpectralSequence.preservesLimitsOfShape_pageFunctor`).

The decomposition is compatible with the abutments when `p` is a Serre fibration. The abutment of
the factor of `c` in degree `n` is `Hⁿ(Γ_c ×_B E; M)`, the map to it from the abutment `Hⁿ(E; M)` is
induced by the projection `Γ_c ×_B E ⟶ E`
(`TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso_hom_pathComponent_naturality`), and these
maps exhibit `Hⁿ(E; M)` as the product of the `Hⁿ(Γ_c ×_B E; M)`
(`TauCeti.TopCat.isLimitFanSingularCohomologyCWApproximationPullback`).

This is the cohomological counterpart of
`TauCeti.TopCat.isColimitCofanArbitraryBaseSerreSpectralSequencePathComponent`. Over a CW base,
`TauCeti.TopCat.isLimitFanSerreCohomologySpectralSequencePathComponent` splits the spectral sequence
over the base itself, along the subcomplexes of the path components.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1 (CW approximation).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} (R : Type u) [Ring R] (k : Type*) [Ring k]
  [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

section SpectralSequence

variable (p : E ⟶ B)

/-- **The cohomological Serre spectral sequence over an arbitrary base maps to the one over the
approximation of a path component.** For a path component `c` of `B`, the map
`Γ_c ×_B E ⟶ ΓB ×_B E` over the inclusion of CW complexes `Γ_c ⟶ ΓB` induces a morphism from the
cohomological Serre spectral sequence of `p : E ⟶ B` over the arbitrary base `B` to the one of the
pullback of `p` along the CW approximation `Γ_c ⟶ B` of `c`. -/
abbrev arbitraryBaseSerreCohomologySpectralSequencePathComponentMap (c : ZerothHomotopy B) :
    p.arbitraryBaseSerreCohomologySpectralSequence R k M ⟶
      serreCohomologySpectralSequence (univ : Set (cwApproximation B (Quotient.out c)))
        (_root_.TopCat.pullbackFst (cwApproximationMap B (Quotient.out c)) p) R k M :=
  serreCohomologySpectralSequenceMap univ univ R k M (f := cwApproximationPullbackMap p c)
    (g := _root_.TopCat.sigmaι (fun c : ZerothHomotopy B ↦ cwApproximation B (Quotient.out c)) c)
    (cwApproximationPullbackMap_comp_pullbackFst p c) (mapsTo_sigmaι_skeletonLT c)

/-- **The cohomological Serre spectral sequence over an arbitrary base is the product of the
cohomological Serre spectral sequences over the approximations of its path components.** For a map
`p : E ⟶ B`, with no hypothesis on `B`, the morphisms induced by the inclusions of the CW
approximations `Γ_c` of the path components `c` of `B` into the CW approximation of `B` exhibit the
cohomological Serre spectral sequence of `p` over the arbitrary base `B` as the product of those of
the pullbacks of `p` along `Γ_c ⟶ B`. -/
def isLimitFanArbitraryBaseSerreCohomologySpectralSequencePathComponent :
    IsLimit (Fan.mk (p.arbitraryBaseSerreCohomologySpectralSequence R k M)
      (arbitraryBaseSerreCohomologySpectralSequencePathComponentMap R k M p)) :=
  isLimitFanSerreCohomologySpectralSequenceSigma
    (X := fun c : ZerothHomotopy B ↦ cwApproximation B (Quotient.out c))
    (cwApproximationPullbackMap_comp_pullbackFst p) R k M
    (isHomeomorph_sigma_cwApproximationPullbackMap p)

/-- The morphism of spectral objects from that of the cohomological Serre spectral sequence over the
arbitrary base `B` to that of the one over the CW approximation `Γ_c` of a path component `c` of
`B`, induced by the map `Γ_c ×_B E ⟶ ΓB ×_B E`, as is the morphism of spectral sequences
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequencePathComponentMap`; the two are compared
on every page by `TauCeti.filteredSpaceCohomologySpectralSequenceMap_hom_f_comp_pageXIso_hom`. -/
abbrev arbitraryBaseSerreCohomologySpectralObjectPathComponentMap (c : ZerothHomotopy B) :
    p.arbitraryBaseSerreCohomologySpectralObject R k M ⟶
      serreCohomologySpectralObject (univ : Set (cwApproximation B (Quotient.out c)))
        (_root_.TopCat.pullbackFst (cwApproximationMap B (Quotient.out c)) p) R k M :=
  filteredSpaceCohomologySpectralObjectMap (ModuleCat.of R R) k M (cwApproximationPullbackMap p c)
    (mapsTo_preimageSkeleton_sigma
      (X := fun c : ZerothHomotopy B ↦ cwApproximation B (Quotient.out c))
      (cwApproximationPullbackMap_comp_pullbackFst p) c)
    (monotone_preimageSkeleton _) (monotone_preimageSkeleton _)

end SpectralSequence

section Abutment

variable {p : E ⟶ B} (hp : serreFibrations p)

/-- **The decomposition over the path components on the abutments, in cohomology.** Let `p : E ⟶ B`
be a Serre fibration and `c` a path component of `B`. Under the identifications of the abutments in
degree `n` with `Hⁿ(E; M)` and `Hⁿ(Γ_c ×_B E; M)`, the morphism from the spectral object over the
arbitrary base `B` to the one over the CW approximation `Γ_c` of `c` is the map induced by the
projection `Γ_c ×_B E ⟶ E`. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologyAbutmentIso_hom_pathComponent_naturality
    (c : ZerothHomotopy B) (n : ℕ) :
    ((arbitraryBaseSerreCohomologySpectralObjectPathComponentMap R k M p c).hom n).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (filteredSpaceCohomologyAbutmentIso (ModuleCat.of R R) k M
          (monotone_preimageSkeleton _) n).hom =
      (arbitraryBaseSerreCohomologyAbutmentIso hp R k M n).hom ≫
        _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
          (_root_.TopCat.pullbackSnd (cwApproximationMap B (Quotient.out c)) p) n := by
  have e := filteredSpaceCohomologyAbutmentIso_hom_naturality (ModuleCat.of R R) k M
    (cwApproximationPullbackMap p c)
    (mapsTo_preimageSkeleton_sigma
      (X := fun c : ZerothHomotopy B ↦ cwApproximation B (Quotient.out c))
      (cwApproximationPullbackMap_comp_pullbackFst p) c)
    (monotone_preimageSkeleton _) (monotone_preimageSkeleton _) n
  -- On cohomology, the projection `Γ_c ×_B E ⟶ E` factors through `ΓB ×_B E`.
  have e' := (_root_.TopCat.singularCohomologyMap_comp (R := ModuleCat.of R R) (k := k) (M := M)
    (cwApproximationPullbackMap p c) (_root_.TopCat.pullbackSnd (sigmaCWApproximationMap B) p)
    n).symm.trans (congrArg (_root_.TopCat.singularCohomologyMap · n)
      (cwApproximationPullbackMap_comp_pullbackSnd p c))
  -- `rw` cannot reassociate here, since instance transparency does not identify the type
  -- `ZerothHomotopy B` of `c` with the quotient in `Quotient.out c`; the steps are terms.
  exact e.trans <| (Iso.inv_comp_eq _).1 <|
    (congrArg (· ≫ _) (arbitraryBaseSerreCohomologyAbutmentIso_inv hp R k M n)).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans e'

include hp in
/-- **The cohomology of the total space is the product of the abutments over the path components of
the base.** For a Serre fibration `p : E ⟶ B`, the projections `Γ_c ×_B E ⟶ E` from the pullbacks
to the CW approximations `Γ_c` of the path components `c` of `B` exhibit `Hⁿ(E; M)` as the product
of the `Hⁿ(Γ_c ×_B E; M)`. With
`TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso_hom_pathComponent_naturality`, the
decomposition of the spectral sequence over the path components decomposes its abutments as well. -/
def isLimitFanSingularCohomologyCWApproximationPullback (n : ℕ) :
    IsLimit (Fan.mk (E.singularCohomology (ModuleCat.of R R) k M n) fun c : ZerothHomotopy B ↦
      _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
        (_root_.TopCat.pullbackSnd (cwApproximationMap B (Quotient.out c)) p) n) :=
  let e := _root_.TopCat.isoOfHomeo (isHomeomorph_sigma_cwApproximationPullbackMap p).homeomorph
  haveI := (isWeakHomotopyEquivalence_pullbackSnd hp
    (isWeakHomotopyEquivalence_sigmaCWApproximationMap B)).isIso_singularCohomologyMap
      (ModuleCat.of R R) k M n
  -- The disjoint union of the `Γ_c ×_B E` is `ΓB ×_B E`, which is weakly equivalent to `E`.
  (isLimitFanSingularCohomology _ (ModuleCat.{u} R) (ModuleCat.of R R) k M n).ofIsoLimit <|
    Fan.ext (asIso (_root_.TopCat.singularCohomologyMap
        (_root_.TopCat.pullbackSnd (sigmaCWApproximationMap B) p) n) ≪≫
      asIso (_root_.TopCat.singularCohomologyMap e.hom n)).symm fun c ↦ by
        rw [Iso.symm_hom, Iso.eq_inv_comp, Iso.trans_hom, asIso_hom, asIso_hom, fan_mk_proj,
          fan_mk_proj, ← _root_.TopCat.singularCohomologyMap_comp,
          ← _root_.TopCat.singularCohomologyMap_comp]
        exact congrArg (_root_.TopCat.singularCohomologyMap · n)
          (cwApproximationPullbackMap_comp_pullbackSnd p c)

end Abutment

end TopCat

end TauCeti
