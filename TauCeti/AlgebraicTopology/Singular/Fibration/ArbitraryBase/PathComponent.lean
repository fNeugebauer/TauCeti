/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
public import TauCeti.AlgebraicTopology.Singular.Fibration.Sigma

/-!
# The Serre spectral sequence over the path components of an arbitrary base

Let `p : E ⟶ B` be a map to an arbitrary space `B`, which need not be path connected. Its Serre
spectral sequence `TopCat.Hom.arbitraryBaseSerreSpectralSequence` is the Serre spectral sequence of
the pullback of `p` to the CW approximation `ΓB` of `B`, which is the disjoint union, over the path
components `c` of `B`, of the CW approximations `Γ_c` built from the points `Quotient.out c`
(`TauCeti.sigmaCWApproximation`). The total space `ΓB ×_B E` is correspondingly the disjoint union
of the pullbacks `Γ_c ×_B E` (`TauCeti.TopCat.isHomeomorph_sigma_cwApproximationPullbackMap`). This
file shows that the Serre spectral sequence of `p` is the coproduct, over the path components `c` of
`B`, of the Serre spectral sequences of the pullbacks of `p` along the approximations `Γ_c ⟶ B` of
the single components
(`TauCeti.TopCat.isColimitCofanArbitraryBaseSerreSpectralSequencePathComponent`).
In particular every page is the direct sum of the corresponding pages over the path components.

The decomposition is compatible with the abutments when `p` is a Serre fibration. The abutment of
the summand of `c` in degree `-n` is `Hₙ(Γ_c ×_B E; R)`, its map to the abutment `Hₙ(E; R)` is
induced by the projection `Γ_c ×_B E ⟶ E`
(`TauCeti.TopCat.arbitraryBaseSerreAbutmentIso_hom_pathComponent_naturality`), and these maps
exhibit `Hₙ(E; R)` as the coproduct of the `Hₙ(Γ_c ×_B E; R)`
(`TauCeti.TopCat.isColimitCofanSingularHomologyCWApproximationPullback`).

Over a CW base, `TauCeti.TopCat.isColimitCofanSerreSpectralSequencePathComponent` splits the Serre
spectral sequence over the base itself, along the subcomplexes of the path components.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1 (CW approximation).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}}

section Pullback

variable (p : E ⟶ B) (c : ZerothHomotopy B)

/-- The map `Γ_c ×_B E ⟶ ΓB ×_B E` of base changes of `p : E ⟶ B` induced by the inclusion of the
CW approximation `Γ_c` of the path component `c` of `B` into the CW approximation `ΓB` of `B`. -/
abbrev cwApproximationPullbackMap :
    _root_.TopCat.of {x : cwApproximation B (Quotient.out c) × E //
        cwApproximationMap B (Quotient.out c) x.1 = p x.2} ⟶
      _root_.TopCat.of {x : sigmaCWApproximation B × E // sigmaCWApproximationMap B x.1 = p x.2} :=
  (IsPullback.id_horiz p).toCommSq.pullbackMapOfCompEq (h' := sigmaCWApproximationMap B)
    (_root_.TopCat.sigmaι (fun c : ZerothHomotopy B ↦ cwApproximation B (Quotient.out c)) c)
    ((_root_.TopCat.hom_ext (sigmaCWApproximationMap_comp_sigmaMk B c)).trans
      (Category.comp_id _).symm)

/-- The map `Γ_c ×_B E ⟶ ΓB ×_B E` lies over the inclusion `Γ_c ⟶ ΓB`. -/
@[reassoc]
lemma cwApproximationPullbackMap_comp_pullbackFst :
    cwApproximationPullbackMap p c ≫ _root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p =
      _root_.TopCat.pullbackFst (cwApproximationMap B (Quotient.out c)) p ≫
        _root_.TopCat.sigmaι (fun c : ZerothHomotopy B ↦ cwApproximation B (Quotient.out c)) c :=
  CommSq.pullbackMapOfCompEq_comp_pullbackFst _ _ _

/-- The map `Γ_c ×_B E ⟶ ΓB ×_B E` commutes with the projections to `E`. -/
@[reassoc]
lemma cwApproximationPullbackMap_comp_pullbackSnd :
    cwApproximationPullbackMap p c ≫ _root_.TopCat.pullbackSnd (sigmaCWApproximationMap B) p =
      _root_.TopCat.pullbackSnd (cwApproximationMap B (Quotient.out c)) p :=
  (CommSq.pullbackMapOfCompEq_comp_pullbackSnd _ _ _).trans (Category.comp_id _)

/-- **The total space over the CW approximation of the base is a disjoint union** over the path
components of the base: the maps `Γ_c ×_B E ⟶ ΓB ×_B E` assemble into a homeomorphism from the
disjoint union of the `Γ_c ×_B E`. -/
lemma isHomeomorph_sigma_cwApproximationPullbackMap :
    IsHomeomorph fun x : Σ c : ZerothHomotopy B, {x : cwApproximation B (Quotient.out c) × E //
        cwApproximationMap B (Quotient.out c) x.1 = p x.2} ↦
      cwApproximationPullbackMap p x.1 x.2 :=
  (IsPullback.id_horiz p).toCommSq.isHomeomorph_sigma_pullbackMapOfCompEq IsHomeomorph.id
    Function.injective_id _ _ IsHomeomorph.id

end Pullback

variable (R : Type u) [Ring R]

section SpectralSequence

variable (p : E ⟶ B)

/-- **The Serre spectral sequence over the approximation of a path component maps to the one over an
arbitrary base.** For a path component `c` of `B`, the map `Γ_c ×_B E ⟶ ΓB ×_B E` over the inclusion
of CW complexes `Γ_c ⟶ ΓB` induces a morphism from the Serre spectral sequence of the pullback of
`p : E ⟶ B` along the CW approximation `Γ_c ⟶ B` of `c` to the Serre spectral sequence of `p` over
the arbitrary base `B`. -/
abbrev arbitraryBaseSerreSpectralSequencePathComponentMap (c : ZerothHomotopy B) :
    serreSpectralSequence (univ : Set (cwApproximation B (Quotient.out c)))
        (_root_.TopCat.pullbackFst (cwApproximationMap B (Quotient.out c)) p) R ⟶
      p.arbitraryBaseSerreSpectralSequence R :=
  serreSpectralSequenceMap univ univ R (f := cwApproximationPullbackMap p c)
    (g := _root_.TopCat.sigmaι (fun c : ZerothHomotopy B ↦ cwApproximation B (Quotient.out c)) c)
    (cwApproximationPullbackMap_comp_pullbackFst p c) (mapsTo_sigmaι_skeletonLT c)

/-- **The Serre spectral sequence over an arbitrary base is the coproduct of the Serre spectral
sequences over the approximations of its path components.** For a map `p : E ⟶ B`, with no
hypothesis on `B`, the morphisms induced by the inclusions of the CW approximations `Γ_c` of the
path components `c` of `B` into the CW approximation of `B` exhibit the Serre spectral sequence of
`p` over the arbitrary base `B` as the coproduct of the Serre spectral sequences of the pullbacks of
`p` along `Γ_c ⟶ B`. In particular every page, from the first on, is the direct sum of the
corresponding pages over the path components
(`CategoryTheory.SpectralSequence.preservesColimitsOfShape_pageFunctor`). -/
def isColimitCofanArbitraryBaseSerreSpectralSequencePathComponent :
    IsColimit (Cofan.mk (p.arbitraryBaseSerreSpectralSequence R)
      (arbitraryBaseSerreSpectralSequencePathComponentMap R p)) :=
  isColimitCofanSerreSpectralSequenceSigma
    (X := fun c : ZerothHomotopy B ↦ cwApproximation B (Quotient.out c))
    (cwApproximationPullbackMap_comp_pullbackFst p) R
    (isHomeomorph_sigma_cwApproximationPullbackMap p)

/-- The morphism of spectral objects from that of the Serre spectral sequence over the CW
approximation `Γ_c` of a path component `c` of `B` to that of the Serre spectral sequence over the
arbitrary base `B`, induced by the map `Γ_c ×_B E ⟶ ΓB ×_B E`. Its spectral sequence morphism is
`TauCeti.TopCat.arbitraryBaseSerreSpectralSequencePathComponentMap`
(`TauCeti.TopCat.arbitraryBaseSerreSpectralSequencePathComponentMap_eq`). -/
abbrev arbitraryBaseSerreSpectralObjectPathComponentMap (c : ZerothHomotopy B) :
    serreSpectralObject (univ : Set (cwApproximation B (Quotient.out c)))
        (_root_.TopCat.pullbackFst (cwApproximationMap B (Quotient.out c)) p) R ⟶
      p.arbitraryBaseSerreSpectralObject R :=
  CochainComplex.spectralObjectMap (chainFiltrationMap (𝟙 _) (monotone_preimageSkeleton _)
    (monotone_preimageSkeleton _) (cwApproximationPullbackMap p c)
    (mapsTo_preimageSkeleton_sigma
      (X := fun c : ZerothHomotopy B ↦ cwApproximation B (Quotient.out c))
      (cwApproximationPullbackMap_comp_pullbackFst p) c))

/-- The morphism from the Serre spectral sequence over the CW approximation of a path component to
the one over an arbitrary base is the morphism of spectral sequences of
`TauCeti.TopCat.arbitraryBaseSerreSpectralObjectPathComponentMap`. -/
lemma arbitraryBaseSerreSpectralSequencePathComponentMap_eq (c : ZerothHomotopy B) :
    arbitraryBaseSerreSpectralSequencePathComponentMap R p c =
      Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
        (arbitraryBaseSerreSpectralObjectPathComponentMap R p c) :=
  filteredSpaceSpectralSequenceMap_def ..

end SpectralSequence

section Abutment

variable {p : E ⟶ B} (hp : serreFibrations p)

/-- **The decomposition over the path components on the abutments.** Let `p : E ⟶ B` be a Serre
fibration and `c` a path component of `B`. Under the identifications of the abutments in degree `-n`
with `Hₙ(Γ_c ×_B E; R)` and `Hₙ(E; R)`, the morphism from the spectral object over the CW
approximation `Γ_c` of `c` to the one over the arbitrary base `B` is the map induced by the
projection `Γ_c ×_B E ⟶ E`. -/
@[reassoc]
theorem arbitraryBaseSerreAbutmentIso_hom_pathComponent_naturality (c : ZerothHomotopy B) (n : ℕ) :
    ((arbitraryBaseSerreSpectralObjectPathComponentMap R p c).hom (-n)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (arbitraryBaseSerreAbutmentIso hp R n).hom =
      (chainFiltrationAbutmentIso (singularChains R) (monotone_preimageSkeleton _) n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map
            (_root_.TopCat.pullbackSnd (cwApproximationMap B (Quotient.out c)) p) := by
  have e := chainFiltrationAbutmentIso_hom_naturality (𝟙 (singularChains R))
    (monotone_preimageSkeleton (C := univ)
      (_root_.TopCat.pullbackFst (cwApproximationMap B (Quotient.out c)) p))
    (monotone_preimageSkeleton (C := univ)
      (_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p)) (cwApproximationPullbackMap p c)
    (mapsTo_preimageSkeleton_sigma
      (X := fun c : ZerothHomotopy B ↦ cwApproximation B (Quotient.out c))
      (cwApproximationPullbackMap_comp_pullbackFst p) c) n
  rw [NatTrans.id_app, Category.comp_id] at e
  have e' := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R R)).map_comp (cwApproximationPullbackMap p c)
      (_root_.TopCat.pullbackSnd (sigmaCWApproximationMap B) p)).symm
  rw [cwApproximationPullbackMap_comp_pullbackSnd] at e'
  rw [arbitraryBaseSerreAbutmentIso_hom]
  -- The homology of the singular chains and singular homology agree only up to unfolding
  -- (`singularHomologyFunctor_obj_map_eq_homologyMap`), so `rw` cannot combine `e` and `e'`; the
  -- square is assembled as a term.
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) e).trans <|
    (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) e'

include hp in
/-- **The homology of the total space is the coproduct of the abutments over the path components of
the base.** For a Serre fibration `p : E ⟶ B`, the projections `Γ_c ×_B E ⟶ E` from the pullbacks
to the CW approximations `Γ_c` of the path components `c` of `B` exhibit `Hₙ(E; R)` as the coproduct
of the `Hₙ(Γ_c ×_B E; R)`. With
`TauCeti.TopCat.arbitraryBaseSerreAbutmentIso_hom_pathComponent_naturality`, the decomposition of
the Serre spectral sequence over the path components decomposes its abutments as well. -/
def isColimitCofanSingularHomologyCWApproximationPullback (n : ℕ) :
    IsColimit (Cofan.mk (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj E) fun c : ZerothHomotopy B ↦
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
        (_root_.TopCat.pullbackSnd (cwApproximationMap B (Quotient.out c)) p)) :=
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)
  haveI := (isWeakHomotopyEquivalence_pullbackSnd hp
    (isWeakHomotopyEquivalence_sigmaCWApproximationMap B)).isIso_singularHomologyMap
      (ModuleCat.of R R) n
  -- The disjoint union of the `Γ_c ×_B E` is `ΓB ×_B E`, which is weakly equivalent to `E`.
  (isColimitCofanSingularHomology _ (ModuleCat.{u} R) (ModuleCat.of R R) n).ofIsoColimit <|
    Cofan.ext (H.mapIso (_root_.TopCat.isoOfHomeo
        (isHomeomorph_sigma_cwApproximationPullbackMap p).homeomorph) ≪≫
      asIso (H.map (_root_.TopCat.pullbackSnd (sigmaCWApproximationMap B) p))) fun c ↦
        ((congrArg (_ ≫ ·) (H.map_comp _ _).symm).trans (H.map_comp _ _).symm).trans <|
          congrArg H.map (cwApproximationPullbackMap_comp_pullbackSnd p c)

end Abutment

end TopCat

end TauCeti
