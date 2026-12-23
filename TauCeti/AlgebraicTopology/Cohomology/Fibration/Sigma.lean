/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Naturality
public import TauCeti.AlgebraicTopology.Cohomology.FilteredSpace.Coproduct
public import TauCeti.AlgebraicTopology.Singular.Fibration.Sigma

/-!
# The cohomological Serre spectral sequence over a disjoint union of CW complexes

Let `p : E ⟶ Σ i, X i` be a map to a disjoint union of CW complexes, and let `p' i : E' i ⟶ X i` be
the parts of `p` over the summands: maps `f i : E' i ⟶ E` over the inclusions of the `X i` that
assemble into a homeomorphism `Σ i, E' i ≃ₜ E`. Then the cohomological Serre spectral sequence of
`p` is the product of the cohomological Serre spectral sequences of the `p' i`
(`TauCeti.TopCat.isLimitFanSerreCohomologySpectralSequenceSigma`), since every stage of the skeletal
filtration of `E` is the disjoint union of those of the `E' i`
(`TauCeti.TopCat.isHomeomorph_sigma_preimageSkeleton`). The map `p` need not be a fibration. This is
the cohomological counterpart of `TauCeti.TopCat.isColimitCofanSerreSpectralSequenceSigma`.

For the decomposition of the cohomological Serre spectral sequence over a single CW complex along
its path components, given as subcomplexes, see
`TauCeti.AlgebraicTopology.Cohomology.Fibration.PathComponent`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology

namespace TauCeti

namespace TopCat

/-- **The cohomological Serre spectral sequence over a disjoint union of CW complexes is the product
of the cohomological Serre spectral sequences over the summands.** Let `p : E ⟶ Σ i, X i` be a map
to a disjoint union of CW complexes whose total space is the disjoint union of spaces `E' i` along
maps `f i` over the inclusions of the `X i`. Then the morphisms induced by the `f i` exhibit the
cohomological Serre spectral sequence of `p` as the product of the cohomological Serre spectral
sequences of the maps `p' i : E' i ⟶ X i`. -/
def isLimitFanSerreCohomologySpectralSequenceSigma {ι : Type u} {X : ι → _root_.TopCat.{u}}
    [∀ i, T2Space (X i)] [∀ i, CWComplex (univ : Set (X i))] {E : _root_.TopCat.{u}}
    {E' : ι → _root_.TopCat.{u}} {p : E ⟶ _root_.TopCat.of (Σ i, X i)} {p' : ∀ i, E' i ⟶ X i}
    {f : ∀ i, E' i ⟶ E} (hf : ∀ i, f i ≫ p = p' i ≫ _root_.TopCat.sigmaι X i) (R : Type u) [Ring R]
    (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)
    (hE : IsHomeomorph fun x : Σ i, E' i ↦ f x.1 x.2) :
    IsLimit (Fan.mk (serreCohomologySpectralSequence (univ : Set (Σ i, X i)) p R k M) fun i ↦
      serreCohomologySpectralSequenceMap (univ : Set (X i)) (univ : Set (Σ i, X i)) R k M (hf i)
        (mapsTo_sigmaι_skeletonLT i)) :=
  isLimitFanFilteredSpaceCohomologySpectralSequence (monotone_preimageSkeleton p)
    (fun i ↦ monotone_preimageSkeleton (p' i)) f (mapsTo_preimageSkeleton_sigma hf)
    (isHomeomorph_sigma_preimageSkeleton hf hE) (ModuleCat.of R R) k M

end TopCat

end TauCeti
