/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Naturality
public import TauCeti.AlgebraicTopology.Cohomology.FilteredSpace.Coproduct
public import TauCeti.AlgebraicTopology.Singular.Fibration.PathComponent

/-!
# The cohomological Serre spectral sequence over the path components of a CW base

Let `p : E ⟶ B` be a map to a CW complex `C` that is all of `B`, which need not be path connected,
and let `M` be a module over a ring `R`. Each path component of `B` is a subcomplex `S_c` of `C`
(`Topology.CWComplex.pathComponentInSubcomplex`), and the preimages of the skeleta of `S_c` lie in
those of `C`, so restricting cochains maps the cohomological Serre spectral sequence of `p` over `C`
to the one over `S_c` (`TauCeti.TopCat.serreCohomologySpectralSequenceSubcomplexMap`). This file
shows that these maps exhibit the cohomological Serre spectral sequence over `C` as the product of
the cohomological Serre spectral sequences over the path components
(`TauCeti.TopCat.isLimitFanSerreCohomologySpectralSequencePathComponent`): every page, the second
page included, is the product of the corresponding pages over the path components of the base
(`TauCeti.TopCat.isLimitPageSerreCohomologySpectralSequencePathComponentFan`). The map `p` need not
be a fibration. This file does not identify the second page with local-coefficient cohomology: it
only splits the existing pages. This is the cohomological counterpart of
`TauCeti.TopCat.isColimitCofanSerreSpectralSequencePathComponent`, with products in place of
coproducts.

The preimage in `E` of every skeleton of `C` is the disjoint union of the preimages of the skeleta
of the `S_c` (`TauCeti.TopCat.isHomeomorph_sigma_preimageSkeleton_pathComponentInSubcomplex`), and
the decomposition is the one of the cohomology spectral sequence of a filtered space whose stages
are disjoint unions (`TauCeti.isLimitFanFilteredSpaceCohomologySpectralSequence`). No exactness
hypothesis is needed, since products of modules are exact.

## Main results

* `TauCeti.TopCat.isLimitFanSerreCohomologySpectralSequencePathComponent`: the cohomological Serre
  spectral sequence over a CW base is the product of the cohomological Serre spectral sequences over
  its path components.
* `TauCeti.TopCat.isLimitPageSerreCohomologySpectralSequencePathComponentFan`: every page from the
  first on is the product of the corresponding pages over the path components.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]
  (M : ModuleCat.{u} R) {E B : _root_.TopCat.{u}} [T2Space B] (p : E ⟶ B)

section PathComponent

variable [CWComplex (univ : Set B)] (β : PathComponentBasepoints B)

/-- The fan of the morphisms from the cohomological Serre spectral sequence of `p` over a CW base
`B` to the cohomological Serre spectral sequences of `p` over the path components of `B`. -/
abbrev serreCohomologySpectralSequencePathComponentFan :
    Fan fun c : ZerothHomotopy B ↦ serreCohomologySpectralSequence
      (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B) p R k M :=
  Fan.mk (serreCohomologySpectralSequence (univ : Set B) p R k M) fun c ↦
    serreCohomologySpectralSequenceSubcomplexMap R k M p
      (CWComplex.pathComponentInSubcomplex univ (β.point c))

/-- **The cohomological Serre spectral sequence over a CW base is the product of the
cohomological Serre spectral sequences over its path components.** For a map `p : E ⟶ B` to
a CW complex that is all of `B`, a module `M` over `R`, and a basepoint `β c` in each path component
`c` of `B`, the morphisms to the cohomological Serre spectral sequences of `p`
over the subcomplexes of the path components exhibit the cohomological Serre spectral sequence of
`p` over `B` as their product. In particular every page, from the first on, is the product of the
corresponding pages over the path components. -/
def isLimitFanSerreCohomologySpectralSequencePathComponent :
    IsLimit (serreCohomologySpectralSequencePathComponentFan R k M p β) :=
  isLimitFanFilteredSpaceCohomologySpectralSequence _ (fun _ ↦ monotone_preimageSkeleton p)
    (fun _ ↦ 𝟙 E) (mapsTo_id_preimageSkeleton_pathComponentInSubcomplex p β)
    (isHomeomorph_sigma_preimageSkeleton_pathComponentInSubcomplex p β) (ModuleCat.of R R) k M

/-- Every page, from the first on, of the cohomological Serre spectral sequence over a CW base is
the product of the corresponding pages over the path components of the base. -/
def isLimitPageSerreCohomologySpectralSequencePathComponentFan (r : ℤ) (hr : 1 ≤ r) :
    IsLimit ((SpectralSequence.pageFunctor _ _ 1 r hr).mapCone
      (serreCohomologySpectralSequencePathComponentFan R k M p β)) :=
  isLimitOfPreserves _ (isLimitFanSerreCohomologySpectralSequencePathComponent R k M p β)

end PathComponent

end TopCat

end TauCeti
