/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.ModuleCoefficients.SecondPage
public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality

/-!
# The second page of the Serre spectral sequence of a fibration

Let `p : E → B` be a Serre fibration and `C ⊆ B` a CW complex containing the path component of
a point `b`. The classical computation of the second page of the Serre spectral sequence of `p`,
with the local system of fibre homology `H_q(F) : b' ↦ H_q(p⁻¹(b'); R)` and path transport as its
monodromy, is

`E²_{n,q} ≅ H_n(C; H_q(F)|_C)`.

This file states it in every column `n ≥ 0` and every row `q ≥ 0`, for the Serre spectral sequence
`TauCeti.TopCat.serreSpectralSequence` with coefficients in the ground ring `R`, as the case `N = R`
of the identification
`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients` with
coefficients in an `R`-module `N`. The local system `TauCeti.TopCat.serreFiberLocalSystemOn` is the
one in the identifications of the column `n = 0`
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedHomology`) and of the row `q = 0`
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`), which hold for every
Serre fibration over a relative CW complex but only along that column or row.

## Main definitions

* `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`: the object `E²_{n,q}` of
  the second page of the Serre spectral sequence of a Serre fibration is `H_n(C; H_q(F)|_C)`.

## Main results

* `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality`: it carries
  the map induced on the second page by a map over `B` to the change of coefficients along the
  induced morphism of local systems of fibre homology.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, *Spectral Sequences*, Chapter 1, Theorem 1.3 and its form with local coefficients.
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] (R : Type u) [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
  {p : C(E, B)}

namespace TopCat

/-- **The second page of the Serre spectral sequence of a Serre fibration.** Let `C ⊆ B` be a CW
complex containing the path component of `b`, with Moore paths `τ` from `b` to the centres of its
cells, and `p : E → B` a Serre fibration. The object at `pq` of the second page (Mathlib's page
`3`) of the Serre spectral sequence of `p` on singular chains, with `pq.2 = n - 1` and
`pq.1 + pq.2 = -(q + n)`, which is the classical `E²_{n,q}`, is the singular homology
`H_n(C; H_q(F)|_C)` of `C` with coefficients in the local system of fibre homology
`b' ↦ H_q(p⁻¹(b'); R)` of `p`, restricted to `C`. This holds in every column `n` and every row
`q`. -/
def serreSpectralSequenceSecondPageXIsoTwistedHomology (hp : serreFibrations (TopCat.ofHom p))
    (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((serreSpectralSequence C (TopCat.ofHom p) R).page 3).X pq ≅
      (complexBasePair C).twistedHomology
        (serreFiberLocalSystemOn (B := TopCat.of B) C R hp q) n :=
  serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients τ hC hp (.of R R) n q pq hb ha

/-- `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology` is the case `N = R` of
`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients`. -/
theorem serreSpectralSequenceSecondPageXIsoTwistedHomology_eq
    (hp : serreFibrations (TopCat.ofHom p)) (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n)) :
    serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC hp n q pq hb ha =
      serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients τ hC hp (.of R R) n q pq
        hb ha :=
  (rfl)

/-- **The second page of the Serre spectral sequence of a Serre fibration, as homology with local
coefficients, is natural in maps over the base.** Let `C ⊆ B` be a CW complex containing the path
component of `b` and `h : E → E''` a map over `B` between Serre fibrations `p` and `p''`. The
identifications `E²_{n,q} ≅ H_n(C; H_q(F)|_C)` of
`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology` carry the morphism of Serre
spectral sequences induced by `h` to the change of coefficients along the morphism
`TauCeti.TopCat.serreFiberLocalSystemOnMap` of the local systems of fibre homology, which acts on
the fibre over each point `b'` of `C` by the map `H_q(p⁻¹(b'); R) ⟶ H_q(p''⁻¹(b'); R)` induced by
`h`. This holds in every column `n` and every row `q`. -/
@[reassoc]
theorem serreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality
    {E'' : Type u} [TopologicalSpace E''] {p'' : C(E'', B)}
    (hp : serreFibrations (TopCat.ofHom p)) (hp'' : serreFibrations (TopCat.ofHom p''))
    (h : C(E, E'')) (hh : p''.comp h = p) (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n)) :
    ((serreSpectralSequenceMapOver C R (p := TopCat.ofHom p) (p' := TopCat.ofHom p'')
        (f := TopCat.ofHom h) (TopCat.hom_ext hh)).hom 3).f pq ≫
        (serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC hp'' n q pq hb ha).hom =
      (serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC hp n q pq hb ha).hom ≫
        (complexBasePair C).twistedHomologyCoefficientMap
          (serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp hp'' (TopCat.hom_ext hh) q) n := by
  rw [serreFiberLocalSystemOnMap_def]
  exact serreSpectralSequenceSecondPageXIsoTwistedHomologyWithCoefficients_hom_naturality_over τ hC
    hp hp'' h hh (.of R R) n q pq hb ha

end TopCat

end TauCeti
