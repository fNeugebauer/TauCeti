/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Coproduct
public import TauCeti.Topology.CWComplex.Classical.Sigma

/-!
# The Serre spectral sequence over a disjoint union of CW complexes

Let `p : E ⟶ Σ i, X i` be a map to a disjoint union of CW complexes, and let `p' i : E' i ⟶ X i` be
the parts of `p` over the summands: maps `f i : E' i ⟶ E` over the inclusions of the `X i` that
assemble into a homeomorphism `Σ i, E' i ≃ₜ E`. The skeleta of `Σ i, X i` are the disjoint unions of
the skeleta of the `X i` (`Topology.CWComplex.mk_mem_skeletonLT_sigmaUniv_iff`), so every stage of
the filtration of `E` by the preimages of the skeleta is the disjoint union of the corresponding
stages of the filtrations of the `E' i`
(`TauCeti.TopCat.isHomeomorph_sigma_preimageSkeleton`). Hence the Serre spectral sequence of `p` is
the coproduct of the Serre spectral sequences of the `p' i`
(`TauCeti.TopCat.isColimitCofanSerreSpectralSequenceSigma`). The map `p` need not be a fibration.

For the decomposition of the Serre spectral sequence over a single CW complex along its path
components, given as subcomplexes, see
`TauCeti.AlgebraicTopology.Singular.Fibration.PathComponent`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable {ι : Type u} {X : ι → _root_.TopCat.{u}} [∀ i, T2Space (X i)]
  [∀ i, CWComplex (univ : Set (X i))] {E : _root_.TopCat.{u}} {E' : ι → _root_.TopCat.{u}}
  {p : E ⟶ _root_.TopCat.of (Σ i, X i)} {p' : ∀ i, E' i ⟶ X i} {f : ∀ i, E' i ⟶ E}
  (hf : ∀ i, f i ≫ p = p' i ≫ _root_.TopCat.sigmaι X i)

/-- The inclusion of a summand of a disjoint union of CW complexes carries skeleta into skeleta. -/
lemma mapsTo_sigmaι_skeletonLT (i : ι) (n : ℕ) :
    MapsTo (_root_.TopCat.sigmaι X i) (skeletonLT (univ : Set (X i)) n)
      (skeletonLT (univ : Set (Σ i, X i)) n) :=
  fun x ↦ (CWComplex.mk_mem_skeletonLT_sigmaUniv_iff (X := fun i ↦ X i) (n : ℕ∞) i x).2

include hf in
/-- Maps over the inclusions of the summands of a disjoint union of CW complexes carry the preimages
of the skeleta of a summand into the preimages of the skeleta of the disjoint union. -/
lemma mapsTo_preimageSkeleton_sigma (i : ι) (q : ℤ) :
    MapsTo (f i) (preimageSkeleton (univ : Set (X i)) (p' i) q)
      (preimageSkeleton (univ : Set (Σ i, X i)) p q) :=
  mapsTo_preimageSkeleton_of_mapsTo_skeletonLT
    (by rw [← _root_.TopCat.coe_comp, hf, _root_.TopCat.coe_comp]) (mapsTo_sigmaι_skeletonLT i) q

/-- **The skeletal filtration over a disjoint union of CW complexes is a disjoint union.** If the
total space of `p : E ⟶ Σ i, X i` is the disjoint union of the `E' i` along maps over the
inclusions of the `X i`, then the preimage under `p` of each skeleton of `Σ i, X i` is the disjoint
union of the preimages in the `E' i` of the skeleta of the `X i`. -/
lemma isHomeomorph_sigma_preimageSkeleton (hE : IsHomeomorph fun x : Σ i, E' i ↦ f x.1 x.2)
    (q : ℤ) :
    IsHomeomorph fun x : Σ i, preimageSkeleton (univ : Set (X i)) (p' i) q ↦
      (mapsTo_preimageSkeleton_sigma hf x.1 q).restrict (f x.1) _ _ x.2 := by
  refine hE.sigma_restrict (g := fun i ↦ f i)
    (fun i ↦ mapsTo_preimageSkeleton_sigma hf i q) fun i x hx ↦ ?_
  have e : p (f i x) = ⟨i, p' i x⟩ := ConcreteCategory.congr_hom (hf i) x
  rw [mem_preimage, mem_preimageSkeleton_iff, e] at hx
  exact (mem_preimageSkeleton_iff _ _ _).2
    ((CWComplex.mk_mem_skeletonLT_sigmaUniv_iff (X := fun i ↦ X i) _ i (p' i x)).1 hx)

/-- **The Serre spectral sequence over a disjoint union of CW complexes is the coproduct of the
Serre spectral sequences over the summands.** Let `p : E ⟶ Σ i, X i` be a map to a disjoint union
of CW complexes whose total space is the disjoint union of spaces `E' i` along maps `f i` over the
inclusions of the `X i`. Then the morphisms induced by the `f i` exhibit the Serre spectral sequence
of `p` as the coproduct of the Serre spectral sequences of the maps `p' i : E' i ⟶ X i`. -/
def isColimitCofanSerreSpectralSequenceSigma (R : Type u) [Ring R]
    (hE : IsHomeomorph fun x : Σ i, E' i ↦ f x.1 x.2) :
    IsColimit (Cofan.mk (serreSpectralSequence (univ : Set (Σ i, X i)) p R) fun i ↦
      serreSpectralSequenceMap (univ : Set (X i)) (univ : Set (Σ i, X i)) R (hf i)
        (mapsTo_sigmaι_skeletonLT i)) :=
  isColimitCofanFilteredSpaceSpectralSequence (monotone_preimageSkeleton p)
    (fun i ↦ monotone_preimageSkeleton (p' i)) f (mapsTo_preimageSkeleton_sigma hf)
    (isHomeomorph_sigma_preimageSkeleton hf hE) (ModuleCat.of R R)

end TopCat

end TauCeti
