/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Coproduct
public import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
public import TauCeti.Topology.CWComplex.Classical.PathComponent
public import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# The Serre spectral sequence over the path components of a CW base

Let `p : E ⟶ B` be a map to a CW complex `C` that is all of `B`, which need not be path connected.
Each path component of `B` is a subcomplex `S_c` of `C`
(`Topology.CWComplex.pathComponentInSubcomplex`), and the preimages of the skeleta of `S_c` lie in
those of `C` (`Topology.RelCWComplex.skeletonLT_subcomplex_subset`), so the Serre spectral
sequence of `p` over `S_c` maps to the Serre spectral sequence of `p` over `C`
(`TauCeti.TopCat.serreSpectralSequenceSubcomplexMap`). This file shows that these maps exhibit the
Serre spectral sequence over `C` as the coproduct of the Serre spectral sequences over the path
components (`TauCeti.TopCat.isColimitCofanSerreSpectralSequencePathComponent`): every page, and in
particular the second page, splits as the direct sum over the path components of the base. The map
`p` need not be a fibration.

A skeleton of `S_c` is the part of the skeleton of `C` in the path component of `c`, and the path
components of a CW complex are open. So the preimage in `E` of every skeleton of `C` is the disjoint
union of the preimages of the skeleta of the `S_c`
(`TauCeti.TopCat.isHomeomorph_sigma_preimageSkeleton_pathComponentInSubcomplex`), and the
decomposition is the one of the spectral sequence of a filtered space whose stages are disjoint
unions (`TauCeti.isColimitCofanFilteredSpaceSpectralSequence`).

## Main results

* `TauCeti.TopCat.isHomeomorph_sigma_preimageSkeleton_pathComponentInSubcomplex`: every stage of the
  skeletal filtration over a CW base is the disjoint union of the stages over the path components.
* `TauCeti.TopCat.isColimitCofanSerreSpectralSequencePathComponent`: the Serre spectral sequence
  over a CW base is the coproduct of the Serre spectral sequences over its path components.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, [*Spectral Sequences*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.1.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable (R : Type u) [Ring R] {E B : _root_.TopCat.{u}} [T2Space B] (p : E ⟶ B)

section PathComponent

variable [CWComplex (univ : Set B)] (β : PathComponentBasepoints B)

/-- The cofan of the morphisms from the Serre spectral sequences of `p` over the path components of
a CW base `B` to the Serre spectral sequence of `p` over `B`. -/
abbrev serreSpectralSequencePathComponentCofan :
    Cofan fun c : ZerothHomotopy B ↦
      serreSpectralSequence (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B) p R :=
  Cofan.mk (serreSpectralSequence (univ : Set B) p R) fun c ↦
    serreSpectralSequenceSubcomplexMap R p (CWComplex.pathComponentInSubcomplex univ (β.point c))

/-- The stages of the skeletal filtration of `E` over a path component of a CW base lie in the
stages over the base. -/
lemma mapsTo_id_preimageSkeleton_pathComponentInSubcomplex (c : ZerothHomotopy B) (q : ℤ) :
    MapsTo (𝟙 E : E ⟶ E)
      (preimageSkeleton (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B) p q)
      (preimageSkeleton (univ : Set B) p q) :=
  mapsTo_preimageSkeleton_of_mapsTo_skeletonLT (g := 𝟙 B) (by simp)
    (fun _ _ hx ↦ skeletonLT_subcomplex_subset _ _ hx) q

/-- **The skeletal filtration over a CW base is a disjoint union over the path components.** The
preimage under `p` of each skeleton of a CW complex that is all of `B` is the disjoint union of the
preimages of the skeleta of the path components of `B`. -/
lemma isHomeomorph_sigma_preimageSkeleton_pathComponentInSubcomplex (q : ℤ) :
    IsHomeomorph fun x : Σ c : ZerothHomotopy B, preimageSkeleton
        (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B) p q ↦
      (mapsTo_id_preimageSkeleton_pathComponentInSubcomplex p β x.1 q).restrict
        (𝟙 E : E ⟶ E) _ _ x.2 := by
  have hS (c) (x : E) : x ∈ preimageSkeleton
      (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B) p q ↔
        p x ∈ pathComponent (β.point c) ∧ x ∈ preimageSkeleton (univ : Set B) p q := by
    rw [mem_preimageSkeleton_iff, mem_preimageSkeleton_iff, ← pathComponentIn_univ,
      ← CWComplex.coe_pathComponentInSubcomplex univ]
    exact Set.ext_iff.1 (coe_skeletonLT_subcomplex
      (CWComplex.pathComponentInSubcomplex (univ : Set B) (β.point c)) _) (p x)
  have hmk (c) {x : E} (hx : p x ∈ pathComponent (β.point c)) : ZerothHomotopy.mk (p x) = c := by
    rw [← β.mk_point c]
    exact (ZerothHomotopy.mk_eq_mk_iff.2 hx).symm
  refine ⟨continuous_sigma fun c ↦ (𝟙 E : E ⟶ E).hom.continuous.restrict
      (mapsTo_id_preimageSkeleton_pathComponentInSubcomplex p β c q),
    isOpenMap_sigma.2 fun c ↦ (IsOpenEmbedding.inclusion
      (mapsTo_id_preimageSkeleton_pathComponentInSubcomplex p β c q) ?_).isOpenMap, ?_, fun y ↦ ?_⟩
  · -- A CW complex is locally path connected, so its path components are open.
    convert ((IsOpen.pathComponent (β.point c)).preimage p.hom.continuous).preimage
      continuous_subtypeVal using 1
    ext y
    exact (hS c y).trans (and_iff_left y.property)
  · rintro ⟨c, x, hx⟩ ⟨c', y, hy⟩ hxy
    obtain rfl : x = y := congrArg Subtype.val hxy
    obtain rfl : c = c' := (hmk c ((hS c x).1 hx).1).symm.trans (hmk c' ((hS c' x).1 hy).1)
    rfl
  · exact ⟨⟨ZerothHomotopy.mk (p y.val), y.val,
      (hS _ _).2 ⟨β.joined_point_mk _, y.property⟩⟩, rfl⟩

/-- **The Serre spectral sequence over a CW base is the coproduct of the Serre spectral sequences
over its path components.** For a map `p : E ⟶ B` to a CW complex that is all of `B` and a
basepoint `β c` in each path component `c` of `B`, the morphisms from the Serre spectral sequences
of `p` over the subcomplexes of the path components exhibit the Serre spectral sequence of `p` over
`B` as their coproduct. In particular every page, from the first on, is the direct sum
of the corresponding pages over the path components. -/
def isColimitCofanSerreSpectralSequencePathComponent :
    IsColimit (serreSpectralSequencePathComponentCofan R p β) :=
  isColimitCofanFilteredSpaceSpectralSequence _ (fun _ ↦ monotone_preimageSkeleton p) (fun _ ↦ 𝟙 E)
    (mapsTo_id_preimageSkeleton_pathComponentInSubcomplex p β)
    (isHomeomorph_sigma_preimageSkeleton_pathComponentInSubcomplex p β) (ModuleCat.of R R)

end PathComponent

end TopCat

end TauCeti
