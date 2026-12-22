/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.SingularCohomology
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.SkeletonPair
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.VerticalSimplices.Triple

/-!
# The second page of the cohomological Serre spectral sequence over a CW complex

Let `p : E → B` be a Serre fibration over a relative CW complex `(C, D)`. This file identifies the
first two pages of the cohomological Serre spectral sequence of `p` in every bidegree, for every
module of coefficients and without assumptions on the fibres. The row `t` of the first page, with
its differential, is the cellular cochain complex of `C` with values in the local system `Hᵗ(F)` of
the degree-`t` cohomology of the fibres, with transport along the paths of the base. Hence
`E₂^{n,t} ≅ Hⁿ(C, D; Hᵗ(F; R, M))`.

The skeletal pairs `(Xⁿ, Xⁿ⁻¹)` have cohomology only in degree `n`, with values in any local system.
So the bicomplex of vertical simplices of `p` over such a pair identifies
`Hⁿ⁺ᵗ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)` with the cellular cochains `Hⁿ(Xⁿ, Xⁿ⁻¹; Hᵗ(F))`, compatibly with
the connecting maps of the triples of skeleta. The first two pages follow, by
`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso`.

For `t = 0` these identifications agree with those through the fibre-evaluation map, by
`TauCeti.TopCat.serreVerticalSimplicesFirstPageXIso_zero`. The identifications of
`TauCeti.TopCat.serreCochainsIso`, for the skeletal pairs, and of
`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoDirectCellularCochainGroup`, for the
first page, are made cell by cell and without the differential. They are not compared with the ones
of this file.

## Main definitions

* `TauCeti.TopCat.preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup`: the isomorphism
  `Hⁿ⁺ᵗ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M) ≅ Hⁿ(Xⁿ, Xⁿ⁻¹; Hᵗ(F))`.
* `TauCeti.TopCat.serreVerticalSimplicesFirstPageXIso`: the first page.
* `TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoDirectCohomology`: the second page,
  as the singular cohomology of `(C, D)` with values in the local system `Hᵗ(F)`.

## Main results

* `TauCeti.TopCat.serreVerticalSimplicesFirstPageXIso_inv_comp_d`: the first differential is the
  cellular coboundary.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex TopCat.Hom

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] (C : Set B) {D : Set B}
  [RelCWComplex C D] {R : Type u} [CommRing R]

/-! ### The cohomology of the skeletal pairs -/

variable (hp : serreFibrations p) (M : ModuleCat.{u} R) (t : ℕ)

/-- The restriction to a skeleton of the local system of the degree-`t` cohomology of the fibres is
the local system of the cohomology of the fibres over the skeleton. -/
def skeletonFiberCohomologyIso (n : ℕ) :
    skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M t) n ≅
      serreFiberCohomologyLocalSystemOn (skeletonLT C (n : ℕ∞)) R hp M t :=
  ((LocalCoefficientSystem.pullbackCompIso (X := _root_.TopCat.of (skeletonLT C (n : ℕ∞)))
    (Y := _root_.TopCat.of C) (ContinuousMap.inclusion (skeletonLT C (n : ℕ∞)).subset_complex)
      (ContinuousMap.subtypeVal C)).app _).symm

/-- The components of `TauCeti.TopCat.skeletonFiberCohomologyIso` are identities. -/
@[simp] lemma skeletonFiberCohomologyIso_hom_app (n : ℕ) (x) :
    (skeletonFiberCohomologyIso C hp M t n).hom.app x = 𝟙 _ :=
  LocalCoefficientSystem.pullbackCompIso_inv_app_app _ _ _ x

include hp in
/-- The bicomplex of vertical simplices over the skeletal pair `(Xⁿ, Xⁿ⁻¹)` is exact outside the
column `n`. -/
lemma exactAt_verticalHomology_verticalBicomplex_skeleton_of_ne (n i q : ℕ) (h : i ≠ n) :
    ((p.verticalBicomplex (skeletonLT_subset_skeletonLT_succ C n) M).verticalHomology q).ExactAt
      i :=
  exactAt_verticalHomology_verticalBicomplex (skeletonFiberCohomologyIso C hp M q (n + 1))
    (skeletonLT_subset_skeletonLT_succ C n) (isZero_directCohomology_skeletonPair_of_ne C h _)

/-- **The cohomology of the preimages of consecutive skeleta.** For a Serre fibration `p` over a
relative CW complex `C`, the group `Hⁿ⁺ᵗ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)` is the cellular cochain group
`Hⁿ(Xⁿ, Xⁿ⁻¹; Hᵗ(F))`. The identification relates the two ends of the zigzags of the bicomplex of
vertical simplices. Unlike `TauCeti.TopCat.serreCochainsIso`, which is not known to commute with the
connecting maps of the triples of skeleta, it carries them to the cellular coboundaries
(`singularCohomologyδ_comp_preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup_hom`, in the
namespace `TauCeti.TopCat`). The two are not compared. -/
def preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup (n m : ℕ) (hm : n + t = m) :
    (preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) R M m ≅
      directCellularCochainGroup C (serreFiberCohomologyLocalSystemOn C R hp M t) n :=
  (exists_linearEquiv_fiberCohomologyGraph_eq_graph
    (skeletonFiberCohomologyIso C hp M t (n + 1))
    (exactAt_verticalHomology_verticalBicomplex_skeleton_of_ne C hp M n) hm).choose.toModuleIso

variable {C hp M t}

/-- The characterisation of
`TauCeti.TopCat.preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup`. -/
lemma preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup_hom_apply_eq_iff
    {n m : ℕ} (hm : n + t = m) {α β} :
    (preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup C hp M t n m hm).hom α = β ↔
      (α, β) ∈ fiberCohomologyGraph (skeletonFiberCohomologyIso C hp M t (n + 1))
        (skeletonLT_subset_skeletonLT_succ C n) m n := by
  have h := (exists_linearEquiv_fiberCohomologyGraph_eq_graph
    (skeletonFiberCohomologyIso C hp M t (n + 1))
      (exactAt_verticalHomology_verticalBicomplex_skeleton_of_ne C hp M n) hm).choose_spec
  rw [h, LinearMap.mem_graph_iff]
  exact eq_comm

variable (C hp M t)

/-- **The connecting maps of the triples of skeleta are the cellular coboundaries.** -/
@[reassoc]
theorem singularCohomologyδ_comp_preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup_hom
    (n m : ℕ) (hm : n + t = m) :
    (preimageSkeletonTriple p C n).singularCohomologyδ (ModuleCat.of R R) R M m (m + 1) ≫
        (preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup C hp M t (n + 1)
          (m + 1) (by lia)).hom =
      (preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup C hp M t n m hm).hom ≫
        directCellularCoboundary C (serreFiberCohomologyLocalSystemOn C R hp M t) n := by
  refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ ?_)
  refine (preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup_hom_apply_eq_iff _).2 ?_
  rw [directCellularCoboundary_eq_directCohomologyCoefficientMap_comp_directCohomologyδ]
  refine δ_mem_fiberCohomologyGraph hm (directCohomologyCoefficientMap_mem_fiberCohomologyGraph _
    (NatTrans.ext (funext fun x ↦ ?_))
    ((preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup_hom_apply_eq_iff hm).1 rfl))
  -- The three comparisons of iterated pullbacks have identity components.
  exact ((congrArg (· ≫ _) (skeletonPairSubspaceSystemIso_inv_app C _ (n + 1) x)).trans
    (Category.id_comp _)).trans ((restrictFiberIso_hom_app
      (skeletonFiberCohomologyIso C hp M t (n + 1 + 1)) x).trans
      ((skeletonFiberCohomologyIso_hom_app C hp M t (n + 1 + 1) _).trans
        (skeletonFiberCohomologyIso_hom_app C hp M t (n + 1) x).symm))

/-! ### The first two pages -/

/-- **The first page of the cohomological Serre spectral sequence.** For a Serre fibration `p` over
a relative CW complex `C`, the object `E₁^{n,t}` is the cellular cochain group
`Hⁿ(Xⁿ, Xⁿ⁻¹; Hᵗ(F))` with values in the local system of the cohomology of the fibres, through
`TauCeti.TopCat.preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup`. Unlike
`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoDirectCellularCochainGroup`, which is
not known to commute with the first differential, it carries the first differential to the cellular
coboundary (`TauCeti.TopCat.serreVerticalSimplicesFirstPageXIso_inv_comp_d`). The two are not
compared. -/
abbrev serreVerticalSimplicesFirstPageXIso (n m : ℕ) (hm : n + t = m) (st : ℤ × ℤ)
    (hs : st.1 = n) (ht : st.2 = t) :
    ((serreCohomologySpectralSequence C p R R M).page 1).X st ≅
      directCellularCochainGroup C (serreFiberCohomologyLocalSystemOn C R hp M t) n :=
  serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso C
    (preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup C hp M t) n m hm st hs ht

/-- **The first differential of the cohomological Serre spectral sequence is the cellular
coboundary** with values in the local system of the degree-`t` cohomology of the fibres. -/
@[reassoc]
theorem serreVerticalSimplicesFirstPageXIso_inv_comp_d (n m m' : ℕ) (hm : n + t = m)
    (hm' : n + 1 + t = m') (st st' : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t)
    (hs' : st'.1 = (n + 1 : ℕ)) (ht' : st'.2 = t) :
    (serreVerticalSimplicesFirstPageXIso C hp M t n m hm st hs ht).inv ≫
        ((serreCohomologySpectralSequence C p R R M).page 1).d st st' =
      directCellularCoboundary C (serreFiberCohomologyLocalSystemOn C R hp M t) n ≫
        (serreVerticalSimplicesFirstPageXIso C hp M t (n + 1) m' hm' st' hs' ht').inv :=
  serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv_comp_d C _
    (singularCohomologyδ_comp_preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup_hom C
      hp M t) n m m' hm hm' st st' hs ht hs' ht'

/-- **The second page of the cohomological Serre spectral sequence is cellular cohomology with
values in the cohomology of the fibres.** For a Serre fibration `p` over a relative CW complex `C`,
the object `E₂^{n,t}`, at `st = (s, t)` with `s = n`, is the cohomology in degree `n` of the
cellular cochain complex of `C` with values in the local system `b ↦ Hᵗ(p⁻¹(b); R, M)`. On classes
of cocycles it is described by the lemma
`homologyπ_comp_serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso_inv`. -/
abbrev serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCochainComplexHomology (n : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t) :
    ((serreCohomologySpectralSequence C p R R M).page 2).X st ≅
      (directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M t)).homology n :=
  serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso C _
    (singularCohomologyδ_comp_preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup_hom C
      hp M t) n st hs ht

/-- **The second page of the cohomological Serre spectral sequence.** For a Serre fibration `p` over
a relative CW complex `C` with base `D`, and for all `n` and `t`,
`E₂^{n,t} ≅ Hⁿ(C, D; Hᵗ(F; R, M))`, the singular cohomology of the pair `(C, D)` with values in the
local system `b ↦ Hᵗ(p⁻¹(b); R, M)` with transport along the paths of the base. -/
def serreCohomologySpectralSequenceSecondPageXIsoDirectCohomology (n : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (ht : st.2 = t) :
    ((serreCohomologySpectralSequence C p R R M).page 2).X st ≅
      (complexBasePair C).directCohomology (serreFiberCohomologyLocalSystemOn C R hp M t) n :=
  serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCochainComplexHomology C hp M t n st hs
      ht ≪≫
    directCellularSingularCohomologyIso C (serreFiberCohomologyLocalSystemOn C R hp M t) n

/-- `TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoDirectCohomology` is the
identification with cellular cohomology, followed by the comparison of cellular and singular
cohomology. -/
lemma serreCohomologySpectralSequenceSecondPageXIsoDirectCohomology_hom (n : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (ht : st.2 = t) :
    (serreCohomologySpectralSequenceSecondPageXIsoDirectCohomology C hp M t n st hs ht).hom =
      (serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCochainComplexHomology C hp M t n
        st hs ht).hom ≫ (directCellularSingularCohomologyIso C
          (serreFiberCohomologyLocalSystemOn C R hp M t) n).hom :=
  (rfl)

end TauCeti.TopCat
