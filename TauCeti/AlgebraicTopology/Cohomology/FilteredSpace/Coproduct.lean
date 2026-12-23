/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Limit
public import TauCeti.AlgebraicTopology.Cohomology.Additivity.Relative
public import TauCeti.AlgebraicTopology.Cohomology.FilteredSpace
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Coproduct
public import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# The cohomology spectral sequence of a disjoint union of filtered spaces

Let `Y` be a space filtered by an increasing family `X : ℤ → Set Y`, and let `g i : Z i ⟶ Y` be
maps from filtered spaces `(Z i, W i)` such that every stage `X q` is the disjoint union of the
stages `W i q`. Then the cohomology spectral sequence of the filtration of `Y` is the product of the
cohomology spectral sequences of the filtrations of the `Z i`
(`TauCeti.isLimitFanFilteredSpaceCohomologySpectralSequence`): relative singular cohomology carries
the coproduct of pairs of stages `TauCeti.isColimitCofanFilteredSpaceStepMap` to a product, which
splits the first page, and the first page detects products of spectral sequences. This is the
cohomological counterpart of `TauCeti.isColimitCofanFilteredSpaceSpectralSequence`. No exactness of
coproducts of coefficients is needed, since products of modules are exact.

## References

* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter I, Section 3
  (additivity).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2, the spectral sequence of a filtered complex.
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace TauCeti

variable {ι : Type w} {Y : TopCat.{w}} {Z : ι → TopCat.{w}} {X : ℤ → Set Y}
  {W : ∀ i, ℤ → Set (Z i)} (hX : Monotone X) (hW : ∀ i, Monotone (W i)) (g : ∀ i, Z i ⟶ Y)
  (hg : ∀ i q, MapsTo (g i) (W i q) (X q))
  (h : ∀ q, IsHomeomorph fun x : Σ i, W i q ↦ (hg x.1 q).restrict (g x.1) (W x.1 q) (X q) x.2)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [Small.{v} ι] (R : C) (k : Type*)
  [Ring k] [Linear k C] (M : C)

include h in
/-- The first page of the cohomology spectral sequence of a disjoint union of filtered spaces is the
product of the first pages of the summands. -/
private def isLimitFanPageOneX (p q : ℤ) :
    IsLimit (Fan.mk (((filteredSpaceCohomologySpectralSequence R k M hX).page 1).X (p, q)) fun i ↦
      ((filteredSpaceCohomologySpectralSequenceMap R k M (g i) (hg i) (hW i) hX).hom 1 le_rfl).f
        (p, q)) := by
  by_cases hneg : p + q < 0
  · -- In negative total degree the first pages vanish.
    exact IsLimit.ofIsZero _ (Functor.isZero _ fun _ ↦
      isZero_filteredSpaceCohomologySpectralSequence_page_one_X R k M _ p q hneg)
      (isZero_filteredSpaceCohomologySpectralSequence_page_one_X R k M _ p q hneg)
  have hn : p + q = ((p + q).toNat : ℕ) := by lia
  exact (Fan.isLimitOfEquiv _
    (TopPair.isLimitFanSingularCohomologyOfIsColimit C R k M
      (isColimitCofanFilteredSpaceStepMap hX hW g hg (by lia : p - 1 ≤ p) (fun y hy ↦
        have ⟨x, hx⟩ := (h _).surjective ⟨y, hy⟩
        ⟨x.1, x.2.val, x.2.property, congrArg Subtype.val hx⟩) (h _)) _)
    (Equiv.refl ι) fun i ↦ filteredSpaceCohomologySpectralSequenceFirstPageXIso R k M (hW i) p q
      (p - 1) p rfl rfl _ hn).ofIsoLimit
    (Fan.ext (filteredSpaceCohomologySpectralSequenceFirstPageXIso R k M hX p q (p - 1) p rfl rfl _
      hn).symm fun i ↦ by
        have e := filteredSpaceCohomologySpectralSequenceFirstPageXIso_hom_naturality R k M (g i)
          (hg i) (hW i) hX p q (p - 1) p rfl rfl _ hn
        rw [Iso.symm_hom, Iso.eq_inv_comp]
        exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 e.symm))

include h in
/-- **The cohomology spectral sequence of a disjoint union of filtered spaces is the product of the
cohomology spectral sequences of the summands.** Let `g i : Z i ⟶ Y` be maps of filtered spaces such
that every stage `X q` of the filtration of `Y` is the disjoint union of the stages `W i q` of the
filtrations of the `Z i`. Then the morphisms induced by the `g i` exhibit the cohomology spectral
sequence of the filtration of `Y` as the product of the cohomology spectral sequences of the
filtrations of the `Z i`. -/
def isLimitFanFilteredSpaceCohomologySpectralSequence :
    IsLimit (Fan.mk (filteredSpaceCohomologySpectralSequence R k M hX) fun i ↦
      filteredSpaceCohomologySpectralSequenceMap R k M (g i) (hg i) (hW i) hX) :=
  have : HasLimitsOfShape (Discrete ι) (ModuleCat.{v} k) := ModuleCat.hasLimitsOfShape
  SpectralSequence.isLimitFanMkOfPageX _ fun ⟨p, q⟩ ↦ isLimitFanPageOneX hX hW g hg h R k M p q

end TauCeti
