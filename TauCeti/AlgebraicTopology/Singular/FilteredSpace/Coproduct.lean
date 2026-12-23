/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Colimit
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# The spectral sequence of a disjoint union of filtered spaces

Let `Y` be a space filtered by an increasing family `X : ℤ → Set Y`, and let `g i : Z i ⟶ Y` be
maps from filtered spaces `(Z i, W i)` that carry `W i q` into `X q`. If every stage `X q` is the
disjoint union of the stages `W i q`, that is, if the restrictions of the `g i` assemble into a
homeomorphism `Σ i, W i q ≃ₜ X q`, then every pair `(X b, X a)` of stages is the coproduct of the
pairs `(W i b, W i a)` (`TauCeti.isColimitCofanFilteredSpaceStepMap`), and the spectral sequence of
the filtration of `Y` is the coproduct of the spectral sequences of the filtrations of the `Z i`
(`TauCeti.isColimitCofanFilteredSpaceSpectralSequence`): by additivity of relative singular homology
it is so on the first page, and the first page detects coproducts of spectral sequences.

The hypothesis is on the stages only: it does not ask the spaces `Z i` to decompose `Y`. When they
do, so that `Σ i, Z i ≃ₜ Y`, and `W i q` is the preimage of `X q`, it holds by
`IsHomeomorph.sigma_restrict`. No fibration, no cell structure and no finiteness of the filtration
is involved.

## Main results

* `TauCeti.isColimitCofanFilteredSpaceStepMap`: the pairs of stages of a filtered space that is a
  disjoint union are coproducts of the pairs of stages of the summands.
* `TauCeti.isColimitCofanFilteredSpaceSpectralSequence`: the spectral sequence of a filtered space
  that is a disjoint union is the coproduct of the spectral sequences of the summands.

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

/-- **The pairs of stages of a disjoint union of filtered spaces.** Let `g i : Z i ⟶ Y` be maps of
filtered spaces and `a ≤ b`. If the stage `X b` is the disjoint union of the stages `W i b`, and
every point of `X a` comes from some `W i a`, then the maps of pairs `(W i b, W i a) ⟶ (X b, X a)`
induced by the `g i` exhibit `(X b, X a)` as the coproduct of the pairs `(W i b, W i a)`. -/
def isColimitCofanFilteredSpaceStepMap {a b : ℤ} (hab : a ≤ b)
    (ha : ∀ y ∈ X a, ∃ i, ∃ x ∈ W i a, g i x = y)
    (hb : IsHomeomorph fun x : Σ i, W i b ↦ (hg x.1 b).restrict (g x.1) (W x.1 b) (X b) x.2) :
    IsColimit (Cofan.mk (TopPair.ofInclusion (hX hab))
      fun i ↦ filteredSpaceStepMap (hW i) hX (g i) (hg i) hab) :=
  TopPair.isColimitCofanOfIsHomeomorph _
    ((funext fun x ↦ Subtype.ext (filteredSpaceStepMap_fst_apply _ hX _ _ hab x.2).symm :
      (fun x : Σ i, W i b ↦ (hg x.1 b).restrict (g x.1) (W x.1 b) (X b) x.2) = _) ▸ hb)
    fun y ↦ by
      obtain ⟨i, x, hx, hxy⟩ := ha y.val y.property
      exact ⟨i, ⟨x, hx⟩, Subtype.ext <|
        (filteredSpaceStepMap_fst_apply (hW i) hX _ (hg i) hab _).trans hxy⟩

variable
  (h : ∀ q, IsHomeomorph fun x : Σ i, W i q ↦ (hg x.1 q).restrict (g x.1) (W x.1 q) (X q) x.2)
  {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{w} A]
  [HasExactColimitsOfShape (Discrete ι) A] (R : A)

include h in
/-- The first page of the spectral sequence of a disjoint union of filtered spaces is the coproduct
of the first pages of the summands. -/
private def isColimitCofanPageTwoX (pq : ℤ × ℤ) :
    IsColimit (Cofan.mk (((filteredSpaceSpectralSequence R hX).page 2).X pq) fun i ↦
      ((filteredSpaceSpectralSequenceMap R (hW i) hX (g i) (hg i)).hom 2 le_rfl).f pq) := by
  by_cases hpos : 0 < pq.1 + pq.2
  · -- In positive total degree the first pages vanish.
    exact IsColimit.ofIsZero _ (Functor.isZero _ fun _ ↦
      isZero_filteredSpaceSpectralSequence_page_two_X R _ pq hpos)
      (isZero_filteredSpaceSpectralSequence_page_two_X R _ pq hpos)
  have hn : pq.1 + pq.2 = -((-(pq.1 + pq.2)).toNat : ℕ) := by lia
  exact (Cofan.isColimitOfEquiv _
    (TopPair.isColimitCofanSingularHomologyOfIsColimit A R _
      (isColimitCofanFilteredSpaceStepMap hX hW g hg (Int.le_add_one le_rfl) (fun y hy ↦
        have ⟨x, hx⟩ := (h _).surjective ⟨y, hy⟩
        ⟨x.1, x.2.val, x.2.property, congrArg Subtype.val hx⟩) (h _)))
    (Equiv.refl ι) fun i ↦ filteredSpaceSpectralSequenceFirstPageXIso R (hW i) pq pq.2 (pq.2 + 1)
      rfl rfl _ rfl _ hn).ofIsoColimit
    (Cofan.ext (filteredSpaceSpectralSequenceFirstPageXIso R hX pq pq.2 (pq.2 + 1) rfl rfl _ rfl _
      hn).symm fun i ↦ by
        rw [Iso.symm_hom, Iso.comp_inv_eq]
        exact (filteredSpaceSpectralSequenceFirstPageXIso_hom_naturality R (hW i) hX (g i) (hg i)
          pq pq.2 (pq.2 + 1) rfl rfl _ rfl _ hn).symm)

include h in
/-- **The spectral sequence of a disjoint union of filtered spaces is the coproduct of the spectral
sequences of the summands.** Let `g i : Z i ⟶ Y` be maps of filtered spaces such that every stage
`X q` of the filtration of `Y` is the disjoint union of the stages `W i q` of the filtrations of the
`Z i`. If coproducts indexed by `ι` are exact in the category of coefficients, the morphisms induced
by the `g i` exhibit the spectral sequence of the filtration of `Y` as the coproduct of the spectral
sequences of the filtrations of the `Z i`. -/
def isColimitCofanFilteredSpaceSpectralSequence :
    IsColimit (Cofan.mk (filteredSpaceSpectralSequence R hX) fun i ↦
      filteredSpaceSpectralSequenceMap R (hW i) hX (g i) (hg i)) :=
  SpectralSequence.isColimitCofanMkOfPageX _ (isColimitCofanPageTwoX hX hW g hg h R)

end TauCeti
