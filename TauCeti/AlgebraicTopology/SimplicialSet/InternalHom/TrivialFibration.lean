/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.Fiber

/-!
# Base change and contractibility of coherent lifts

A diagram in a new base lifts to the pullback precisely by lifting its composite
to the original total space. This identifies the simplicial sets of lifts, compatibly
with restriction and iterated base change. Taking the identity diagram identifies
coherent sections after base change with lifts of the base change map.

For a trivial fibration, the space of lifts of any diagram is a weakly contractible
Kan complex. In particular its coherent sections admit a contraction.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Simplicial

universe u

namespace SSet

variable {X S K : SSet.{u}}

namespace ihomOver

variable {X' S' : SSet.{u}} {p : X ⟶ S} {q : X' ⟶ S'} {t : X' ⟶ X} {b : S' ⟶ S}
  {d : K ⟶ S'} {f : K ⟶ S}

/-- A lift through a pullback is the same as a lift of the composite diagram.
Use `Category.id_comp b` for the comparison of coherent sections with lifts of `b`. -/
noncomputable def isoOfIsPullback (sq : IsPullback t q p b) (w : d ≫ b = f) :
    (ihomOver q d : SSet) ≅ (ihomOver p f : SSet) where
  hom := Subcomplex.lift ((ihomOver q d).ι ≫ (ihom K).map t) (by
    have h := (range_le_ihomOver_iff (p := q) (f := d) (ihomOver q d).ι).1 (by simp)
    rw [range_le_ihomOver_iff, uncurry_natural_right, Category.assoc, sq.w,
      ← Category.assoc, h, Category.assoc, w])
  inv := homEquiv.symm
    ⟨sq.lift (homEquiv (𝟙 (ihomOver p f : SSet))).val (fst K _ ≫ d)
      (by rw [(homEquiv _).property, Category.assoc, w]), sq.lift_snd _ _ _⟩
  hom_inv_id := by
    apply homEquiv.injective
    apply Subtype.ext
    apply sq.hom_ext
    · rw [homEquiv_comp_coe, Equiv.apply_symm_apply]
      dsimp only
      rw [Category.assoc, sq.lift_fst, ← homEquiv_comp_coe, Category.comp_id,
        homEquiv_apply_coe, Subcomplex.lift_ι, uncurry_natural_right,
        homEquiv_apply_coe, Category.id_comp]
    · rw [(homEquiv _).property, (homEquiv _).property]
  inv_hom_id := by
    rw [← cancel_mono (ihomOver p f).ι, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc, homEquiv_symm_apply_ι, ← curry_natural_right, sq.lift_fst,
      homEquiv_apply_coe, curry_uncurry]

/-- On underlying diagrams the comparison postcomposes with the map of total spaces. -/
@[reassoc (attr := simp)]
lemma isoOfIsPullback_hom_ι (sq : IsPullback t q p b) (w : d ≫ b = f) :
    (isoOfIsPullback sq w).hom ≫ (ihomOver p f).ι = (ihomOver q d).ι ≫ (ihom K).map t := by
  simp only [isoOfIsPullback, Subcomplex.lift_ι]

/-- The comparison commutes with restriction of the diagram. -/
@[reassoc]
lemma isoOfIsPullback_hom_pre {L : SSet.{u}} (sq : IsPullback t q p b) (w : d ≫ b = f)
    (i : L ⟶ K) :
    (isoOfIsPullback sq w).hom ≫ pre i =
      pre i ≫ (isoOfIsPullback sq (d := i ≫ d) (f := i ≫ f) (by rw [Category.assoc, w])).hom := by
  rw [← cancel_mono (ihomOver p (i ≫ f)).ι, Category.assoc, pre_ι,
    isoOfIsPullback_hom_ι_assoc, Category.assoc, isoOfIsPullback_hom_ι, pre_ι_assoc,
    (MonoidalClosed.pre i).naturality t]

/-- Base change along an identity gives the identity comparison. -/
@[simp]
lemma isoOfIsPullback_id (p : X ⟶ S) (f : K ⟶ S) :
    isoOfIsPullback (IsPullback.id_horiz p) (Category.comp_id f) =
      Iso.refl (ihomOver p f : SSet) := by
  apply Iso.ext
  rw [← cancel_mono (ihomOver p f).ι]
  simp

/-- Comparison along a composite agrees with the successive comparisons. -/
lemma isoOfIsPullback_paste_horiz {X'' S'' : SSet.{u}} {q' : X'' ⟶ S''} {t' : X'' ⟶ X'}
    {b' : S'' ⟶ S'} {d' : K ⟶ S''} (sq' : IsPullback t' q' q b') (sq : IsPullback t q p b)
    (w' : d' ≫ b' = d) (w : d ≫ b = f) :
    isoOfIsPullback (sq'.paste_horiz sq) (d := d') (f := f) (by rw [← Category.assoc, w', w]) =
      isoOfIsPullback sq' w' ≪≫ isoOfIsPullback sq w := by
  apply Iso.ext
  rw [← cancel_mono (ihomOver p f).ι]
  simp

end ihomOver

/-- All coherent lifts of a prescribed diagram along a trivial fibration form a
weakly contractible Kan complex. -/
theorem kanComplex_and_isWeaklyContractible_ihomOver_of_rlp (p : X ⟶ S)
    (hp : (monomorphisms SSet.{u}).rlp p) (d : K ⟶ S) :
    KanComplex (ihomOver p d : SSet) ∧ IsWeaklyContractible (ihomOver p d : SSet) := by
  apply (rlp_monomorphisms_iff_kanComplex_and_isWeaklyContractible_of_isTerminal
    stdSimplex.isTerminalObj₀ (stdSimplex.isTerminalObj₀.from _)).mp
  intro A B i hi
  have : Mono i := hi
  have : Mono (K ◁ i) := inferInstanceAs (Mono ((tensorLeft K).map i))
  have := hp (K ◁ i) (monomorphisms.infer_property _)
  refine ⟨fun {a b} _ ↦ ?_⟩
  have sq : CommSq (ihomOver.homEquiv a).val (K ◁ i) p (fst K B ≫ d) :=
    ⟨by rw [(ihomOver.homEquiv a).property, whiskerLeft_fst_assoc]⟩
  refine ⟨⟨{ l := ihomOver.homEquiv.symm ⟨sq.lift, sq.fac_right⟩,
              fac_left := ihomOver.homEquiv.injective (Subtype.ext ?_),
              fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩
  rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply, sq.fac_left]

/-- A trivial fibration has a coherent section and a contraction to that section. -/
theorem exists_homotopy_const_coherentSections_of_rlp (p : X ⟶ S)
    (hp : (monomorphisms SSet.{u}).rlp p) :
    ∃ v : (coherentSections p : SSet) _⦋0⦌,
      Nonempty (SSet.Homotopy (SSet.const v) (𝟙 (coherentSections p : SSet))) := by
  obtain ⟨hkan, hweak⟩ := kanComplex_and_isWeaklyContractible_ihomOver_of_rlp p hp (𝟙 S)
  exact IsWeaklyContractible.exists_homotopy_const (𝟙 (coherentSections p : SSet))

end SSet
