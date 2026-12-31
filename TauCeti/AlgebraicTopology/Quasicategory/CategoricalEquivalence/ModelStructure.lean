/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.LeftHomotopy
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Opposite
public import TauCeti.AlgebraicTopology.SimplicialSet.CoherentIso.Symmetry
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Generators
public import TauCeti.AlgebraicTopology.ModelCategory.Proper
public import TauCeti.AlgebraicTopology.ModelCategory.Quillen.Basic
import TauCeti.CategoryTheory.SmallObject.LocallyPresentable
import TauCeti.CategoryTheory.SmallObject.AccessibleFactorization
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The Joyal model structure

The accessible small object argument supplies the two factorizations used to
detect categorical equivalences. Smith's generating set then supplies a third
factorization, with no fibrancy assumption on the target.
-/

public section

universe u

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory MonoidalClosed

namespace SSet

open modelCategoryQuillen (I)

/-- A small generating family for the Joyal trivial cofibrations. -/
theorem Joyal.small_generators : ∃ J : MorphismProperty SSet.{u}, IsSmall.{u} J ∧
    J.rlp.llp = monomorphisms SSet ⊓ categoricalEquivalences := by
  have := isAccessible_llpRlpFactorizationData_Z.{u} categoricalAnodyneGenerators.{u}
  have := isAccessible_llpRlpFactorizationData_Z.{u} I.{u}
  exact Joyal.exists_generators (llpRlpFactorizationData categoricalAnodyneGenerators.{u})
    (llpRlpFactorizationData I.{u})

instance : HasFunctorialFactorization (monomorphisms SSet.{u} ⊓ categoricalEquivalences)
    isofibrations := by
  obtain ⟨J, _, hJ⟩ := Joyal.small_generators.{u}
  rw [isofibrations, ← hJ, rlp_llp_rlp]
  infer_instance

instance : IsWeakFactorizationSystem (monomorphisms SSet.{u} ⊓ categoricalEquivalences)
    isofibrations where
  rlp := rfl
  llp := llp_isofibrations

/-- The Joyal model structure. Use locally to avoid competing with Kan–Quillen. -/
@[expose, instance_reducible]
def joyalModelCategory : ModelCategory SSet.{u} := by
  letI : CategoryWithWeakEquivalences SSet.{u} := ⟨categoricalEquivalences⟩
  letI : CategoryWithCofibrations SSet.{u} := ⟨monomorphisms _⟩
  letI : CategoryWithFibrations SSet.{u} := ⟨isofibrations⟩
  have : (weakEquivalences SSet.{u}).HasTwoOutOfThreeProperty :=
    inferInstanceAs categoricalEquivalences.{u}.HasTwoOutOfThreeProperty
  have : IsWeakFactorizationSystem (cofibrations SSet.{u}) (trivialFibrations SSet) := by
    change IsWeakFactorizationSystem (monomorphisms _) (isofibrations ⊓ categoricalEquivalences)
    have h : isofibrations.{u} ⊓ categoricalEquivalences = (monomorphisms SSet).rlp := by
      ext X Y p
      exact (rlp_monomorphisms_iff_isofibrations_and_categoricalEquivalences p).symm
    rw [h, rlp_monomorphisms]
    infer_instance
  have : IsWeakFactorizationSystem (trivialCofibrations SSet.{u}) (fibrations SSet) :=
    inferInstanceAs (IsWeakFactorizationSystem
      (monomorphisms SSet.{u} ⊓ categoricalEquivalences) isofibrations)
  exact ModelCategory.mk' _

/-- The three distinguished classes of the Joyal model structure. -/
theorem exists_joyalModelCategory :
    ∃ M : ModelCategory SSet.{u},
      @cofibrations SSet.{u} _ M.categoryWithCofibrations = monomorphisms SSet.{u} ∧
      @weakEquivalences SSet.{u} _ M.categoryWithWeakEquivalences = categoricalEquivalences ∧
      @fibrations SSet.{u} _ M.categoryWithFibrations = isofibrations :=
  ⟨joyalModelCategory, rfl, rfl, rfl⟩

attribute [local instance] joyalModelCategory

/-- Pushout along a Joyal cofibration preserves categorical equivalences. -/
theorem Joyal.isLeftProper : IsLeftProper SSet.{u} := by
  rw [isLeftProper_iff]
  intro A B X Y t l r b sq hl ht
  rw [cofibration_iff] at hl
  rw [weakEquivalence_iff] at ht ⊢
  have : Mono l := hl
  exact categoricalEquivalences_of_isPushout sq.flip ht

/-- Product with any simplicial set is left Quillen for the Joyal model structure. -/
theorem Joyal.isQuillen (K : SSet.{u}) : (ihom.adjunction K).IsQuillen := by
  rw [Adjunction.isQuillen_iff_cofibrations_le_and_fibrations_le]
  refine ⟨?_, fun _ _ _ hp ↦ isofibrations.ihom_map K hp⟩
  intro X Y i hi
  have : Mono i := hi
  change Mono ((tensorLeft K).map i)
  infer_instance

/-- Every simplicial set is Joyal cofibrant. -/
theorem Joyal.isCofibrant (X : SSet.{u}) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff]
  change Mono (initial.to X)
  infer_instance

/-- Joyal fibrancy means that all inner horns admit fillers. -/
theorem Joyal.isFibrant_iff (X : SSet.{u}) : IsFibrant X ↔ Quasicategory X := by
  rw [HomotopicalAlgebra.isFibrant_iff, fibration_iff]
  exact isofibrations_iff_of_isTerminal _ terminalIsTerminal

/-- Taking opposites is a Quillen self-adjunction. -/
theorem Joyal.op_isQuillen : opEquivalence.{u}.toAdjunction.IsQuillen := by
  rw [Adjunction.isQuillen_iff_cofibrations_le_and_fibrations_le]
  refine ⟨?_, fun _ _ _ hp ↦ isofibrations.op hp⟩
  intro X Y i hi
  have : Mono i := hi
  change Mono (opFunctor.map i)
  infer_instance

/-- The Quillen equivalence criterion for opposites holds even without a fibrant target. -/
theorem Joyal.op_homEquiv_iff {X Y : SSet.{u}} (f : X.op ⟶ Y) :
    WeakEquivalence (opEquivalence.toAdjunction.homEquiv X Y f) ↔ WeakEquivalence f := by
  rw [weakEquivalence_iff, weakEquivalence_iff]
  have h := categoricalEquivalences.of_isIso (opEquivalence.unitIso.hom.app X)
  exact (show categoricalEquivalences (opEquivalence.unitIso.hom.app X ≫ opFunctor.map f) ↔
      categoricalEquivalences (opFunctor.map f) from
    ⟨fun he ↦ categoricalEquivalences.of_precomp _ _ h he, fun he ↦ h.comp he⟩).trans
      (categoricalEquivalences_opFunctor_map_iff f)

open CartesianMonoidalCategory Simplicial

/-- The walking isomorphism supplies a cylinder for every simplicial set. -/
@[expose] noncomputable def Joyal.cylinder (X : SSet.{u}) : Cylinder X where
  I := coherentIso ⊗ X
  i₀ := lift (const coherentIso.x₀) (𝟙 X)
  i₁ := lift (const coherentIso.x₁) (𝟙 X)
  π := snd _ _
  weakEquivalence_π := (weakEquivalence_iff _).mpr
    (categoricalEquivalences_of_rlp_monomorphisms (coherentIso.rlp_monomorphisms_snd X))

private lemma cylinder_faces_disjoint (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) (x y : X.obj n) :
    (Joyal.cylinder X).i₀.app n x ≠ (Joyal.cylinder X).i₁.app n y := by
  intro h
  have he := congrArg (fun z ↦ WalkingIso.equivBool
    (((fst coherentIso X).app n z).obj (0 : Fin (n.unop.len + 1)))) h
  change false = true at he
  contradiction

private lemma cylinder_face_cases (X : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (x : (X ⨿ X).obj n) :
    (∃ y, (coprod.inl : X ⟶ X ⨿ X).app n y = x) ∨ (∃ y, (coprod.inr : X ⟶ X ⨿ X).app n y = x) := by
  obtain ⟨⟨j⟩, y, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj n) (coprodIsCoprod X X)) x
  cases j
  · exact .inl ⟨y, rfl⟩
  · exact .inr ⟨y, rfl⟩

/-- The two faces are jointly monic as a coproduct and the projection is a
trivial fibration in the Joyal model structure. -/
theorem Joyal.cylinder_isVeryGood (X : SSet.{u}) : (cylinder X).IsVeryGood where
  fibration_π := (fibration_iff _).mpr
    ((rlp_monomorphisms_iff_isofibrations_and_categoricalEquivalences _).mp
      (coherentIso.rlp_monomorphisms_snd X)).1
  cofibration_i := by
    rw [cofibration_iff]
    change Mono (cylinder X).i
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro x y he
    rcases cylinder_face_cases X n x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases cylinder_face_cases X n y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [← NatTrans.comp_app_apply, Precylinder.inl_i, Precylinder.inr_i] at he
    · exact congrArg _ (congrArg (fun z ↦ (snd coherentIso X).app n z) he)
    · exact (cylinder_faces_disjoint X n x y he).elim
    · exact (cylinder_faces_disjoint X n y x he.symm).elim
    · exact congrArg _ (congrArg (fun z ↦ (snd coherentIso X).app n z) he)

/-- A model structure is determined by the cofibrations and weak equivalences,
since the fibrations lift against precisely their intersection on the left. -/
theorem _root_.HomotopicalAlgebra.ModelCategory.eq_of_cofibrations_weakEquivalences
    {C : Type u} [Category C] (M N : ModelCategory C)
    (hc : @cofibrations C _ M.categoryWithCofibrations =
      @cofibrations C _ N.categoryWithCofibrations)
    (hw : @weakEquivalences C _ M.categoryWithWeakEquivalences =
      @weakEquivalences C _ N.categoryWithWeakEquivalences) : M = N := by
  have hf (P : ModelCategory C) :
      (@cofibrations C _ P.categoryWithCofibrations ⊓
        @weakEquivalences C _ P.categoryWithWeakEquivalences).rlp =
          @fibrations C _ P.categoryWithFibrations := by
    let model := P
    exact trivialCofibrations_rlp C
  have h := hf M
  rw [hc, hw, hf N] at h
  obtain ⟨⟨f⟩, ⟨c⟩, ⟨w⟩, _⟩ := M
  obtain ⟨⟨f'⟩, ⟨c'⟩, ⟨w'⟩, _⟩ := N
  change c = c' at hc
  change w = w' at hw
  change f' = f at h
  subst c' w' f'
  rfl

/-- The two prescribed classes determine the Joyal model structure uniquely. -/
theorem eq_joyalModelCategory (M : ModelCategory SSet.{u})
    (hc : @cofibrations SSet.{u} _ M.categoryWithCofibrations = monomorphisms SSet)
    (hw : @weakEquivalences SSet.{u} _ M.categoryWithWeakEquivalences = categoricalEquivalences) :
    M = joyalModelCategory :=
  ModelCategory.eq_of_cofibrations_weakEquivalences _ _ hc hw

/-- Both Joyal weak factorization systems have functorial factorizations. -/
theorem Joyal.functorialFactorizations :
    HasFunctorialFactorization (cofibrations SSet.{u}) (trivialFibrations SSet) ∧
    HasFunctorialFactorization (trivialCofibrations SSet.{u}) (fibrations SSet) := by
  refine ⟨?_, inferInstanceAs (HasFunctorialFactorization
    (monomorphisms SSet.{u} ⊓ categoricalEquivalences) isofibrations)⟩
  rw [← cofibrations_rlp]
  change HasFunctorialFactorization (monomorphisms SSet) (monomorphisms SSet).rlp
  rw [rlp_monomorphisms, ← modelCategoryQuillen.llp_rlp_I]
  infer_instance

/-- A J-homotopy is exactly a left homotopy using the walking isomorphism cylinder. -/
theorem jHomotopic_iff_leftHomotopy {X Y : SSet.{u}} (f g : X ⟶ Y) :
    JHomotopic f g ↔ Nonempty ((Joyal.cylinder X).LeftHomotopy f g) := by
  simp only [JHomotopic, Equiv.eq_symm_apply, ihomObj₀Equiv_app]
  constructor
  · rintro ⟨h, hf, hg⟩
    refine ⟨⟨(β_ _ _).hom ≫ uncurry h, ?_, ?_⟩⟩
    · simpa only [Joyal.cylinder, lift_braiding_hom_assoc] using hf
    · simpa only [Joyal.cylinder, lift_braiding_hom_assoc] using hg
  · rintro ⟨⟨h, hf, hg⟩⟩
    change coherentIso ⊗ X ⟶ Y at h
    refine ⟨curry ((β_ _ _).hom ≫ h), ?_, ?_⟩
    · rw [uncurry_curry, lift_braiding_hom_assoc]
      exact hf
    · rw [uncurry_curry, lift_braiding_hom_assoc]
      exact hg

end SSet
