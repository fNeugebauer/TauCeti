/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.PUnit
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Strict.Isofibration

/-!
# Strict pullbacks and pseudopullbacks of points of a codiscrete category

The comparison functor `StrictCategoricalPullback.toCategoricalPullback F G` from the strict
pullback to the categorical pullback (or pseudopullback) `F ⊡ G` is an equivalence as soon as `F`
or `G` is an isofibration. This file shows, on the simplest example, that this hypothesis cannot be
dropped, and that it is not necessary either.

The example is the codiscrete category `Codiscrete A` on a type `A`, in which any two objects are
uniquely isomorphic. For `A = Bool` it is the groupoid with two isomorphic objects and no
non-identity automorphisms. The functors considered are the inclusions
`Functor.fromPUnit (Codiscrete.mk x)` of its objects, for `x : A`.

For different objects the strict pullback of the inclusions is empty, whereas their pseudopullback
is equivalent to the terminal category, so the comparison functor is not an equivalence. For twice
the same object the comparison functor is an equivalence.

If `A` has at least two elements, none of these inclusions is an isofibration: otherwise, by the
theorem recalled above, the comparison functor for this inclusion and the inclusion of a different
object would be an equivalence. So the case of different objects shows that the hypothesis cannot be
dropped, and the case of equal objects shows that it is not necessary.

## Main declarations

* `TauCeti.nonempty_categoricalPullback_fromPUnit_codiscreteMk_equiv_punit`: the pseudopullback of
  the inclusions of two objects is equivalent to the terminal category.
* `TauCeti.StrictCategoricalPullback.isEmpty_fromPUnit`: the strict pullback of the inclusions of
  two different objects of any category is empty.
* `StrictCategoricalPullback.isEquivalence_toCategoricalPullback_fromPUnit_codiscreteMk_iff`, in
  the namespace `TauCeti`: the comparison functor for the inclusions of two objects is an
  equivalence if and only if the objects are equal.

## References

* A. Joyal and R. Street, *Pullbacks equivalent to pseudopullbacks*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **34** (1993), no. 2, 153–156.
-/

public section

namespace TauCeti

open CategoryTheory Limits
open CategoryTheory.Functor (fromPUnit)
open scoped CategoricalPullback

universe w₁ w₂ w₃

variable {A : Type*}

/-- The categorical pullback of the inclusions of two objects of a codiscrete category is
equivalent to the terminal category. -/
theorem nonempty_categoricalPullback_fromPUnit_codiscreteMk_equiv_punit (x y : A) :
    Nonempty ((fromPUnit.{w₁} (Codiscrete.mk x)) ⊡ (fromPUnit.{w₂} (Codiscrete.mk y)) ≌
      Discrete PUnit.{w₃ + 1}) :=
  (equiv_punit_iff_unique _).mpr ⟨⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, Codiscrete.iso _ _⟩, fun _ _ ↦ ⟨{
    default := ⟨eqToHom (Subsingleton.elim _ _), eqToHom (Subsingleton.elim _ _),
      Subsingleton.elim _ _⟩
    uniq _ := CategoricalPullback.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }⟩⟩

namespace StrictCategoricalPullback

/-- The strict pullback of the inclusions of two different objects of a category is empty. -/
theorem isEmpty_fromPUnit {B : Type*} [Category* B] {x y : B} (h : x ≠ y) :
    IsEmpty (StrictCategoricalPullback (fromPUnit.{w₁} x) (fromPUnit.{w₂} y)) :=
  ⟨fun X ↦ h (by simpa using X.eq)⟩

/-- The comparison functor from the strict pullback to the categorical pullback of the inclusions
of two objects of a codiscrete category is an equivalence if and only if the two objects are equal.
Together with `StrictCategoricalPullback.isEquivalence_toCategoricalPullback_of_isIsofibration_left`
this shows that the inclusion of an object of a codiscrete category with at least two objects is not
an isofibration, although the comparison functor for twice this inclusion is an equivalence. -/
theorem isEquivalence_toCategoricalPullback_fromPUnit_codiscreteMk_iff {x y : A} :
    (toCategoricalPullback (fromPUnit.{w₁} (Codiscrete.mk x))
      (fromPUnit.{w₂} (Codiscrete.mk y))).IsEquivalence ↔ x = y := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · by_contra h
    have hxy : Codiscrete.mk x ≠ Codiscrete.mk y := by simpa using h
    exact (isEmpty_fromPUnit hxy).false
      ((toCategoricalPullback _ _).objPreimage ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, Codiscrete.iso _ _⟩)
  · rintro rfl
    have : (toCategoricalPullback (fromPUnit.{w₁} (Codiscrete.mk x))
        (fromPUnit.{w₂} (Codiscrete.mk x))).EssSurj :=
      ⟨fun z ↦ ⟨⟨z.fst, z.snd, rfl⟩, ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)
        (Subsingleton.elim _ _)⟩⟩⟩
    exact { }

end StrictCategoricalPullback

end TauCeti
