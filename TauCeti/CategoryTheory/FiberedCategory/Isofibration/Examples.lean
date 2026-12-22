/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.PUnit
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration.Basic

/-!
# Standard examples of isofibrations

This file collects the standard examples of isofibrations: isomorphisms of categories, the
projections from inserters and from categorical pullbacks, and the forgetful functors from
categories of algebras and coalgebras. The inclusions of replete full subcategories are treated in
`TauCeti.CategoryTheory.FiberedCategory.Isofibration.Basic`, and the forgetful functor from groups
to types (`GrpCat.isIsofibration_forget`) in `TauCeti.Algebra.Category.Grp.Isofibration`.

These isofibrations are collected because strict pullbacks of categories along an isofibration agree
with pseudopullbacks up to equivalence (Joyal–Street).

The isofibrations in this file are of two kinds.

* **Isomorphisms of categories.** A full functor that reflects isomorphisms and is surjective on
  objects is an isofibration (`CategoryTheory.Functor.IsIsofibration.of_obj_surjective`). Every
  isomorphism of categories is such a functor.
* **Categories of objects with structure.** An object of an inserter, or of a category of algebras
  or coalgebras, is an object of a base category together with a structure morphism. An object of
  the categorical pullback of `F : A ⥤ B` and `G : C ⥤ B` with first component `a` is given by an
  object `c` of `C` and an isomorphism `F.obj a ≅ G.obj c`, and symmetrically for a given second
  component. In each case these data can be transported along an isomorphism of the underlying
  objects, so the functor forgetting them is an isofibration.

The file also records functors that are not isofibrations: the inclusion of a single object `X` that
is isomorphic to some other object. An isomorphism from another object to `X` has no lift, because
its domain is not in the strict image.

## Main results

* `CategoryTheory.Functor.IsIsofibration.of_isIso`: isomorphisms of categories are isofibrations.
* `CategoryTheory.Inserter.isIsofibration_proj`: the projection from an inserter.
* `CategoryTheory.Limits.CategoricalPullback.isIsofibration_π₁` and
  `CategoryTheory.Limits.CategoricalPullback.isIsofibration_π₂`: the projections from a categorical
  pullback, for arbitrary functors `F` and `G`.
* `CategoryTheory.Endofunctor.Algebra.isIsofibration_forget`,
  `CategoryTheory.Endofunctor.Coalgebra.isIsofibration_forget`,
  `CategoryTheory.Monad.isIsofibration_forget` and
  `CategoryTheory.Comonad.isIsofibration_forget`: the forgetful functors from algebras and
  coalgebras.
* `CategoryTheory.Functor.not_isIsofibration_fromPUnit_of_iso_of_ne`: the inclusion of one object
  is not an isofibration if that object is isomorphic to a different one.
* `CategoryTheory.Functor.not_isIsofibration_fromPUnit_codiscreteMk`: the inclusion of one object
  into the codiscrete category on a nontrivial type `A` is not an isofibration. For `A = Bool` this
  category is the groupoid with two uniquely isomorphic objects.

## References

* A. Joyal and R. Street, *Pullbacks equivalent to pseudopullbacks*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **34** (1993), no. 2, 153–156.
-/

public section

namespace CategoryTheory

/-! ### Isomorphisms of categories -/

/-- An isomorphism of categories is an isofibration. In particular both `e.functor` and
`e.inverse` are isofibrations for `e : IsoCat 𝒳 𝒮`. -/
instance Functor.IsIsofibration.of_isIso {𝒮 𝒳 : Type*} [Category* 𝒮] [Category* 𝒳] (p : 𝒳 ⥤ 𝒮)
    [p.IsIso] : p.IsIsofibration :=
  of_obj_surjective p p.bijective_obj.surjective

/-! ### Inserters and categorical pullbacks

The structure morphism of an object of an inserter, and the structure isomorphism of an object of a
categorical pullback, are transported along an isomorphism of underlying objects. -/

-- The projections below send the isomorphism built by `mkIso` from `e` to `e` by definition. This
-- is the final `rfl` in each instance: the lift of `e` is mapped to `e`. The ascription on `e`
-- states its type with the object map of the projection unfolded; otherwise the automation proving
-- the compatibility condition of `mkIso` can fail to cancel `e` with its inverse.

/-- The projection `Inserter F G ⥤ C` is an isofibration. -/
instance Inserter.isIsofibration_proj {C D : Type*} [Category* C] [Category* D] (F G : C ⥤ D) :
    (proj F G).IsIsofibration where
  exists_iso_lift' {a R} (e : R ≅ a.obj) :=
    ⟨⟨F.map e.hom ≫ a.hom ≫ G.map e.inv⟩, mkIso e (by simp [← G.map_comp]),
      Functor.isHomLift_iff_map_eq.mpr rfl⟩

namespace Limits.CategoricalPullback

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] (F : A ⥤ B) (G : C ⥤ B)

/-- The first projection from a categorical pullback is an isofibration. -/
instance isIsofibration_π₁ : (π₁ F G).IsIsofibration where
  exists_iso_lift' {a R} (e : R ≅ a.fst) :=
    ⟨⟨R, a.snd, F.mapIso e ≪≫ a.iso⟩, mkIso e (Iso.refl _),
      Functor.isHomLift_iff_map_eq.mpr rfl⟩

/-- The second projection from a categorical pullback is an isofibration. -/
instance isIsofibration_π₂ : (π₂ F G).IsIsofibration where
  exists_iso_lift' {a R} (e : R ≅ a.snd) :=
    ⟨⟨a.fst, R, a.iso ≪≫ G.mapIso e.symm⟩, mkIso (Iso.refl _) e (by simp [← G.map_comp]),
      Functor.isHomLift_iff_map_eq.mpr rfl⟩

end Limits.CategoricalPullback

/-! ### Algebras and coalgebras

The structure morphism of an algebra or coalgebra is transported along an isomorphism of underlying
objects. -/

section Algebras

variable {C : Type*} [Category* C]

-- The forgetful functors below send the isomorphism built by `isoMk` from `e` to `e` by definition.
-- This is the final `rfl` in each instance: the lift of `e` is mapped to `e`. The ascription on `e`
-- states its type with the object map of the forgetful functor unfolded; otherwise the automation
-- proving the compatibility condition of `isoMk` can fail to cancel `e` with its inverse.

/-- The forgetful functor from the algebras of an endofunctor is an isofibration. -/
instance Endofunctor.Algebra.isIsofibration_forget (F : C ⥤ C) : (forget F).IsIsofibration where
  exists_iso_lift' {a R} (e : R ≅ a.a) :=
    ⟨⟨R, F.map e.hom ≫ a.str ≫ e.inv⟩, isoMk e,
      Functor.isHomLift_iff_map_eq.mpr rfl⟩

/-- The forgetful functor from the coalgebras of an endofunctor is an isofibration. -/
instance Endofunctor.Coalgebra.isIsofibration_forget (F : C ⥤ C) :
    (forget F).IsIsofibration where
  exists_iso_lift' {a R} (e : R ≅ a.V) :=
    ⟨⟨R, e.hom ≫ a.str ≫ F.map e.inv⟩, isoMk e (by simp [← F.map_comp]),
      Functor.isHomLift_iff_map_eq.mpr rfl⟩

/-- The forgetful functor from the Eilenberg–Moore algebras of a monad is an isofibration. -/
instance Monad.isIsofibration_forget (T : Monad C) : T.forget.IsIsofibration where
  exists_iso_lift' {a R} (e : R ≅ a.A) :=
    ⟨{ A := R
       a := T.map e.hom ≫ a.a ≫ e.inv
       unit := by simp [← T.η.naturality_assoc, a.unit_assoc]
       assoc := by simp [← T.μ.naturality_assoc, a.assoc_assoc] }, Algebra.isoMk e,
      Functor.isHomLift_iff_map_eq.mpr rfl⟩

/-- The forgetful functor from the Eilenberg–Moore coalgebras of a comonad is an isofibration. -/
instance Comonad.isIsofibration_forget (T : Comonad C) : T.forget.IsIsofibration where
  exists_iso_lift' {a R} (e : R ≅ a.A) :=
    ⟨{ A := R
       a := e.hom ≫ a.a ≫ T.map e.inv
       counit := by simp [a.counit_assoc]
       coassoc := by simp [a.coassoc_assoc] },
      Coalgebra.isoMk e (by simp [← T.map_comp]),
      Functor.isHomLift_iff_map_eq.mpr rfl⟩

end Algebras

/-! ### Functors that are not isofibrations -/

/-- The inclusion of an object `X` that is isomorphic to a different object `Y` is not an
isofibration: `Y` is not in the strict image. -/
theorem Functor.not_isIsofibration_fromPUnit_of_iso_of_ne {D : Type*} [Category* D] {X Y : D}
    (e : Y ≅ X) (h : Y ≠ X) : ¬ (Functor.fromPUnit X).IsIsofibration := by
  intro _
  obtain ⟨_, φ, _⟩ := IsIsofibration.exists_iso_lift (Functor.fromPUnit X) (a := ⟨⟨⟩⟩) rfl e
  exact h (by simpa using (IsHomLift.domain_eq (Functor.fromPUnit X) e.hom φ.hom).symm)

/-- The inclusion of one object into the codiscrete category on a nontrivial type `A` is not an
isofibration: any other object is isomorphic to the included one but is not in the strict image.
For `A = Bool` the codiscrete category is the groupoid with two uniquely isomorphic objects. -/
theorem Functor.not_isIsofibration_fromPUnit_codiscreteMk {A : Type*} [Nontrivial A] (x : A) :
    ¬ (Functor.fromPUnit (Codiscrete.mk x)).IsIsofibration := by
  obtain ⟨y, hy⟩ := exists_ne x
  exact not_isIsofibration_fromPUnit_of_iso_of_ne (Codiscrete.iso ⟨y⟩ ⟨x⟩) (by simpa using hy)

end CategoryTheory
