/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Strict

/-!
# Strict pullbacks of categories along isofibrations

Let `F : A ⥤ B` and `G : C ⥤ B` be functors. An object of the categorical pullback (or
pseudopullback) `F ⊡ G` is a triple `(a, c, θ : F a ≅ G c)`, whereas an object of the strict
pullback `StrictCategoricalPullback F G` is a pair `(a, c)` with `F a = G c`. Sending `(a, c)` to
`(a, c, 𝟙)` defines a comparison functor
`StrictCategoricalPullback.toCategoricalPullback F G : StrictCategoricalPullback F G ⥤ F ⊡ G`. It is
always fully faithful, and it commutes with the projections to `A` and `C`.

By a theorem of Joyal and Street the comparison functor is an equivalence as soon as one of `F` and
`G` is an isofibration: lifting `θ` through that functor replaces `(a, c, θ)` by an isomorphic
object whose structural isomorphism is an identity. Some hypothesis is needed: for the inclusions
of the two objects of the groupoid with two uniquely isomorphic objects, the strict pullback is
empty whereas the pseudopullback has one object.

The same lifting argument shows that isofibrations are stable under strict base change.

## Main declarations

* `TauCeti.StrictCategoricalPullback.toCategoricalPullback`: the comparison functor from the strict
  pullback to the categorical pullback. It is fully faithful
  (`StrictCategoricalPullback.full_toCategoricalPullback`,
  `StrictCategoricalPullback.faithful_toCategoricalPullback`) and compatible with the projections
  (`StrictCategoricalPullback.toCategoricalPullback_comp_π₁`,
  `StrictCategoricalPullback.toCategoricalPullback_comp_π₂`).
* `StrictCategoricalPullback.isEquivalence_toCategoricalPullback_of_isIsofibration_right`,
  `StrictCategoricalPullback.isEquivalence_toCategoricalPullback_of_isIsofibration_left`, in the
  same namespace: the comparison functor is an equivalence if `G`, respectively `F`, is an
  isofibration.
* `TauCeti.StrictCategoricalPullback.isIsofibration_π₁`,
  `TauCeti.StrictCategoricalPullback.isIsofibration_π₂`: base changes of isofibrations are
  isofibrations.

## References

* A. Joyal and R. Street, *Pullbacks equivalent to pseudopullbacks*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **34** (1993), no. 2, 153–156.
-/

public section

namespace TauCeti

open CategoryTheory Limits
open scoped CategoricalPullback

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  (F : A ⥤ B) (G : C ⥤ B)

namespace StrictCategoricalPullback

/-! ### The comparison functor -/

/-- The comparison functor from the strict pullback of `F : A ⥤ B` and `G : C ⥤ B` to their
categorical pullback, sending a pair `(a, c)` with `F a = G c` to the triple `(a, c, 𝟙)`. -/
-- The body is exposed and reducible for instances: the types in the lemmas on morphisms depend on
-- the action on objects, which `simp` has to unfold to compose their right-hand sides.
@[expose, implicit_reducible, simps]
def toCategoricalPullback : StrictCategoricalPullback F G ⥤ F ⊡ G where
  obj X := ⟨X.fst, X.snd, eqToIso X.eq⟩
  map φ := ⟨φ.fst, φ.snd, by simp⟩

/-- The comparison functor commutes with the projections to `A`. -/
@[simp]
theorem toCategoricalPullback_comp_π₁ :
    toCategoricalPullback F G ⋙ CategoricalPullback.π₁ F G = π₁ F G := (rfl)

/-- The comparison functor commutes with the projections to `C`. -/
@[simp]
theorem toCategoricalPullback_comp_π₂ :
    toCategoricalPullback F G ⋙ CategoricalPullback.π₂ F G = π₂ F G := (rfl)

/-- The comparison functor from the strict pullback to the categorical pullback is faithful. -/
instance faithful_toCategoricalPullback : (toCategoricalPullback F G).Faithful where
  map_injective h := hom_ext congr($(h).fst) congr($(h).snd)

/-- The comparison functor from the strict pullback to the categorical pullback is full. -/
instance full_toCategoricalPullback : (toCategoricalPullback F G).Full where
  map_surjective f := ⟨⟨f.fst, f.snd, by simpa using f.w⟩, rfl⟩

/-! ### Comparison with the categorical pullback along an isofibration -/

variable {F G} in
/-- If `G` is an isofibration, then for every object `x` of `F ⊡ G` and every isomorphism
`e : a ≅ x.fst` there is an isomorphism with first component `e` from the image of an object of the
strict pullback to `x`. -/
private theorem exists_iso_fst [G.IsIsofibration] (x : F ⊡ G) {a : A} (e : a ≅ x.fst) :
    ∃ (c : C) (h : F.obj a = G.obj c) (φ : (toCategoricalPullback F G).obj ⟨a, c, h⟩ ≅ x),
      φ.hom.fst = e.hom := by
  obtain ⟨c, ψ, hψ⟩ := Functor.IsIsofibration.exists_iso_lift G rfl (F.mapIso e ≪≫ x.iso)
  exact ⟨c, (IsHomLift.domain_eq G (F.mapIso e ≪≫ x.iso).hom ψ.hom).symm,
    CategoricalPullback.mkIso e ψ (by simp [IsHomLift.fac' G (F.mapIso e ≪≫ x.iso).hom ψ.hom]), rfl⟩

variable {F G} in
/-- If `F` is an isofibration, then for every object `x` of `F ⊡ G` and every isomorphism
`e : c ≅ x.snd` there is an isomorphism with second component `e` from the image of an object of the
strict pullback to `x`. -/
private theorem exists_iso_snd [F.IsIsofibration] (x : F ⊡ G) {c : C} (e : c ≅ x.snd) :
    ∃ (a : A) (h : F.obj a = G.obj c) (φ : (toCategoricalPullback F G).obj ⟨a, c, h⟩ ≅ x),
      φ.hom.snd = e.hom := by
  obtain ⟨a, ψ, hψ⟩ := Functor.IsIsofibration.exists_iso_lift F rfl (G.mapIso e ≪≫ x.iso.symm)
  exact ⟨a, IsHomLift.domain_eq F (G.mapIso e ≪≫ x.iso.symm).hom ψ.hom,
    CategoricalPullback.mkIso ψ e
      (by simp [IsHomLift.fac' F (G.mapIso e ≪≫ x.iso.symm).hom ψ.hom]), rfl⟩

/-- If `G` is an isofibration, every object of the categorical pullback `F ⊡ G` is isomorphic to
the image of an object of the strict pullback. -/
instance essSurj_toCategoricalPullback_of_isIsofibration_right [G.IsIsofibration] :
    (toCategoricalPullback F G).EssSurj where
  mem_essImage x :=
    have ⟨_, _, φ, _⟩ := exists_iso_fst x (Iso.refl _)
    ⟨_, ⟨φ⟩⟩

/-- If `F` is an isofibration, every object of the categorical pullback `F ⊡ G` is isomorphic to
the image of an object of the strict pullback. -/
instance essSurj_toCategoricalPullback_of_isIsofibration_left [F.IsIsofibration] :
    (toCategoricalPullback F G).EssSurj where
  mem_essImage x :=
    have ⟨_, _, φ, _⟩ := exists_iso_snd x (Iso.refl _)
    ⟨_, ⟨φ⟩⟩

/-- **Joyal–Street**: if `G` is an isofibration, the comparison functor from the strict pullback of
`F` and `G` to the categorical pullback `F ⊡ G` is an equivalence. -/
instance isEquivalence_toCategoricalPullback_of_isIsofibration_right [G.IsIsofibration] :
    (toCategoricalPullback F G).IsEquivalence where

/-- **Joyal–Street**: if `F` is an isofibration, the comparison functor from the strict pullback of
`F` and `G` to the categorical pullback `F ⊡ G` is an equivalence. -/
instance isEquivalence_toCategoricalPullback_of_isIsofibration_left [F.IsIsofibration] :
    (toCategoricalPullback F G).IsEquivalence where

/-! ### Base change of isofibrations -/

/-- The base change of an isofibration `G : C ⥤ B` along `F : A ⥤ B`, that is, the projection of
the strict pullback to `A`, is an isofibration. -/
instance isIsofibration_π₁ [G.IsIsofibration] : (π₁ F G).IsIsofibration where
  exists_iso_lift' {X _} e := by
    obtain ⟨_, _, φ, hφ⟩ := exists_iso_fst ((toCategoricalPullback F G).obj X) e
    refine ⟨_, (toCategoricalPullback F G).preimageIso φ, Functor.isHomLift_iff_map_eq.mpr ?_⟩
    -- `π₁` is unfolded since `π₁_obj` cannot rewrite the endpoints in the type of the goal.
    simpa [π₁, ← toCategoricalPullback_map_fst] using hφ

/-- The base change of an isofibration `F : A ⥤ B` along `G : C ⥤ B`, that is, the projection of
the strict pullback to `C`, is an isofibration. -/
instance isIsofibration_π₂ [F.IsIsofibration] : (π₂ F G).IsIsofibration where
  exists_iso_lift' {X _} e := by
    obtain ⟨_, _, φ, hφ⟩ := exists_iso_snd ((toCategoricalPullback F G).obj X) e
    refine ⟨_, (toCategoricalPullback F G).preimageIso φ, Functor.isHomLift_iff_map_eq.mpr ?_⟩
    -- `π₂` is unfolded since `π₂_obj` cannot rewrite the endpoints in the type of the goal.
    simpa [π₂, ← toCategoricalPullback_map_snd] using hφ

end StrictCategoricalPullback

end TauCeti
