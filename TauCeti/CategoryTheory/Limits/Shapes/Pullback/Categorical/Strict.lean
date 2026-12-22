/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration

/-!
# Strict pullbacks of categories along isofibrations

Let `F : A ⥤ B` and `G : C ⥤ B` be functors. An object of the categorical pullback (or
pseudopullback) `F ⊡ G` is a triple `(a, c, θ : F a ≅ G c)`. The objects of the *strict pullback*
of `F` and `G` are the pairs `(a, c)` with `F a = G c`, and its morphisms `(a, c) ⟶ (a', c')` are
the pairs `(f : a ⟶ a', g : c ⟶ c')` with `F f = G g` modulo these equalities. Sending `(a, c)` to
`(a, c, 𝟙)` identifies the strict pullback with the full subcategory of `F ⊡ G` on the objects
whose structural isomorphism is an identity. We take this as the definition: `isStrict F G` is the
corresponding property of objects of `F ⊡ G`, and `Strict F G` is its full subcategory. The three
categories may live in unrelated universes.

The comparison functor from the strict pullback to the pseudopullback is then the inclusion
`(isStrict F G).ι`. It is always fully faithful, and it commutes with the projections to `A` and
`C`. By a theorem of Joyal and Street it is an equivalence as soon as one of `F` and `G` is an
isofibration: lifting `θ` through that functor replaces `(a, c, θ)` by an isomorphic strict object.
Some hypothesis is needed: for the inclusions of the two objects of the groupoid with two uniquely
isomorphic objects, the strict pullback is empty whereas the pseudopullback has one object.

The same lifting argument shows that isofibrations are stable under strict base change.

## Main declarations

* `CategoryTheory.Limits.CategoricalPullback.isStrict`: the property of objects of `F ⊡ G` that
  the structural isomorphism is an identity.
* `CategoryTheory.Limits.CategoricalPullback.Strict`: the strict pullback of `F` and `G`, with
  objects constructed by `Strict.mk`, morphisms by `Strict.homMk`, and projections `Strict.π₁` and
  `Strict.π₂`.
* `CategoryTheory.Limits.CategoricalPullback.Strict.lift`: the functor into the strict pullback
  induced by functors `H : X ⥤ A` and `K : X ⥤ C` with `H ⋙ F = K ⋙ G`. It is the unique functor
  with projections `H` and `K` (`Strict.lift_comp_π₁`, `Strict.lift_comp_π₂`,
  `Strict.functor_ext`).
* `CategoryTheory.Limits.CategoricalPullback.Strict.isEquivalence_ι_of_isIsofibration_right`,
  `CategoryTheory.Limits.CategoricalPullback.Strict.isEquivalence_ι_of_isIsofibration_left`: the
  comparison from the strict pullback to the pseudopullback is an equivalence if `G`,
  respectively `F`, is an isofibration.
* `CategoryTheory.Limits.CategoricalPullback.Strict.isIsofibration_π₁`,
  `CategoryTheory.Limits.CategoricalPullback.Strict.isIsofibration_π₂`: base changes of
  isofibrations are isofibrations.

## References

* A. Joyal and R. Street, *Pullbacks equivalent to pseudopullbacks*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **34** (1993), no. 2, 153–156.
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]

section

variable (F : A ⥤ B) (G : C ⥤ B)

/-- The property of objects `(a, c, θ : F a ≅ G c)` of the categorical pullback `F ⊡ G` that `θ`
is the identity, up to an equality `F a = G c`. -/
def isStrict : ObjectProperty (F ⊡ G) :=
  fun x ↦ ∃ h : F.obj x.fst = G.obj x.snd, x.iso = eqToIso h

/-- The strict pullback of the functors `F : A ⥤ B` and `G : C ⥤ B`, as the full subcategory of the
categorical pullback `F ⊡ G` on the objects whose structural isomorphism is an identity. An object
amounts to a pair `(a, c)` with `F a = G c` (`Strict.mk`), and a morphism to a pair `(f, g)` with
`F f = G g` modulo these equalities (`Strict.homMk`). -/
abbrev Strict : Type _ := (isStrict F G).FullSubcategory

end

variable {F : A ⥤ B} {G : C ⥤ B}

/-- An object of `F ⊡ G` is strict iff its structural isomorphism is an `eqToIso`. -/
lemma isStrict_iff (x : F ⊡ G) :
    isStrict F G x ↔ ∃ h : F.obj x.fst = G.obj x.snd, x.iso = eqToIso h :=
  Iff.rfl

namespace Strict

/-! ### Objects and morphisms -/

/-- The two components of an object of the strict pullback have the same image in `B`. -/
lemma obj_fst_eq_obj_snd (x : Strict F G) : F.obj x.obj.fst = G.obj x.obj.snd :=
  ((isStrict_iff _).mp x.property).1

/-- The structural isomorphism of an object of the strict pullback is an identity. -/
@[simp]
lemma iso_eq_eqToIso (x : Strict F G) : x.obj.iso = eqToIso x.obj_fst_eq_obj_snd :=
  ((isStrict_iff _).mp x.property).2

/-- The object `(a, c)` of the strict pullback given by objects `a` and `c` with `F a = G c`. Its
image in the categorical pullback is `(a, c, 𝟙)`. -/
abbrev mk (a : A) (c : C) (h : F.obj a = G.obj c) : Strict F G :=
  ⟨⟨a, c, eqToIso h⟩, (isStrict_iff _).mpr ⟨h, rfl⟩⟩

/-- Two objects of the strict pullback are equal if their components are. -/
@[ext]
lemma ext {x y : Strict F G} (h₁ : x.obj.fst = y.obj.fst) (h₂ : x.obj.snd = y.obj.snd) :
    x = y := by
  obtain ⟨⟨a, c, θ⟩, hx⟩ := x
  obtain ⟨⟨a', c', θ'⟩, hy⟩ := y
  obtain rfl : a = a' := h₁
  obtain rfl : c = c' := h₂
  obtain rfl : θ = θ' := (iso_eq_eqToIso ⟨_, hx⟩).trans (iso_eq_eqToIso ⟨_, hy⟩).symm
  rfl

/-- The components `(f, g)` of a morphism of the strict pullback satisfy `F f = G g`, modulo the
equalities between the images of the components of its source and target. -/
@[reassoc (attr := simp)]
lemma w {x y : Strict F G} (f : x ⟶ y) :
    F.map f.hom.fst ≫ eqToHom y.obj_fst_eq_obj_snd =
      eqToHom x.obj_fst_eq_obj_snd ≫ G.map f.hom.snd := by
  simpa only [iso_eq_eqToIso, eqToIso.hom] using f.hom.w

/-- The components `(f, g)` of a morphism of the strict pullback satisfy `G g = F f`, modulo the
inverse equalities between the images of the components of its source and target. -/
@[reassoc (attr := simp)]
lemma w' {x y : Strict F G} (f : x ⟶ y) :
    G.map f.hom.snd ≫ eqToHom y.obj_fst_eq_obj_snd.symm =
      eqToHom x.obj_fst_eq_obj_snd.symm ≫ F.map f.hom.fst := by
  simpa only [iso_eq_eqToIso, eqToIso.inv] using f.hom.w'

/-- The morphism `(f, g)` of the strict pullback given by morphisms `f` and `g` with `F f = G g`,
modulo the equalities between the images of the components of its source and target. -/
abbrev homMk {x y : Strict F G} (f : x.obj.fst ⟶ y.obj.fst) (g : x.obj.snd ⟶ y.obj.snd)
    (w : F.map f ≫ eqToHom y.obj_fst_eq_obj_snd = eqToHom x.obj_fst_eq_obj_snd ≫ G.map g := by
      cat_disch) :
    x ⟶ y :=
  ObjectProperty.homMk ⟨f, g, by simpa using w⟩

/-- Two morphisms of the strict pullback with equal sources and equal targets agree, modulo these
equalities, if their components do. -/
private lemma hom_ext_of_eq {x y x' y' : Strict F G} (hx : x = x') (hy : y = y') {f : x ⟶ y}
    {f' : x' ⟶ y'}
    (h₁ : f.hom.fst = eqToHom (by rw [hx]) ≫ f'.hom.fst ≫ eqToHom (by rw [hy]))
    (h₂ : f.hom.snd = eqToHom (by rw [hx]) ≫ f'.hom.snd ≫ eqToHom (by rw [hy])) :
    f = eqToHom hx ≫ f' ≫ eqToHom hy.symm := by
  subst hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₁ h₂ ⊢
  exact ObjectProperty.hom_ext _ (hom_ext h₁ h₂)

/-! ### Projections -/

variable (F G)

/-- The projection of the strict pullback of `F : A ⥤ B` and `G : C ⥤ B` to `A`: the comparison
functor `(isStrict F G).ι` to the categorical pullback followed by the first projection, so that
the comparison commutes with the projections to `A` by construction. -/
abbrev π₁ : Strict F G ⥤ A := (isStrict F G).ι ⋙ CategoricalPullback.π₁ F G

/-- The projection of the strict pullback of `F : A ⥤ B` and `G : C ⥤ B` to `C`: the comparison
functor `(isStrict F G).ι` to the categorical pullback followed by the second projection, so that
the comparison commutes with the projections to `C` by construction. -/
abbrev π₂ : Strict F G ⥤ C := (isStrict F G).ι ⋙ CategoricalPullback.π₂ F G

/-- The strict pullback square commutes. -/
lemma π₁_comp_eq_π₂_comp : π₁ F G ⋙ F = π₂ F G ⋙ G :=
  Functor.ext obj_fst_eq_obj_snd fun _ _ f ↦
    ((comp_eqToHom_iff _ _ _).mp (w f)).trans (Category.assoc _ _ _)

/-! ### The universal property -/

section lift

variable {X : Type u₄} [Category.{v₄} X]

variable {F G}

-- The body is exposed and reducible for instances, like that of `ObjectProperty.lift`: the
-- components of the image of a morphism only have the expected source and target after unfolding
-- the functor on objects, and `simp` has to see through this.
/-- The functor to the strict pullback induced by functors `H : X ⥤ A` and `K : X ⥤ C` with
`H ⋙ F = K ⋙ G`, sending `x` to `(H x, K x)`. -/
@[expose, implicit_reducible, simps! obj_obj_fst obj_obj_snd map_hom_fst map_hom_snd]
def lift (H : X ⥤ A) (K : X ⥤ C) (w : H ⋙ F = K ⋙ G) : X ⥤ Strict F G where
  obj x := mk (H.obj x) (K.obj x) (Functor.congr_obj w x)
  map f := homMk (H.map f) (K.map f) (by simpa [eqToHom_app] using (eqToHom w).naturality f)

/-- The first component of `lift H K w` is `H`. -/
@[simp]
lemma lift_comp_π₁ (H : X ⥤ A) (K : X ⥤ C) (w : H ⋙ F = K ⋙ G) : lift H K w ⋙ π₁ F G = H :=
  (rfl)

/-- The second component of `lift H K w` is `K`. -/
@[simp]
lemma lift_comp_π₂ (H : X ⥤ A) (K : X ⥤ C) (w : H ⋙ F = K ⋙ G) : lift H K w ⋙ π₂ F G = K :=
  (rfl)

/-- Two functors to the strict pullback are equal if their composites with both projections are. -/
lemma functor_ext {S T : X ⥤ Strict F G} (h₁ : S ⋙ π₁ F G = T ⋙ π₁ F G)
    (h₂ : S ⋙ π₂ F G = T ⋙ π₂ F G) : S = T :=
  have h (x : X) : S.obj x = T.obj x := ext (Functor.congr_obj h₁ x) (Functor.congr_obj h₂ x)
  Functor.ext h fun x y f ↦
    hom_ext_of_eq (h x) (h y) (Functor.congr_hom h₁ f) (Functor.congr_hom h₂ f)

end lift

/-! ### Comparison with the pseudopullback along an isofibration -/

variable {F G}

/-- If `G` is an isofibration, then for every object `x` of `F ⊡ G` and every isomorphism
`e : a ≅ x.fst` there is an isomorphism with first component `e` from a strict object to
`x`. -/
private lemma exists_iso_fst [G.IsIsofibration] (x : F ⊡ G) {a : A} (e : a ≅ x.fst) :
    ∃ (c : C) (h : F.obj a = G.obj c) (φ : (mk a c h).obj ≅ x), φ.hom.fst = e.hom := by
  obtain ⟨c, ψ, hψ⟩ := Functor.IsIsofibration.exists_iso_lift G rfl (F.mapIso e ≪≫ x.iso)
  exact ⟨c, (IsHomLift.domain_eq G (F.mapIso e ≪≫ x.iso).hom ψ.hom).symm,
    mkIso e ψ (by simp [IsHomLift.fac' G (F.mapIso e ≪≫ x.iso).hom ψ.hom]), rfl⟩

/-- If `F` is an isofibration, then for every object `x` of `F ⊡ G` and every isomorphism
`e : c ≅ x.snd` there is an isomorphism with second component `e` from a strict object to
`x`. -/
private lemma exists_iso_snd [F.IsIsofibration] (x : F ⊡ G) {c : C} (e : c ≅ x.snd) :
    ∃ (a : A) (h : F.obj a = G.obj c) (φ : (mk a c h).obj ≅ x), φ.hom.snd = e.hom := by
  obtain ⟨a, ψ, hψ⟩ := Functor.IsIsofibration.exists_iso_lift F rfl (G.mapIso e ≪≫ x.iso.symm)
  exact ⟨a, IsHomLift.domain_eq F (G.mapIso e ≪≫ x.iso.symm).hom ψ.hom,
    mkIso ψ e (by simp [IsHomLift.fac' F (G.mapIso e ≪≫ x.iso.symm).hom ψ.hom]), rfl⟩

variable (F G)

/-- If `G` is an isofibration, every object of the categorical pullback `F ⊡ G` is isomorphic to an
object of the strict pullback. -/
instance essSurj_ι_of_isIsofibration_right [G.IsIsofibration] : (isStrict F G).ι.EssSurj where
  mem_essImage x :=
    have ⟨_, h, φ, _⟩ := exists_iso_fst x (Iso.refl _)
    ⟨mk _ _ h, ⟨φ⟩⟩

/-- If `F` is an isofibration, every object of the categorical pullback `F ⊡ G` is isomorphic to an
object of the strict pullback. -/
instance essSurj_ι_of_isIsofibration_left [F.IsIsofibration] : (isStrict F G).ι.EssSurj where
  mem_essImage x :=
    have ⟨_, h, φ, _⟩ := exists_iso_snd x (Iso.refl _)
    ⟨mk _ _ h, ⟨φ⟩⟩

/-- **Joyal–Street**: if `G` is an isofibration, the comparison functor from the strict pullback of
`F` and `G` to the categorical pullback `F ⊡ G` is an equivalence. -/
instance isEquivalence_ι_of_isIsofibration_right [G.IsIsofibration] :
    (isStrict F G).ι.IsEquivalence where

/-- **Joyal–Street**: if `F` is an isofibration, the comparison functor from the strict pullback of
`F` and `G` to the categorical pullback `F ⊡ G` is an equivalence. -/
instance isEquivalence_ι_of_isIsofibration_left [F.IsIsofibration] :
    (isStrict F G).ι.IsEquivalence where

/-! ### Base change of isofibrations -/

/-- The base change of an isofibration `G : C ⥤ B` along `F : A ⥤ B`, that is, the projection of
the strict pullback to `A`, is an isofibration. -/
instance isIsofibration_π₁ [G.IsIsofibration] : (π₁ F G).IsIsofibration where
  exists_iso_lift' {x _} e := by
    obtain ⟨c, h, φ, hφ⟩ := exists_iso_fst x.obj e
    exact ⟨mk _ c h, (isStrict F G).isoMk φ, Functor.isHomLift_iff_map_eq.mpr hφ⟩

/-- The base change of an isofibration `F : A ⥤ B` along `G : C ⥤ B`, that is, the projection of
the strict pullback to `C`, is an isofibration. -/
instance isIsofibration_π₂ [F.IsIsofibration] : (π₂ F G).IsIsofibration where
  exists_iso_lift' {x _} e := by
    obtain ⟨a, h, φ, hφ⟩ := exists_iso_snd x.obj e
    exact ⟨mk a _ h, (isStrict F G).isoMk φ, Functor.isHomLift_iff_map_eq.mpr hφ⟩

end Strict

end CategoryTheory.Limits.CategoricalPullback
