/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Functor tensor products

For a bifunctor `T : K ⥤ L ⥤ M` and a category `A`, the functor tensor product of
`W : Aᵒᵖ ⥤ K` and `X : A ⥤ L` is the coend of `(a, a') ↦ (T.obj (W.obj a)).obj (X.obj a')`. This
file defines it as a bifunctor `T.functorTensor A : (Aᵒᵖ ⥤ K) ⥤ (A ⥤ L) ⥤ M` and proves that it is
cocontinuous in each variable in which `T` is.

Both cocontinuity statements are instances of a statement about coends with parameters: if
`H : D ⥤ Aᵒᵖ ⥤ A ⥤ M` preserves a colimit at each pair of objects of `A`, then so does the functor
`H.parametrizedCoend : D ⥤ M` sending `d` to the coend of `H.obj d`.

The value of `T.functorTensor A` at `W` and `X` is by definition a `CategoryTheory.Limits.coend`,
and its values on maps are `CategoryTheory.Limits.coend.map`. Its inclusions, the construction of
maps out of it and their extensionality are therefore `coend.ι`, `coend.desc` and `coend.hom_ext`.

## Main definitions

* `CategoryTheory.Functor.parametrizedCoend`: the coend of a bifunctor depending functorially on
  a parameter, as a functor of the parameter.
* `CategoryTheory.Functor.functorTensor`: the functor tensor product bifunctor.

## Main results

* `CategoryTheory.Functor.isColimitMapCoconeParametrizedCoend`: coends with parameters send a cocone
  to a colimit cocone if the bifunctor does so at each pair of objects.
* Instances: `(T.functorTensor A).flip.obj X` preserves colimits of shape `J` if `K` has them and
  `T.flip.obj (X.obj a)` preserves them for every `a`, and `(T.functorTensor A).obj W` does if `L`
  has them and `T.obj (W.obj a)` preserves them for every `a`.

## References

* E. Riehl, [*Inductive presentations of generalized Reedy
  categories*](https://emilyriehl.github.io/files/generalized-reedy.pdf), Definitions 2.6 and 2.7,
  Remark 2.13.
-/

public noncomputable section

namespace CategoryTheory.Functor

open Limits Opposite

variable {A D J K L M : Type*} [Category* A] [Category* D] [Category* J] [Category* K]
  [Category* L] [Category* M]

section ParametrizedCoend

variable (H : D ⥤ Aᵒᵖ ⥤ A ⥤ M) [∀ d, HasCoend (H.obj d)]

/-- The coend with parameters of `H : D ⥤ Aᵒᵖ ⥤ A ⥤ M`, sending `d` to the coend of `H.obj d`.
Only the coends of the bifunctors `H.obj d` are assumed to exist. If all bifunctors
`Aᵒᵖ ⥤ A ⥤ M` have coends, this is `H ⋙ coendFunctor A M`. -/
@[expose, implicit_reducible, simps]
def parametrizedCoend : D ⥤ M where
  obj d := coend (H.obj d)
  map f := coend.map (H.map f)

variable {H} {G : J ⥤ D} {t : Cocone G}

/-- The cocone on the values of `H` at `(a, a)` obtained by restricting a cocone on coends. -/
private def evaluationCocone (s : Cocone (G ⋙ H.parametrizedCoend)) (a : A) :
    Cocone (G ⋙ H ⋙ (evaluation _ _).obj (op a) ⋙ (evaluation _ _).obj a) where
  pt := s.pt
  ι.app j := coend.ι (H.obj (G.obj j)) a ≫ s.ι.app j
  ι.naturality i j f := by
    have h := s.w f
    dsimp at h ⊢
    rw [← h]
    simp

/-- The map out of `((H.obj t.pt).obj (op a)).obj a` induced by a cocone on coends, if `t` is a
colimit cocone at `(a, a)`. -/
private def valueDesc (a : A)
    (ht : IsColimit ((H ⋙ (evaluation _ _).obj (op a) ⋙ (evaluation _ _).obj a).mapCocone t))
    (s : Cocone (G ⋙ H.parametrizedCoend)) : ((H.obj t.pt).obj (op a)).obj a ⟶ s.pt :=
  ht.desc (evaluationCocone s a)

@[reassoc (attr := simp)]
private theorem map_app_app_valueDesc (a : A)
    (ht : IsColimit ((H ⋙ (evaluation _ _).obj (op a) ⋙ (evaluation _ _).obj a).mapCocone t))
    (s : Cocone (G ⋙ H.parametrizedCoend)) (j : J) :
    ((H.map (t.ι.app j)).app (op a)).app a ≫ valueDesc a ht s =
      coend.ι (H.obj (G.obj j)) a ≫ s.ι.app j :=
  ht.fac (evaluationCocone s a) j

/-- Let `t` be a cocone on `G : J ⥤ D`. If at each pair of objects `a` and `b` of `A` the functor
`d ↦ ((H.obj d).obj a).obj b` sends `t` to a colimit cocone, then so does the functor sending `d`
to the coend of `H.obj d`. The coends of the bifunctors `H.obj d` are assumed to exist. -/
def isColimitMapCoconeParametrizedCoend
    (ht : ∀ (a : Aᵒᵖ) (b : A), IsColimit
      ((H ⋙ (evaluation _ _).obj a ⋙ (evaluation _ _).obj b).mapCocone t)) :
    IsColimit (H.parametrizedCoend.mapCocone t) where
  desc s := coend.desc (fun a ↦ valueDesc a (ht (op a) a) s) fun a b f ↦ by
    refine (ht (op b) a).hom_ext fun j ↦ ?_
    have h₁ := NatTrans.congr_app ((H.map (t.ι.app j)).naturality f.op) a
    have h₂ := ((H.map (t.ι.app j)).app (op b)).naturality f
    dsimp at h₁ h₂ ⊢
    rw [← reassoc_of% h₁, map_app_app_valueDesc, ← reassoc_of% h₂, map_app_app_valueDesc,
      coend.condition_assoc]
  fac s j := coend.hom_ext fun a ↦ by simp
  uniq s m hm := coend.hom_ext fun a ↦ (ht (op a) a).hom_ext fun j ↦ by
    have hj := hm j
    dsimp at hj ⊢
    rw [coend.ι_desc, map_app_app_valueDesc, ← hj, coend.ι_map_assoc]

/-- Coends with parameters preserve the colimit of `G : J ⥤ D` if the functors
`d ↦ ((H.obj d).obj a).obj b` do so for all objects `a` and `b` of `A`. The coends of the
bifunctors `H.obj d` are assumed to exist. -/
instance [∀ (a : Aᵒᵖ) (b : A),
      PreservesColimit G (H ⋙ (evaluation _ _).obj a ⋙ (evaluation _ _).obj b)] :
    PreservesColimit G H.parametrizedCoend where
  preserves ht := ⟨isColimitMapCoconeParametrizedCoend fun _ _ ↦ isColimitOfPreserves _ ht⟩

end ParametrizedCoend

section FunctorTensor

variable (T : K ⥤ L ⥤ M) (A)
  [∀ (W : Aᵒᵖ ⥤ K) (X : A ⥤ L), HasCoend ((((whiskeringLeft₂ M).obj W).obj X).obj T)]

/-- The functor tensor product bifunctor of `T : K ⥤ L ⥤ M` over `A`. It sends `W : Aᵒᵖ ⥤ K` and
`X : A ⥤ L` to the coend of the bifunctor `(a, a') ↦ (T.obj (W.obj a)).obj (X.obj a')`, and acts on
natural transformations by `coend.map`. Only the coends of these bifunctors are assumed to exist;
they do if `A` is small and `M` has small colimits. -/
@[expose, implicit_reducible, simps]
def functorTensor : (Aᵒᵖ ⥤ K) ⥤ (A ⥤ L) ⥤ M where
  obj W :=
    { obj X := coend ((((whiskeringLeft₂ M).obj W).obj X).obj T)
      map φ := coend.map ((((whiskeringLeft₂ M).obj W).map φ).app T) }
  map α := { app X := coend.map ((((whiskeringLeft₂ M).map α).app X).app T) }

/-- The functor tensor product with a fixed `X : A ⥤ L` preserves colimits of shape `J` if `K` has
them and the functors `T.flip.obj (X.obj a)` preserve them for all `a`. The coends defining
`T.functorTensor A` are assumed to exist. -/
instance [HasColimitsOfShape J K] (X : A ⥤ L)
    [∀ a, PreservesColimitsOfShape J (T.flip.obj (X.obj a))] :
    PreservesColimitsOfShape J ((T.functorTensor A).flip.obj X) := by
  let H : (Aᵒᵖ ⥤ K) ⥤ Aᵒᵖ ⥤ A ⥤ M :=
    (whiskeringLeft₂ M).flip.obj X ⋙ (evaluation _ _).obj T
  have : ∀ W : Aᵒᵖ ⥤ K, HasCoend (H.obj W) := fun W ↦
    inferInstanceAs (HasCoend ((((whiskeringLeft₂ M).obj W).obj X).obj T))
  have (a : Aᵒᵖ) (b : A) : PreservesColimitsOfShape J
      (H ⋙ (evaluation _ _).obj a ⋙ (evaluation _ _).obj b) :=
    preservesColimitsOfShape_of_natIso (NatIso.ofComponents (fun _ ↦ Iso.refl _) :
      (evaluation Aᵒᵖ K).obj a ⋙ T.flip.obj (X.obj b) ≅ _)
  have : PreservesColimitsOfShape J H.parametrizedCoend := ⟨inferInstance⟩
  exact preservesColimitsOfShape_of_natIso (F := H.parametrizedCoend)
    (NatIso.ofComponents fun _ ↦ Iso.refl _)

/-- The functor tensor product with a fixed `W : Aᵒᵖ ⥤ K` preserves colimits of shape `J` if `L` has
them and the functors `T.obj (W.obj a)` preserve them for all `a`. The coends defining
`T.functorTensor A` are assumed to exist. -/
instance [HasColimitsOfShape J L] (W : Aᵒᵖ ⥤ K)
    [∀ a, PreservesColimitsOfShape J (T.obj (W.obj a))] :
    PreservesColimitsOfShape J ((T.functorTensor A).obj W) := by
  let H : (A ⥤ L) ⥤ Aᵒᵖ ⥤ A ⥤ M :=
    (whiskeringLeft₂ M).obj W ⋙ (evaluation _ _).obj T
  have : ∀ X : A ⥤ L, HasCoend (H.obj X) := fun X ↦
    inferInstanceAs (HasCoend ((((whiskeringLeft₂ M).obj W).obj X).obj T))
  have (a : Aᵒᵖ) (b : A) : PreservesColimitsOfShape J
      (H ⋙ (evaluation _ _).obj a ⋙ (evaluation _ _).obj b) :=
    preservesColimitsOfShape_of_natIso (NatIso.ofComponents (fun _ ↦ Iso.refl _) :
      (evaluation A L).obj b ⋙ T.obj (W.obj a) ≅ _)
  have : PreservesColimitsOfShape J H.parametrizedCoend := ⟨inferInstance⟩
  exact preservesColimitsOfShape_of_natIso (F := H.parametrizedCoend)
    (NatIso.ofComponents fun _ ↦ Iso.refl _)

end FunctorTensor

end CategoryTheory.Functor
