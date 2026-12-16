/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.CategoryTheory.Enriched.Opposite
public import TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
public import TauCeti.CategoryTheory.Enriched.NaturalTransformation
import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

/-!
# Unmarked unstraightening of simplicial presheaves

Given a simplicial category `C` and a simplicial presheaf `F : EnrichedFunctor SSet Cᵒᵖ SSet`,
the *presheaf collage* `SSet.PresheafCollage F` adjoins a terminal cone object `conePoint` to `C`
with mapping simplicial sets `Hom(some c, conePoint) = F (op c)`,
`Hom(conePoint, conePoint) = Δ[0]`, and `Hom(conePoint, some c) = ⊥`. Composition with `conePoint`
is given by the enriched action of `F`.

When `C` is locally Kan and `F` is objectwise Kan, `PresheafCollage F` is locally Kan, so its
homotopy coherent nerve `SimplicialNerve (PresheafCollage F)` is a quasicategory
(`CategoryTheory.SimplicialNerve.quasicategory`). Pulling back the slice projection
`sliceModelπ (SimplicialNerve (PresheafCollage F)) conePoint` along the nerve of the inclusion
`C ↪ PresheafCollage F` defines the *unmarked unstraightening*
`SSet.unstraightenπ F : SSet.unstraighten F ⟶ SimplicialNerve C` (Lurie, *Higher Topos Theory*,
§2.2.1; Kerodon, §5.3.3).

Because `sliceModelπ` of a quasicategory is a right fibration, `SSet.unstraightenπ F` is
automatically a right fibration whenever `C` is locally Kan and `F` is objectwise Kan
(`SSet.rightFibration_unstraightenπ`), and so is its base change `SSet.unstraightenOverπ F u` along
any map `u : S ⟶ SimplicialNerve C` (`SSet.rightFibration_unstraightenOverπ`). Unstraightening is
functorial in unit-graded natural transformations `α : UnitGradedNatTrans F G`
(`SSet.unstraightenMap`), and its fibre over a vertex `c` of `SimplicialNerve C` is canonically
isomorphic to the right mapping space `Hom^R_{N_Δ(PresheafCollage F)}(c, conePoint)`
(`SSet.unstraightenFiberIso`), whose vertices are in bijection with `(F.obj (op c)) _⦋0⦌`
(`SSet.unstraightenFiberObj₀Equiv`).

## Main definitions

* `SSet.PresheafCollageObj F`, `SSet.PresheafCollage F`: the simplicial collage category adjoining
  a cone object to `C` with homs `F (op c)`.
* `SSet.PresheafCollage.incl F`: the full simplicial embedding `C ↪ PresheafCollage F`.
* `SSet.PresheafCollage.conePoint F`: the adjoined cone object.
* `SSet.PresheafCollage.map α`: the simplicial functor `PresheafCollage F ⥤ PresheafCollage G`
  induced by a unit-graded natural transformation `α : UnitGradedNatTrans F G`.
* `SSet.unstraighten F`, `SSet.unstraightenπ F`: the unmarked unstraightening of `F` over
  `SimplicialNerve C`.
* `SSet.unstraightenOver F u`, `SSet.unstraightenOverπ F u`: base change of `unstraightenπ F` along
  `u : S ⟶ SimplicialNerve C`.
* `SSet.unstraightenMap α`: functoriality of unstraightening in `α : UnitGradedNatTrans F G`.
* `SSet.unstraightenFiberIso`: identification of the fibre of `unstraightenπ F` over `c : C` with
  the right mapping space into `conePoint` in `SimplicialNerve (PresheafCollage F)`.
* `SSet.unstraightenFiberObj₀Equiv`: bijection between the vertices of the fibre over `c` and
  `(F.obj (op c)) _⦋0⦌`.

## Main results

* `SSet.PresheafCollage.kanComplex_hom`: if `C` is locally Kan and `F` is objectwise Kan, then
  `PresheafCollage F` is locally Kan.
* `SSet.rightFibration_unstraightenπ`, `SSet.rightFibration_unstraightenOverπ`: the unstraightening
  of an objectwise Kan presheaf on a locally Kan simplicial category is a right fibration.
* `SSet.unstraightenMap_π`, `SSet.unstraightenMap_id`, `SSet.unstraightenMap_comp`: functoriality
  laws of unstraightening over `SimplicialNerve C`.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.1 (Straightening and Unstraightening).
* J. Lurie, *Kerodon*, §5.3.3 (Weighted Nerves).
-/

public section

universe u

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory
  Opposite Simplicial SimplicialCategory TauCeti

namespace SSet

/-! ### Empty simplicial set helpers -/

private lemma isEmpty_initial_obj (m : SimplexCategoryᵒᵖ) : IsEmpty ((⊥_ SSet.{u}).obj m) := by
  let e : (⊥_ SSet.{u}) ⟶ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) := initial.to _
  exact ⟨fun x ↦ (e.app m x).property⟩

private noncomputable def isInitial_of_isEmpty {X : SSet.{u}} (h : ∀ m, IsEmpty (X.obj m)) :
    IsInitial X :=
  IsInitial.ofUniqueHom
    (fun Y ↦ { app := fun m ↦ ↾fun x ↦ (h m).elim x
               naturality := fun m _ _ ↦ by ext x; exact (h m).elim x })
    (fun _ _ ↦ by ext m x; exact (h m).elim x)

private noncomputable def isInitial_initial_tensor (X : SSet.{u}) : IsInitial ((⊥_ SSet.{u}) ⊗ X) :=
  isInitial_of_isEmpty fun m ↦ ⟨fun p ↦ (isEmpty_initial_obj m).elim p.1⟩

private noncomputable def isInitial_tensor_initial (X : SSet.{u}) : IsInitial (X ⊗ (⊥_ SSet.{u})) :=
  isInitial_of_isEmpty fun m ↦ ⟨fun p ↦ (isEmpty_initial_obj m).elim p.2⟩

/-- The initial (empty) simplicial set is a Kan complex: every horn is nonempty, so no horn map
into `⊥_ SSet` exists. -/
private lemma kanComplex_initial : KanComplex (⊥_ SSet.{u}) :=
  KanComplex.iff.2 fun n i σ₀ _ ↦ by
    have ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := by
      by_cases hi : i = 0
      · exact ⟨1, by simp [hi]⟩
      · exact ⟨0, Ne.symm hi⟩
    exact (isEmpty_initial_obj (op ⦋0⦌)).elim
      ((σ₀ j hj).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))

/-! ### The presheaf collage simplicial category -/

section Collage

variable {C : Type u} [Category.{u} C] [SimplicialCategory.{u} C]

/-- The underlying object type of the collage of a simplicial presheaf `F : Cᵒᵖ ⥤_SSet SSet`:
`some c` represents `c : C` and `none` represents the adjoined cone point. -/
@[expose, nolint unusedArguments]
def PresheafCollageObj (_F : EnrichedFunctor SSet.{u} Cᵒᵖ SSet.{u}) : Type u :=
  Option C

namespace PresheafCollageObj

variable (F : EnrichedFunctor SSet.{u} Cᵒᵖ SSet.{u})

/-- Enriched hom objects in `PresheafCollageObj F`. -/
noncomputable def homObj : PresheafCollageObj F → PresheafCollageObj F → SSet.{u}
  | some c, some d => c ⟶[SSet.{u}] d
  | some c, none => F.obj (op c)
  | none, none => 𝟙_ SSet.{u}
  | none, some _ => ⊥_ SSet.{u}

/-- Enriched identity morphisms in `PresheafCollageObj F`. -/
noncomputable def homId : ∀ x : PresheafCollageObj F, 𝟙_ SSet.{u} ⟶ homObj F x x
  | some c => eId SSet.{u} c
  | none => 𝟙 (𝟙_ SSet.{u})

private noncomputable def mapToIhom (c d : C) :
    (c ⟶[SSet.{u}] d) ⟶ (ihom (F.obj (op d))).obj (F.obj (op c)) :=
  F.map (op d) (op c)

/-- The action map `(c ⟶[SSet] d) ⊗ F (op d) ⟶ F (op c)` of a simplicial presheaf `F`. -/
noncomputable def action (c d : C) :
    (c ⟶[SSet.{u}] d) ⊗ F.obj (op d) ⟶ F.obj (op c) :=
  (β_ (c ⟶[SSet.{u}] d) (F.obj (op d))).hom ≫ MonoidalClosed.uncurry (mapToIhom F c d)

/-- Enriched composition in `PresheafCollageObj F`. -/
noncomputable def homComp :
    ∀ x y z : PresheafCollageObj F, homObj F x y ⊗ homObj F y z ⟶ homObj F x z
  | some c, some d, some e => eComp SSet.{u} c d e
  | some c, some d, none => action F c d
  | some c, none, none => (ρ_ (F.obj (op c))).hom
  | none, none, none => (ρ_ (𝟙_ SSet.{u})).hom
  | some c, none, some _ => (isInitial_tensor_initial (F.obj (op c))).to _
  | none, some d, some e => (isInitial_initial_tensor (d ⟶[SSet.{u}] e)).to _
  | none, some d, none => (isInitial_initial_tensor (F.obj (op d))).to _
  | none, none, some _ => (isInitial_tensor_initial (𝟙_ SSet.{u})).to _

private lemma id_action (c : C) :
    (λ_ (F.obj (op c))).inv ≫ (eId SSet.{u} c ▷ F.obj (op c)) ≫ action F c c = 𝟙 _ := by
  dsimp only [action]
  rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left]
  have hid : eId SSet.{u} c ≫ mapToIhom F c c = eId SSet.{u} (F.obj (op c)) := F.map_id (op c)
  rw [hid]
  ext m x
  rfl

private lemma action_assoc (c d e : C) :
    (α_ (c ⟶[SSet.{u}] d) (d ⟶[SSet.{u}] e) (F.obj (op e))).inv ≫
      (eComp SSet.{u} c d e ▷ F.obj (op e)) ≫ action F c e =
    ((c ⟶[SSet.{u}] d) ◁ action F d e) ≫ action F c d := by
  dsimp only [action]
  rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left]
  have hcomp : eComp SSet.{u} c d e ≫ mapToIhom F c e =
      (β_ _ _).hom ≫ (mapToIhom F d e ⊗ₘ mapToIhom F c d) ≫
        (eComp SSet.{u} (F.obj (op e)) (F.obj (op d)) (F.obj (op c)) :
          (ihom (F.obj (op e))).obj (F.obj (op d)) ⊗ (ihom (F.obj (op d))).obj (F.obj (op c)) ⟶
            (ihom (F.obj (op e))).obj (F.obj (op c))) := by
    change eComp SSet.{u} c d e ≫ F.map (op e) (op c) =
      (β_ (c ⟶[SSet.{u}] d) (d ⟶[SSet.{u}] e)).hom ≫
        (F.map (op e) (op d) ⊗ₘ F.map (op d) (op c)) ≫
        eComp SSet.{u} (F.obj (op e)) (F.obj (op d)) (F.obj (op c))
    rw [← F.map_comp (op e) (op d) (op c)]
    change eComp SSet.{u} c d e ≫ F.map (op e) (op c) =
      (β_ (c ⟶[SSet.{u}] d) (d ⟶[SSet.{u}] e)).hom ≫
        ((β_ (d ⟶[SSet.{u}] e) (c ⟶[SSet.{u}] d)).hom ≫ eComp SSet.{u} c d e) ≫
        F.map (op e) (op c)
    rw [← Category.assoc, SymmetricCategory.symmetry_assoc]
  rw [hcomp]
  ext m ⟨u, v, x⟩
  rfl

noncomputable instance : EnrichedCategory SSet.{u} (PresheafCollageObj F) where
  Hom := homObj F
  id := homId F
  comp := homComp F
  id_comp x y := by
    cases x <;> cases y
    · exact isTerminalTensorUnit.hom_ext _ _
    · exact initialIsInitial.hom_ext _ _
    · exact id_action F _
    · exact e_id_comp SSet.{u} _ _
  comp_id x y := by
    cases x <;> cases y
    · exact isTerminalTensorUnit.hom_ext _ _
    · exact initialIsInitial.hom_ext _ _
    · simp [homObj, homId, homComp]
    · exact e_comp_id SSet.{u} _ _
  assoc w x y z := by
    cases w <;> cases x <;> cases y <;> cases z
    · exact isTerminalTensorUnit.hom_ext _ _
    · ext m ⟨_, _, z⟩; exact (isEmpty_initial_obj m).elim z
    · ext m ⟨_, y, _⟩; exact (isEmpty_initial_obj m).elim y
    · ext m ⟨_, y, _⟩; exact (isEmpty_initial_obj m).elim y
    · ext m ⟨x, _, _⟩; exact (isEmpty_initial_obj m).elim x
    · ext m ⟨x, _, _⟩; exact (isEmpty_initial_obj m).elim x
    · ext m ⟨x, _, _⟩; exact (isEmpty_initial_obj m).elim x
    · ext m ⟨x, _, _⟩; exact (isEmpty_initial_obj m).elim x
    · simp [homObj, homComp]
    · ext m ⟨_, _, z⟩; exact (isEmpty_initial_obj m).elim z
    · ext m ⟨_, y, _⟩; exact (isEmpty_initial_obj m).elim y
    · ext m ⟨_, y, _⟩; exact (isEmpty_initial_obj m).elim y
    · simp [homObj, homComp]
    · ext m ⟨_, _, z⟩; exact (isEmpty_initial_obj m).elim z
    · exact action_assoc F _ _ _
    · exact e_assoc SSet.{u} _ _ _ _

end PresheafCollageObj

/-- The simplicial collage category of `F : EnrichedFunctor SSet Cᵒᵖ SSet`, equipped with both its
ordinary and simplicial category structures via `ForgetEnrichment`. -/
abbrev PresheafCollage (F : EnrichedFunctor SSet.{u} Cᵒᵖ SSet.{u}) : Type u :=
  ForgetEnrichment SSet.{u} (PresheafCollageObj F)

namespace PresheafCollage

variable (F : EnrichedFunctor SSet.{u} Cᵒᵖ SSet.{u})

/-- The adjoined cone object of `PresheafCollage F`. -/
noncomputable def conePoint : PresheafCollage F :=
  ForgetEnrichment.of SSet.{u} (none : PresheafCollageObj F)

/-- The full simplicial embedding `C ↪ PresheafCollage F`. -/
noncomputable def incl : EnrichedFunctor SSet.{u} C (PresheafCollage F) where
  obj c := ForgetEnrichment.of SSet.{u} (some c : PresheafCollageObj F)
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp a b c := by
    change eComp SSet.{u} a b c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} a b c
    simp

/-- If `C` is locally Kan and `F` is objectwise Kan, then `PresheafCollage F` is locally Kan. -/
lemma kanComplex_hom [hC : ∀ c d : C, KanComplex (c ⟶[SSet.{u}] d)]
    (hF : ∀ c : Cᵒᵖ, KanComplex (F.obj c)) (x y : PresheafCollage F) :
    KanComplex (x ⟶[SSet.{u}] y) := by
  cases x <;> cases y
  · exact kanComplex_of_isTerminal (isTerminalTensorUnit (C := SSet.{u}))
  · exact kanComplex_initial
  · exact hF _
  · exact hC _ _

/-- If `C` is locally Kan and `F` is objectwise Kan, the homotopy coherent nerve of
`PresheafCollage F` is a quasicategory. -/
lemma quasicategory_simplicialNerve [∀ c d : C, KanComplex (c ⟶[SSet.{u}] d)]
    (hF : ∀ c : Cᵒᵖ, KanComplex (F.obj c)) :
    Quasicategory (SimplicialNerve (PresheafCollage F)) :=
  have := kanComplex_hom F hF
  SimplicialNerve.quasicategory _

section Functoriality

variable {F G H : EnrichedFunctor SSet.{u} Cᵒᵖ SSet.{u}}

/-- The underlying morphism `F (op c) ⟶ G (op c)` of a unit-graded natural transformation. -/
noncomputable def natTransApp (α : UnitGradedNatTrans F G) (c : C) :
    F.obj (op c) ⟶ G.obj (op c) :=
  (eHomEquiv SSet.{u}).symm (α.app (op c))

/-- The simplicial functor `PresheafCollage F ⥤ PresheafCollage G` induced by a unit-graded
natural transformation `α : UnitGradedNatTrans F G`. -/
noncomputable def map (α : UnitGradedNatTrans F G) :
    EnrichedFunctor SSet.{u} (PresheafCollage F) (PresheafCollage G) where
  obj x := x
  map x y := match x, y with
    | some _, some _ => 𝟙 _
    | some c, none => natTransApp α c
    | none, none => 𝟙 _
    | none, some _ => 𝟙 _
  map_id x := by
    cases x <;> exact Category.comp_id _
  map_comp x y z := by
    cases x <;> cases y <;> cases z
    · exact isTerminalTensorUnit.hom_ext _ _
    · exact (isInitial_tensor_initial _).hom_ext _ _
    · exact (isInitial_initial_tensor _).hom_ext _ _
    · exact (isInitial_initial_tensor _).hom_ext _ _
    · change (ρ_ _).hom ≫ natTransApp α _ = (natTransApp α _ ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom
      simp
    · exact (isInitial_tensor_initial _).hom_ext _ _
    · rename_i c d
      have hnat := (unitGradedNaturality_iff F G (op d) (op c) (α.app _) (α.app _)).1
        (α.naturality (op d) (op c))
      change PresheafCollageObj.action F c d ≫ natTransApp α c =
        (𝟙 _ ⊗ₘ natTransApp α d) ≫ PresheafCollageObj.action G c d
      dsimp only [PresheafCollageObj.action]
      rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right,
        BraidedCategory.braiding_naturality_assoc, tensorHom_id, ← MonoidalClosed.uncurry_pre_app]
      congr 1
      apply MonoidalClosed.curry_injective
      rw [MonoidalClosed.curry_uncurry, MonoidalClosed.curry_uncurry]
      have hL : (ihom (F.obj (op d))).map (natTransApp α c) =
          eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj (op d)))
            (ForgetEnrichment.homOf SSet.{u} (α.app (op c))) := by
        apply MonoidalClosed.uncurry_injective
        ext m ⟨x, u⟩
        rfl
      have hR : (MonoidalClosed.pre (natTransApp α d)).app (G.obj (op c)) =
          eHomWhiskerRight SSet.{u} (ForgetEnrichment.homOf SSet.{u} (α.app (op d)))
            (ForgetEnrichment.of SSet.{u} (G.obj (op c))) := by
        apply MonoidalClosed.uncurry_injective
        ext m ⟨x, u⟩
        rfl
      rw [hL, hR]
      exact hnat
    · rename_i a b c
      change eComp SSet.{u} a b c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} a b c
      simp

lemma incl_comp_map (α : UnitGradedNatTrans F G) :
    (incl F).comp SSet.{u} (map α) = incl G := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun _ _ ↦ ?_
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simp

@[simp]
lemma map_conePoint (α : UnitGradedNatTrans F G) :
    (map α).obj (conePoint F) = conePoint G := by
  rfl

lemma map_id :
    map (UnitGradedNatTrans.id F) = EnrichedFunctor.id SSet.{u} (PresheafCollage F) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  cases x <;> cases y
  · simp [map, EnrichedFunctor.id]
  · simp [map, EnrichedFunctor.id]
  · rename_i c
    change natTransApp (UnitGradedNatTrans.id F) c ≫ 𝟙 _ = 𝟙 _
    simp only [Category.comp_id, natTransApp, UnitGradedNatTrans.id_app]
    ext m x
    rfl
  · simp [map, EnrichedFunctor.id]

lemma map_comp (α : UnitGradedNatTrans F G) (β : UnitGradedNatTrans G H) :
    map (UnitGradedNatTrans.comp α β) = (map α).comp SSet.{u} (map β) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  cases x <;> cases y
  · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl
  · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl
  · rename_i c
    change natTransApp (UnitGradedNatTrans.comp α β) c ≫ 𝟙 _ =
      natTransApp α c ≫ natTransApp β c
    rw [Category.comp_id]
    dsimp only [natTransApp]
    rw [UnitGradedNatTrans.comp_app]
    ext m x
    rfl
  · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl

end Functoriality

end PresheafCollage

/-! ### Unmarked unstraightening and its right fibration property -/

section Unstraighten

variable (F : EnrichedFunctor SSet.{u} Cᵒᵖ SSet.{u})

/-- The unmarked unstraightening of a simplicial presheaf `F : Cᵒᵖ ⥤_SSet SSet`, defined as the
pullback of the slice over `conePoint` in `SimplicialNerve (PresheafCollage F)` along the nerve of
the inclusion `C ↪ PresheafCollage F`. -/
noncomputable def unstraighten : SSet.{u} :=
  pullback (simplicialNerveMap (PresheafCollage.incl F))
    (sliceModelπ (SimplicialNerve (PresheafCollage F))
      ((SimplicialNerve.vertexEquiv (PresheafCollage F)).symm (PresheafCollage.conePoint F)))

/-- The canonical projection `unstraighten F ⟶ SimplicialNerve C`. -/
noncomputable def unstraightenπ : unstraighten F ⟶ SimplicialNerve C :=
  pullback.fst _ _

/-- The canonical map `unstraighten F ⟶ sliceModel (SimplicialNerve (PresheafCollage F)) conePoint`.
-/
noncomputable def unstraightenToSliceModel :
    unstraighten F ⟶
      (sliceModel (SimplicialNerve (PresheafCollage F))
        ((SimplicialNerve.vertexEquiv (PresheafCollage F)).symm
          (PresheafCollage.conePoint F)) : SSet.{u}) :=
  pullback.snd _ _

/-- The defining pullback square of `unstraighten F`. -/
lemma isPullback_unstraighten :
    IsPullback (unstraightenπ F) (unstraightenToSliceModel F)
      (simplicialNerveMap (PresheafCollage.incl F))
      (sliceModelπ (SimplicialNerve (PresheafCollage F))
        ((SimplicialNerve.vertexEquiv (PresheafCollage F)).symm
          (PresheafCollage.conePoint F))) :=
  IsPullback.of_hasPullback _ _

/-- **Unstraightening produces a right fibration** (HTT §2.2.1): if `C` is locally Kan and `F` is
objectwise Kan, then `unstraightenπ F : unstraighten F ⟶ SimplicialNerve C` is a right fibration.
-/
theorem rightFibration_unstraightenπ [∀ c d : C, KanComplex (c ⟶[SSet.{u}] d)]
    (hF : ∀ c : Cᵒᵖ, KanComplex (F.obj c)) : RightFibration (unstraightenπ F) :=
  have := PresheafCollage.quasicategory_simplicialNerve F hF
  RightFibration.of_isPullback (isPullback_unstraighten F).flip

/-- The unmarked unstraightening of `F` over a simplicial set `S` equipped with a map
`u : S ⟶ SimplicialNerve C`, obtained by base change of `unstraightenπ F` along `u`. -/
noncomputable def unstraightenOver {S : SSet.{u}} (u : S ⟶ SimplicialNerve C) : SSet.{u} :=
  pullback u (unstraightenπ F)

/-- The canonical projection `unstraightenOver F u ⟶ S`. -/
noncomputable def unstraightenOverπ {S : SSet.{u}} (u : S ⟶ SimplicialNerve C) :
    unstraightenOver F u ⟶ S :=
  pullback.fst _ _

/-- Base-changed unstraightening `unstraightenOverπ F u : unstraightenOver F u ⟶ S` is a right
fibration whenever `C` is locally Kan and `F` is objectwise Kan. -/
theorem rightFibration_unstraightenOverπ [∀ c d : C, KanComplex (c ⟶[SSet.{u}] d)]
    (hF : ∀ c : Cᵒᵖ, KanComplex (F.obj c)) {S : SSet.{u}} (u : S ⟶ SimplicialNerve C) :
    RightFibration (unstraightenOverπ F u) :=
  have := rightFibration_unstraightenπ F hF
  RightFibration.of_isPullback (IsPullback.of_hasPullback u (unstraightenπ F)).flip

end Unstraighten

/-! ### Functoriality in enriched natural transformations -/

section Functoriality

variable {F G H : EnrichedFunctor SSet.{u} Cᵒᵖ SSet.{u}}

/-- The map of slice models induced by a morphism `f : X ⟶ Y` sending `x` to `y`. -/
private noncomputable def sliceModelMap {X Y : SSet.{u}} (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (h : f.app (op ⦋0⦌) x = y) : (sliceModel X x : SSet.{u}) ⟶ (sliceModel Y y : SSet.{u}) :=
  Subcomplex.lift ((sliceModel X x).ι ≫ Functor.whiskerLeft SimplexCategory.joinVertex.op f) (by
    rintro ⟨⟨n⟩⟩ _ ⟨⟨σ, hσ⟩, rfl⟩
    rw [mem_sliceModel_obj_iff] at hσ ⊢
    change Y.map (SimplexCategory.joinVertexInr ⦋n⦌).op (f.app _ σ) = y
    rw [← NatTrans.naturality_apply, hσ, h])

private lemma sliceModelMap_π {X Y : SSet.{u}} (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (h : f.app (op ⦋0⦌) x = y) :
    sliceModelMap f h ≫ sliceModelπ Y y = sliceModelπ X x ≫ f := by
  ext ⟨⟨n⟩⟩ s
  change (sliceModelπ Y y).app _ ((sliceModelMap f h).app _ s) = f.app _ ((sliceModelπ X x).app _ s)
  rw [sliceModelπ_app, sliceModelπ_app]
  exact (NatTrans.naturality_apply f (SimplexCategory.joinVertexInl ⦋n⦌).op s.val).symm

/-- Functoriality of unmarked unstraightening: a unit-graded natural transformation
`α : UnitGradedNatTrans F G` induces a morphism `unstraighten F ⟶ unstraighten G` over
`SimplicialNerve C`. -/
noncomputable def unstraightenMap (α : UnitGradedNatTrans F G) :
    unstraighten F ⟶ unstraighten G :=
  pullback.lift (unstraightenπ F)
    (unstraightenToSliceModel F ≫ sliceModelMap (simplicialNerveMap (PresheafCollage.map α))
      ((SimplicialNerve.simplicialNerveMap_app_vertexEquiv_symm _ _).trans
        (congrArg _ (PresheafCollage.map_conePoint α))))
    (by
      rw [Category.assoc, sliceModelMap_π, ← (isPullback_unstraighten F).w_assoc,
        ← simplicialNerveMap_comp, PresheafCollage.incl_comp_map])

/-- `unstraightenMap α` is a morphism over `SimplicialNerve C`. -/
@[reassoc (attr := simp)]
lemma unstraightenMap_π (α : UnitGradedNatTrans F G) :
    unstraightenMap α ≫ unstraightenπ G = unstraightenπ F :=
  pullback.lift_fst _ _ _

@[reassoc]
private lemma unstraightenMap_toSliceModel (α : UnitGradedNatTrans F G) :
    unstraightenMap α ≫ unstraightenToSliceModel G =
      unstraightenToSliceModel F ≫
        sliceModelMap (simplicialNerveMap (PresheafCollage.map α))
          ((SimplicialNerve.simplicialNerveMap_app_vertexEquiv_symm _ _).trans
            (congrArg _ (PresheafCollage.map_conePoint α))) :=
  pullback.lift_snd _ _ _

/-- `unstraightenMap` preserves identity natural transformations. -/
@[simp]
lemma unstraightenMap_id : unstraightenMap (UnitGradedNatTrans.id F) = 𝟙 (unstraighten F) := by
  apply (isPullback_unstraighten F).hom_ext
  · simp [unstraightenMap_π]
  · rw [Category.id_comp, unstraightenMap_toSliceModel, ← cancel_mono (sliceModel _ _).ι,
      Category.assoc]
    ext ⟨⟨n⟩⟩ s
    change ((simplicialNerveMap (PresheafCollage.map (UnitGradedNatTrans.id F))).app _
      ((unstraightenToSliceModel F).app _ s).val) = ((unstraightenToSliceModel F).app _ s).val
    rw [PresheafCollage.map_id, simplicialNerveMap_id, id_app, ConcreteCategory.id_apply]

/-- `unstraightenMap` preserves vertical composition of unit-graded natural transformations. -/
lemma unstraightenMap_comp (α : UnitGradedNatTrans F G) (β : UnitGradedNatTrans G H) :
    unstraightenMap (UnitGradedNatTrans.comp α β) = unstraightenMap α ≫ unstraightenMap β := by
  apply (isPullback_unstraighten H).hom_ext
  · simp [unstraightenMap_π]
  · rw [Category.assoc, unstraightenMap_toSliceModel, unstraightenMap_toSliceModel,
      unstraightenMap_toSliceModel_assoc, ← cancel_mono (sliceModel _ _).ι,
      Category.assoc, Category.assoc]
    ext ⟨⟨n⟩⟩ s
    change ((simplicialNerveMap (PresheafCollage.map (UnitGradedNatTrans.comp α β))).app _
      ((unstraightenToSliceModel F).app _ s).val) =
      (simplicialNerveMap (PresheafCollage.map β)).app _
        ((simplicialNerveMap (PresheafCollage.map α)).app _
          ((unstraightenToSliceModel F).app _ s).val)
    rw [PresheafCollage.map_comp, simplicialNerveMap_comp, comp_app, ConcreteCategory.comp_apply]

end Functoriality

/-! ### Fibre identification -/

section Fiber

variable (F : EnrichedFunctor SSet.{u} Cᵒᵖ SSet.{u})

/-- The fibre of `unstraightenπ F` over a vertex `c : C` is canonically isomorphic to the right
mapping space `Hom^R_{N_Δ(PresheafCollage F)}(c, conePoint)`. -/
noncomputable def unstraightenFiberIso (c : C) :
    (fiber (unstraightenπ F) ((SimplicialNerve.vertexEquiv C).symm c) : SSet.{u}) ≅
      ((SimplicialNerve (PresheafCollage F)).rightMappingSpace
        ((SimplicialNerve.vertexEquiv (PresheafCollage F)).symm ((PresheafCollage.incl F).obj c))
        ((SimplicialNerve.vertexEquiv (PresheafCollage F)).symm
          (PresheafCollage.conePoint F)) : SSet.{u}) :=
  fiber.isoOfIsPullback (isPullback_unstraighten F).flip ((SimplicialNerve.vertexEquiv C).symm c) ≪≫
    Subcomplex.eqToIso (by rw [SimplicialNerve.simplicialNerveMap_app_vertexEquiv_symm]) ≪≫
    rightMappingSpace.sliceModelFiberIso _ _

/-- The vertices of the fibre of `unstraightenπ F` over `c : C` are in bijection with the vertices
of `F (op c)`. -/
noncomputable def unstraightenFiberObj₀Equiv (c : C) :
    ((fiber (unstraightenπ F) ((SimplicialNerve.vertexEquiv C).symm c) : SSet.{u}) _⦋0⦌) ≃
      (F.obj (op c)) _⦋0⦌ :=
  ((unstraightenFiberIso F c).app (op ⦋0⦌)).toEquiv.trans <|
    rightMappingSpace.obj₀Equiv.trans <|
      SimplicialNerve.homEquiv.trans <|
        (eHomEquiv SSet.{u}).trans (unitHomEquiv (F.obj (op c)))

end Fiber

end Collage

end SSet
