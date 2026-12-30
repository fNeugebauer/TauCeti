/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.CategoryTheory.Elements.WeightedColimit.Fubini
public import TauCeti.CategoryTheory.Elements.WeightedColimit.Bifunctor
public import TauCeti.CategoryTheory.LiftingProperties.Leibniz.Associativity

/-!
# Weighted Fubini for Leibniz products

The Fubini comparison on weights extends to arrows by the universal property of pushouts.
-/

public noncomputable section

universe u

namespace TauCeti

open CategoryTheory CategoryTheory.Functor CategoryTheory.Functor.Elements Limits

variable {C D : Type u} [SmallCategory C] [SmallCategory D] {M : Type*} [Category* M]
  [HasColimitsOfSize.{u, u} M]

variable (C M) in
/-- The functors taking weighted colimits, with the diagram argument first. -/
@[expose, simps]
def weightedColimitByDiagram : (Cᵒᵖ ⥤ M) ⥤ (C ⥤ Type u) ⥤ M where
  obj P := colimitWithWeight P
  map γ := colimitWithWeightMap γ
  map_id P := by
    ext W : 2
    exact (congrArg colim.map (whiskerLeft_id _)).trans (colim.map_id _)
  map_comp α β := by
    ext W : 2
    exact (congrArg colim.map (whiskerLeft_comp _ _ _)).trans (colim.map_comp _ _)

variable (C D M) in
/-- Take the inner weighted colimit at each object of the outer index. -/
@[expose]
def pointwiseWeightedColim :
    (Dᵒᵖ ⥤ C ⥤ Type u) ⥤ (Cᵒᵖ ⥤ M) ⥤ Dᵒᵖ ⥤ M :=
  (weightedColimitByDiagram C M ⋙ whiskeringRight Dᵒᵖ _ _).flip

private lemma weight_change {W W' : D ⥤ Type u} (α : W ⟶ W') (P : Dᵒᵖ ⥤ M) :
    ((weightedColim D M).map α).app P = (colimitWithWeight P).map α := by
  have h := (weightedColimFlipObjIso P).hom.naturality α
  erw [weightedColimFlipObjIso_hom_app, weightedColimFlipObjIso_hom_app,
    Category.id_comp, Category.comp_id] at h
  exact h

private lemma diagram_change (W : D ⥤ Type u) {P P' : Dᵒᵖ ⥤ M} (γ : P ⟶ P') :
    ((weightedColim D M).obj W).map γ = colim.map (whiskerLeft (π W).op γ) := by
  apply colimit.hom_ext
  intro a
  rw [show ((weightedColim D M).obj W).map γ = (weightedColimObj W).map γ from rfl,
    weightedColimObj_map, ι_mapWeightedColimit, colimit.ι_map]
  rfl

variable (C D M) in
/-- Weighted Fubini as an associativity comparison. -/
def fubiniComparison : ProductComparison (weightedColim.{u} D (C ⥤ Type u))
    (weightedColimitByDiagram C M).flip (pointwiseWeightedColim C D M) (weightedColim.{u} D M) where
  app := weightedFubini
  first α V P := by
    erw [weight_change, weight_change, ← Iso.eq_comp_inv, Category.assoc,
      ← Iso.inv_comp_eq]
    exact (weightedFubini_inv_naturality_weight α V P).symm
  middle W _ _ β P := by
    erw [diagram_change, diagram_change, ← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
    exact (weightedFubini_inv_naturality_middle W β P).symm
  last W V _ _ γ := by
    erw [diagram_change, ← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
    exact (weightedFubini_inv_naturality_diagram W V (colimitWithWeightMap γ)).symm

local instance (P : Cᵒᵖ ⥤ M) :
    PreservesColimitsOfShape WalkingSpan ((weightedColimitByDiagram C M).flip.flip.obj P) where
  preservesColimit {J} := by
    change PreservesColimit J (colimitWithWeight P)
    apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit J)
    exact isColimitMapCoconeColimitWithWeight P _ fun c ↦
      isColimitOfPreserves ((evaluation _ _).obj c) (colimit.isColimit _)

local instance (W : D ⥤ Type u) :
    PreservesColimitsOfShape WalkingSpan ((weightedColim D M).flip.flip.obj W) :=
  inferInstanceAs (PreservesColimitsOfShape WalkingSpan ((weightedColim D M).obj W))

/-- The Leibniz extension of weighted Fubini, for any choices of the four pushouts. -/
def weightedLeibnizFubini {W W' : D ⥤ Type u} {V V' : Dᵒᵖ ⥤ C ⥤ Type u} {P P' : Cᵒᵖ ⥤ M}
    {w : W ⟶ W'} {v : V ⟶ V'} {f : P ⟶ P'}
    (outer : (weightedColim D (C ⥤ Type u)).PushoutObjObj w v)
    (inner : (pointwiseWeightedColim C D M).PushoutObjObj v f)
    (left : (weightedColimitByDiagram C M).flip.PushoutObjObj outer.ι f)
    (right : (weightedColim D M).PushoutObjObj w inner.ι) :
    Arrow.mk left.ι ≅ Arrow.mk right.ι :=
  (fubiniComparison C D M).leibnizIso outer inner left right

end TauCeti
