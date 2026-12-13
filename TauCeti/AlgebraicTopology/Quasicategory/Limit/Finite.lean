/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ShapePushout
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Stable
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Preservation of finite limits and finite colimits in quasicategories

A map `F : C ⟶ D` of simplicial sets *preserves finite limits* (`SSet.PreservesFiniteLimits`) if
pushing cones forward along `F` (`SSet.slice.map`) sends limit cones over every diagram indexed by
a finite simplicial set to limit cones; dually it *preserves finite colimits*
(`SSet.PreservesFiniteColimits`) if pushing cocones forward along `F` (`SSet.coslice.map`) sends
colimit cocones over every finite diagram to colimit cocones.

The main result is the quasicategorical criterion for preserving finite colimits (Lurie,
*Higher Topos Theory*, Proposition 4.4.2.7): if `C` and `D` are quasicategories and `C` admits all
finite colimits, then `F : C ⟶ D` preserves finite colimits if and only if it preserves initial
vertices and pushout squares (`SSet.preservesFiniteColimits_iff_of_exists_isColimit`). Dually, if
`C` admits all finite limits, `F` preserves finite limits if and only if it preserves terminal
vertices and pullback squares (`SSet.preservesFiniteLimits_iff_of_exists_isLimit`).

The proof inducts on the dimension and number of top-dimensional nondegenerate simplices of a
finite indexing simplicial set `K`:
* Empty diagrams reduce to initial vertices (`SSet.coslice.isColimit_iff_isInitialVertex_π`).
* Standard simplices `Δ[n]` are handled unconditionally: the inclusion of the last vertex into
  `Δ[n]` is right anodyne (`SSet.stdSimplex.rightAnodyneExtensions_const_last`), so restriction of
  cocones to `Δ[0]` is a trivial fibration, reducing colimits of `Δ[n]`-diagrams to equivalences in
  a coslice under a vertex, which every map of quasicategories preserves
  (`SSet.coslice.isColimit_map_stdSimplex`).
* Attaching a top-dimensional nondegenerate simplex `x` to the subcomplex `B` of all other
  simplices exhibits `K` as a pushout `B ⨿_{∂Δ[d]} Δ[d]`. Pushing a `ComparisonSpan` forward along
  `F` (`SSet.coslice.ComparisonSpan.map`, `SSet.coslice.ComparisonSpan.mapCocones`) transfers
  colimit preservation across this pushout via `SSet.coslice.ComparisonSpan.isColimit_toCoslice_iff`
  (HTT Proposition 4.4.2.2).

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.4.2.2, Corollary 4.4.2.5 and Proposition 4.4.2.7.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  Opposite Simplicial

namespace SSet

variable {C D E : SSet.{u}}

/-! ### Preservation of finite limits and colimits -/

/-- A map `F : C ⟶ D` *preserves finite limits* if, for every finite simplicial set `K` and every
diagram `p : K ⟶ C`, pushing cones forward along `F` (`SSet.slice.map`) sends limit cones over `p`
to limit cones over `p ≫ F`. -/
class PreservesFiniteLimits (F : C ⟶ D) : Prop where
  isLimit_map ⦃K : SSet.{u}⦄ [K.Finite] ⦃p : K ⟶ C⦄ ⦃q : K ⟶ D⦄ (h : 𝟙 K ≫ p ≫ F = q)
    ⦃c : (slice p) _⦋0⦌⦄ (hc : slice.IsLimit p c) :
    slice.IsLimit q ((slice.map (𝟙 K) F h).app _ c)

/-- A map `F : C ⟶ D` *preserves finite colimits* if, for every finite simplicial set `K` and every
diagram `p : K ⟶ C`, pushing cocones forward along `F` (`SSet.coslice.map`) sends colimit cocones
under `p` to colimit cocones under `p ≫ F`. -/
class PreservesFiniteColimits (F : C ⟶ D) : Prop where
  isColimit_map ⦃K : SSet.{u}⦄ [K.Finite] ⦃p : K ⟶ C⦄ ⦃q : K ⟶ D⦄ (h : 𝟙 K ≫ p ≫ F = q)
    ⦃c : (coslice p) _⦋0⦌⦄ (hc : coslice.IsColimit p c) :
    coslice.IsColimit q ((coslice.map (𝟙 K) F h).app _ c)

namespace PreservesFiniteLimits

/-- Isomorphisms preserve finite limits. -/
instance of_isIso (F : C ⟶ D) [IsIso F] : PreservesFiniteLimits F where
  isLimit_map _ _ _ _ h _ hc := (slice.isLimit_iff _).2
    ((isTerminalVertex_iff_of_iso (asIso (slice.map (𝟙 _) F h)) _).2 ((slice.isLimit_iff _).1 hc))

/-- The identity preserves finite limits. -/
instance id : PreservesFiniteLimits (𝟙 C) :=
  of_isIso _

/-- A composite of maps preserving finite limits preserves finite limits. -/
instance comp (F : C ⟶ D) (G : D ⟶ E) [PreservesFiniteLimits F] [PreservesFiniteLimits G] :
    PreservesFiniteLimits (F ≫ G) where
  isLimit_map _ _ p q h c hc := by
    have h' : 𝟙 _ ≫ (p ≫ F) ≫ G = q := by simpa using h
    have e : slice.map (𝟙 _) (F ≫ G) h =
        slice.map (𝟙 _) F (Category.id_comp _) ≫ slice.map (𝟙 _) G h' := by simp
    rw [e, comp_app, ConcreteCategory.comp_apply]
    exact isLimit_map h' (isLimit_map (Category.id_comp _) hc)

/-- A map preserving finite limits sends terminal vertices to terminal vertices. -/
lemma isTerminalVertex_map (F : C ⟶ D) [PreservesFiniteLimits F] {x : C _⦋0⦌}
    (hx : C.IsTerminalVertex x) : D.IsTerminalVertex (F.app _ x) := by
  let K : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hK : ¬ K.Nonempty := Subcomplex.not_nonempty_bot
  have : K.Finite := finite_of_mono (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let p : K ⟶ C := (isInitialOfNotNonempty hK).to C
  have := slice.isIso_π p hK
  let c : (slice p) _⦋0⦌ := (asIso (slice.π p)).inv.app _ x
  have hcx : (slice.π p).app _ c = x := ConcreteCategory.congr_hom
    (congr_app (asIso (slice.π p)).inv_hom_id _) x
  have hc := isLimit_map (F := F) (Category.id_comp _)
    ((slice.isLimit_iff_isTerminalVertex_π p hK c).2 (hcx.symm ▸ hx))
  rw [slice.isLimit_iff_isTerminalVertex_π _ hK] at hc
  have hπ : (slice.π (p ≫ F)).app _ ((slice.map (𝟙 K) F (Category.id_comp _)).app _ c) =
      F.app _ x := by
    rw [← ConcreteCategory.comp_apply, ← comp_app, slice.map_π, comp_app,
      ConcreteCategory.comp_apply, hcx]
  rwa [hπ] at hc

/-- A map preserving finite limits sends pullback squares to pullback squares. -/
lemma isPullbackSquare_map (F : C ⟶ D) [PreservesFiniteLimits F] {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) : IsPullbackSquare (σ ≫ F) := by
  have hc := isLimit_map (F := F) (q := square.cospan (σ ≫ F))
    (by simp [square.cospan_def]) ((isPullbackSquare_iff σ).1 hσ)
  rw [isPullbackSquare_iff]
  convert hc using 1
  apply slice.objEquiv.injective
  ext1
  rw [square.objEquiv_cone, slice.objEquiv_map_app_coe, square.objEquiv_cone,
    join.map_id, Category.id_comp, Category.assoc]

end PreservesFiniteLimits

namespace PreservesFiniteColimits

/-- Isomorphisms preserve finite colimits. -/
instance of_isIso (F : C ⟶ D) [IsIso F] : PreservesFiniteColimits F where
  isColimit_map _ _ _ _ h _ hc := (coslice.isColimit_iff _).2
    ((isInitialVertex_iff_of_iso (asIso (coslice.map (𝟙 _) F h)) _).2
      ((coslice.isColimit_iff _).1 hc))

/-- The identity preserves finite colimits. -/
instance id : PreservesFiniteColimits (𝟙 C) :=
  of_isIso _

/-- A composite of maps preserving finite colimits preserves finite colimits. -/
instance comp (F : C ⟶ D) (G : D ⟶ E) [PreservesFiniteColimits F] [PreservesFiniteColimits G] :
    PreservesFiniteColimits (F ≫ G) where
  isColimit_map _ _ p q h c hc := by
    have h' : 𝟙 _ ≫ (p ≫ F) ≫ G = q := by simpa using h
    have e : coslice.map (𝟙 _) (F ≫ G) h =
        coslice.map (𝟙 _) F (Category.id_comp _) ≫ coslice.map (𝟙 _) G h' := by
      rw [coslice.map_comp]
      exact (coslice.map_eq_map (Category.id_comp _) rfl _ _).symm
    rw [e, comp_app, ConcreteCategory.comp_apply]
    exact isColimit_map h' (isColimit_map (Category.id_comp _) hc)

/-- A map preserving finite colimits sends initial vertices to initial vertices. -/
lemma isInitialVertex_map (F : C ⟶ D) [PreservesFiniteColimits F] {x : C _⦋0⦌}
    (hx : C.IsInitialVertex x) : D.IsInitialVertex (F.app _ x) := by
  let K : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hK : ¬ K.Nonempty := Subcomplex.not_nonempty_bot
  have : K.Finite := finite_of_mono (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let p : K ⟶ C := (isInitialOfNotNonempty hK).to C
  have := coslice.isIso_π p hK
  let c : (coslice p) _⦋0⦌ := (asIso (coslice.π p)).inv.app _ x
  have hcx : (coslice.π p).app _ c = x := ConcreteCategory.congr_hom
    (congr_app (asIso (coslice.π p)).inv_hom_id _) x
  have hc := isColimit_map (F := F) (Category.id_comp _)
    ((coslice.isColimit_iff_isInitialVertex_π p hK c).2 (hcx.symm ▸ hx))
  rw [coslice.isColimit_iff_isInitialVertex_π _ hK] at hc
  have hπ : (coslice.π (p ≫ F)).app _ ((coslice.map (𝟙 K) F (Category.id_comp _)).app _ c) =
      F.app _ x := by
    rw [← ConcreteCategory.comp_apply, ← comp_app, coslice.map_π, comp_app,
      ConcreteCategory.comp_apply, hcx]
  rwa [hπ] at hc

/-- A map preserving finite colimits sends pushout squares to pushout squares. -/
lemma isPushoutSquare_map (F : C ⟶ D) [PreservesFiniteColimits F] {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hσ : IsPushoutSquare σ) : IsPushoutSquare (σ ≫ F) := by
  have hc := isColimit_map (F := F) (q := square.span (σ ≫ F))
    (by simp [square.span_def]) ((isPushoutSquare_iff σ).1 hσ)
  rw [isPushoutSquare_iff]
  convert hc using 1
  apply coslice.objEquiv.injective
  ext1
  rw [square.objEquiv_cocone, coslice.objEquiv_map_app_coe, square.objEquiv_cocone,
    join.map_id, Category.id_comp, Category.assoc]

end PreservesFiniteColimits

private lemma finite_op_of_finite (K : SSet.{u}) [K.Finite] : K.op.Finite :=
  ⟨Finite.of_injective (fun x : K.op.N ↦ SSet.N.mk (opObjEquiv x.simplex)
    ((opObjEquiv_mem_nonDegenerate_iff K x.simplex).2 x.nonDegenerate)) fun x y h ↦ by
      have hd : x.dim = y.dim := congrArg (·.dim) h
      cases x with | mk d₁ s₁ =>
      cases y with | mk d₂ s₂ =>
      cases hd
      have hs : s₁ = s₂ := by
        apply Subtype.ext
        apply opObjEquiv.injective
        dsimp only [SSet.N.mk] at h
        injection h with h'
        injection h' with _ h''
      subst hs; rfl⟩

/-- The opposite of a map preserves finite limits exactly when the map preserves finite colimits. -/
@[simp]
theorem preservesFiniteLimits_op_iff (F : C ⟶ D) :
    PreservesFiniteLimits (opFunctor.map F) ↔ PreservesFiniteColimits F := by
  constructor
  · intro _
    refine ⟨fun K _ p q h c hc ↦ ?_⟩
    have : K.op.Finite := finite_op_of_finite K
    rw [coslice.isColimit_map_iff_isLimit_op (𝟙 K) F h (opFunctor.map_id K) rfl c]
    exact PreservesFiniteLimits.isLimit_map (F := opFunctor.map F) _
      ((coslice.isColimit_iff_isLimit_op (p := p) c).1 hc)
  · intro _
    refine ⟨fun K _ p q h c hc ↦ ?_⟩
    have : K.op.Finite := finite_op_of_finite K
    let eK : K.op.op ≅ K := opFunctorCompOpFunctorIso.app K
    let p₀ : K.op ⟶ C := opFunctor.preimage (eK.hom ≫ p)
    let q₀ : K.op ⟶ D := opFunctor.preimage (eK.hom ≫ q)
    have hp₀ : eK.hom ≫ p ≫ 𝟙 C.op = opFunctor.map p₀ := by
      rw [Category.comp_id, opFunctor.map_preimage]
    have hq₀ : eK.hom ≫ q ≫ 𝟙 D.op = opFunctor.map q₀ := by
      rw [Category.comp_id, opFunctor.map_preimage]
    have h₀ : 𝟙 K.op ≫ p₀ ≫ F = q₀ := opFunctor.map_injective (by
      rw [Category.id_comp, opFunctor.map_comp, ← hp₀, ← hq₀, Category.comp_id, Category.comp_id,
        Category.assoc, ← h, Category.id_comp])
    let c₀ : (coslice p₀) _⦋0⦌ :=
      (coslice.opSliceIso p₀).inv.app _
        (opObjEquiv.symm ((slice.map eK.hom (𝟙 C.op) hp₀).app _ c))
    have h1 : opObjEquiv ((coslice.opSliceIso p₀).hom.app _ c₀) =
        (slice.map eK.hom (𝟙 C.op) hp₀).app _ c := by
      simp [c₀]
    have hc₀ : coslice.IsColimit p₀ c₀ := by
      rw [coslice.isColimit_iff_isLimit_op, h1]
      exact (slice.isLimit_map_iff_of_isIso eK.hom (𝟙 C.op) hp₀ c).2 hc
    have hres := (coslice.isColimit_map_iff_isLimit_op (𝟙 K.op) F h₀ (opFunctor.map_id _) rfl c₀).1
      (PreservesFiniteColimits.isColimit_map h₀ hc₀)
    have hF : 𝟙 K.op.op ≫ opFunctor.map p₀ ≫ opFunctor.map F = opFunctor.map q₀ := by
      rw [Category.id_comp, ← opFunctor.map_comp, ← h₀, Category.id_comp]
    have heq : (slice.map (𝟙 K.op.op) (opFunctor.map F) hF).app _
        (opObjEquiv ((coslice.opSliceIso p₀).hom.app _ c₀)) =
        (slice.map eK.hom (𝟙 D.op) hq₀).app _
          ((slice.map (𝟙 K) (opFunctor.map F) h).app _ c) := by
      rw [h1, ← ConcreteCategory.comp_apply, ← comp_app, ← ConcreteCategory.comp_apply, ← comp_app,
        slice.map_comp, slice.map_comp]
      congr 1
    rw [heq] at hres
    exact (slice.isLimit_map_iff_of_isIso eK.hom (𝟙 D.op) hq₀ _).1 hres

/-- The opposite of a map preserves finite colimits exactly when the map preserves finite limits. -/
@[simp]
theorem preservesFiniteColimits_op_iff (F : C ⟶ D) :
    PreservesFiniteColimits (opFunctor.map F) ↔ PreservesFiniteLimits F := by
  rw [← preservesFiniteLimits_op_iff]
  constructor <;> intro _ <;> refine ⟨fun K _ p q h c hc ↦ ?_⟩
  · let eC : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
    let eD : D.op.op ≅ D := opFunctorCompOpFunctorIso.app D
    have hnat : eC.inv ≫ opFunctor.map (opFunctor.map F) = F ≫ eD.inv :=
      opFunctorCompOpFunctorIso.inv.naturality F
    have hq : 𝟙 K ≫ (p ≫ eC.inv) ≫ opFunctor.map (opFunctor.map F) = q ≫ eD.inv := by
      rw [Category.id_comp, Category.assoc, hnat, ← Category.assoc, ← h, Category.id_comp,
        Category.assoc]
    have hc' := PreservesFiniteLimits.isLimit_map (F := opFunctor.map (opFunctor.map F)) hq
      ((slice.isLimit_map_iff_of_isIso (q := p ≫ eC.inv) (𝟙 K) eC.inv (by simp) c).2 hc)
    have hcmp : (slice.map (𝟙 K) (opFunctor.map (opFunctor.map F)) hq).app _
        ((slice.map (𝟙 K) eC.inv (by simp : 𝟙 K ≫ p ≫ eC.inv = p ≫ eC.inv)).app _ c) =
        (slice.map (𝟙 K) eD.inv (by simp : 𝟙 K ≫ q ≫ eD.inv = q ≫ eD.inv)).app _
          ((slice.map (𝟙 K) F h).app _ c) := by
      rw [← ConcreteCategory.comp_apply, ← comp_app, ← ConcreteCategory.comp_apply, ← comp_app,
        slice.map_comp, slice.map_comp]
      congr 1
    rw [hcmp] at hc'
    exact (slice.isLimit_map_iff_of_isIso (q := q ≫ eD.inv) (𝟙 K) eD.inv (by simp) _).1 hc'
  · let eC : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
    let eD : D.op.op ≅ D := opFunctorCompOpFunctorIso.app D
    have hnat : eC.hom ≫ F = opFunctor.map (opFunctor.map F) ≫ eD.hom :=
      (opFunctorCompOpFunctorIso.hom.naturality F).symm
    have hq : 𝟙 K ≫ (p ≫ eC.hom) ≫ F = q ≫ eD.hom := by
      rw [Category.id_comp, Category.assoc, hnat, ← Category.assoc, ← h, Category.id_comp,
        Category.assoc]
    have hc' := PreservesFiniteLimits.isLimit_map (F := F) hq
      ((slice.isLimit_map_iff_of_isIso (q := p ≫ eC.hom) (𝟙 K) eC.hom (by simp) c).2 hc)
    have hcmp : (slice.map (𝟙 K) F hq).app _
        ((slice.map (𝟙 K) eC.hom (by simp : 𝟙 K ≫ p ≫ eC.hom = p ≫ eC.hom)).app _ c) =
        (slice.map (𝟙 K) eD.hom (by simp : 𝟙 K ≫ q ≫ eD.hom = q ≫ eD.hom)).app _
          ((slice.map (𝟙 K) (opFunctor.map (opFunctor.map F)) h).app _ c) := by
      rw [← ConcreteCategory.comp_apply, ← comp_app, ← ConcreteCategory.comp_apply, ← comp_app,
        slice.map_comp, slice.map_comp]
      congr 1
    rw [hcmp] at hc'
    exact (slice.isLimit_map_iff_of_isIso (q := q ≫ eD.hom) (𝟙 K) eD.hom (by simp) _).1 hc'

/-! ### Colimits indexed by standard simplices -/

namespace stdSimplex

/-- The inclusion of the last vertex `Δ[0] ⟶ Δ[n]` is a right anodyne extension: `contractionLast`
exhibits it as a retract of the pushout-product of `const (last n)` with `Λ[1, 1] ⟶ Δ[1]`. -/
lemma rightAnodyneExtensions_const_last (n : ℕ) :
    rightAnodyneExtensions
      (SSet.const (obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ (Δ[n] : SSet.{u})) := by
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (obj₀Equiv.symm (Fin.last n))
  have : Mono i := mono_of_mono_fac (stdSimplex.isTerminalObj₀.hom_ext
    (i ≫ stdSimplex.isTerminalObj₀.from Δ[n]) (𝟙 Δ[0]))
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i Λ[1, 1].ι
  have hsq : rightAnodyneExtensions sq.ι :=
    rightAnodyneExtensions_pushoutObjObjι sq (.horn_ι (by decide))
  refine rightAnodyneExtensions.of_retract ?_ hsq
  let s : Δ[0] ⟶ sq.pt := ι₀ ≫ sq.inr
  let r : sq.pt ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from sq.pt
  refine { i := Arrow.homMk s ι₀ ?_, r := Arrow.homMk r (contractionLast n).h ?_, retract := ?_ }
  · dsimp [s]
    rw [Category.assoc, sq.inr_ι, curriedTensor_map_app]
    ext : 1 <;> simp [i, ι₀, comp_const]
  · refine sq.hom_ext ?_ ?_
    · dsimp [r]
      rw [sq.inl_ι_assoc, curriedTensor_obj_map, whiskerLeft_horn_one_ι, Category.assoc]
      have h1 : lift (𝟙 Δ[n]) (SSet.const (obj₀Equiv.symm 1)) ≫ (contractionLast n).h =
          SSet.const (obj₀Equiv.symm (Fin.last n)) := (contractionLast n).h₁
      rw [h1, comp_const]
    · dsimp [r]
      rw [sq.inr_ι_assoc, curriedTensor_map_app]
      have h : i ▷ Δ[1] = lift (SSet.const (obj₀Equiv.symm (Fin.last n))) (snd Δ[0] Δ[1]) := by
        ext : 1 <;> simp [i, comp_const]
      rw [h, lift_const_last_contractionLast_h]
  · apply Arrow.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact (contractionLast n).h₀

end stdSimplex

namespace coslice

/-- The degenerate edge at a vertex `y` of `C`, viewed as a vertex of the coslice `C_{y/}`. -/
noncomputable def idVertex (y : C _⦋0⦌) : (coslice (const y : Δ[0] ⟶ C)) _⦋0⦌ :=
  objEquiv.symm ⟨const y, comp_const _ _⟩

@[simp]
lemma π_idVertex (y : C _⦋0⦌) : (π (const y : Δ[0] ⟶ C)).app _ (idVertex y) = y := by
  rw [π_app, idVertex, Equiv.apply_symm_apply, comp_const, yonedaEquiv_const]

private lemma preimage_eqToHom_horn_zero {a b : ℕ} (h : a = b) :
    (Λ[a, 0] : (Δ[a] : SSet.{u}).Subcomplex).preimage (eqToHom (by rw [h])) = Λ[b, 0] := by
  subst h
  simp

private lemma preimage_range_map_id_boundary_ι_coneIso (n : ℕ) :
    (Subcomplex.range (join.map (𝟙 (Δ[0] : SSet.{u})) ∂Δ[n].ι)).preimage
      (join.coneIso n).inv = Λ[n + 1, 0] := by
  have h1 : (join.coneIso.{u} n).inv =
      eqToHom (by rw [Nat.zero_add]) ≫ (join.stdSimplexIso 0 n).inv := by
    rw [← cancel_mono (join.stdSimplexIso 0 n).hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_comp_eq, join.coneIso_hom_eq, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [h1, Subcomplex.preimage_comp, join.preimage_range_map_id_boundary_ι n]
  exact preimage_eqToHom_horn_zero (by omega)

private lemma eq_of_stdSimplex_δ_comp {n : ℕ} {f g : (Δ[1] : SSet.{u}) ⟶ Δ[n]}
    (h0 : stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ g)
    (h1 : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) : f = g := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i
  · have h := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[n] ↦ (yonedaEquiv a) 0) h0
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h
    exact h
  · have h := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[n] ↦ (yonedaEquiv a) 0) h1
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h
    exact h

private lemma yonedaEquiv_comp_eqToHom_val {a b : ℕ} (h : a = b) (f : (Δ[0] : SSet.{u}) ⟶ Δ[a]) :
    ((yonedaEquiv (f ≫ (eqToHom (by rw [h]) : (Δ[a] : SSet.{u}) ⟶ Δ[b]))) 0).val =
      ((yonedaEquiv f) 0).val := by
  subst h
  simp

private lemma horn_edge_comp_coneIso_inv (m : ℕ) :
    yonedaEquiv.symm (horn.edge.{u} (m + 2) 0 0 1 (Fin.zero_le _) (by simp)) ≫
      (Subcomplex.isoOfPreimageEq (join.coneIso.{u} (m + 1))
        (preimage_range_map_id_boundary_ι_coneIso.{u} (m + 1))).inv ≫
      (asIso (Subcomplex.toRange (join.map (𝟙 (Δ[0] : SSet.{u})) ∂Δ[m + 1].ι))).inv =
    (join.stdSimplexIso 0 0).inv ≫
      join.map (𝟙 Δ[0]) (yonedaEquiv.symm (boundary.vertex m 0)) := by
  let e := join.coneIso.{u} (m + 1)
  let r := asIso (Subcomplex.toRange (join.map (𝟙 (Δ[0] : SSet.{u})) ∂Δ[m + 1].ι))
  rw [← cancel_mono (join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι), ← cancel_mono e.hom]
  have hr : r.inv ≫ join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι =
      (Subcomplex.range (join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι)).ι := by
    rw [Iso.inv_comp_eq]
    exact (Subcomplex.toRange_ι (join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι)).symm
  rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% hr,
    Subcomplex.isoOfPreimageEq_inv_ι_assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, Category.assoc, ← join.map_comp_assoc, Category.id_comp]
  refine eq_of_stdSimplex_δ_comp ?_ ?_
  · rw [reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc, Category.id_comp]
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun i ↦ ?_
    fin_cases i
    apply Fin.ext
    have hL : ((yonedaEquiv (stdSimplex.δ 1 ≫
        yonedaEquiv.symm (horn.edge.{u} (m + 2) 0 0 1 (Fin.zero_le _) (by simp)) ≫
        Λ[m + 2, 0].ι)) 0).val = 0 := by
      rw [stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    have hR : ((yonedaEquiv (join.inl Δ[0] Δ[m + 1] ≫ e.hom)) 0).val = 0 := by
      simp only [e, join.coneIso_hom_eq, ← Category.assoc]
      rw [yonedaEquiv_comp_eqToHom_val (by omega)]
      exact congrArg Fin.val (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 0) (m := m + 1)
        (0 : Fin 1))
    exact hL.trans hR.symm
  · rw [reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc]
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun i ↦ ?_
    fin_cases i
    apply Fin.ext
    have hL : ((yonedaEquiv (stdSimplex.δ 0 ≫
        yonedaEquiv.symm (horn.edge.{u} (m + 2) 0 0 1 (Fin.zero_le _) (by simp)) ≫
        Λ[m + 2, 0].ι)) 0).val = 1 := by
      rw [stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    have hbv' : yonedaEquiv.symm (boundary.vertex.{u} m 0) ≫ ∂Δ[m + 1].ι =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0) :=
      yonedaEquiv.injective (by
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact (boundary.vertex_val m 0).trans (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl))
    have hR : ((yonedaEquiv ((yonedaEquiv.symm (boundary.vertex m 0) ≫ ∂Δ[m + 1].ι) ≫
        join.inr Δ[0] Δ[m + 1] ≫ e.hom)) 0).val = 1 := by
      simp only [e, join.coneIso_hom_eq, ← Category.assoc]
      rw [yonedaEquiv_comp_eqToHom_val (by omega), hbv', Category.assoc, ← yonedaEquiv_naturality]
      exact congrArg Fin.val (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 0) (m := m + 1)
        (0 : Fin (m + 2)))
    exact hL.trans hR.symm

/-- In a quasicategory `C`, the degenerate edge `id_y` is an initial vertex of the coslice
`C_{y/}` (HTT Lemma 1.2.12.5). -/
lemma isInitialVertex_idVertex [C.Quasicategory] (y : C _⦋0⦌) :
    (coslice (const y : Δ[0] ⟶ C)).IsInitialVertex (idVertex y) := by
  rw [isInitialVertex_iff]
  intro m σ₀ hσ₀
  let e := join.coneIso.{u} (m + 1)
  let τ₀ : join Δ[0] ∂Δ[m + 1] ⟶ C := (homEquiv σ₀).val
  have hτ₀ : join.inl _ _ ≫ τ₀ = const y := (homEquiv σ₀).property
  have hpre := preimage_range_map_id_boundary_ι_coneIso.{u} (m + 1)
  let j := Subcomplex.isoOfPreimageEq e hpre
  let r := asIso (Subcomplex.toRange (join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι))
  let f : (Λ[m + 2, 0] : SSet.{u}) ⟶ C := j.inv ≫ r.inv ≫ τ₀
  have hf_eq : j.hom ≫ f = r.inv ≫ τ₀ := by simp [f]
  have hfe : (Edge.mk' (f.app _
      (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)))).IsEquivalence := by
    have h0 : (yonedaEquiv.symm (boundary.vertex m 0) : Δ[0] ⟶ ∂Δ[m + 1]) ≫ σ₀ =
        const (idVertex y) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_const, Equiv.apply_symm_apply, hσ₀]
    have h0' : join.map (𝟙 Δ[0]) (yonedaEquiv.symm (boundary.vertex m 0)) ≫ τ₀ = const y := by
      have := congrArg Subtype.val (congrArg homEquiv h0)
      rw [homEquiv_comp_coe] at this
      refine this.trans ?_
      have hcy : (const (idVertex y) : Δ[0] ⟶ coslice (const y)) =
          yonedaEquiv.symm (idVertex y) := (yonedaEquiv_symm_zero _).symm
      rw [hcy, ← objEquiv_apply, idVertex, Equiv.apply_symm_apply]
    have heq : f.app _ (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)) = (Edge.id y).edge := by
      apply yonedaEquiv.symm.injective
      rw [← yonedaEquiv_symm_comp, show f = j.inv ≫ r.inv ≫ τ₀ from rfl, ← Category.assoc,
        Category.assoc (yonedaEquiv.symm _), reassoc_of% horn_edge_comp_coneIso_inv m, h0',
        comp_const, Edge.id_edge]
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ ↦ C.map g.op y) (Subsingleton.elim _ _)
    exact (Edge.isEquivalence_iff_of_edge_eq (by rw [Edge.mk'_edge, heq])).2
      (Edge.isEquivalence_id y)
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling_zero f hfe
  have hcomp : join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι ≫ e.hom ≫ σ = τ₀ := by
    rw [← Subcomplex.toRange_ι (join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι), Category.assoc,
      ← Subcomplex.isoOfPreimageEq_hom_ι_assoc e hpre, ← hσ, hf_eq]
    exact Iso.hom_inv_id_assoc r τ₀
  refine ⟨homEquiv.symm ⟨e.hom ≫ σ, ?_⟩, ?_⟩
  · have hinl : join.inl Δ[0] Δ[m + 1] =
        join.inl Δ[0] ∂Δ[m + 1] ≫ join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι := by
      rw [join.inl_map, Category.id_comp]
    rw [hinl, Category.assoc, hcomp, hτ₀]
  · apply hom_ext
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, hcomp]

/-- In a quasicategory `C`, every map `F : C ⟶ D` to a quasicategory `D` preserves initial vertices
of `C_{y/}` (the colimit cocones of a `Δ[0]`-diagram). -/
lemma isInitialVertex_map_const [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) (y : C _⦋0⦌)
    {q : Δ[0] ⟶ D} (hq : 𝟙 Δ[0] ≫ const y ≫ F = q)
    {c : (coslice (const y : Δ[0] ⟶ C)) _⦋0⦌}
    (hc : (coslice (const y : Δ[0] ⟶ C)).IsInitialVertex c) :
    (coslice q).IsInitialVertex ((map (𝟙 Δ[0]) F hq).app _ c) := by
  obtain rfl : q = const (F.app _ y) := by rw [← hq, Category.id_comp, const_comp]
  obtain ⟨e⟩ := (isInitialVertex_idVertex y).nonempty_edge c
  have he : e.IsEquivalence :=
    let ⟨I⟩ := (isInitialVertex_idVertex y).nonempty_invStruct hc e
    I.isEquivalence
  have hid : (map (𝟙 Δ[0]) F hq).app _ (idVertex y) = idVertex (F.app _ y) := by
    apply objEquiv.injective
    ext1
    rw [objEquiv_map_app_coe, idVertex, idVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      join.map_id, Category.id_comp, const_comp]
  exact (isInitialVertex_iff_of_isEquivalence ((e.map (map (𝟙 Δ[0]) F hq)).ofEq hid rfl)
    ((Edge.isEquivalence_ofEq_iff hid rfl).2 (he.map _))).1 (isInitialVertex_idVertex (F.app _ y))

/-- Every map `F : C ⟶ D` between quasicategories preserves colimit cocones of diagrams indexed by
a standard simplex `Δ[n]`. -/
lemma isColimit_map_stdSimplex [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) {n : ℕ}
    {p : Δ[n] ⟶ C} {q : Δ[n] ⟶ D} (h : 𝟙 Δ[n] ≫ p ≫ F = q) {c : (coslice p) _⦋0⦌}
    (hc : IsColimit p c) : IsColimit q ((map (𝟙 Δ[n]) F h).app _ c) := by
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[n] := const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  have hi : rightAnodyneExtensions i := stdSimplex.rightAnodyneExtensions_const_last n
  have hrlpC : (monomorphisms SSet.{u}).rlp (map (p := p) (q := i ≫ p) i (𝟙 C) (by simp)) :=
    rlp_map_of_rightAnodyneExtensions p hi
  have hrlpD : (monomorphisms SSet.{u}).rlp (map (p := q) (q := i ≫ q) i (𝟙 D) (by simp)) :=
    rlp_map_of_rightAnodyneExtensions q hi
  rw [isColimit_iff, ← isInitialVertex_app_iff_of_rlp_monomorphisms hrlpD]
  rw [isColimit_iff, ← isInitialVertex_app_iff_of_rlp_monomorphisms hrlpC] at hc
  have hsq : map (𝟙 Δ[n]) F h ≫ map (p := q) (q := i ≫ q) i (𝟙 D) (by simp) =
      map (p := p) (q := i ≫ p) i (𝟙 C) (by simp) ≫ map (𝟙 Δ[0]) F
        (by rw [Category.id_comp, Category.assoc, ← Category.id_comp (p ≫ F), h]) := by
    rw [map_comp, map_comp]
    exact map_eq_map (by simp) (by simp) _ _
  have happ := ConcreteCategory.congr_hom (congr_app hsq _) c
  simp only [comp_app, ConcreteCategory.comp_apply] at happ
  rw [happ]
  let y : C _⦋0⦌ := p.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n))
  have hip : i ≫ p = const y := const_comp _ _
  have hF := isInitialVertex_map_const F y (q := i ≫ q)
    (by rw [Category.id_comp, ← hip, Category.assoc, ← Category.id_comp (p ≫ F), h])
    ((isInitialVertex_iff_of_iso (asIso (map (𝟙 Δ[0]) (𝟙 C) (by simp [hip]) :
      coslice (i ≫ p) ⟶ coslice (const y))) _).2 hc)
  have hcomm : (map (𝟙 Δ[0]) (𝟙 C) (by simp [hip]) :
      coslice (i ≫ p) ⟶ coslice (const y)) ≫
      map (𝟙 Δ[0]) F
        (by rw [Category.id_comp, ← hip, Category.assoc, ← Category.id_comp (p ≫ F), h]) =
      map (𝟙 Δ[0]) F (by rw [Category.id_comp, Category.assoc, ← Category.id_comp (p ≫ F), h]) := by
    rw [map_comp]
    exact map_eq_map (by simp) (by simp) _ _
  simp only [asIso_hom] at hF
  rwa [← ConcreteCategory.comp_apply, ← comp_app, hcomm] at hF

/-! ### Colimit preservation across a pushout of shapes -/

namespace ComparisonSpan

section Map

variable {A B D' K X Y : SSet.{u}} {t : A ⟶ B} {l : A ⟶ D'} {r : B ⟶ K} {b : D' ⟶ K}
  {sq : IsPushout t l r b} {p : K ⟶ X} (F : ComparisonSpan sq p) (G : X ⟶ Y)

/-- **Colimit preservation across a pushout of shapes** (HTT Proposition 4.4.2.2). If `G : X ⟶ Y`
between quasicategories preserves colimit cocones on the three pieces of a pushout `K = B ⨿_A D'`
(with `A ⟶ D'` a monomorphism) and preserves pushout squares, then `G` preserves colimit cocones
under `p : K ⟶ X` whenever the three restrictions of `p` admit colimit cocones in `X`. -/
theorem isColimit_map_of_isPushout [Quasicategory X] [Quasicategory Y] [Mono l]
    (hL : IsColimit (r ≫ p) F.coconeLeft) (hR : IsColimit (b ≫ p) F.coconeRight)
    (hA : IsColimit (l ≫ b ≫ p) (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ F.span)))
    (hGL : IsColimit (r ≫ p ≫ G) (F.map G).coconeLeft)
    (hGR : IsColimit (b ≫ p ≫ G) (F.map G).coconeRight)
    (hGA : IsColimit (l ≫ b ≫ p ≫ G)
      (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ (F.map G).span)))
    (hpush : ∀ σ : Δ[1] ⊗ Δ[1] ⟶ X, IsPushoutSquare σ → IsPushoutSquare (σ ≫ G))
    {c : (coslice p) _⦋0⦌} (hc : IsColimit p c) :
    IsColimit (p ≫ G) ((coslice.map (𝟙 K) G (Category.id_comp _)).app _ c) := by
  obtain ⟨w, rfl⟩ := exists_app_eq_of_rlp (F.rlp_toCoslice hL hR hA) c
  have hpt : IsColimit F.pointSpan (F.toCoslicePointSpan.app _ w) :=
    (F.isColimit_toCoslice_iff hL hR hA w).1 hc
  have hptG : IsColimit (F.map G).pointSpan
      ((F.map G).toCoslicePointSpan.app _ ((F.mapCocones G).app _ w)) := by
    rw [← ConcreteCategory.comp_apply, ← comp_app, F.mapCocones_toCoslicePointSpan,
      comp_app, ConcreteCategory.comp_apply]
    let σ : Δ[1] ⊗ Δ[1] ⟶ X :=
      square.coconeIso.inv ≫ (coslice.objEquiv (F.toCoslicePointSpan.app _ w)).val
    have hσspan : square.span σ = F.pointSpan := by
      dsimp only [σ]
      rw [square.span_def, Iso.hom_inv_id_assoc,
        (coslice.objEquiv (F.toCoslicePointSpan.app _ w)).property]
    have hσ : IsPushoutSquare σ := by
      rw [isPushoutSquare_iff_isColimit hσspan]
      convert hpt
      apply coslice.objEquiv.injective
      ext1
      rw [Equiv.apply_symm_apply]
      dsimp only [σ]
      rw [Iso.hom_inv_id_assoc]
    have hσG : IsPushoutSquare (σ ≫ G) := hpush σ hσ
    have hσG_span : square.span (σ ≫ G) = (F.map G).pointSpan := by
      simp only [map_pointSpan, ← hσspan, square.span_def, Category.assoc]
    have hcoc : (coslice.map (𝟙 _) G (by rw [Category.id_comp, map_pointSpan])).app _
        (F.toCoslicePointSpan.app _ w) =
        coslice.objEquiv.symm ⟨square.coconeIso.hom ≫ σ ≫ G,
          (square.span_def (σ ≫ G)).symm.trans hσG_span⟩ := by
      apply coslice.objEquiv.injective
      ext1
      rw [coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp]
      dsimp only [σ]
      rw [← Category.assoc, Iso.hom_inv_id_assoc]
    rw [hcoc]
    exact (isPushoutSquare_iff_isColimit hσG_span).1 hσG
  have hres := ((F.map G).isColimit_toCoslice_iff hGL hGR hGA ((F.mapCocones G).app _ w)).2 hptG
  rwa [← ConcreteCategory.comp_apply, ← comp_app, F.mapCocones_toCoslice, comp_app,
    ConcreteCategory.comp_apply] at hres

end Map

end ComparisonSpan

end coslice

/-! ### Removing a top-dimensional nondegenerate simplex -/

section TopSimplex

variable {K : SSet.{u}} {d : ℕ}

private lemma simplex_end_eq_id_of_bijective {n : ℕ} (f : ⦋n⦌ ⟶ ⦋n⦌)
    (hf : Function.Bijective f.toOrderHom) : f = 𝟙 ⦋n⦌ := by
  have hst : StrictMono f.toOrderHom := f.toOrderHom.monotone.strictMono_of_injective hf.1
  have hfix : ∀ k (i : Fin (n + 1)), n - i.val = k → f.toOrderHom i = i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      apply le_antisymm _ (hst.id_le i)
      by_contra hlt
      have hgt : i < f.toOrderHom i := lt_of_not_ge hlt
      have hlt_k : n - (f.toOrderHom i).val < k := by omega
      have hfix' : f.toOrderHom (f.toOrderHom i) = f.toOrderHom i :=
        ih _ hlt_k (f.toOrderHom i) rfl
      exact hgt.ne' (hf.1 hfix')
  ext i : 3
  exact hfix (n - i.val) i rfl

/-- Given a simplicial set `K` of dimension `< d + 1` and a nondegenerate `d`-simplex `x`, the
subcomplex of `K` consisting of all simplices whose nondegenerate part is not `x`. -/
private def subcomplexWithoutTop [K.HasDimensionLT (d + 1)] (x : K.nonDegenerate d) :
    K.Subcomplex where
  obj n := {s : K.obj n | ¬ ∃ (e : n.unop ⟶ ⦋d⦌) (_ : Epi e), K.map e.op x.val = s}
  map {U V} f s hs := by
    rcases U with ⟨m⟩
    rcases V with ⟨n⟩
    rintro ⟨e, he, h⟩
    obtain ⟨k, e', he', y, hy⟩ := K.exists_nonDegenerate s
    have hEq : K.map e.op x.val = K.map (f.unop ≫ e').op y.val := by
      rw [h, hy, op_comp, Functor.map_comp_apply]; rfl
    let p := factorThruImage (f.unop ≫ e')
    let q := image.ι (f.unop ≫ e')
    have hfac : K.map e.op x.val = K.map p.op (K.map q.op y.val) := by
      rw [hEq, ← Functor.map_comp_apply, ← op_comp, image.fac]
    obtain ⟨k', p', hp', z, hz⟩ := K.exists_nonDegenerate (K.map q.op y.val)
    have hEq' : K.map e.op x.val = K.map (p ≫ p').op z.val := by
      rw [hfac, hz, op_comp, Functor.map_comp_apply]
    have : Epi (p ≫ p') := epi_comp p p'
    obtain rfl : d = k' := K.unique_nonDegenerate_dim _ e x rfl (p ≫ p') z hEq'
    have hzx : x = z := K.unique_nonDegenerate_simplex _ e x rfl (p ≫ p') z hEq'
    have hk_le : k ≤ d := Nat.lt_succ_iff.1 (K.dim_lt_of_nonDegenerate y (d + 1))
    have hlen1 : d ≤ (image (f.unop ≫ e')).len := SimplexCategory.len_le_of_epi p'
    have hlen2 : (image (f.unop ≫ e')).len ≤ k := SimplexCategory.len_le_of_mono q
    obtain rfl : d = k := le_antisymm (hlen1.trans hlen2) hk_le
    have hlen_eq : (image (f.unop ≫ e')).len = d := le_antisymm hlen2 hlen1
    have hIso : image (f.unop ≫ e') = ⦋d⦌ := by
      cases h : image (f.unop ≫ e')
      rw [h] at hlen_eq
      exact congrArg SimplexCategory.mk hlen_eq
    have hq_id : eqToHom hIso.symm ≫ q = 𝟙 ⦋d⦌ := by
      apply simplex_end_eq_id_of_bijective
      exact Finite.injective_iff_bijective.1
        (SimplexCategory.mono_iff_injective.1 (mono_comp _ _))
    have hp'_id : eqToHom hIso.symm ≫ p' = 𝟙 ⦋d⦌ := by
      apply simplex_end_eq_id_of_bijective
      exact Finite.surjective_iff_bijective.1
        (SimplexCategory.epi_iff_surjective.1 (epi_comp _ _))
    have hyx : y = x := by
      rw [hzx]
      apply Subtype.ext
      have h1 : K.map (eqToHom hIso.symm ≫ q).op y.val =
          K.map (eqToHom hIso.symm ≫ p').op z.val := by
        rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hz]
      simpa [hq_id, hp'_id] using h1
    exact hs ⟨e', he', hyx ▸ hy.symm⟩

private lemma not_mem_subcomplexWithoutTop_of_not_mem_boundary [K.HasDimensionLT (d + 1)]
    (x : K.nonDegenerate d) {n : SimplexCategoryᵒᵖ} {s : (Δ[d] : SSet.{u}).obj n}
    (hs : s ∉ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n) :
    (yonedaEquiv.symm x.val).app n s ∉ (subcomplexWithoutTop x).obj n := by
  intro hmem
  rcases n with ⟨m⟩
  have hepi : Epi (stdSimplex.objEquiv s) := by
    simpa [SimplexCategory.epi_iff_surjective, boundary] using! hs
  refine hmem ⟨stdSimplex.objEquiv s, hepi, ?_⟩
  rw [yonedaEquiv_symm_app]

private lemma mem_subcomplexWithoutTop_of_mem_boundary [K.HasDimensionLT (d + 1)]
    (x : K.nonDegenerate d) {n : SimplexCategoryᵒᵖ} {s : (Δ[d] : SSet.{u}).obj n}
    (hs : s ∈ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj n) :
    (yonedaEquiv.symm x.val).app n s ∈ (subcomplexWithoutTop x).obj n := by
  rcases n with ⟨m⟩
  rintro ⟨e, he, h⟩
  let f : m ⟶ ⦋d⦌ := stdSimplex.objEquiv s
  have hEq : K.map e.op x.val = K.map f.op x.val := by
    rw [h, yonedaEquiv_symm_app]
  let p := factorThruImage f
  let q := image.ι f
  have hfac : K.map e.op x.val = K.map p.op (K.map q.op x.val) := by
    rw [hEq, ← Functor.map_comp_apply, ← op_comp, image.fac]
  obtain ⟨k', p', hp', z, hz⟩ := K.exists_nonDegenerate (K.map q.op x.val)
  have hEq' : K.map e.op x.val = K.map (p ≫ p').op z.val := by
    rw [hfac, hz, op_comp, Functor.map_comp_apply]
  have : Epi (p ≫ p') := epi_comp p p'
  obtain rfl : d = k' := K.unique_nonDegenerate_dim _ e x rfl (p ≫ p') z hEq'
  have hlen1 : d ≤ (image f).len := SimplexCategory.len_le_of_epi p'
  have hlen2 : (image f).len ≤ d := SimplexCategory.len_le_of_mono q
  have hlen_eq : (image f).len = d := le_antisymm hlen2 hlen1
  have hIso : image f = ⦋d⦌ := by
    cases h' : image f
    rw [h'] at hlen_eq
    exact congrArg SimplexCategory.mk hlen_eq
  have hq_epi : Epi q := by
    have : Epi (eqToHom hIso.symm ≫ q) := by
      rw [simplex_end_eq_id_of_bijective _ (Finite.injective_iff_bijective.1
        (SimplexCategory.mono_iff_injective.1 (mono_comp _ _)))]
      infer_instance
    exact epi_of_epi (eqToHom hIso.symm) q
  have hf_epi : Epi f := by
    rw [← image.fac f]
    exact epi_comp p q
  have hnot : ¬ Epi f := by
    simpa [SimplexCategory.epi_iff_surjective, boundary] using! hs
  exact hnot hf_epi

private def boundaryToSubcomplexWithoutTop [K.HasDimensionLT (d + 1)] (x : K.nonDegenerate d) :
    (∂Δ[d] : SSet.{u}) ⟶ subcomplexWithoutTop x where
  app n := TypeCat.ofHom fun s ↦ ⟨(yonedaEquiv.symm x.val).app n s.val,
    mem_subcomplexWithoutTop_of_mem_boundary x s.property⟩
  naturality _ _ f := by
    ext s
    exact Subtype.ext (by simp)

private lemma isPullback_subcomplexWithoutTop [K.HasDimensionLT (d + 1)] (x : K.nonDegenerate d) :
    IsPullback (boundaryToSubcomplexWithoutTop x) ∂Δ[d].ι
      (subcomplexWithoutTop x).ι (yonedaEquiv.symm x.val) := by
  have hw : boundaryToSubcomplexWithoutTop x ≫ (subcomplexWithoutTop x).ι =
      ∂Δ[d].ι ≫ yonedaEquiv.symm x.val := by ext n s; rfl
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦ {
      app n := TypeCat.ofHom fun y ↦ ⟨s.snd.app n y, by
        by_contra hnot
        have h1 := not_mem_subcomplexWithoutTop_of_not_mem_boundary x hnot
        have h2 : (yonedaEquiv.symm x.val).app n (s.snd.app n y) = (s.fst.app n y).val := by
          simpa using congrArg (fun f : s.pt ⟶ K ↦ f.app n y) s.condition.symm
        exact h1 (h2 ▸ (s.fst.app n y).property)⟩
      naturality n m f := by
        ext y
        exact Subtype.ext (by simp) })
    (fun s ↦ by
      ext n y
      simpa [boundaryToSubcomplexWithoutTop] using
        congrArg (fun f : s.pt ⟶ K ↦ f.app n y) s.condition.symm)
    (fun s ↦ by ext n y; rfl)
    (fun s m _ hm₂ ↦ by
      ext n y
      simpa using congrArg (fun f : s.pt ⟶ Δ[d] ↦ f.app n y) hm₂))

private lemma isPushout_subcomplexWithoutTop [K.HasDimensionLT (d + 1)] (x : K.nonDegenerate d) :
    IsPushout (boundaryToSubcomplexWithoutTop x) ∂Δ[d].ι
      (subcomplexWithoutTop x).ι (yonedaEquiv.symm x.val) where
  w := by ext n s; rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ fun ⟨⟨n⟩⟩ ↦ by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).invFun (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono'
      ((isPullback_subcomplexWithoutTop x).map ((evaluation _ _).obj _)) ?_ ?_
    · ext s
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      by_cases hs : s ∈ (subcomplexWithoutTop x).obj (op ⦋n⦌)
      · exact Or.inl ⟨⟨s, hs⟩, rfl⟩
      · change ¬ ¬ ∃ (e : ⦋n⦌ ⟶ ⦋d⦌) (_ : Epi e), K.map e.op x.val = s at hs
        push Not at hs
        obtain ⟨e, -, rfl⟩ := hs
        exact Or.inr ⟨stdSimplex.objEquiv.symm e, by dsimp; simp⟩
    · dsimp
      intro s₁ s₂ hs₁ hs₂ h
      have hnot₁ : s₁ ∉ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj (op ⦋n⦌) :=
        fun hm ↦ hs₁ ⟨⟨s₁, hm⟩, rfl⟩
      have hnot₂ : s₂ ∉ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj (op ⦋n⦌) :=
        fun hm ↦ hs₂ ⟨⟨s₂, hm⟩, rfl⟩
      have : Epi (stdSimplex.objEquiv s₁) := by
        simpa [SimplexCategory.epi_iff_surjective, boundary] using! hnot₁
      have : Epi (stdSimplex.objEquiv s₂) := by
        simpa [SimplexCategory.epi_iff_surjective, boundary] using! hnot₂
      have hEq : K.map (stdSimplex.objEquiv s₁).op x.val =
          K.map (stdSimplex.objEquiv s₂).op x.val := by
        simpa [yonedaEquiv_symm_app] using h
      exact stdSimplex.objEquiv.injective
        (K.unique_nonDegenerate_map _ (stdSimplex.objEquiv s₁) x rfl
          (stdSimplex.objEquiv s₂) x hEq)⟩

private lemma hasDimensionLT_subcomplexWithoutTop [K.HasDimensionLT (d + 1)]
    (x : K.nonDegenerate d) : (subcomplexWithoutTop x : SSet.{u}).HasDimensionLT (d + 1) where
  degenerate_eq_top m hm := Set.eq_univ_of_forall fun s ↦ by
    by_contra hnd
    have hndK : s.val ∈ K.nonDegenerate m :=
      ((subcomplexWithoutTop x).mem_nonDegenerate_iff s).1 hnd
    exact (K.dim_lt_of_nonDegenerate ⟨s.val, hndK⟩ (d + 1)).not_ge hm

private lemma card_nonDegenerate_subcomplexWithoutTop_lt [K.Finite] [K.HasDimensionLT (d + 1)]
    (x : K.nonDegenerate d) :
    Nat.card ((subcomplexWithoutTop x : SSet.{u}).nonDegenerate d) <
      Nat.card (K.nonDegenerate d) := by
  classical
  let f : (subcomplexWithoutTop x : SSet.{u}).nonDegenerate d → K.nonDegenerate d :=
    fun s ↦ ⟨s.val.val, ((subcomplexWithoutTop x).mem_nonDegenerate_iff s.val).1 s.property⟩
  have hf : Function.Injective f := fun s₁ s₂ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun a : K.nonDegenerate d ↦ a.val) h))
  have hnot : x ∉ Set.range f := by
    rintro ⟨s, hs⟩
    have hmem : x.val ∈ (subcomplexWithoutTop x).obj (op ⦋d⦌) :=
      (congrArg Subtype.val hs) ▸ s.val.property
    exact hmem ⟨𝟙 ⦋d⦌, inferInstance, by simp⟩
  have : _root_.Finite (K.nonDegenerate d) := inferInstance
  let _ := Fintype.ofFinite (K.nonDegenerate d)
  let _ := Fintype.ofFinite ((subcomplexWithoutTop x : SSet.{u}).nonDegenerate d)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hlt : (Finset.univ.image f).card < (Finset.univ : Finset (K.nonDegenerate d)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h ↦ by
      have : x ∈ Finset.univ.image f := h ▸ Finset.mem_univ x
      rw [Finset.mem_image] at this
      obtain ⟨s, -, hs⟩ := this
      exact hnot ⟨s, hs⟩⟩)
  rwa [Finset.card_image_of_injective _ hf] at hlt

private lemma hasDimensionLT_of_nonDegenerate_isEmpty [K.HasDimensionLT (d + 1)]
    (h : IsEmpty (K.nonDegenerate d)) : K.HasDimensionLT d where
  degenerate_eq_top m hm := Set.eq_univ_of_forall fun s ↦ by
    by_contra hnd
    by_cases hmd : m = d
    · subst hmd
      exact h.false ⟨s, hnd⟩
    · exact (K.dim_lt_of_nonDegenerate ⟨s, hnd⟩ (d + 1)).not_ge (by omega)

private lemma not_nonempty_of_hasDimensionLT_zero [K.HasDimensionLT 0] : ¬ K.Nonempty := by
  rintro ⟨x⟩
  have hnd : x ∈ K.nonDegenerate 0 := by simp [nonDegenerate]
  exact Nat.not_lt_zero 0 (K.dim_lt_of_nonDegenerate ⟨x, hnd⟩ 0)

end TopSimplex

/-! ### Preservation of finite colimits and finite limits (HTT Proposition 4.4.2.7) -/

section Characterization

/-- Inner induction step of HTT Proposition 4.4.2.7: assuming preservation for dimension `< d`,
induct on the number of nondegenerate `d`-simplices to get preservation for dimension `< d + 1`. -/
private lemma isColimit_map_of_hasDimensionLT_succ [Quasicategory C] [Quasicategory D] (F : C ⟶ D)
    (hcolim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ c, coslice.IsColimit p c)
    (hpush : ∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPushoutSquare σ → IsPushoutSquare (σ ≫ F)) {d : ℕ}
    (ihd : ∀ (K : SSet.{u}) [K.Finite] [K.HasDimensionLT d] (p : K ⟶ C) {c : (coslice p) _⦋0⦌},
      coslice.IsColimit p c →
      coslice.IsColimit (p ≫ F) ((coslice.map (𝟙 K) F (Category.id_comp _)).app _ c)) :
    ∀ (k : ℕ) (L : SSet.{u}) [L.Finite] [L.HasDimensionLT (d + 1)],
      Nat.card (L.nonDegenerate d) ≤ k →
      ∀ (q : L ⟶ C) {c : (coslice q) _⦋0⦌}, coslice.IsColimit q c →
        coslice.IsColimit (q ≫ F) ((coslice.map (𝟙 L) F (Category.id_comp _)).app _ c)
  | 0, L, _, _, hcard, q, _, hc => by
      have hempty : IsEmpty (L.nonDegenerate d) :=
        (Nat.card_eq_zero.1 (Nat.le_zero.1 hcard)).resolve_right
          (not_infinite_iff_finite.2 inferInstance)
      have : L.HasDimensionLT d := hasDimensionLT_of_nonDegenerate_isEmpty hempty
      exact ihd L q hc
  | k + 1, L, _, _, hcard, q, _, hc => by
      by_cases hempty : IsEmpty (L.nonDegenerate d)
      · have : L.HasDimensionLT d := hasDimensionLT_of_nonDegenerate_isEmpty hempty
        exact ihd L q hc
      · rw [not_isEmpty_iff] at hempty
        obtain ⟨x⟩ := hempty
        let B : SSet.{u} := subcomplexWithoutTop x
        have hsq := isPushout_subcomplexWithoutTop x
        have : B.Finite := finite_of_mono (subcomplexWithoutTop x).ι
        have : B.HasDimensionLT (d + 1) := hasDimensionLT_subcomplexWithoutTop x
        have hcardB : Nat.card (B.nonDegenerate d) ≤ k :=
          Nat.lt_succ_iff.1 ((card_nonDegenerate_subcomplexWithoutTop_lt x).trans_le hcard)
        obtain ⟨cB, hcB⟩ := hcolim B ((subcomplexWithoutTop x).ι ≫ q)
        obtain ⟨cD, hcD⟩ := hcolim Δ[d] (yonedaEquiv.symm x.val ≫ q)
        obtain ⟨cA, hcA⟩ := hcolim ∂Δ[d] (∂Δ[d].ι ≫ yonedaEquiv.symm x.val ≫ q)
        obtain ⟨G, hGB, hGD, hGA⟩ := coslice.ComparisonSpan.exists_of_isColimit hsq q cB cD hcA
        have hGB' : coslice.IsColimit _ G.coconeLeft := hGB ▸ hcB
        have hGD' : coslice.IsColimit _ G.coconeRight := hGD ▸ hcD
        have hGA' : coslice.IsColimit _ (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ G.span)) :=
          hGA ▸ hcA
        have hFG_L : coslice.IsColimit _ (G.map F).coconeLeft := by
          rw [coslice.ComparisonSpan.map_coconeLeft]
          have hres := isColimit_map_of_hasDimensionLT_succ F hcolim hpush ihd k B hcardB
            ((subcomplexWithoutTop x).ι ≫ q) hGB'
          have hcomp : coslice.map (p := (subcomplexWithoutTop x).ι ≫ q)
              (q := (subcomplexWithoutTop x).ι ≫ q ≫ F) (𝟙 B) F
              (by dsimp only [B]; simp [Category.assoc]) =
              coslice.map (𝟙 B) F (Category.id_comp _) ≫
                coslice.map (𝟙 B) (𝟙 D) (by dsimp only [B]; simp [Category.assoc]) := by
            rw [coslice.map_comp]; exact coslice.map_eq_map (by simp) (by simp) _ _
          rw [hcomp, comp_app, ConcreteCategory.comp_apply]
          exact (coslice.isColimit_map_iff_of_isIso (𝟙 B) (𝟙 D)
            (by dsimp only [B]; simp [Category.assoc]) _).2 hres
        have hFG_R : coslice.IsColimit _ (G.map F).coconeRight := by
          rw [coslice.ComparisonSpan.map_coconeRight]
          exact coslice.isColimit_map_stdSimplex F (by simp [Category.assoc]) hGD'
        have hFG_A : coslice.IsColimit _
            (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ (G.map F).span)) := by
          have hres := ihd ∂Δ[d] (∂Δ[d].ι ≫ yonedaEquiv.symm x.val ≫ q) hGA'
          have heq : yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ (G.map F).span) =
              (coslice.map (𝟙 (∂Δ[d] : SSet.{u})) F (by simp [Category.assoc])).app _
                (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ G.span)) := by
            rw [coslice.ComparisonSpan.map_span, ← yonedaEquiv_comp, Category.assoc, Category.assoc]
          have hcomp : coslice.map (p := ∂Δ[d].ι ≫ yonedaEquiv.symm x.val ≫ q)
              (q := ∂Δ[d].ι ≫ yonedaEquiv.symm x.val ≫ q ≫ F) (𝟙 (∂Δ[d] : SSet.{u})) F
              (by simp [Category.assoc]) =
              coslice.map (𝟙 (∂Δ[d] : SSet.{u})) F (Category.id_comp _) ≫
                coslice.map (𝟙 (∂Δ[d] : SSet.{u})) (𝟙 D) (by simp [Category.assoc]) := by
            rw [coslice.map_comp]; exact coslice.map_eq_map (by simp) (by simp) _ _
          rw [heq, hcomp, comp_app, ConcreteCategory.comp_apply]
          exact (coslice.isColimit_map_iff_of_isIso (𝟙 (∂Δ[d] : SSet.{u})) (𝟙 D)
            (by simp [Category.assoc]) _).2 hres
        exact G.isColimit_map_of_isPushout F hGB' hGD' hGA' hFG_L hFG_R hFG_A hpush hc

/-- Induction step of HTT Proposition 4.4.2.7: if `C` admits all finite colimits, `F : C ⟶ D`
preserves initial vertices and pushout squares, then `F` preserves colimit cocones of all finite
diagrams of dimension `< d`. -/
private theorem isColimit_map_of_hasDimensionLT [Quasicategory C] [Quasicategory D] (F : C ⟶ D)
    (hcolim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ c, coslice.IsColimit p c)
    (hinit : ∀ x : C _⦋0⦌, C.IsInitialVertex x → D.IsInitialVertex (F.app _ x))
    (hpush : ∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPushoutSquare σ → IsPushoutSquare (σ ≫ F)) :
    ∀ (d : ℕ) (K : SSet.{u}) [K.Finite] [K.HasDimensionLT d] (p : K ⟶ C)
      {c : (coslice p) _⦋0⦌}, coslice.IsColimit p c →
      coslice.IsColimit (p ≫ F) ((coslice.map (𝟙 K) F (Category.id_comp _)).app _ c)
  | 0, K, _, _, p, c, hc => by
      have hK : ¬ K.Nonempty := not_nonempty_of_hasDimensionLT_zero
      rw [coslice.isColimit_iff_isInitialVertex_π p hK] at hc
      rw [coslice.isColimit_iff_isInitialVertex_π (p ≫ F) hK,
        ← ConcreteCategory.comp_apply, ← comp_app, coslice.map_π, comp_app,
        ConcreteCategory.comp_apply]
      exact hinit _ hc
  | d + 1, K, _, _, p, _, hc =>
      isColimit_map_of_hasDimensionLT_succ F hcolim hpush
        (fun L _ _ q _ hq ↦ isColimit_map_of_hasDimensionLT F hcolim hinit hpush d L q hq)
        (Nat.card (K.nonDegenerate d)) K le_rfl p hc

/-- **HTT Proposition 4.4.2.7 (colimits):** a functor `F : C ⟶ D` between quasicategories, where
`C` admits all finite colimits, preserves finite colimits if and only if it preserves initial
vertices and pushout squares. -/
theorem preservesFiniteColimits_iff_of_exists_isColimit [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) (hcolim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ c, coslice.IsColimit p c) :
    PreservesFiniteColimits F ↔
      (∀ x : C _⦋0⦌, C.IsInitialVertex x → D.IsInitialVertex (F.app _ x)) ∧
      (∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPushoutSquare σ → IsPushoutSquare (σ ≫ F)) := by
  refine ⟨fun _ ↦ ⟨fun _ hx ↦ PreservesFiniteColimits.isInitialVertex_map F hx,
    fun _ hσ ↦ PreservesFiniteColimits.isPushoutSquare_map F hσ⟩, fun ⟨hinit, hpush⟩ ↦ ⟨by
      intro K _ p q h c hc
      obtain rfl : q = p ≫ F := by simpa using h.symm
      obtain ⟨d, _⟩ := K.hasDimensionLT_of_finite
      exact isColimit_map_of_hasDimensionLT F hcolim hinit hpush d K p hc⟩⟩

/-- Preserving pullback squares implies preserving limit cones over cospans `Λ[2, 2] ⟶ C`. -/
private lemma isLimit_map_cospan_of_isPullbackSquare_map (F : C ⟶ D)
    (hpb : ∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F))
    {q : (Λ[2, 2] : SSet.{u}) ⟶ C} {c : (slice q) _⦋0⦌} (hc : slice.IsLimit q c) :
    slice.IsLimit (q ≫ F) ((slice.map (𝟙 _) F (Category.id_comp _)).app _ c) := by
  let σ : Δ[1] ⊗ Δ[1] ⟶ C := square.coneIso.inv ≫ (slice.objEquiv c).val
  have hσcospan : square.cospan σ = q := by
    dsimp only [σ]
    rw [square.cospan_def, Iso.hom_inv_id_assoc, (slice.objEquiv c).property]
  have hσ : IsPullbackSquare σ := by
    rw [isPullbackSquare_iff_isLimit hσcospan]
    convert hc
    apply slice.objEquiv.injective
    ext1
    rw [Equiv.apply_symm_apply]
    dsimp only [σ]
    rw [Iso.hom_inv_id_assoc]
  have hσF_cospan : square.cospan (σ ≫ F) = q ≫ F := by
    simp only [← hσcospan, square.cospan_def, Category.assoc]
  have hlim := (isPullbackSquare_iff_isLimit hσF_cospan).1 (hpb σ hσ)
  convert hlim
  apply slice.objEquiv.injective
  ext1
  rw [slice.objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp]
  dsimp only [σ]
  rw [← Category.assoc, Iso.hom_inv_id_assoc]

/-- Translating pullback-square preservation of `F` into pushout-square preservation of
`opFunctor.map F`. -/
private lemma isPushoutSquare_map_op_of_isPullbackSquare_map (F : C ⟶ D)
    (hpb : ∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F))
    (τ : Δ[1] ⊗ Δ[1] ⟶ C.op) (hτ : IsPushoutSquare τ) :
    IsPushoutSquare (τ ≫ opFunctor.{u}.map F) := by
  let e : (Λ[2, 0] : SSet.{u}).op ≅ Λ[2, 2] := horn.opIso 2 0
  let φC : C.op.op ≅ C := opFunctorCompOpFunctorIso.{u}.app C
  let φD : D.op.op ≅ D := opFunctorCompOpFunctorIso.{u}.app D
  let q : (Λ[2, 2] : SSet.{u}) ⟶ C := e.inv ≫ opFunctor.{u}.map (square.span τ) ≫ φC.hom
  have hτ_lim : coslice.IsColimit (square.span τ) (square.cocone τ) := (isPushoutSquare_iff τ).1 hτ
  rw [coslice.isColimit_iff_isLimit_op] at hτ_lim
  let c₁ : (slice (opFunctor.{u}.map (square.span τ))) _⦋0⦌ :=
    (slice _).opObjEquiv ((coslice.opSliceIso _).hom.app _ (square.cocone τ))
  let c₂ : (slice q) _⦋0⦌ := (slice.map e.inv φC.hom rfl).app _ c₁
  have hc₂F := isLimit_map_cospan_of_isPullbackSquare_map F hpb
    ((slice.isLimit_map_iff_of_isIso e.inv φC.hom rfl c₁).2 hτ_lim)
  have hspanF : square.span (τ ≫ opFunctor.{u}.map F) = square.span τ ≫ opFunctor.{u}.map F := by
    simp only [square.span_def, Category.assoc]
  have hnatF : φC.hom ≫ F ≫ φD.inv = opFunctor.{u}.map (opFunctor.{u}.map F) := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    exact (opFunctorCompOpFunctorIso.{u}.hom.naturality F).symm
  have hqF_back : e.hom ≫ (q ≫ F) ≫ φD.inv =
      opFunctor.{u}.map (square.span (τ ≫ opFunctor.{u}.map F)) := by
    rw [hspanF, Functor.map_comp]
    dsimp only [q]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, hnatF]
  have hback := (slice.isLimit_map_iff_of_isIso e.hom φD.inv hqF_back _).2 hc₂F
  have hcocF : square.cocone (τ ≫ opFunctor.{u}.map F) =
      (coslice.map (𝟙 _) (opFunctor.{u}.map F) (by rw [Category.id_comp, hspanF])).app _
        (square.cocone τ) := by
    apply coslice.objEquiv.injective
    ext1
    rw [coslice.objEquiv_map_app_coe, square.objEquiv_cocone, square.objEquiv_cocone,
      join.map_id, Category.id_comp, Category.assoc]
  rw [isPushoutSquare_iff, hcocF,
    coslice.isColimit_map_iff_isLimit_op (𝟙 _) (opFunctor.{u}.map F)
      (by rw [Category.id_comp, hspanF]) (opFunctor.map_id _) rfl]
  convert hback using 1
  dsimp only [c₂, c₁]
  simp only [← ConcreteCategory.comp_apply, ← comp_app, slice.map_comp]
  congr 3
  simp only [Category.id_comp, Iso.hom_inv_id, Category.assoc, hnatF]

/-- **HTT Proposition 4.4.2.7 (limits):** a functor `F : C ⟶ D` between quasicategories, where
`C` admits all finite limits, preserves finite limits if and only if it preserves terminal
vertices and pullback squares. -/
theorem preservesFiniteLimits_iff_of_exists_isLimit [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) (hlim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ c, slice.IsLimit p c) :
    PreservesFiniteLimits F ↔
      (∀ x : C _⦋0⦌, C.IsTerminalVertex x → D.IsTerminalVertex (F.app _ x)) ∧
      (∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F)) := by
  refine ⟨fun _ ↦ ⟨fun _ hx ↦ PreservesFiniteLimits.isTerminalVertex_map F hx,
    fun _ hσ ↦ PreservesFiniteLimits.isPullbackSquare_map F hσ⟩, fun ⟨hterm, hpb⟩ ↦ ?_⟩
  rw [← preservesFiniteColimits_op_iff]
  have hcolim_op : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C.op), ∃ c, coslice.IsColimit p c := by
    intro K _ p
    have : K.op.Finite := finite_op_of_finite K
    let φC : C.op.op ≅ C := opFunctorCompOpFunctorIso.{u}.app C
    obtain ⟨c, hc⟩ := hlim K.op (opFunctor.{u}.map p ≫ φC.hom)
    have hc' : slice.IsLimit (opFunctor.{u}.map p)
        ((slice.map (𝟙 K.op) φC.inv (by simp)).app _ c) :=
      (slice.isLimit_map_iff_of_isIso (𝟙 K.op) φC.inv (by simp) c).2 hc
    refine ⟨(coslice.opSliceIso p).inv.app _ ((slice _).opObjEquiv.symm
      ((slice.map (𝟙 K.op) φC.inv (by simp)).app _ c)), ?_⟩
    rw [coslice.isColimit_iff_isLimit_op]
    simpa using hc'
  refine (preservesFiniteColimits_iff_of_exists_isColimit (opFunctor.{u}.map F) hcolim_op).2
    ⟨fun x hx ↦ ?_, isPushoutSquare_map_op_of_isPullbackSquare_map F hpb⟩
  obtain ⟨y, rfl⟩ := C.opObjEquiv.symm.surjective x
  rw [isInitialVertex_op_iff] at hx
  have hFy : (opFunctor.{u}.map F).app (op ⦋0⦌) (C.opObjEquiv.symm y) =
      D.opObjEquiv.symm (F.app (op ⦋0⦌) y) := rfl
  rw [hFy, isInitialVertex_op_iff]
  exact hterm y hx

end Characterization

end SSet
