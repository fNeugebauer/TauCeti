/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# Cartesian and coCartesian fibrations with groupoidal fibres

A Cartesian fibration is a right fibration precisely when all its fibres are Kan complexes
(HTT Proposition 2.4.2.4). Over a quasicategory, any edge factors through a Cartesian lift
of its image by a vertical equivalence, hence is Cartesian. For a general base, pull back
to the standard simplex of each horn lifting problem. Passing to opposites gives the dual
criterion for left fibrations.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Simplicial

universe u

namespace SSet

open modelCategoryQuillen

variable {X S : SSet.{u}} (p : X ⟶ S)

/-- An edge over the same base edge as a Cartesian lift factors through the lift
by an edge lying in the fibre of its source. -/
lemma Edge.IsCartesian.exists_compStruct {p : X ⟶ S} {x y z : X _⦋0⦌}
    {g : Edge y z} (hg : g.IsCartesian p) (e : Edge x z)
    (he : p.app _ e.edge = p.app _ g.edge) :
    ∃ (f : Edge x y) (c : CompStruct f g e), p.app _ c.simplex = S.σ 0 (p.app _ g.edge) := by
  obtain ⟨f, c, hc⟩ := ((isCartesian_iff_isCoCartesian_opEquiv g p).1 hg).exists_compStruct
    (opEquiv e) (by
      rw [opEquiv_edge, opEquiv_edge, opFunctor_map]
      exact congrArg S.opObjEquiv.symm he)
  obtain ⟨f, rfl⟩ := (@opEquiv X x y).surjective f
  refine ⟨f, CompStruct.opEquiv.symm c, ?_⟩
  rw [CompStruct.opEquiv_symm_simplex]
  rw [op_σ, opEquiv_edge, opFunctor_map] at hc
  exact congrArg S.opObjEquiv hc

/-- The right fibration condition can be checked after base change to every simplex. -/
theorem RightFibration.of_pullback_stdSimplex
    (h : ∀ ⦃n : ℕ⦄ (b : Δ[n] ⟶ S), RightFibration (pullback.snd p b)) : RightFibration p := by
  rw [rightFibration_iff_hasLiftingProperty]
  intro n i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have := (rightFibration_iff_hasLiftingProperty _).1 (h b) i hi
  have sq' : CommSq (pullback.lift a Λ[n, i].ι sq.w) Λ[n, i].ι (pullback.snd p b) (𝟙 _) :=
    ⟨by simp⟩
  exact ⟨⟨⟨sq'.lift ≫ pullback.fst p b, by rw [sq'.fac_left_assoc, pullback.lift_fst],
    by rw [Category.assoc, pullback.condition, sq'.fac_right_assoc, Category.id_comp]⟩⟩⟩

/-- A map of simplicial sets is a right fibration if and only if it is a Cartesian
fibration with Kan fibres (HTT Proposition 2.4.2.4). -/
theorem rightFibration_iff_cartesianFibration_and_kanComplex_fiber :
    RightFibration p ↔ CartesianFibration p ∧ ∀ s, KanComplex (fiber p s : SSet) := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ ↦ inferInstance⟩, ?_⟩
  rintro ⟨hp, h⟩
  apply RightFibration.of_pullback_stdSimplex
  intro n b
  let q := pullback.snd p b
  have : CartesianFibration q := CartesianFibration.of_isPullback (IsPullback.of_hasPullback p b)
  refine (rightFibration_iff_cartesianFibration_and_forall_isCartesian q).2
    ⟨inferInstance, fun x z e ↦ ?_⟩
  obtain ⟨y, g, hg, he⟩ := CartesianFibration.exists_isCartesian_lift (p := q) (e.map q)
  obtain ⟨f, c, hc⟩ := hg.exists_compStruct e he.symm
  let t := (Δ[n] : SSet.{u}).δ 1 (q.app _ g.edge)
  have hf : f.edge ∈ (fiber q t).obj _ := by
    refine mem_fiber_of_app_eq_map _ _ _ (SimplexCategory.σ 0) ?_
    rw [← c.d₂, δ_naturality_apply, hc]
    exact δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := 0) (by decide) _
  have := h (b.app _ t)
  have : KanComplex (fiber q t : SSet) :=
    isFibrant_of_fibration (fiber.isoOfIsPullback (IsPullback.of_hasPullback p b) t).hom
  have hv := (Edge.isEquivalence_of_kanComplex (f.toSubcomplex (fiber q t) hf)).map
    (fiber q t).ι
  have hf' := (Edge.isEquivalence_iff_of_edge_eq (e' := f) rfl).1 hv
  exact Edge.IsCartesian.of_compStruct
    ((Edge.isEquivalence_iff_isCartesian_and_map f q).1 hf').1 hg c

/-- A map of simplicial sets is a left fibration if and only if it is a coCartesian
fibration with Kan fibres. -/
theorem leftFibration_iff_coCartesianFibration_and_kanComplex_fiber :
    LeftFibration p ↔ CoCartesianFibration p ∧ ∀ s, KanComplex (fiber p s : SSet) := by
  refine ⟨fun hp ↦ ⟨((leftFibration_iff_coCartesianFibration_and_forall_isCoCartesian p).1 hp).1,
    fun _ ↦ inferInstance⟩, ?_⟩
  rintro ⟨hp, h⟩
  rw [← rightFibration_opFunctor_map_iff,
    rightFibration_iff_cartesianFibration_and_kanComplex_fiber]
  refine ⟨(coCartesianFibration_iff_cartesianFibration_opFunctor_map p).1 hp, ?_⟩
  intro t
  obtain ⟨s, rfl⟩ := S.opObjEquiv.symm.surjective t
  rw [fiber_opFunctor_map]
  have := h s
  exact isFibrant_of_fibration (Subcomplex.opIso (fiber p s)).inv

end SSet
