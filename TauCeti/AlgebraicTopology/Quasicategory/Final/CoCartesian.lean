/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Model
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Finality of terminal fibres of coCartesian fibrations

If `p : E ⟶ B` is a coCartesian fibration of simplicial sets and `b` is a terminal vertex of `B`,
then the fibre inclusion `(fiber p b).ι : E_b ⟶ E` is final
(`SSet.CoCartesianFibration.isFinal_fiber_ι`). More generally, when `B` is a quasicategory and `b`
is any vertex of `B`, the canonical inclusion `E_b ⟶ E ×_B B_{/b}` into the base change of `p`
along the slice projection `B_{/b} ⟶ B` is final
(`SSet.CoCartesianFibration.isFinal_fiber_toSlicePullback`).

The proof applies the quasicategorical Quillen Theorem A criterion (`SSet.IsFinal`, HTT Theorem
4.1.3.1): for every vertex `e` of `E`, choosing an edge `p e ⟶ b` into the terminal vertex `b` and
a `p`-coCartesian lift `f : e ⟶ e'` produces a vertex of the comma simplicial set
`E_b ×_E E_{e/}` (`SSet.commaFiberVertex`). Using horn filling along the coCartesian edge `f`
(`SSet.Edge.IsCoCartesian.exists_lift_horn_zero`) together with the terminality of `b`, this vertex
is initial in `E_b ×_E E_{e/}` (`SSet.isInitialVertex_comma_fiber_ι_of_isCoCartesian`), so the
comma simplicial set is weakly contractible.

## Main definitions

* `SSet.commaFiberVertex`: the vertex of `E_b ×_E E_{e/}` associated to an edge `e ⟶ e'` with
  `p e' = b`.
* `SSet.fiberToSlicePullback`: the canonical inclusion `E_b ⟶ E ×_B B_{/b}` of the fibre over `b`
  into the pullback of `p : E ⟶ B` along `B_{/b} ⟶ B`.

## Main results

* `SSet.isInitialVertex_comma_fiber_ι_of_isCoCartesian`: if `b` is terminal in `B` and `f : e ⟶ e'`
  is a `p`-coCartesian edge with `p e' = b`, then `commaFiberVertex p he' f` is an initial vertex
  of `E_b ×_E E_{e/}`.
* `SSet.CoCartesianFibration.exists_isInitialVertex_comma_fiber_ι`: for a coCartesian fibration
  `p : E ⟶ B` and a terminal vertex `b` of `B`, every comma simplicial set `E_b ×_E E_{e/}` admits
  an initial vertex.
* `SSet.CoCartesianFibration.isFinal_fiber_ι`: for a coCartesian fibration `p : E ⟶ B` and a
  terminal vertex `b` of `B`, the fibre inclusion `E_b ⟶ E` is final.
* `SSet.CoCartesianFibration.isFinal_fiber_toSlicePullback`: for a coCartesian fibration `p : E ⟶ B`
  over a quasicategory `B` and any vertex `b` of `B`, the inclusion `E_b ⟶ E ×_B B_{/b}` is final.
* `SSet.stdSimplex.not_isFinal_fiber_ι_id_zero`: the inclusion of the fibre over the non-terminal
  vertex `0` of `𝟙 Δ[1]` is not final.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 4.1.3.1 (Quillen's Theorem A for quasicategories).
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

/-! ### Cone-to-horn identification -/

private lemma preimage_eqToHom_horn_zero {a b : ℕ} (h : a = b) :
    (Λ[a, 0] : (Δ[a] : SSet.{u}).Subcomplex).preimage (eqToHom (by rw [h])) = Λ[b, 0] := by
  subst h
  simp

private lemma preimage_range_map_id_boundary_ι_coneIso (n : ℕ) :
    (Subcomplex.range (join.map (𝟙 (Δ[0] : SSet.{u})) ∂Δ[n].ι)).preimage
      (join.coneIso.{u} n).inv = Λ[n + 1, 0] := by
  have hinv : (join.coneIso.{u} n).inv =
      eqToHom (by rw [Nat.zero_add]) ≫ (join.stdSimplexIso.{u} 0 n).inv := by
    rw [← cancel_mono (join.stdSimplexIso 0 n).hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_comp_eq, join.coneIso_hom_eq, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hinv, Subcomplex.preimage_comp, join.preimage_range_map_id_boundary_ι n]
  exact preimage_eqToHom_horn_zero (by omega)

private lemma eq_of_stdSimplex_δ_comp {n : ℕ} {f g : (Δ[1] : SSet.{u}) ⟶ Δ[n]}
    (h1 : stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ g)
    (h0 : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) : f = g := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i
  · have h := congrArg (fun x : (Δ[0] : SSet.{u}) ⟶ Δ[n] ↦ (yonedaEquiv x) 0) h1
    rwa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h
  · have h := congrArg (fun x : (Δ[0] : SSet.{u}) ⟶ Δ[n] ↦ (yonedaEquiv x) 0) h0
    rwa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h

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
      (Subcomplex.range (join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι)).ι :=
    (Iso.inv_comp_eq _).2 (Subcomplex.toRange_ι _).symm
  rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% hr,
    Subcomplex.isoOfPreimageEq_inv_ι_assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, Category.assoc, ← join.map_comp_assoc, Category.id_comp]
  refine eq_of_stdSimplex_δ_comp ?_ ?_
  · rw [reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc, Category.id_comp]
    refine yonedaEquiv.injective (stdSimplex.ext _ _ fun i ↦ ?_); fin_cases i; apply Fin.ext
    have hL : ((yonedaEquiv (stdSimplex.δ 1 ≫
        yonedaEquiv.symm (horn.edge.{u} (m + 2) 0 0 1 (Fin.zero_le _) (by simp)) ≫
        Λ[m + 2, 0].ι)) 0).val = 0 := by
      rw [stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    have hR : ((yonedaEquiv (join.inl Δ[0] Δ[m + 1] ≫ e.hom)) 0).val = 0 := by
      simp only [e, join.coneIso_hom_eq, ← Category.assoc]
      rw [yonedaEquiv_comp_eqToHom_val (by omega)]
      exact congrArg Fin.val (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 0) (m := m + 1) 0)
    exact hL.trans hR.symm
  · rw [reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc]
    refine yonedaEquiv.injective (stdSimplex.ext _ _ fun i ↦ ?_); fin_cases i; apply Fin.ext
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
      exact congrArg Fin.val (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 0) (m := m + 1) 0)
    exact hL.trans hR.symm

/-! ### Initial vertices in comma simplicial sets of terminal fibres -/

section TerminalFiber

variable {E B : SSet.{u}} (p : E ⟶ B) {b : B _⦋0⦌}

private lemma inl_stdSimplexIso_edge {e e' : E _⦋0⦌} (f : Edge e e') :
    join.inl Δ[0] Δ[0] ≫ (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm f.edge = const e := by
  rw [← join.δ_one_comp_stdSimplexIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
    stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq, yonedaEquiv_symm_zero]

private lemma inr_stdSimplexIso_edge {e e' : E _⦋0⦌} (he' : p.app _ e' = b) (f : Edge e e') :
    join.inr Δ[0] Δ[0] ≫ (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm f.edge =
      const (fiber.basePoint p he') ≫ (fiber p b).ι := by
  rw [← join.δ_zero_comp_stdSimplexIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
    stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq, yonedaEquiv_symm_zero, const_comp,
    fiber.ι_app_basePoint]

/-- Given an edge `f : e ⟶ e'` in `E` with `p e' = b`, the induced vertex of the comma simplicial
set `E_b ×_E E_{e/}`. -/
noncomputable def commaFiberVertex {e e' : E _⦋0⦌} (he' : p.app _ e' = b) (f : Edge e e') :
    (comma (fiber p b).ι e) _⦋0⦌ :=
  yonedaEquiv (comma.lift (const (fiber.basePoint p he'))
    ((join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm f.edge)
    (inl_stdSimplexIso_edge f) (inr_stdSimplexIso_edge p he' f))

/-- The tautological cone on `commaFiberVertex` recovers the edge `f`. -/
lemma map_const_commaFiberVertex_coneMap {e e' : E _⦋0⦌} (he' : p.app _ e' = b) (f : Edge e e') :
    join.map (𝟙 Δ[0]) (const (commaFiberVertex p he' f)) ≫ comma.coneMap (fiber p b).ι e =
      (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm f.edge := by
  rw [← yonedaEquiv_symm_zero, commaFiberVertex, Equiv.symm_apply_apply, comma.map_lift_coneMap]

/-- A map `Δ[0] ⋆ ∂Δ[n] ⟶ B` sending `Δ[0]` to `y` and `∂Δ[n]` to a terminal vertex `b` extends
to `Δ[0] ⋆ Δ[n] ⟶ B` still sending `Δ[n]` to `b`. -/
private lemma exists_join_extension_of_isTerminalVertex (hb : B.IsTerminalVertex b) (y : B _⦋0⦌)
    {n : ℕ} (τ : join Δ[0] ∂Δ[n] ⟶ B) (h₀ : join.inl _ _ ≫ τ = const y)
    (h₁ : join.inr _ _ ≫ τ = const b) :
    ∃ σ : join Δ[0] Δ[n] ⟶ B, join.map (𝟙 _) ∂Δ[n].ι ≫ σ = τ ∧ join.inr _ _ ≫ σ = const b := by
  let a : (∂Δ[n] : SSet.{u}) ⟶ comma (const b : Δ[0] ⟶ B) y :=
    comma.lift (stdSimplex.isTerminalObj₀.from _) τ h₀ (by simp [h₁])
  have hlift : HasLiftingProperty ∂Δ[n].ι
      (stdSimplex.isTerminalObj₀.from (comma (const b : Δ[0] ⟶ B) y)) :=
    hb.rlp_monomorphisms_comma_const y _ (monomorphisms.infer_property ∂Δ[n].ι)
  have sq : CommSq a ∂Δ[n].ι (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨join.map (𝟙 Δ[0]) sq.lift ≫ comma.coneMap (const b) y, ?_, ?_⟩
  · rw [← join.map_comp_assoc, Category.id_comp, sq.fac_left]
    exact comma.map_lift_coneMap _ _ _ _
  · rw [join.inr_map_assoc, comma.inr_coneMap, comp_const, comp_const]

private lemma exists_join_lift_of_isCoCartesian {e e' : E _⦋0⦌} {f : Edge e e'}
    (hf : f.IsCoCartesian p) {m : ℕ} (τ₀ : join Δ[0] ∂Δ[m + 1] ⟶ E)
    (β : join Δ[0] Δ[m + 1] ⟶ B) (hβ_ext : join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι ≫ β = τ₀ ≫ p)
    (h0 : (join.stdSimplexIso 0 0).inv ≫
      join.map (𝟙 Δ[0]) (yonedaEquiv.symm (boundary.vertex m 0)) ≫ τ₀ = yonedaEquiv.symm f.edge) :
    ∃ τ : join Δ[0] Δ[m + 1] ⟶ E, join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι ≫ τ = τ₀ ∧ τ ≫ p = β := by
  let eIso := join.coneIso.{u} (m + 1)
  have hpre := preimage_range_map_id_boundary_ι_coneIso.{u} (m + 1)
  let j := Subcomplex.isoOfPreimageEq eIso hpre
  let r := asIso (Subcomplex.toRange (join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι))
  let g : (Λ[m + 2, 0] : SSet.{u}) ⟶ E := j.inv ≫ r.inv ≫ τ₀
  have hg_edge : g.app _ (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)) = f.edge := by
    apply yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_comp, show g = j.inv ≫ r.inv ≫ τ₀ from rfl, ← Category.assoc,
      Category.assoc (yonedaEquiv.symm _), reassoc_of% horn_edge_comp_coneIso_inv m, h0]
  have hg_p : g ≫ p = Λ[m + 2, 0].ι ≫ (eIso.inv ≫ β) := by
    rw [← cancel_epi j.hom, ← cancel_epi r.hom, Category.assoc, Category.assoc,
      Subcomplex.isoOfPreimageEq_hom_ι_assoc eIso hpre, Iso.hom_inv_id_assoc]
    simp only [Iso.hom_inv_id_assoc, r, asIso_hom, Subcomplex.toRange_ι_assoc, hβ_ext]
    exact Iso.hom_inv_id_assoc r (τ₀ ≫ p)
  obtain ⟨σ', hσ'_horn, hσ'_p⟩ := hf.exists_lift_horn_zero g hg_edge (eIso.inv ≫ β) hg_p
  refine ⟨eIso.hom ≫ σ', ?_, by rw [Category.assoc, hσ'_p, Iso.hom_inv_id_assoc]⟩
  rw [← Subcomplex.toRange_ι (join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι), Category.assoc,
    ← Subcomplex.isoOfPreimageEq_hom_ι_assoc eIso hpre, hσ'_horn]
  simp [g, j, r]

/-- If `b` is a terminal vertex of `B` and `f : e ⟶ e'` is a `p`-coCartesian edge with `p e' = b`,
then `commaFiberVertex p he' f` is an initial vertex of the comma simplicial set `E_b ×_E E_{e/}`.
-/
theorem isInitialVertex_comma_fiber_ι_of_isCoCartesian (hb : B.IsTerminalVertex b)
    {e e' : E _⦋0⦌} (he' : p.app _ e' = b) {f : Edge e e'} (hf : f.IsCoCartesian p) :
    (comma (fiber p b).ι e).IsInitialVertex (commaFiberVertex p he' f) := by
  rw [isInitialVertex_iff]
  intro m σ₀ hσ₀
  let τ₀ : join Δ[0] ∂Δ[m + 1] ⟶ E := join.map (𝟙 Δ[0]) σ₀ ≫ comma.coneMap (fiber p b).ι e
  have hτ₀_inl : join.inl _ _ ≫ τ₀ = const e := by simp [τ₀, join.inl_map_assoc]
  have hτ₀_inr : join.inr _ _ ≫ τ₀ ≫ p = const b := by simp [τ₀, join.inr_map_assoc, fiber.ι_comp]
  obtain ⟨β, hβ_ext, hβ_inr⟩ := exists_join_extension_of_isTerminalVertex hb (p.app _ e) (τ₀ ≫ p)
    (by rw [← Category.assoc, hτ₀_inl, const_comp]) hτ₀_inr
  have h0 : (yonedaEquiv.symm (boundary.vertex m 0) : Δ[0] ⟶ ∂Δ[m + 1]) ≫ σ₀ =
      const (commaFiberVertex p he' f) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_const, Equiv.apply_symm_apply, hσ₀]
  obtain ⟨τ, hτ_ext, hτ_p⟩ := exists_join_lift_of_isCoCartesian p hf τ₀ β hβ_ext (by
    dsimp only [τ₀]
    rw [← join.map_comp_assoc, Category.id_comp, h0, map_const_commaFiberVertex_coneMap,
      Iso.inv_hom_id_assoc])
  have hτ_inl : join.inl _ _ ≫ τ = const e := by
    have hinl : join.inl Δ[0] Δ[m + 1] =
        join.inl Δ[0] ∂Δ[m + 1] ≫ join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι := by
      rw [join.inl_map, Category.id_comp]
    rw [hinl, Category.assoc, hτ_ext, hτ₀_inl]
  have hτ_inr_p : (join.inr _ _ ≫ τ) ≫ p = const b := by rw [Category.assoc, hτ_p, hβ_inr]
  refine ⟨comma.lift (fiber.lift (join.inr _ _ ≫ τ) p b hτ_inr_p) τ hτ_inl
    (by rw [fiber.lift_ι]), ?_⟩
  apply comma.hom_ext
  · rw [Category.assoc, comma.lift_π, ← cancel_mono (fiber p b).ι, Category.assoc, Category.assoc,
      fiber.lift_ι, ← join.inr_map_assoc, hτ_ext]
    simp [τ₀, join.inr_map_assoc]
  · rw [show join.map (𝟙 Δ[0]) (∂Δ[m + 1].ι ≫ comma.lift _ τ hτ_inl _) =
      join.map (𝟙 Δ[0]) ∂Δ[m + 1].ι ≫ join.map (𝟙 Δ[0]) (comma.lift _ τ hτ_inl _) by
        rw [← join.map_comp, Category.id_comp], Category.assoc, comma.map_lift_coneMap, hτ_ext]

namespace CoCartesianFibration

/-- For a coCartesian fibration `p : E ⟶ B` and a terminal vertex `b` of `B`, every comma
simplicial set `E_b ×_E E_{e/}` admits an initial vertex. -/
theorem exists_isInitialVertex_comma_fiber_ι [CoCartesianFibration p] (hb : B.IsTerminalVertex b)
    (e : E _⦋0⦌) :
    ∃ v : (comma (fiber p b).ι e) _⦋0⦌, (comma (fiber p b).ι e).IsInitialVertex v := by
  obtain ⟨α⟩ := hb.nonempty_edge (p.app _ e)
  obtain ⟨e', f, hf, hfe⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) α
  have he' : p.app _ e' = b := by
    rw [← (f.map p).tgt_eq, hfe, α.tgt_eq]
  exact ⟨commaFiberVertex p he' f, isInitialVertex_comma_fiber_ι_of_isCoCartesian p hb he' hf⟩

/-- **Finality of a terminal fibre** (HTT Theorem 4.1.3.1 applied to a coCartesian fibration): if
`p : E ⟶ B` is a coCartesian fibration and `b` is a terminal vertex of `B`, then the inclusion
`E_b ⟶ E` of the fibre over `b` is final. -/
theorem isFinal_fiber_ι [CoCartesianFibration p] (hb : B.IsTerminalVertex b) :
    IsFinal (fiber p b).ι := by
  rw [isFinal_iff]
  intro e
  obtain ⟨v, hv⟩ := exists_isInitialVertex_comma_fiber_ι p hb e
  have hw := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((isInitialVertex_iff_rlp_monomorphisms_π v).1 hv)
  refine (@isWeaklyContractible_iff_of_isWeakHomotopyEquivalence _ _ _ hw).1 ?_
  have := IsWeaklyContractible.of_homotopy
    (Homotopy.mk' (cosliceModelContraction v) (ι₀_cosliceModelContraction v)
      (ι₁_cosliceModelContraction v))
  exact IsWeaklyContractible.of_iso (cosliceModelIso v).symm

end CoCartesianFibration

end TerminalFiber

/-! ### Finality of a fibre into the slice pullback -/

section SlicePullback

variable {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌)

private lemma sliceModelπ_app_sliceModelVertex :
    (sliceModelπ B b).app _ (sliceModelVertex b) = b := by
  rw [sliceModelπ_app, sliceModelVertex_val, ← Functor.map_comp_apply, ← op_comp,
    Subsingleton.elim (SimplexCategory.joinVertexInl ⦋0⦌ ≫
      SimplexCategory.const (SimplexCategory.joinVertex.obj ⦋0⦌) ⦋0⦌ 0) (𝟙 ⦋0⦌)]
  simp

/-- The canonical inclusion `E_b ⟶ E ×_B B_{/b}` of the fibre of `p : E ⟶ B` over `b` into the
base change of `p` along the slice projection `B_{/b} ⟶ B`, sending `E_b` to the identity edge of
`b` in `B_{/b}`. -/
noncomputable def fiberToSlicePullback :
    (fiber p b : SSet.{u}) ⟶ pullback p (slice.π (const b : Δ[0] ⟶ B)) :=
  pullback.lift (fiber p b).ι
    (const ((sliceModelIso b).inv.app _ (sliceModelVertex b)) ≫
      slice.map (𝟙 Δ[0]) (𝟙 B) (by rw [Category.id_comp, Category.comp_id, yonedaEquiv_symm_zero]))
    (by
      rw [fiber.ι_comp, Category.assoc, slice.map_π, Category.comp_id,
        ← sliceModelIso_hom_sliceModelπ b, const_comp]
      congr 1
      rw [← ConcreteCategory.comp_apply, ← comp_app, Iso.inv_hom_id_assoc,
        sliceModelπ_app_sliceModelVertex])

/-- **Finality of the fibre inclusion `E_b ⟶ E ×_B B_{/b}`**: for a coCartesian fibration
`p : E ⟶ B` over a quasicategory `B` and any vertex `b` of `B`, the inclusion of `E_b` into the
pullback `E ×_B B_{/b}` is final. -/
theorem CoCartesianFibration.isFinal_fiber_toSlicePullback [B.Quasicategory]
    [CoCartesianFibration p] : IsFinal (fiberToSlicePullback p b) := by
  let q := slice.π (const b : Δ[0] ⟶ B)
  let sq : IsPullback (pullback.fst p q) (pullback.snd p q) p q := IsPullback.of_hasPullback p q
  have : CoCartesianFibration (pullback.snd p q) := CoCartesianFibration.of_isPullback sq
  let eSlice : (sliceModel B b : SSet.{u}) ≅ slice (const b : Δ[0] ⟶ B) :=
    (sliceModelIso b).symm ≪≫
      asIso (slice.map (𝟙 Δ[0]) (𝟙 B)
        (by rw [Category.id_comp, Category.comp_id, yonedaEquiv_symm_zero]))
  let v : (slice (const b : Δ[0] ⟶ B)) _⦋0⦌ := eSlice.hom.app _ (sliceModelVertex b)
  have hv : (slice (const b : Δ[0] ⟶ B)).IsTerminalVertex v :=
    (isTerminalVertex_sliceModelVertex b).map_iso eSlice
  have hqv : q.app _ v = b := by
    have hcomp : eSlice.hom ≫ q = sliceModelπ B b := by
      dsimp only [eSlice, q]
      rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, asIso_hom, slice.map_π, Category.comp_id,
        ← sliceModelIso_hom_sliceModelπ b, Iso.inv_hom_id_assoc]
    have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (Opposite.op ⦋0⦌))
      (sliceModelVertex b)
    exact h0.trans (sliceModelπ_app_sliceModelVertex b)
  have hfin : IsFinal (fiber (pullback.snd p q) v).ι :=
    CoCartesianFibration.isFinal_fiber_ι (pullback.snd p q) hv
  let eFib : (fiber p b : SSet.{u}) ≅ (fiber (pullback.snd p q) v : SSet.{u}) :=
    (Subcomplex.eqToIso (by rw [hqv])).symm ≪≫ (fiber.isoOfIsPullback sq v).symm
  have hfac : eFib.hom ≫ (fiber (pullback.snd p q) v).ι = fiberToSlicePullback p b := by
    dsimp only [eFib, fiberToSlicePullback]
    rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, fiber.isoOfIsPullback_inv_ι]
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, pullback.lift_fst]
      simp [Subcomplex.eqToIso]
    · rw [Category.assoc, sq.lift_snd, pullback.lift_snd, comp_const]
      simp [v, eSlice, const_comp]
  rw [← hfac]
  exact (isFinal_precomp_iff_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isIso eFib.hom)).2 hfin

end SlicePullback

/-! ### Non-example for a non-terminal vertex -/

namespace stdSimplex

/-- The inclusion of the fibre over the non-terminal vertex `0` of `𝟙 Δ[1]` is not final. -/
theorem not_isFinal_fiber_ι_id_zero :
    ¬ IsFinal (fiber (𝟙 (Δ[1] : SSet.{u})) (obj₀Equiv.symm 0)).ι := by
  intro h
  have hterm := fiber.isTerminalOfIsIso (𝟙 (Δ[1] : SSet.{u})) (obj₀Equiv.symm 0)
  let e : (Δ[0] : SSet.{u}) ≅ (fiber (𝟙 (Δ[1] : SSet.{u})) (obj₀Equiv.symm 0) : SSet.{u}) :=
    IsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀ hterm
  have hcomp : e.hom ≫ (fiber (𝟙 (Δ[1] : SSet.{u})) (obj₀Equiv.symm 0)).ι =
      SSet.const (obj₀Equiv.symm 0) := by
    rw [← Category.comp_id (e.hom ≫ _), Category.assoc, fiber.ι_comp, comp_const]
  have h0 : IsFinal (SSet.const (obj₀Equiv.symm 0) : Δ[0] ⟶ (Δ[1] : SSet.{u})) := by
    rw [← hcomp]
    exact (isFinal_precomp_iff_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isIso e.hom)).2 h
  exact not_isFinal_const_zero h0

end stdSimplex

end SSet
