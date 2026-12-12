/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex

/-!
# Coherent sections over a Kan parameter space

A categorical fibration with Kan fibres detects equivalences by factoring an edge
through an equivalence lift of its image. Over a Kan base every edge of the source
is therefore invertible and hence Cartesian. This makes the map a right fibration.
If the fibres are also weakly contractible, the map is a trivial fibration.
The internal hom adjunction then gives contractibility of the coherent section space.
-/

public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MorphismProperty

universe u

namespace SSet

variable {X S : SSet.{u}} (p : X ⟶ S)

/-- In a categorical fibration with Kan fibres an edge is invertible if its image is.
Factor through an equivalence lift of the same edge. The comparison lies in a fibre. -/
theorem CategoricalFibration.isEquivalence_of_map_of_kanComplex_fiber [Quasicategory S]
    [CategoricalFibration p] (h : ∀ s, KanComplex (fiber p s : SSet))
    {x y : X _⦋0⦌} (e : Edge x y) (he : (e.map p).IsEquivalence) : e.IsEquivalence := by
  have := quasicategory_of_innerFibration p
  obtain ⟨z, f, hf, heq⟩ := CategoricalFibration.exists_isEquivalence_lift (p := p) x (e.map p) he
  obtain ⟨g, c, hc⟩ := (hf.isCoCartesian p).exists_compStruct e heq.symm
  let t := S.δ 0 (p.app _ f.edge)
  have hg : g.edge ∈ (fiber p t).obj _ := by
    rw [← c.d₀]
    exact δ_zero_mem_fiber rfl _ hc
  have := h t
  have hv := (Edge.isEquivalence_of_kanComplex (g.toSubcomplex (fiber p t) hg)).map
    (fiber p t).ι
  exact c.isEquivalence₀₂ hf ((Edge.isEquivalence_iff_of_edge_eq (e' := g) rfl).1 hv)

/-- A categorical fibration over a Kan complex with Kan fibres is a right fibration. -/
theorem CategoricalFibration.rightFibration_of_kanComplex_fiber [KanComplex S]
    [CategoricalFibration p]
    (h : ∀ s, KanComplex (fiber p s : SSet)) : RightFibration p := by
  refine (rightFibration_iff_cartesianFibration_and_forall_isCartesian p).2
    ⟨(categoricalFibration_iff_cartesianFibration_of_kanComplex p).1 inferInstance, ?_⟩
  intro x y e
  have he := isEquivalence_of_map_of_kanComplex_fiber p h e
    (Edge.isEquivalence_of_kanComplex _)
  exact ((Edge.isEquivalence_iff_isCartesian_and_map e p).1 he).1

/-- All coherent lifts of a prescribed diagram along a trivial fibration form a
weakly contractible Kan complex. -/
theorem kanComplex_and_isWeaklyContractible_ihomOver_of_rlp
    (hp : (monomorphisms SSet.{u}).rlp p) {K : SSet.{u}} (d : K ⟶ S) :
    KanComplex (ihomOver p d : SSet) ∧ IsWeaklyContractible (ihomOver p d : SSet) := by
  apply (rlp_monomorphisms_iff_kanComplex_and_isWeaklyContractible_of_isTerminal
    stdSimplex.isTerminalObj₀ (stdSimplex.isTerminalObj₀.from _)).mp
  intro A B i hi
  have : Mono i := hi
  have : Mono (K ◁ i) := inferInstanceAs (Mono ((tensorLeft K).map i))
  have := hp (K ◁ i) (monomorphisms.infer_property _)
  refine ⟨fun {a b} _ ↦ ?_⟩
  have sq : CommSq (ihomOver.homEquiv a).val (K ◁ i) p (fst K B ≫ d) :=
    ⟨by rw [(ihomOver.homEquiv a).property, whiskerLeft_fst_assoc]⟩
  refine ⟨⟨{ l := ihomOver.homEquiv.symm ⟨sq.lift, sq.fac_right⟩,
              fac_left := ihomOver.homEquiv.injective (Subtype.ext ?_),
              fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩
  rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply, sq.fac_left]

/-- A categorical fibration over a Kan parameter space with weakly contractible
Kan fibres has a contractible space of coherent sections. -/
theorem CategoricalFibration.exists_homotopy_const_coherentSections [KanComplex S]
    [CategoricalFibration p]
    (h : ∀ s, KanComplex (fiber p s : SSet))
    (hw : ∀ s, IsWeaklyContractible (fiber p s : SSet)) :
    ∃ v : (coherentSections p : SSet) _⦋0⦌,
      Nonempty (SSet.Homotopy (SSet.const v) (𝟙 (coherentSections p : SSet))) := by
  have := rightFibration_of_kanComplex_fiber p h
  have hp := (RightFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber p).2 hw
  obtain ⟨hkan, hweak⟩ := kanComplex_and_isWeaklyContractible_ihomOver_of_rlp p hp (𝟙 S)
  exact IsWeaklyContractible.exists_homotopy_const (𝟙 (coherentSections p : SSet))

end SSet
