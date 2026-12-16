/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Finite

/-!
# Exact functors between stable quasicategories

A functor `F : C ⟶ D` between stable quasicategories preserves finite limits if and only if it
preserves finite colimits (Lurie, *Higher Algebra*, Proposition 1.1.4.1).

The proof combines two ingredients:
* In a pointed quasicategory (one with a zero vertex), initial vertices, terminal vertices, and
  zero vertices coincide (`SSet.isInitialVertex_iff_isTerminalVertex_of_hasZeroVertex`), because
  any two initial (resp. terminal) vertices are equivalent and equivalences preserve and reflect
  initial and terminal vertices.
* By *Higher Topos Theory*, Proposition 4.4.2.7
  (`SSet.preservesFiniteLimits_iff_of_exists_isLimit` and
  `SSet.preservesFiniteColimits_iff_of_exists_isColimit`), a functor out of a quasicategory with
  finite limits (resp. finite colimits) preserves them precisely when it preserves terminal
  vertices and pullback squares (resp. initial vertices and pushout squares). Since pullback and
  pushout squares coincide in both stable quasicategories, the two conditions are equivalent.

## Main results

* `SSet.isInitialVertex_iff_isTerminalVertex_of_hasZeroVertex`: in a pointed quasicategory, a
  vertex is initial if and only if it is terminal.
* `SSet.isInitialVertex_iff_isZeroVertex_of_hasZeroVertex`,
  `SSet.isTerminalVertex_iff_isZeroVertex_of_hasZeroVertex`: in a pointed quasicategory, initial
  vertices and terminal vertices are both the same as zero vertices.
* `SSet.IsStable.preservesFiniteLimits_iff_preservesFiniteColimits`: **Higher Algebra,
  Proposition 1.1.4.1** (`stable_exact_iff`): a functor between stable quasicategories preserves
  finite limits if and only if it preserves finite colimits.
* `SSet.IsStable.preservesFiniteLimits_iff`, `SSet.IsStable.preservesFiniteColimits_iff`:
  characterisation of exact functors between stable quasicategories in terms of zero vertices and
  pullback (equivalently pushout) squares.

## References

* J. Lurie, *Higher Algebra*, Proposition 1.1.4.1.
* J. Lurie, *Higher Topos Theory*, Proposition 4.4.2.7.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

universe u

section Pointed

variable {X : SSet.{u}}

/-- In a pointed quasicategory (one with a zero vertex), a vertex is initial if and only if it is
terminal. -/
theorem isInitialVertex_iff_isTerminalVertex_of_hasZeroVertex [X.Quasicategory]
    (hX : X.HasZeroVertex) {x : X _⦋0⦌} :
    X.IsInitialVertex x ↔ X.IsTerminalVertex x := by
  obtain ⟨z, hz⟩ := (hasZeroVertex_iff (X := X)).1 hX
  constructor
  · intro hx
    obtain ⟨e⟩ := hx.nonempty_edge z
    have he : e.IsEquivalence := (hx.nonempty_invStruct hz.isInitialVertex e).some.isEquivalence
    exact (isTerminalVertex_iff_of_isEquivalence e he).2 hz.isTerminalVertex
  · intro hx
    obtain ⟨e⟩ := hx.nonempty_edge z
    have he : e.IsEquivalence := (hz.isTerminalVertex.nonempty_invStruct hx e).some.isEquivalence
    exact (isInitialVertex_iff_of_isEquivalence e he).1 hz.isInitialVertex

/-- In a pointed quasicategory, a vertex is initial if and only if it is a zero vertex. -/
theorem isInitialVertex_iff_isZeroVertex_of_hasZeroVertex [X.Quasicategory]
    (hX : X.HasZeroVertex) {x : X _⦋0⦌} :
    X.IsInitialVertex x ↔ X.IsZeroVertex x := by
  rw [isZeroVertex_iff, isInitialVertex_iff_isTerminalVertex_of_hasZeroVertex hX, and_self]

/-- In a pointed quasicategory, a vertex is terminal if and only if it is a zero vertex. -/
theorem isTerminalVertex_iff_isZeroVertex_of_hasZeroVertex [X.Quasicategory]
    (hX : X.HasZeroVertex) {x : X _⦋0⦌} :
    X.IsTerminalVertex x ↔ X.IsZeroVertex x := by
  rw [isZeroVertex_iff, ← isInitialVertex_iff_isTerminalVertex_of_hasZeroVertex hX, and_self]

end Pointed

namespace IsStable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [C.IsStable]

/-- A functor from a stable quasicategory to a pointed quasicategory preserves finite limits if and
only if it preserves zero vertices and pullback squares. -/
theorem preservesFiniteLimits_iff (hD : D.HasZeroVertex) (F : C ⟶ D) :
    PreservesFiniteLimits F ↔
      (∀ x : C _⦋0⦌, C.IsZeroVertex x → D.IsZeroVertex (F.app _ x)) ∧
      (∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F)) := by
  rw [preservesFiniteLimits_iff_of_exists_isLimit F (fun _ _ p ↦ IsStable.exists_isLimit p)]
  simp only [isTerminalVertex_iff_isZeroVertex_of_hasZeroVertex IsStable.hasZeroVertex,
    isTerminalVertex_iff_isZeroVertex_of_hasZeroVertex hD]

/-- A functor from a stable quasicategory to a pointed quasicategory preserves finite colimits if
and only if it preserves zero vertices and pushout squares. -/
theorem preservesFiniteColimits_iff (hD : D.HasZeroVertex) (F : C ⟶ D) :
    PreservesFiniteColimits F ↔
      (∀ x : C _⦋0⦌, C.IsZeroVertex x → D.IsZeroVertex (F.app _ x)) ∧
      (∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPushoutSquare σ → IsPushoutSquare (σ ≫ F)) := by
  rw [preservesFiniteColimits_iff_of_exists_isColimit F (fun _ _ p ↦ IsStable.exists_isColimit p)]
  simp only [isInitialVertex_iff_isZeroVertex_of_hasZeroVertex IsStable.hasZeroVertex,
    isInitialVertex_iff_isZeroVertex_of_hasZeroVertex hD]

/-- **Higher Algebra, Proposition 1.1.4.1 (`stable_exact_iff`):** a functor between stable
quasicategories preserves finite limits if and only if it preserves finite colimits. -/
theorem preservesFiniteLimits_iff_preservesFiniteColimits [D.IsStable] (F : C ⟶ D) :
    PreservesFiniteLimits F ↔ PreservesFiniteColimits F := by
  rw [preservesFiniteLimits_iff IsStable.hasZeroVertex,
    preservesFiniteColimits_iff IsStable.hasZeroVertex]
  simp only [IsStable.isPullbackSquare_iff_isPushoutSquare]

end IsStable

end SSet
