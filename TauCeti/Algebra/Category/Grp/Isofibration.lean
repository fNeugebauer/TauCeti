/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.TransferInstance
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration.Basic

/-!
# The forgetful functor from groups to types is an isofibration

A bijection between a type and the underlying type of a group transports the group structure to
that type, and the bijection is then an isomorphism of groups. Hence `forget GrpCat` is an
isofibration (`GrpCat.isIsofibration_forget`), and likewise `forget AddGrpCat`
(`AddGrpCat.isIsofibration_forget`).

These instances need the category of groups, so they are kept apart from the purely categorical
examples in `TauCeti.CategoryTheory.FiberedCategory.Isofibration.Examples`.
-/

public section

open CategoryTheory

universe u

/-- The forgetful functor from groups to types is an isofibration. -/
@[to_additive /-- The forgetful functor from additive groups to types is an isofibration. -/]
instance GrpCat.isIsofibration_forget : (forget GrpCat.{u}).IsIsofibration where
  exists_iso_lift' {_ R} e :=
    let _ : Group R := e.toEquiv.group
    -- The forgetful functor sends the isomorphism built from `e` to `e` by definition.
    ⟨of R, e.toEquiv.mulEquiv.toGrpIso, Functor.isHomLift_iff_map_eq.mpr rfl⟩
