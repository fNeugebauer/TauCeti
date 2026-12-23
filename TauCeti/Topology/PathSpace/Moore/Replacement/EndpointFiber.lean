/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Replacement.Transport

/-!
# Transport in the Moore-path replacement is the action of the Moore loops

Let `p : E → B` be a continuous map and `b ∈ B`. The fibre `F' = TauCeti.MooreReplacement.Fiber p b`
of the Moore-path replacement of `p` is the preimage of `b` under the end point map `E' → B`
(`TauCeti.MooreReplacement.Fiber.homeomorphPreimageEndpoint`). The Moore loops at `b` act on `F'` by
concatenation, and a lifting function of the end point map, on paths of the unit interval, gives a
transport along every loop at `b`. The two agree up to homotopy
(`TauCeti.LiftingFunction.actLoop_comp_homeomorphPreimageEndpoint_symm_homotopic`), whatever the
lifting function: the transport given by concatenation inverts the inclusion of `F'` into the fibre
of the replacement of the end point map and commutes with the action of the Moore loops, so the
statement is `TauCeti.LiftingFunction.actLoop_comp_preimageFiberIncl_homotopic` for the end point
map.

## Main definitions

* `TauCeti.MooreReplacement.Fiber.homeomorphPreimageEndpoint`: the fibre `F'`, as the preimage of
  `b` under the end point map.

## Main results

* `TauCeti.LiftingFunction.actLoop_comp_homeomorphPreimageEndpoint_symm_homotopic`: transport along
  a loop in the Moore-path replacement is homotopic to the action of the loop.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
-/

public noncomputable section

universe u v

namespace TauCeti

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

namespace MooreReplacement.Fiber

/-- The fibre `F'` of the Moore-path replacement over `b` is the preimage of `b` under the end point
map: a point of `F'` is sent to its underlying pair. -/
def homeomorphPreimageEndpoint (p : C(E, B)) (b : B) : Fiber p b ≃ₜ endpoint p ⁻¹' {b} :=
  (homeomorphEndpointFiber p b).trans ((Homeomorph.refl _).subtype fun _ ↦ Iff.rfl)

@[simp]
theorem coe_homeomorphPreimageEndpoint_apply (p : C(E, B)) (b : B) (x : Fiber p b) :
    (homeomorphPreimageEndpoint p b x : MooreReplacement p) = x.val :=
  coe_homeomorphEndpointFiber_apply p b x

@[simp]
theorem val_homeomorphPreimageEndpoint_symm_apply (p : C(E, B)) (b : B)
    (x : endpoint p ⁻¹' {b}) : ((homeomorphPreimageEndpoint p b).symm x).val = x :=
  val_homeomorphEndpointFiber_symm_apply p b ⟨x, x.property⟩

/-- The action of a Moore loop on the fibre `F'` is the action through the lifting function of the
end point map given by concatenation. -/
theorem coe_fiberAct_endpointLiftingFunction {p : C(E, B)} {b : B} (x : {x // endpoint p x = b})
    (ω : MooreLoopSpace B b) :
    ((endpointLiftingFunction p).fiberAct b x ω : MooreReplacement p) =
      (((homeomorphEndpointFiber p b).symm x).act ω).val := by
  rw [MooreLiftingFunction.coe_fiberAct, endpointLiftingFunction_lift, MoorePath.target_def]
  refine MooreReplacement.ext (by simp) ?_
  simp only [liftPath_apply, path_mk, path_act, val_homeomorphEndpointFiber_symm_apply]
  congr 1
  rw [length_liftPath, MoorePath.truncate_length]

end MooreReplacement.Fiber

namespace LiftingFunction

open MooreReplacement MooreLiftingFunction

variable {p : C(E, B)} {b : B}

/-- The map from the fibre over `b` of the Moore-path replacement of the end point map
`E' → B` to the fibre `F'` over `b` of the Moore-path replacement of `p`, given by concatenation of
paths. -/
private def concat (p : C(E, B)) (b : B) : C(Fiber (endpoint p) b, Fiber p b) :=
  (Fiber.homeomorphEndpointFiber p b).symm.toContinuousMap.comp
    ((endpointLiftingFunction p).transport b)

private theorem val_concat_apply (x : Fiber (endpoint p) b) :
    (concat p b x).val = (endpointLiftingFunction p).transport b x :=
  Fiber.val_homeomorphEndpointFiber_symm_apply p b ((endpointLiftingFunction p).transport b x)

private theorem concat_act (x : Fiber (endpoint p) b) (ω : MooreLoopSpace B b) :
    concat p b (x.act ω) = (concat p b x).act ω := by
  refine Fiber.ext ?_
  rw [val_concat_apply, (isTransitive_endpointLiftingFunction p).transport_act b x ω,
    Fiber.coe_fiberAct_endpointLiftingFunction]
  refine congrArg (fun y ↦ (Fiber.act y ω).val) (Fiber.ext ?_)
  rw [val_concat_apply, Fiber.val_homeomorphEndpointFiber_symm_apply]

private theorem concat_comp_preimageFiberIncl :
    (concat p b).comp (preimageFiberIncl (endpoint p) b) =
      (Fiber.homeomorphPreimageEndpoint p b).symm.toContinuousMap := by
  refine ContinuousMap.ext fun x ↦ Fiber.ext ?_
  have h : preimageFiberIncl (endpoint p) b x = fiberIncl (endpoint p) b ⟨x, x.property⟩ :=
    Fiber.ext (by rw [val_preimageFiberIncl, val_fiberIncl])
  rw [ContinuousMap.comp_apply, val_concat_apply, h, ← ContinuousMap.comp_apply,
    transport_comp_fiberIncl]
  exact (Fiber.val_homeomorphPreimageEndpoint_symm_apply p b x).symm

/-- **Transport along a loop in the Moore-path replacement is the action of the loop**, up to
homotopy in `F'`: for any lifting function `Λ` of the end point map `E' → B` and any loop `γ` at
`b`, acting on the fibre `F'` by the Moore loop of `γ` is homotopic to transporting along `γ`
through `Λ`. -/
theorem actLoop_comp_homeomorphPreimageEndpoint_symm_homotopic (Λ : LiftingFunction (endpoint p))
    (γ : Path b b) :
    ((Fiber.actLoop γ.toMooreLoop).comp
        (Fiber.homeomorphPreimageEndpoint p b).symm.toContinuousMap).Homotopic
      ((Fiber.homeomorphPreimageEndpoint p b).symm.toContinuousMap.comp (Λ.transport γ)) := by
  have h := ContinuousMap.Homotopic.comp (.refl (concat p b))
    (Λ.actLoop_comp_preimageFiberIncl_homotopic γ)
  rw [← ContinuousMap.comp_assoc _ _ (Λ.transport γ), concat_comp_preimageFiberIncl] at h
  convert h using 1
  rw [← concat_comp_preimageFiberIncl]
  refine ContinuousMap.ext fun x ↦ ?_
  simp only [ContinuousMap.comp_apply, Fiber.actLoop_apply, concat_act]

end LiftingFunction

end TauCeti
