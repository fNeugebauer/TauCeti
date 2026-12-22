/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

/-!
# The values of singular cochains

A singular cochain of degree `n` of a space `X`, with chains over a commutative ring `R` and values
in an `R`-module `M`, is a function on the singular `n`-simplices of `X`; a relative cochain of a
pair is such a function which vanishes on the simplices of the subspace. This file records the
values of a cochain as linear maps, for spaces and for pairs, with the formulas for the coboundary
and for pullbacks in terms of values.

## Main definitions

* `TopCat.cochainValue`, `TopPair.cochainValue`: the value of a cochain on a singular simplex.
* `TopCat.cochainOfValues`: the cochain with prescribed values.

## Main results

* `TopPair.cochainValue_eq_zero`, `TopPair.exists_cochainValue_eq`: the functions on the simplices
  of the ambient space which are relative cochains are those vanishing on the simplices of the
  subspace.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.1.
-/

public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R} {n : ℕ}

namespace TopCat

variable {X Y : TopCat.{u}}

/-- The value of a singular cochain on a singular simplex. -/
def cochainValue (σ : (toSSet.obj X) _⦋n⦌) :
    (X.singularCochainComplex (ModuleCat.of R R) R M).X n →ₗ[R] M :=
  LinearMap.proj σ ∘ₗ (TauCeti.cochainValuesLinearEquiv R M (toSSet.obj X) n).toLinearMap

/-- The value of a singular cochain, in terms of `TauCeti.cochainValuesEquiv`. -/
lemma cochainValue_apply (σ : (toSSet.obj X) _⦋n⦌)
    (c : (X.singularCochainComplex (ModuleCat.of R R) R M).X n) :
    cochainValue σ c = TauCeti.cochainValuesEquiv R M (toSSet.obj X) n c σ :=
  congrFun (congrFun (TauCeti.coe_cochainValuesLinearEquiv R M (toSSet.obj X) n) c) σ

/-- A singular cochain is determined by its values on the singular simplices. -/
lemma cochainValue_ext {c c' : (X.singularCochainComplex (ModuleCat.of R R) R M).X n}
    (h : ∀ σ, cochainValue σ c = cochainValue σ c') : c = c' :=
  (TauCeti.cochainValuesLinearEquiv R M (toSSet.obj X) n).injective (funext h)

/-- The singular cochain with prescribed values on the singular simplices. -/
def cochainOfValues : ((toSSet.obj X) _⦋n⦌ → M) →ₗ[R]
    (X.singularCochainComplex (ModuleCat.of R R) R M).X n :=
  (TauCeti.cochainValuesLinearEquiv R M (toSSet.obj X) n).symm.toLinearMap

/-- The values of the cochain with prescribed values. -/
lemma cochainValue_cochainOfValues (v : (toSSet.obj X) _⦋n⦌ → M) (σ : (toSSet.obj X) _⦋n⦌) :
    cochainValue σ (cochainOfValues v) = v σ :=
  congrFun ((TauCeti.cochainValuesLinearEquiv R M (toSSet.obj X) n).apply_symm_apply v) σ

/-- The value of a coboundary is the alternating sum of the values on the faces. -/
lemma cochainValue_d (σ : (toSSet.obj X) _⦋n + 1⦌)
    (c : (X.singularCochainComplex (ModuleCat.of R R) R M).X n) :
    cochainValue σ ((X.singularCochainComplex (ModuleCat.of R R) R M).d n (n + 1) c) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cochainValue ((toSSet.obj X).δ i σ) c := by
  simp only [cochainValue_apply]
  exact TauCeti.cochainValuesEquiv_linearYonedaObj_d R M _ n c σ

/-- The value of the pullback of a cochain is its value on the image simplex. -/
lemma cochainValue_singularCochainComplexMap (f : X ⟶ Y) (σ : (toSSet.obj X) _⦋n⦌)
    (c : (Y.singularCochainComplex (ModuleCat.of R R) R M).X n) :
    cochainValue σ ((singularCochainComplexMap f).f n c) =
      cochainValue ((toSSet.map f).app _ σ) c := by
  rw [cochainValue_apply, cochainValue_apply]
  exact TauCeti.cochainValuesEquiv_chainComplexMap R M _ (toSSet.map f) n c σ

end TopCat

namespace TopPair

variable {P Q : TopPair.{u}}

/-- The value of a relative singular cochain of a pair on a singular simplex of the ambient
space. -/
def cochainValue (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌) :
    (P.singularCochainComplex (ModuleCat.of R R) R M).X n →ₗ[R] M :=
  TopCat.cochainValue σ ∘ₗ
    ((P.singularCochainComplexShortComplex (ModuleCat.of R R) R M).f.f n).hom

/-- The value of a relative cochain is the value of the cochain of the ambient space which it is. -/
lemma cochainValue_apply (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌)
    (c : (P.singularCochainComplex (ModuleCat.of R R) R M).X n) :
    cochainValue σ c = TopCat.cochainValue σ
      ((P.singularCochainComplexShortComplex (ModuleCat.of R R) R M).f.f n c) :=
  (rfl)

/-- A relative cochain is determined by its values. -/
lemma cochainValue_ext {c c' : (P.singularCochainComplex (ModuleCat.of R R) R M).X n}
    (h : ∀ σ, cochainValue σ c = cochainValue σ c') : c = c' :=
  (P.shortExact_singularCochainComplexShortComplex (ModuleCat.of R R) R M).moduleCat_injective_f_f n
    (TopCat.cochainValue_ext h)

/-- A relative cochain vanishes on the simplices of the subspace. -/
lemma cochainValue_eq_zero (c : (P.singularCochainComplex (ModuleCat.of R R) R M).X n)
    {σ : (TopCat.toSSet.obj P.fst) _⦋n⦌}
    (hσ : Set.range (P.fst.toSSetObjEquiv _ σ) ⊆ Set.range P.map) : cochainValue σ c = 0 := by
  have h := (P.mem_range_linearYonedaFunctor_map_singularChainComplexπ_f_iff (ModuleCat.of R R) R M
    n ((P.singularCochainComplexShortComplex (ModuleCat.of R R) R M).f.f n c)).1 ⟨c, rfl⟩ σ hσ
  exact ((TopCat.cochainValue_apply σ _).trans (TauCeti.cochainValuesEquiv_apply R M _ n _ σ)).trans
    (congrArg (fun φ ↦ φ.hom 1) h)

/-- The values of a relative cochain may be prescribed, subject to vanishing on the simplices of
the subspace. -/
lemma exists_cochainValue_eq (v : (TopCat.toSSet.obj P.fst) _⦋n⦌ → M)
    (hv : ∀ σ, Set.range (P.fst.toSSetObjEquiv _ σ) ⊆ Set.range P.map → v σ = 0) :
    ∃ c : (P.singularCochainComplex (ModuleCat.of R R) R M).X n, ∀ σ, cochainValue σ c = v σ := by
  obtain ⟨c, hc⟩ := (P.mem_range_linearYonedaFunctor_map_singularChainComplexπ_f_iff
    (ModuleCat.of R R) R M n (TopCat.cochainOfValues v)).2 fun σ hσ ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      exact ((TopCat.cochainValue_apply σ _).trans
        (TauCeti.cochainValuesEquiv_apply R M _ n _ σ)).symm.trans
          ((TopCat.cochainValue_cochainOfValues v σ).trans (hv σ hσ))
  exact ⟨c, fun σ ↦ (congrArg (TopCat.cochainValue σ) hc).trans
    (TopCat.cochainValue_cochainOfValues v σ)⟩

/-- The value of a relative coboundary is the alternating sum of the values on the faces. -/
lemma cochainValue_d (σ : (TopCat.toSSet.obj P.fst) _⦋n + 1⦌)
    (c : (P.singularCochainComplex (ModuleCat.of R R) R M).X n) :
    cochainValue σ ((P.singularCochainComplex (ModuleCat.of R R) R M).d n (n + 1) c) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cochainValue ((TopCat.toSSet.obj P.fst).δ i σ) c :=
  (congrArg (TopCat.cochainValue σ) (HomologicalComplex.Hom.comm_apply
    (P.singularCochainComplexShortComplex (ModuleCat.of R R) R M).f n (n + 1) c).symm).trans
      (TopCat.cochainValue_d σ _)

/-- The value of the pullback of a relative cochain is its value on the image simplex. -/
lemma cochainValue_singularCochainComplexMap (f : P ⟶ Q) (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌)
    (c : (Q.singularCochainComplex (ModuleCat.of R R) R M).X n) :
    cochainValue σ ((singularCochainComplexMap f).f n c) =
      cochainValue ((TopCat.toSSet.map (Hom.fst f)).app _ σ) c := by
  have h := (singularCochainComplexShortComplexMap (R := ModuleCat.of R R) (k := R) (M := M)
    f).comm₁₂
  rw [singularCochainComplexShortComplexMap_τ₁, singularCochainComplexShortComplexMap_τ₂] at h
  exact (congrArg (TopCat.cochainValue σ) (ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom h n) c)).trans
      (TopCat.cochainValue_singularCochainComplexMap (Hom.fst f) σ _)

end TopPair
