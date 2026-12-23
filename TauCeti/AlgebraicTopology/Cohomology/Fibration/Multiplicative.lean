/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Multiplicative.SpectralSequence

/-!
# The multiplicative spectral sequence of a map filtered by the singular simplices of the base

Let `p : E ⟶ B` be a continuous map. The singular cochains of `E` are filtered by the skeleta of the
singular simplicial set of `B`: stage `F^s` consists of the cochains vanishing on the singular
simplices `σ` of `E` for which `p ∘ σ` is a degeneracy of a singular simplex of dimension `< s`.
This file specializes the spectral sequence of a map of simplicial sets
(`SSet.baseSkeletonSpectralSequence`) to the singular simplicial map of `p`,

`E_r^{s,t} ⟹ H^{s+t}(E)`, `d_r : E_r^{s,t} → E_r^{s+r,t-r+1}`,

and relates its products to the cup product `TopCat.singularCup` on the singular cohomology of `E`.
The general statements apply to it with `π = toSSet.map p`: the spectral sequence lies in the first
quadrant (`SSet.isZero_baseSkeletonSpectralSequence_page_X`), the differentials obey the Leibniz
rule for the products (`SSet.baseSkeletonSpectralSequence_d_product`), the products are natural in
commutative squares (`SSet.baseSkeletonSpectralSequenceMap_product`), and on the pages far enough
out they are the products of graded pieces of the cohomology of `E`
(`SSet.baseSkeletonSpectralSequenceEquivHomologyGr_product`).

## Relation with the Serre spectral sequence

The spectral sequence `TauCeti.TopCat.serreCohomologySpectralSequence` of a fibration over a CW
complex comes from another filtration of the same cochains, by vanishing on the preimages `p⁻¹(Bⁿ)`
of the skeleta. A singular simplex lying over `Bⁿ` need not have a degenerate image, and one whose
image is a degeneracy of an `n`-simplex need not lie over `Bⁿ`. The Alexander–Whitney product does
not in general respect that filtration, but it respects the one used here, for every map `p`.

`TauCeti.AlgebraicTopology.Cohomology.Fibration.Multiplicative.Serre` maps the Serre spectral
sequence of the base change of `p` to the realization of the singular simplicial set of `B` to the
spectral sequence of this file.

## Main definitions

* `TopCat.baseSkeletonFiltration`: the filtration of the singular cochains of `E`.
* `TopCat.baseSkeletonSpectralSequence`: its spectral sequence.
* `TopCat.baseSkeletonSpectralSequenceMap`: the morphism of spectral sequences of a commutative
  square.
* `TopCat.baseSkeletonSpectralSequenceProduct`: the product
  `E_r^{s,t} × E_r^{s',t'} → E_r^{s+s',t+t'}`.

## Main results

* `TopCat.singularCup_mem_homologyFiltration`: the filtration of the cohomology of `E` is
  multiplicative for the cup product.
* `TopCat.baseSkeletonHomologyGrProduct_mk_singularCup`: the product of graded pieces of the
  cohomology is induced by the cup product.
* `TopCat.baseSkeletonSpectralSequenceEquivHomologyGr_product_singularCup`: the products on the
  pages converge to the cup product.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés*, Ann. of Math. 54 (1951), 425–505.
* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Chapters 5 and 6.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex CochainComplex TauCeti.ChainComplex

universe w v u

namespace TopCat

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

section Filtration

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*)
  [CommRing k] [Linear k C] (M : C) {E B E' B' : TopCat.{w}}

/-- **The filtration of the singular cochains of `E` by a map `p : E ⟶ B`**: stage `s ∈ ℤ` consists
of the cochains vanishing on the singular simplices `σ` of `E` for which `p ∘ σ` is a degeneracy of
a singular simplex of `B` of dimension `< s`. It is the filtration
`SSet.baseSkeletonFiltration` of the singular simplicial map of `p`. -/
abbrev baseSkeletonFiltration (p : E ⟶ B) :
    SubmoduleFiltration (E.singularCochainComplex R k M) :=
  SSet.baseSkeletonFiltration R k M (toSSet.map p)

/-- **The spectral sequence of a map `p : E ⟶ B`**, that of the filtration
`TopCat.baseSkeletonFiltration` of the singular cochains of `E` by the skeleta of the singular
simplicial set of `B`. -/
abbrev baseSkeletonSpectralSequence (p : E ⟶ B) :
    CohomologicalSpectralSequence (ModuleCat.{v} k) 1 :=
  SSet.baseSkeletonSpectralSequence R k M (toSSet.map p)

variable {R k M}

/-- **The morphism of spectral sequences of a commutative square** `f ≫ p' = p ≫ g` of spaces,
induced by pulling back singular cochains along `f`. -/
abbrev baseSkeletonSpectralSequenceMap {p : E ⟶ B} {p' : E' ⟶ B'} {f : E ⟶ E'} {g : B ⟶ B'}
    (h : f ≫ p' = p ≫ g) :
    baseSkeletonSpectralSequence R k M p' ⟶ baseSkeletonSpectralSequence R k M p :=
  SSet.baseSkeletonSpectralSequenceMap (toSSet.map_commSq ⟨h⟩).w

end Filtration

section Product

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] {k : Type*} [CommRing k] [Linear k C] [MonoidalLinear k C]
  {R S T M N P : C} {E B : TopCat.{w}}

/-- **The filtration of the cohomology of `E` by a map `p : E ⟶ B` is multiplicative**: the cup
product carries `F^s Hᵐ(E) × F^t H^q(E)` into `F^{s+t} H^{m+q}(E)`. -/
theorem singularCup_mem_homologyFiltration (p : E ⟶ B) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) {s t : ℤ}
    {m q n : ℕ} (h : m + q = n) {a : E.singularCohomology R k M m}
    {b : E.singularCohomology S k N q}
    (ha : a ∈ (baseSkeletonFiltration R k M p).homologyFiltration s m)
    (hb : b ∈ (baseSkeletonFiltration S k N p).homologyFiltration t q) :
    E.singularCup k u μ m q n h a b ∈
      (baseSkeletonFiltration T k P p).homologyFiltration (s + t) n := by
  rw [singularCup_eq_cup_toSSet]
  exact SSet.cup_mem_homologyFiltration _ u μ h ha hb

variable (k) in
/-- **The product on page `r` of the spectral sequence of a map `p : E ⟶ B`**,
`E_r^{s,t} × E_r^{s',t'} → E_r^{s+s',t+t'}`, induced by the Alexander–Whitney cup product of
singular cochains of `E`, for a coefficient morphism `u : T ⟶ R ⊗ S` and a pairing
`μ : M ⊗ N ⟶ P`. -/
abbrev baseSkeletonSpectralSequenceProduct (p : E ⟶ B) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) {r : ℤ}
    (hr : 1 ≤ r) {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'') (ht : t + t' = t'') {m q : ℕ}
    (hm : s + t = m) (hq : s' + t' = q) :
    ((baseSkeletonSpectralSequence R k M p).page r).X (s, t) →ₗ[k]
      ((baseSkeletonSpectralSequence S k N p).page r).X (s', t') →ₗ[k]
        ((baseSkeletonSpectralSequence T k P p).page r).X (s'', t'') :=
  SSet.baseSkeletonSpectralSequenceProduct k (toSSet.map p) u μ hr hs ht hm hq

/-- The product of graded pieces of the cohomology of `E` is computed by the singular cup product
of cohomology classes. -/
theorem baseSkeletonHomologyGrProduct_mk_singularCup (p : E ⟶ B) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P)
    (s t : ℤ) (m q n : ℕ) (h : m + q = n)
    (a : (baseSkeletonFiltration R k M p).homologyFiltration s m)
    (b : (baseSkeletonFiltration S k N p).homologyFiltration t q) :
    SSet.baseSkeletonHomologyGrProduct k (toSSet.map p) u μ s t (s + t) rfl m q n h
        (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨E.singularCup k u μ m q n h a b,
        singularCup_mem_homologyFiltration p u μ h a.property b.property⟩ := by
  refine (SSet.baseSkeletonHomologyGrProduct_mk _ u μ s t m q n h a b).trans
    (congrArg _ (Subtype.ext ?_))
  exact (LinearMap.congr_fun₂ (singularCup_eq_cup_toSSet E k u μ m q n h) _ _).symm

/-- **The products converge to the cup product**: let `x ∈ E_r^{s,t}` and `y ∈ E_r^{s',t'}`, at
positions which, with their sum, have reached their limits on page `r`. If `x` and `y` correspond to
the classes of `a ∈ F^s Hᵐ(E)` and `b ∈ F^{s'} H^q(E)` in the graded pieces, then their product
corresponds to the class of the cup product of `a` and `b`. -/
theorem baseSkeletonSpectralSequenceEquivHomologyGr_product_singularCup (p : E ⟶ B)
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) {r : ℤ} (hr : 1 ≤ r) {s t s' t' : ℤ} {m q n : ℕ}
    (hm : s + t = m) (hq : s' + t' = q) (h : m + q = n) (hsr : s < r) (htr : t + 1 < r)
    (hsr' : s' < r) (htr' : t' + 1 < r) (hsr'' : s + s' < r) (htr'' : t + t' + 1 < r)
    {x : ((baseSkeletonSpectralSequence R k M p).page r).X (s, t)}
    {y : ((baseSkeletonSpectralSequence S k N p).page r).X (s', t')}
    {a : (baseSkeletonFiltration R k M p).homologyFiltration s m}
    {b : (baseSkeletonFiltration S k N p).homologyFiltration s' q}
    (hx : SSet.baseSkeletonSpectralSequenceEquivHomologyGr (toSSet.map p) hr hsr htr hm x =
      Submodule.Quotient.mk a)
    (hy : SSet.baseSkeletonSpectralSequenceEquivHomologyGr (toSSet.map p) hr hsr' htr' hq y =
      Submodule.Quotient.mk b) :
    SSet.baseSkeletonSpectralSequenceEquivHomologyGr (toSSet.map p) hr hsr'' htr'' (n := n)
        (by omega) (baseSkeletonSpectralSequenceProduct k p u μ hr rfl rfl hm hq x y) =
      Submodule.Quotient.mk ⟨E.singularCup k u μ m q n h a b,
        singularCup_mem_homologyFiltration p u μ h a.property b.property⟩ := by
  rw [← baseSkeletonHomologyGrProduct_mk_singularCup, ← hx, ← hy]
  exact SSet.baseSkeletonSpectralSequenceEquivHomologyGr_product (toSSet.map p) u μ hr rfl rfl hm
    hq h hsr htr hsr' htr' hsr'' htr'' x y

end Product

end TopCat
