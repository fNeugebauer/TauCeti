/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison.Naturality
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Multiplicative.SpectralSequence
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Multiplicative.SimplicialSet

/-!
# The multiplicative spectral sequence of a simplicial set over another

Let `π : Y ⟶ X` be a map of simplicial sets. The filtration `SSet.baseSkeletonFiltration` of the
cochains of `Y` by the skeleta of `X` is multiplicative for the Alexander–Whitney cup product. This
file sets out its spectral sequence

`E_r^{s,t} ⟹ H^{s+t}(Y)`, `d_r : E_r^{s,t} → E_r^{s+r,t-r+1}`,

with the products on its pages. It lies in the first quadrant, is natural in commutative squares,
and converges with its products to the cohomology of `Y` with the cup product. No hypothesis is made
on `π`, and the pages are not computed. The unit and associativity laws are stated in
`TauCeti.AlgebraicTopology.Cohomology.Fibration.Multiplicative.SimplicialSet`, on the pages indexed
by filtration degree and total degree.

## Main definitions

* `SSet.baseSkeletonSpectralSequence`: the spectral sequence.
* `SSet.baseSkeletonSpectralSequenceEquivHomologyGr`: the isomorphism of `E_r^{s,t}`, for `s < r`
  and `t + 1 < r`, with the graded piece `F^s H^{s+t}(Y) / F^{s+1} H^{s+t}(Y)`.
* `SSet.baseSkeletonSpectralSequenceMap`: the morphism of spectral sequences of a commutative
  square.
* `SSet.baseSkeletonSpectralSequenceProduct`: the product
  `E_r^{s,t} × E_r^{s',t'} → E_r^{s+s',t+t'}`.

## Main results

* `SSet.isZero_baseSkeletonSpectralSequence_page_X`: the spectral sequence lies in the first
  quadrant.
* `SSet.baseSkeletonSpectralSequence_d_product`: the Leibniz rule
  `d_r (x y) = d_r(x) y + (-1)^(s+t) x d_r(y)`.
* `SSet.baseSkeletonSpectralSequenceMap_product`: naturality of the products.
* `SSet.baseSkeletonSpectralSequenceEquivHomologyGr_product`: the products converge to the product
  of graded pieces induced by the cup product.

In the indexing by filtration degree and total degree, the product on page `r + 1` is induced by the
product on page `r` through the isomorphism `CochainComplex.SubmoduleFiltration.pageSuccEquiv`
(`CochainComplex.SubmoduleFiltration.pageSuccEquiv_pageProduct`). This isomorphism is not compared
with the one in the structure of the spectral sequence.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés*, Ann. of Math. 54 (1951), 425–505.
* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Chapters 5 and 6.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex CochainComplex TauCeti.ChainComplex

universe w v u

namespace SSet

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

section Filtration

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*)
  [CommRing k] [Linear k C] (M : C) {Y X Y' X' : SSet.{w}}

/-- **The spectral sequence of a map `π : Y ⟶ X`**, that of the filtration
`SSet.baseSkeletonFiltration` of the cochains of `Y` by the skeleta of `X`. -/
abbrev baseSkeletonSpectralSequence (π : Y ⟶ X) :
    CohomologicalSpectralSequence (ModuleCat.{v} k) 1 :=
  (baseSkeletonFiltration R k M π).spectralSequence

variable {R k M}

/-- **The spectral sequence lies in the first quadrant**: `E_r^{s,t} = 0` if `s < 0` or `t < 0`. -/
theorem isZero_baseSkeletonSpectralSequence_page_X (π : Y ⟶ X) {r s t : ℤ} (hr : 1 ≤ r)
    (h : s < 0 ∨ t < 0) : IsZero (((baseSkeletonSpectralSequence R k M π).page r).X (s, t)) := by
  rcases lt_or_ge (s + t) 0 with hn | hn
  · exact SubmoduleFiltration.isZero_spectralSequence_page_X_of_neg _ hr hn
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hn
    refine IsZero.of_iso ?_
      ((baseSkeletonFiltration R k M π).spectralSequencePageXIso hr s n t hn)
    refine ModuleCat.isZero_of_iff_subsingleton.2 ?_
    rcases h with h | h
    · exact subsingleton_baseSkeletonFiltration_page_of_neg _ r h n
    · exact subsingleton_baseSkeletonFiltration_page_of_lt _ r (by omega)

/-- **Convergence**: for `s < r` and `t + 1 < r`, the entry `E_r^{s,t}` is the graded piece
`F^s Hⁿ / F^{s+1} Hⁿ`, `n = s + t`, of the filtration of the cohomology of `Y` induced by
`SSet.baseSkeletonFiltration`. -/
def baseSkeletonSpectralSequenceEquivHomologyGr (π : Y ⟶ X) {r s t : ℤ} (hr : 1 ≤ r) (hs : s < r)
    (ht : t + 1 < r) {n : ℕ} (hn : s + t = n) :
    ((baseSkeletonSpectralSequence R k M π).page r).X (s, t) ≃ₗ[k]
      (baseSkeletonFiltration R k M π).homologyGr s n :=
  ((baseSkeletonFiltration R k M π).spectralSequencePageXIso hr s n t hn).toLinearEquiv ≪≫ₗ
    baseSkeletonPageEquivHomologyGr π hs (by omega)

/-- The isomorphism `SSet.baseSkeletonSpectralSequenceEquivHomologyGr` is that of the page of
almost cycles in filtration `s` and total degree `n`, `SSet.baseSkeletonPageEquivHomologyGr`. -/
theorem baseSkeletonSpectralSequenceEquivHomologyGr_apply (π : Y ⟶ X) {r s t : ℤ} (hr : 1 ≤ r)
    (hs : s < r) (ht : t + 1 < r) {n : ℕ} (hn : s + t = n)
    (x : ((baseSkeletonSpectralSequence R k M π).page r).X (s, t)) :
    baseSkeletonSpectralSequenceEquivHomologyGr π hr hs ht hn x =
      baseSkeletonPageEquivHomologyGr π hs (by omega)
        (((baseSkeletonFiltration R k M π).spectralSequencePageXIso hr s n t hn).hom.hom x) :=
  (rfl)

/-- **The morphism of spectral sequences of a commutative square** `f ≫ π' = π ≫ g` of
simplicial sets, induced by pulling back cochains along `f`. -/
abbrev baseSkeletonSpectralSequenceMap {π : Y ⟶ X} {π' : Y' ⟶ X'} {f : Y ⟶ Y'} {g : X ⟶ X'}
    (h : f ≫ π' = π ≫ g) :
    baseSkeletonSpectralSequence R k M π' ⟶ baseSkeletonSpectralSequence R k M π :=
  SubmoduleFiltration.spectralSequenceMap (cochainComplexMap f)
    (cochainComplexMap_mem_baseSkeletonFiltration h)

/-- **The convergence is natural**: for a commutative square `f ≫ π' = π ≫ g`, the isomorphisms of
`SSet.baseSkeletonSpectralSequenceEquivHomologyGr` carry the morphism of spectral sequences to
the map induced on graded pieces by the pullback of cohomology along `f`. -/
theorem baseSkeletonSpectralSequenceEquivHomologyGr_baseSkeletonSpectralSequenceMap {π : Y ⟶ X}
    {π' : Y' ⟶ X'} {f : Y ⟶ Y'} {g : X ⟶ X'} (h : f ≫ π' = π ≫ g) {r s t : ℤ} (hr : 1 ≤ r)
    (hs : s < r) (ht : t + 1 < r) {n : ℕ} (hn : s + t = n)
    (x : ((baseSkeletonSpectralSequence R k M π').page r).X (s, t)) :
    baseSkeletonSpectralSequenceEquivHomologyGr π hr hs ht hn
        ((((baseSkeletonSpectralSequenceMap h).hom r hr).f (s, t)).hom x) =
      SubmoduleFiltration.homologyGrMap (cochainComplexMap f)
        (cochainComplexMap_mem_baseSkeletonFiltration h) s n
        (baseSkeletonSpectralSequenceEquivHomologyGr π' hr hs ht hn x) := by
  rw [baseSkeletonSpectralSequenceEquivHomologyGr_apply,
    baseSkeletonSpectralSequenceEquivHomologyGr_apply,
    SubmoduleFiltration.spectralSequencePageXIso_spectralSequenceMap_apply,
    coe_baseSkeletonPageEquivHomologyGr, coe_baseSkeletonPageEquivHomologyGr]
  exact SubmoduleFiltration.pageToHomologyGr_pageMap _ _ _ _ _

end Filtration

section Product

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] {k : Type*} [CommRing k] [Linear k C] [MonoidalLinear k C]
  {R S T M N P : C} {Y X Y' X' : SSet.{w}}

variable (k) in
/-- **The product on page `r` of the spectral sequence of a map `π : Y ⟶ X`**,
`E_r^{s,t} × E_r^{s',t'} → E_r^{s+s',t+t'}`, induced by the Alexander–Whitney cup product of
cochains of `Y`, for a coefficient morphism `u : T ⟶ R ⊗ S` and a pairing `μ : M ⊗ N ⟶ P`. -/
abbrev baseSkeletonSpectralSequenceProduct (π : Y ⟶ X) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) {r : ℤ}
    (hr : 1 ≤ r) {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'') (ht : t + t' = t'') {m q : ℕ}
    (hm : s + t = m) (hq : s' + t' = q) :
    ((baseSkeletonSpectralSequence R k M π).page r).X (s, t) →ₗ[k]
      ((baseSkeletonSpectralSequence S k N π).page r).X (s', t') →ₗ[k]
        ((baseSkeletonSpectralSequence T k P π).page r).X (s'', t'') :=
  SubmoduleFiltration.spectralSequenceProduct
    (cupCochainHom k (Y.alexanderWhitneyDiagonal u) μ) (d_cupCochainHom _ μ)
    (cupCochainHom_mem_baseSkeletonFiltration _ u μ) hr hs ht hm hq

/-- **The Leibniz rule**: the differential `d_r : E_r^{s,t} → E_r^{s+r,t-r+1}` of the spectral
sequence of a map `π : Y ⟶ X` satisfies `d_r (x y) = d_r(x) y + (-1)^(s+t) x d_r(y)` for
`x ∈ E_r^{s,t}`. -/
theorem baseSkeletonSpectralSequence_d_product (π : Y ⟶ X) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) {r : ℤ}
    (hr : 1 ≤ r) {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'') (ht : t + t' = t'') {m q : ℕ}
    (hm : s + t = m) (hq : s' + t' = q)
    (x : ((baseSkeletonSpectralSequence R k M π).page r).X (s, t))
    (y : ((baseSkeletonSpectralSequence S k N π).page r).X (s', t')) :
    (((baseSkeletonSpectralSequence T k P π).page r).d (s'', t'') (s'' + r, t'' - r + 1)).hom
        (baseSkeletonSpectralSequenceProduct k π u μ hr hs ht hm hq x y) =
      baseSkeletonSpectralSequenceProduct k π u μ hr (m := m + 1) (by omega) (by omega)
          (by push_cast; omega) hq
          ((((baseSkeletonSpectralSequence R k M π).page r).d (s, t) (s + r, t - r + 1)).hom x) y +
        (-1 : ℤ) ^ m • baseSkeletonSpectralSequenceProduct k π u μ hr (q := q + 1) (by omega)
          (by omega) hm (by push_cast; omega) x
          ((((baseSkeletonSpectralSequence S k N π).page r).d (s', t')
            (s' + r, t' - r + 1)).hom y) :=
  SubmoduleFiltration.spectralSequence_d_spectralSequenceProduct _ _ _ hr hs ht hm hq x y

/-- **Naturality of the products**: the morphism of spectral sequences of a commutative square
`f ≫ π' = π ≫ g` of simplicial sets is multiplicative on every page. -/
theorem baseSkeletonSpectralSequenceMap_product {π : Y ⟶ X} {π' : Y' ⟶ X'} {f : Y ⟶ Y'}
    {g : X ⟶ X'} (h : f ≫ π' = π ≫ g) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) {r : ℤ} (hr : 1 ≤ r)
    {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'') (ht : t + t' = t'') {m q : ℕ} (hm : s + t = m)
    (hq : s' + t' = q) (x : ((baseSkeletonSpectralSequence R k M π').page r).X (s, t))
    (y : ((baseSkeletonSpectralSequence S k N π').page r).X (s', t')) :
    (((baseSkeletonSpectralSequenceMap h).hom r hr).f (s'', t'')).hom
        (baseSkeletonSpectralSequenceProduct k π' u μ hr hs ht hm hq x y) =
      baseSkeletonSpectralSequenceProduct k π u μ hr hs ht hm hq
        ((((baseSkeletonSpectralSequenceMap h).hom r hr).f (s, t)).hom x)
        ((((baseSkeletonSpectralSequenceMap h).hom r hr).f (s', t')).hom y) :=
  SubmoduleFiltration.spectralSequenceMap_spectralSequenceProduct _ _ _ _ _ _ _ _ _ _ _ _
    (cochainComplexMap_cupCochainHom f u μ) hr hs ht hm hq x y

/-- **The products converge to the cup product**: where the three entries have reached their
limits, the isomorphisms `SSet.baseSkeletonSpectralSequenceEquivHomologyGr` with the graded pieces
of the cohomology of `Y` carry the product on page `r` to the product induced by the cup product
(`SSet.baseSkeletonHomologyGrProduct_mk`). -/
theorem baseSkeletonSpectralSequenceEquivHomologyGr_product (π : Y ⟶ X) (u : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ P) {r : ℤ} (hr : 1 ≤ r) {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'')
    (ht : t + t' = t'') {m q n : ℕ} (hm : s + t = m) (hq : s' + t' = q) (h : m + q = n)
    (hsr : s < r) (htr : t + 1 < r) (hsr' : s' < r) (htr' : t' + 1 < r)
    (hsr'' : s'' < r) (htr'' : t'' + 1 < r)
    (x : ((baseSkeletonSpectralSequence R k M π).page r).X (s, t))
    (y : ((baseSkeletonSpectralSequence S k N π).page r).X (s', t')) :
    baseSkeletonSpectralSequenceEquivHomologyGr π hr hsr'' htr'' (n := n) (by omega)
        (baseSkeletonSpectralSequenceProduct k π u μ hr hs ht hm hq x y) =
      baseSkeletonHomologyGrProduct k π u μ s s' s'' hs m q n h
        (baseSkeletonSpectralSequenceEquivHomologyGr π hr hsr htr hm x)
        (baseSkeletonSpectralSequenceEquivHomologyGr π hr hsr' htr' hq y) := by
  rw [baseSkeletonSpectralSequenceEquivHomologyGr_apply,
    baseSkeletonSpectralSequenceEquivHomologyGr_apply,
    baseSkeletonSpectralSequenceEquivHomologyGr_apply,
    SubmoduleFiltration.spectralSequencePageXIso_spectralSequenceProduct (h := h)]
  exact baseSkeletonPageEquivHomologyGr_pageProduct _ u μ hs h _ _ _ _ _ _ _ _

end Product

end SSet
