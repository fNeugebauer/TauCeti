/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Vanishing
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.InducedFiltration.Naturality
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Multiplicative.Algebra
public import TauCeti.AlgebraicTopology.SimplicialSet.AlexanderWhitney.Cup
public import TauCeti.AlgebraicTopology.SimplicialSet.Skeleton.Preimage

/-!
# The multiplicative filtration of the cochains of a simplicial set over another

Let `π : Y ⟶ X` be a map of simplicial sets. The cochains `Hom(C(Y; R), M)` of `Y` are filtered by
the skeleta of `X`: stage `F^s` consists of the cochains vanishing on the simplices of `Y` whose
image in `X` is a degeneracy of a simplex of dimension `< s`.

This filtration is multiplicative for the Alexander–Whitney cup product, `F^s ⌣ F^t ⊆ F^{s+t}`: if
the image of `y` is a degeneracy of a simplex of dimension `< s + t`, then the image of the front
face of `y` is a degeneracy of a simplex of dimension `< s`, or that of the complementary back face
is one of a simplex of dimension `< t` (`SSet.map_subinterval_mem_skeletonPreimage_or`). It is also
finite in each degree and natural in commutative squares. The theory of multiplicative filtrations
by submodules (`CochainComplex.SubmoduleFiltration.pageProduct`) therefore gives products on every
page `E_r^{s,n}`, `s` the filtration degree and `n` the total degree, which converge
to the cup product on the cohomology of `Y`. They are unital and associative when the pairings of
coefficients are.

No hypothesis is made on `π`, and the pages are not computed here. The spectral sequence is in
`TauCeti.AlgebraicTopology.Cohomology.Fibration.Multiplicative.SpectralSequence`, and the
specialization to the singular simplicial map of a continuous map in
`TauCeti.AlgebraicTopology.Cohomology.Fibration.Multiplicative`.

## Main definitions

* `SSet.baseSkeletonFiltration`: the filtration of the cochains of `Y`.
* `SSet.baseSkeletonPageEquivHomologyGr`: the isomorphism of the limit page `E_r^{s,n}`,
  `s < r` and `n + 1 < s + r`, with `F^s Hⁿ(Y) / F^{s+1} Hⁿ(Y)`.
* `SSet.baseSkeletonPageProduct`, `SSet.baseSkeletonHomologyGrProduct`: the products on the pages
  and on the graded pieces of the cohomology.
* `SSet.baseSkeletonPageMap`: the map of pages of a commutative square.
* `SSet.baseSkeletonPageConst`: the classes of the constant `0`-cochains on the pages.

## Main results

* `SSet.mem_baseSkeletonFiltration_iff`: the cochains of filtration `s`.
* `SSet.baseSkeletonFiltration_F_eq_top`, `SSet.baseSkeletonFiltration_F_eq_bot`: `F^s` is
  everything for `s ≤ 0`, and zero in degree `n` for `s > n`.
* `SSet.cupCochainHom_mem_baseSkeletonFiltration`, `SSet.cup_mem_homologyFiltration`: the cup
  product respects the filtrations of cochains and of cohomology.
* `SSet.baseSkeletonPageEquivHomologyGr_pageProduct`: on the limit page the product is the one
  induced by the cup product, which `SSet.baseSkeletonHomologyGrProduct_mk` computes.
* `SSet.cochainComplexMap_cupCochainHom`: the pullback of cochains is multiplicative.
* `SSet.baseSkeletonPageMap_pageProduct`, `SSet.baseSkeletonPageMap_pageConst`: the products on the
  pages and the classes of the constant `0`-cochains are natural.
* `SSet.baseSkeletonPageProduct_pageConst_left`, `SSet.baseSkeletonPageProduct_pageConst_right`,
  `SSet.baseSkeletonPageProduct_assoc`: the unit and associativity laws.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés*, Ann. of Math. 54 (1951), 425–505.
* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Opposite Simplicial
open CochainComplex TauCeti.ChainComplex

universe w v u

namespace SSet

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

section Filtration

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*)
  [CommRing k] [Linear k C] (M : C) {Y X Y' X' : SSet.{w}}

/-- **The filtration of the cochains of a simplicial set over `X` by the base**. For a map
`π : Y ⟶ X` of simplicial sets, stage `s ∈ ℤ` of this decreasing filtration of the cochains
`Hom(C(Y; R), M)` consists of the cochains vanishing on the simplices of `Y` whose image in `X` is a
degeneracy of a simplex of dimension `< s` (`SSet.mem_baseSkeletonFiltration_iff`): the kernel of
the restriction to the subcomplex `SSet.skeletonPreimage π s` of `Y`. -/
def baseSkeletonFiltration (π : Y ⟶ X) :
    SubmoduleFiltration ((Y.chainComplex R).linearYonedaObj k M) where
  F s n := LinearMap.ker ((cochainComplexMap (R := R) (k := k) (M := M)
    (skeletonPreimage π s).ι).f n).hom
  antitone n s s' h := by
    beta_reduce
    rw [← Subcomplex.homOfLE_ι ((skeletonPreimage π).monotone h), cochainComplexMap_comp,
      HomologicalComplex.comp_f, ModuleCat.hom_comp]
    exact LinearMap.ker_le_ker_comp _ _
  d_mem s n x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← Hom.comm_apply, hx, map_zero]

variable {R k M}

/-- A cochain has filtration `s` exactly when it vanishes on every simplex of `Y` whose image in
`X` lies in `X.skeleton s`, the subcomplex generated by the simplices of dimension `< s`. -/
theorem mem_baseSkeletonFiltration_iff {π : Y ⟶ X} {s : ℤ} {n : ℕ}
    {φ : (Y.chainComplex R).X n ⟶ M} :
    φ ∈ (baseSkeletonFiltration R k M π).F s n ↔
      ∀ y : Y _⦋n⦌, π.app _ y ∈ (X.skeleton s.toNat).obj (op ⦋n⦌) →
        Y.ιChainComplex y ≫ φ = 0 := by
  refine LinearMap.mem_ker.trans
    ((chainComplexMap_f_comp_eq_zero_iff (skeletonPreimage π s).ι R φ).trans ?_)
  exact ⟨fun h y hy ↦ h ⟨y, mem_skeletonPreimage_obj_iff.2 hy⟩,
    fun h y ↦ h y (mem_skeletonPreimage_obj_iff.1 y.property)⟩

/-- Every cochain has filtration `s ≤ 0`. -/
theorem baseSkeletonFiltration_F_eq_top (π : Y ⟶ X) {s : ℤ} (hs : s ≤ 0) (n : ℕ) :
    (baseSkeletonFiltration R k M π).F s n = ⊤ := by
  refine top_unique fun φ _ ↦ mem_baseSkeletonFiltration_iff.2 fun y hy ↦ ?_
  simp [Int.toNat_of_nonpos hs] at hy

/-- **The filtration is finite in each degree**: no nonzero `n`-cochain has filtration `s > n`,
because every `n`-simplex of `X` lies in `X.skeleton (n + 1)`. -/
theorem baseSkeletonFiltration_F_eq_bot (π : Y ⟶ X) {s : ℤ} {n : ℕ} (hs : (n : ℤ) < s) :
    (baseSkeletonFiltration R k M π).F s n = ⊥ := by
  refine bot_unique fun φ hφ ↦ (Submodule.mem_bot k).2 ?_
  exact chainComplex_hom_ext fun y ↦ (mem_baseSkeletonFiltration_iff.1 hφ y
    (X.mem_skeleton _ (by omega))).trans comp_zero.symm

/-- **Functoriality of the filtration**: in a commutative square of simplicial sets, pulling back
cochains along the map on top preserves the filtration. -/
theorem cochainComplexMap_mem_baseSkeletonFiltration {π : Y ⟶ X} {π' : Y' ⟶ X'} {f : Y ⟶ Y'}
    {g : X ⟶ X'} (h : f ≫ π' = π ≫ g) (s : ℤ) (n : ℕ)
    {φ : ((Y'.chainComplex R).linearYonedaObj k M).X n}
    (hφ : φ ∈ (baseSkeletonFiltration R k M π').F s n) :
    ((cochainComplexMap f).f n).hom φ ∈ (baseSkeletonFiltration R k M π).F s n := by
  refine mem_baseSkeletonFiltration_iff.2 fun y hy ↦ ?_
  refine (ι_chainComplexMap_f_assoc _ _ f R y _).trans ?_
  exact mem_baseSkeletonFiltration_iff.1 hφ _ (mem_skeletonPreimage_obj_iff.1
    (skeletonPreimage_le_preimage h s _ (mem_skeletonPreimage_obj_iff.2 hy)))

/-! ### The pages -/

/-- The pages vanish in negative filtration. -/
theorem subsingleton_baseSkeletonFiltration_page_of_neg (π : Y ⟶ X) (r : ℤ) {s : ℤ} (hs : s < 0)
    (n : ℕ) : Subsingleton ((baseSkeletonFiltration R k M π).page r s n) :=
  SubmoduleFiltration.subsingleton_page_of_F_eq_top _
    (baseSkeletonFiltration_F_eq_top π (by omega) n) r

/-- The pages vanish in filtration larger than the total degree. -/
theorem subsingleton_baseSkeletonFiltration_page_of_lt (π : Y ⟶ X) (r : ℤ) {s : ℤ} {n : ℕ}
    (hs : (n : ℤ) < s) : Subsingleton ((baseSkeletonFiltration R k M π).page r s n) :=
  SubmoduleFiltration.subsingleton_page_of_F_eq_bot _ (baseSkeletonFiltration_F_eq_bot π hs) r

/-- No differential `d_r` with `n + 1 < s + r` leaves `(s, n)`: its target has filtration larger
than its total degree. -/
theorem baseSkeletonFiltration_inf_map_d_eq_bot (π : Y ⟶ X) {r s : ℤ} {n : ℕ}
    (h : (n : ℤ) + 1 < s + r) :
    (baseSkeletonFiltration R k M π).F (s + r) (n + 1) ⊓
      ((baseSkeletonFiltration R k M π).F s n).map
        (((Y.chainComplex R).linearYonedaObj k M).d n (n + 1)).hom = ⊥ := by
  rw [baseSkeletonFiltration_F_eq_bot π (by push_cast; omega), bot_inf_eq]

/-- **Convergence**: for `s < r` and `n + 1 < s + r`, the page `E_r^{s,n}` is the graded piece
`F^s Hⁿ / F^{s+1} Hⁿ` of the filtration of the cohomology `Hⁿ` of `Y` induced by the filtration of
its cochains, since no differential `d_{r'}`, `r' ≥ r`, enters or leaves `(s, n)`. -/
def baseSkeletonPageEquivHomologyGr (π : Y ⟶ X) {r s : ℤ} {n : ℕ} (hs : s < r)
    (h : (n : ℤ) + 1 < s + r) :
    (baseSkeletonFiltration R k M π).page r s n ≃ₗ[k]
      (baseSkeletonFiltration R k M π).homologyGr s n :=
  (baseSkeletonFiltration R k M π).pageEquivHomologyGr
    (baseSkeletonFiltration_inf_map_d_eq_bot π h)
    ((SubmoduleFiltration.filtrationBoundaries_le_almostBoundaries _ fun m _ ↦
      baseSkeletonFiltration_F_eq_top π (by omega) m).trans le_sup_right)

/-- On representatives, the isomorphism `SSet.baseSkeletonPageEquivHomologyGr` is the map of
`CochainComplex.SubmoduleFiltration.pageToHomologyGr`: it sends the class of an almost cycle, which
is then a cocycle, to the class of its cohomology class. -/
@[simp]
theorem coe_baseSkeletonPageEquivHomologyGr (π : Y ⟶ X) {r s : ℤ} {n : ℕ} (hs : s < r)
    (h : (n : ℤ) + 1 < s + r) :
    ⇑(baseSkeletonPageEquivHomologyGr (R := R) (k := k) (M := M) π hs h) =
      (baseSkeletonFiltration R k M π).pageToHomologyGr
        (baseSkeletonFiltration_inf_map_d_eq_bot π h) :=
  SubmoduleFiltration.coe_pageEquivHomologyGr _ _ _

/-- The filtration of the cohomology of `Y` is exhaustive: `F^s Hⁿ = Hⁿ` for `s ≤ 0`. -/
theorem baseSkeletonFiltration_homologyFiltration_eq_top (π : Y ⟶ X) {s : ℤ} (hs : s ≤ 0)
    (n : ℕ) : (baseSkeletonFiltration R k M π).homologyFiltration s n = ⊤ :=
  SubmoduleFiltration.homologyFiltration_eq_top_of_F_eq_top _
    (baseSkeletonFiltration_F_eq_top π hs n)

/-- The filtration of the cohomology of `Y` is finite: `F^s Hⁿ = 0` for `s > n`. -/
theorem baseSkeletonFiltration_homologyFiltration_eq_bot (π : Y ⟶ X) {s : ℤ} {n : ℕ}
    (hs : (n : ℤ) < s) : (baseSkeletonFiltration R k M π).homologyFiltration s n = ⊥ :=
  SubmoduleFiltration.homologyFiltration_eq_bot_of_F_eq_bot _
    (baseSkeletonFiltration_F_eq_bot π hs)

/-- **The map of pages of a commutative square** `f ≫ π' = π ≫ g` of simplicial sets, induced by
pulling back cochains along `f`. -/
abbrev baseSkeletonPageMap {π : Y ⟶ X} {π' : Y' ⟶ X'} {f : Y ⟶ Y'} {g : X ⟶ X'}
    (h : f ≫ π' = π ≫ g) (r s : ℤ) (n : ℕ) :
    (baseSkeletonFiltration R k M π').page r s n →ₗ[k]
      (baseSkeletonFiltration R k M π).page r s n :=
  SubmoduleFiltration.pageMap (cochainComplexMap f)
    (cochainComplexMap_mem_baseSkeletonFiltration h) r s n

/-- The constant `0`-cochains are cocycles of filtration `0`. -/
theorem constCochain_mem_filtrationCycles (π : Y ⟶ X) (e : R ⟶ M) :
    Y.constCochain e ∈ (baseSkeletonFiltration R k M π).filtrationCycles 0 0 := by
  refine (baseSkeletonFiltration R k M π).mem_filtrationCycles_iff.2 ⟨?_, ?_⟩
  · rw [baseSkeletonFiltration_F_eq_top _ le_rfl]
    exact Submodule.mem_top
  · exact (linearYonedaObj_d_apply 0 1 _).trans (Y.d_comp_constCochain e)

variable (k) in
/-- The class on page `r`, in filtration `0` and total degree `0`, of the constant `0`-cochain with
value `e : R ⟶ M`. For `e` the unit of a ring of coefficients it is the unit for the products on
page `r` (`SSet.baseSkeletonPageProduct_pageConst_left`,
`SSet.baseSkeletonPageProduct_pageConst_right`). -/
def baseSkeletonPageConst (π : Y ⟶ X) (e : R ⟶ M) (r : ℤ) :
    (baseSkeletonFiltration R k M π).page r 0 0 :=
  Submodule.Quotient.mk (Submodule.inclusion
    ((baseSkeletonFiltration R k M π).filtrationCycles_le_almostCycles r 0 0)
    ⟨Y.constCochain e, constCochain_mem_filtrationCycles π e⟩)

/-- The class `SSet.baseSkeletonPageConst` is represented by the constant cochain, which is a
cocycle of filtration `0`. -/
theorem baseSkeletonPageConst_def (π : Y ⟶ X) (e : R ⟶ M) (r : ℤ) :
    baseSkeletonPageConst k π e r =
      Submodule.Quotient.mk (Submodule.inclusion
        ((baseSkeletonFiltration R k M π).filtrationCycles_le_almostCycles r 0 0)
        ⟨Y.constCochain e, constCochain_mem_filtrationCycles π e⟩) :=
  (rfl)

/-- For a commutative square `f ≫ π' = π ≫ g` of simplicial sets, pulling back along `f` carries
the classes of the constant `0`-cochains to the classes of the constant `0`-cochains. -/
theorem baseSkeletonPageMap_pageConst {π : Y ⟶ X} {π' : Y' ⟶ X'} {f : Y ⟶ Y'} {g : X ⟶ X'}
    (h : f ≫ π' = π ≫ g) (e : R ⟶ M) (r : ℤ) :
    baseSkeletonPageMap h r 0 0 (baseSkeletonPageConst k π' e r) =
      baseSkeletonPageConst k π e r := by
  refine (SubmoduleFiltration.pageMap_mk _ _ _ _ _ _).trans (congrArg _ (Subtype.ext ?_))
  refine chainComplex_hom_ext fun y ↦ ?_
  rw [SubmoduleFiltration.coe_almostCyclesMap_apply, cochainComplexMap_f_apply]
  exact (ι_chainComplexMap_f_assoc _ _ f R y _).trans (by simp)

end Filtration

section Product

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] {k : Type*} [CommRing k] [Linear k C] [MonoidalLinear k C]
  {R S T M N P : C} {Y X Y' X' : SSet.{w}}

/-- **The cup product of cochains respects the filtration by the base**: for a map `π : Y ⟶ X` of
simplicial sets, the cup product of a cochain of filtration `s` and a cochain of filtration `t` has
filtration `s + t`. -/
theorem cupCochainHom_mem_baseSkeletonFiltration (π : Y ⟶ X) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P)
    (s t : ℤ) (p q n : ℕ) (h : p + q = n) {φ : ((Y.chainComplex R).linearYonedaObj k M).X p}
    {ψ : ((Y.chainComplex S).linearYonedaObj k N).X q}
    (hφ : φ ∈ (baseSkeletonFiltration R k M π).F s p)
    (hψ : ψ ∈ (baseSkeletonFiltration S k N π).F t q) :
    cupCochainHom k (Y.alexanderWhitneyDiagonal u) μ p q n h φ ψ ∈
      (baseSkeletonFiltration T k P π).F (s + t) n := by
  refine mem_baseSkeletonFiltration_iff.2 fun y hy ↦ ?_
  rw [cupCochainHom_apply, cupCochain_apply,
    ιChainComplex_alexanderWhitneyDiagonal_f_tensorCochain _ _ _ _ _ _ h]
  -- The front face of `y` lies in the subcomplex where `φ` vanishes, or its back face in that
  -- where `ψ` vanishes.
  obtain hy | hy := map_subinterval_mem_skeletonPreimage_or π
    (mem_skeletonPreimage_obj_iff.2 hy) p q h.le
  · rw [mem_baseSkeletonFiltration_iff.1 hφ _ (mem_skeletonPreimage_obj_iff.1 hy)]
    simp
  · rw [mem_baseSkeletonFiltration_iff.1 hψ _ (mem_skeletonPreimage_obj_iff.1 hy)]
    simp

/-- **The cup product on cohomology respects the filtration by the base**:
`F^s Hᵖ · F^t H^q ⊆ F^{s+t} H^{p+q}`. -/
theorem cup_mem_homologyFiltration (π : Y ⟶ X) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) {s t : ℤ}
    {p q n : ℕ} (h : p + q = n) {a : ((Y.chainComplex R).linearYonedaObj k M).homology p}
    {b : ((Y.chainComplex S).linearYonedaObj k N).homology q}
    (ha : a ∈ (baseSkeletonFiltration R k M π).homologyFiltration s p)
    (hb : b ∈ (baseSkeletonFiltration S k N π).homologyFiltration t q) :
    cup k (Y.alexanderWhitneyDiagonal u) μ p q n h a b ∈
      (baseSkeletonFiltration T k P π).homologyFiltration (s + t) n := by
  rw [cup_def]
  exact SubmoduleFiltration.moduleCatHomologyMap₂_mem_homologyFiltration _ _
    (cupCochainHom_mem_baseSkeletonFiltration π u μ) le_rfl h ha hb

variable (k) in
/-- **The product on page `r`** `E_r^{s,p} × E_r^{t,q} → E_r^{v,n}`, for `v = s + t` and
`n = p + q`, induced by the cup product of cochains of `Y`. The differential `d_r` is a derivation
for it (`CochainComplex.SubmoduleFiltration.pageD_pageProduct`), and it induces the product on page
`r + 1` (`CochainComplex.SubmoduleFiltration.pageSuccEquiv_pageProduct`). -/
abbrev baseSkeletonPageProduct (π : Y ⟶ X) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) (r s t v : ℤ)
    (hv : s + t = v) (p q n : ℕ) (h : p + q = n) :
    (baseSkeletonFiltration R k M π).page r s p →ₗ[k]
      (baseSkeletonFiltration S k N π).page r t q →ₗ[k]
        (baseSkeletonFiltration T k P π).page r v n :=
  SubmoduleFiltration.pageProduct (cupCochainHom k (Y.alexanderWhitneyDiagonal u) μ)
    (d_cupCochainHom _ μ) (cupCochainHom_mem_baseSkeletonFiltration π u μ) r s t v hv p q n h

variable (k) in
/-- **The product of graded pieces of the cohomology of `Y`**
`gr^s Hᵖ × gr^t H^q → gr^v Hⁿ`, for `v = s + t` and `n = p + q`, induced by the cup product. -/
abbrev baseSkeletonHomologyGrProduct (π : Y ⟶ X) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) (s t v : ℤ)
    (hv : s + t = v) (p q n : ℕ) (h : p + q = n) :
    (baseSkeletonFiltration R k M π).homologyGr s p →ₗ[k]
      (baseSkeletonFiltration S k N π).homologyGr t q →ₗ[k]
        (baseSkeletonFiltration T k P π).homologyGr v n :=
  SubmoduleFiltration.homologyGrProduct (cupCochainHom k (Y.alexanderWhitneyDiagonal u) μ)
    (d_cupCochainHom _ μ) (cupCochainHom_mem_baseSkeletonFiltration π u μ) s t v hv p q n h

/-- The product of graded pieces is computed by the cup product of cohomology classes. -/
theorem baseSkeletonHomologyGrProduct_mk (π : Y ⟶ X) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) (s t : ℤ)
    (p q n : ℕ) (h : p + q = n) (a : (baseSkeletonFiltration R k M π).homologyFiltration s p)
    (b : (baseSkeletonFiltration S k N π).homologyFiltration t q) :
    baseSkeletonHomologyGrProduct k π u μ s t (s + t) rfl p q n h (Submodule.Quotient.mk a)
        (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨cup k (Y.alexanderWhitneyDiagonal u) μ p q n h a b,
        cup_mem_homologyFiltration π u μ h a.property b.property⟩ := by
  rw [SubmoduleFiltration.homologyGrProduct_mk]
  exact congrArg _ (Subtype.ext ((SubmoduleFiltration.coe_homologyFiltrationProduct_apply ..).trans
    (LinearMap.congr_fun₂ (cup_def _ μ p q n h) _ _).symm))

/-- **The product on the limit page is the cup product**: on a page `r` where no differential enters
or leaves the three positions, the isomorphisms `SSet.baseSkeletonPageEquivHomologyGr` with the
graded pieces of the cohomology of `Y` carry the product on page `r` to the product of graded pieces
induced by the cup product. -/
theorem baseSkeletonPageEquivHomologyGr_pageProduct (π : Y ⟶ X) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P)
    {r s t v : ℤ} (hv : s + t = v) {p q n : ℕ} (h : p + q = n) (hs : s < r) (ht : t < r)
    (hv' : v < r) (hp : (p : ℤ) + 1 < s + r) (hq : (q : ℤ) + 1 < t + r) (hn : (n : ℤ) + 1 < v + r)
    (x : (baseSkeletonFiltration R k M π).page r s p)
    (y : (baseSkeletonFiltration S k N π).page r t q) :
    baseSkeletonPageEquivHomologyGr π hv' hn
        (baseSkeletonPageProduct k π u μ r s t v hv p q n h x y) =
      baseSkeletonHomologyGrProduct k π u μ s t v hv p q n h
        (baseSkeletonPageEquivHomologyGr π hs hp x)
        (baseSkeletonPageEquivHomologyGr π ht hq y) := by
  simp only [coe_baseSkeletonPageEquivHomologyGr]
  exact SubmoduleFiltration.pageToHomologyGr_pageProduct _ _ _ hv h _ _ _ x y

/-- Pulling back cochains along a map of simplicial sets is multiplicative for the
Alexander–Whitney cup product. -/
theorem cochainComplexMap_cupCochainHom (f : Y ⟶ Y') (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) (p q n : ℕ)
    (h : p + q = n) (φ : ((Y'.chainComplex R).linearYonedaObj k M).X p)
    (ψ : ((Y'.chainComplex S).linearYonedaObj k N).X q) :
    ((cochainComplexMap f).f n).hom
        (cupCochainHom k (Y'.alexanderWhitneyDiagonal u) μ p q n h φ ψ) =
      cupCochainHom k (Y.alexanderWhitneyDiagonal u) μ p q n h (((cochainComplexMap f).f p).hom φ)
        (((cochainComplexMap f).f q).hom ψ) := by
  rw [cochainComplexMap_f_apply, cochainComplexMap_f_apply, cochainComplexMap_f_apply,
    cupCochainHom_apply, cupCochainHom_apply]
  exact (cupCochain_naturality _ μ _ _ _ _ (alexanderWhitneyDiagonal_naturality f u)
    p q n h φ ψ).symm

/-- **Naturality of the products on the pages**: for a commutative square `f ≫ π' = π ≫ g` of
simplicial sets, pulling back along `f` is multiplicative on every page. -/
theorem baseSkeletonPageMap_pageProduct {π : Y ⟶ X} {π' : Y' ⟶ X'} {f : Y ⟶ Y'} {g : X ⟶ X'}
    (hf : f ≫ π' = π ≫ g) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) (r s t v : ℤ) (hv : s + t = v)
    (p q n : ℕ) (h : p + q = n) (x : (baseSkeletonFiltration R k M π').page r s p)
    (y : (baseSkeletonFiltration S k N π').page r t q) :
    baseSkeletonPageMap hf r v n (baseSkeletonPageProduct k π' u μ r s t v hv p q n h x y) =
      baseSkeletonPageProduct k π u μ r s t v hv p q n h (baseSkeletonPageMap hf r s p x)
        (baseSkeletonPageMap hf r t q y) :=
  SubmoduleFiltration.pageMap_pageProduct _ _ _ _ _ _ _ _ _ _ _ _
    (cochainComplexMap_cupCochainHom f u μ) r s t v hv p q n h x y

/-! ### Unit and associativity laws -/

/-- **The left unit law on page `r`**: the class of the constant `0`-cochain with value `e` is a
left unit, under the hypotheses of `SSet.cupCochain_constCochain_left`. -/
theorem baseSkeletonPageProduct_pageConst_left (π : Y ⟶ X) {u : S ⟶ R ⊗ S} {μ : M ⊗ N ⟶ N}
    {e : R ⟶ M} {η : 𝟙_ C ⟶ M} (hu : u ≫ e ▷ S = (λ_ S).inv ≫ η ▷ S)
    (hμ : η ▷ N ≫ μ = (λ_ N).hom) (r t : ℤ) (q : ℕ)
    (y : (baseSkeletonFiltration S k N π).page r t q) :
    baseSkeletonPageProduct k π u μ r 0 t t (zero_add t) 0 q q (zero_add q)
      (baseSkeletonPageConst k π e r) y = y :=
  SubmoduleFiltration.pageProduct_unit_left _ _ _ _
    (fun ψ ↦ by
      rw [cupCochainHom_apply]
      exact cupCochain_constCochain_left Y hu hμ (zero_add q) ψ) r t y

/-- **The right unit law on page `r`**: the class of the constant `0`-cochain with value `e` is a
right unit, under the hypotheses of `SSet.cupCochain_constCochain_right`. -/
theorem baseSkeletonPageProduct_pageConst_right (π : Y ⟶ X) {u : R ⟶ R ⊗ S} {μ : M ⊗ N ⟶ M}
    {e : S ⟶ N} {η : 𝟙_ C ⟶ N} (hu : u ≫ R ◁ e = (ρ_ R).inv ≫ R ◁ η)
    (hμ : M ◁ η ≫ μ = (ρ_ M).hom) (r s : ℤ) (m : ℕ)
    (x : (baseSkeletonFiltration R k M π).page r s m) :
    baseSkeletonPageProduct k π u μ r s 0 s (add_zero s) m 0 m (add_zero m) x
      (baseSkeletonPageConst k π e r) = x :=
  SubmoduleFiltration.pageProduct_unit_right _ _ _ _
    (fun φ ↦ by
      rw [cupCochainHom_apply]
      exact cupCochain_constCochain_right Y hu hμ (add_zero m) φ) r s x

/-- **Associativity of the products on page `r`**, for coefficient morphisms that are coassociative
up to the associator (`hu`) and pairings that are associative up to the associator (`hμ`), as in
`SSet.cupCochain_alexanderWhitneyDiagonal_assoc`. -/
theorem baseSkeletonPageProduct_assoc (π : Y ⟶ X) {R₁ R₂ R₃ T₁₂ T₂₃ M₁ M₂ M₃ M₁₂ M₂₃ : C}
    {u₁₂ : T₁₂ ⟶ R₁ ⊗ R₂} {u : T ⟶ T₁₂ ⊗ R₃} {u₂₃ : T₂₃ ⟶ R₂ ⊗ R₃} {u' : T ⟶ R₁ ⊗ T₂₃}
    (hu : u ≫ u₁₂ ▷ R₃ ≫ (α_ R₁ R₂ R₃).hom = u' ≫ R₁ ◁ u₂₃)
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ P} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ P}
    (hμ : μ₁₂ ▷ M₃ ≫ μ = (α_ M₁ M₂ M₃).hom ≫ M₁ ◁ μ₂₃ ≫ μ') (r : ℤ) {s t v s' t' w : ℤ}
    (hs' : s + t = s') (hw : s' + v = w) (ht' : t + v = t') (hw' : s + t' = w)
    {m q l m' q' n : ℕ} (hm' : m + q = m') (hn : m' + l = n) (hq' : q + l = q') (hn' : m + q' = n)
    (x : (baseSkeletonFiltration R₁ k M₁ π).page r s m)
    (y : (baseSkeletonFiltration R₂ k M₂ π).page r t q)
    (z : (baseSkeletonFiltration R₃ k M₃ π).page r v l) :
    baseSkeletonPageProduct k π u μ r s' v w hw m' l n hn
        (baseSkeletonPageProduct k π u₁₂ μ₁₂ r s t s' hs' m q m' hm' x y) z =
      baseSkeletonPageProduct k π u' μ' r s t' w hw' m q' n hn' x
        (baseSkeletonPageProduct k π u₂₃ μ₂₃ r t v t' ht' q l q' hq' y z) :=
  SubmoduleFiltration.pageProduct_assoc _ _ _ _ _ _ _ _ _ _ _ _ r hs' hw ht' hw' hm' hn hq' hn'
    (fun φ₁ φ₂ φ₃ ↦ by
      simp only [cupCochainHom_apply]
      exact cupCochain_alexanderWhitneyDiagonal_assoc Y hu hμ hm' hn hq' hn' φ₁ φ₂ φ₃) x y z

end Product

end SSet
