/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiberComponents.SecondPage
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.SecondPage

/-!
# The two identifications of the row `t = 0` of the cohomological Serre spectral sequence agree

Let `p : E → B` be a Serre fibration over a relative CW complex `C` with skeleta `Xⁿ`, and let `M`
be a module over a commutative ring `R`. The cohomology `Hⁿ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)` is identified
with the cellular cochains `Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F))` in two ways:

* by the bicomplex of vertical simplices, which works in every bidegree
  (`TauCeti.TopCat.preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup`);
* for `t = 0`, by the inverse of the fibre-evaluation map
  (`TauCeti.TopCat.serreFiberEvaluationMap`), which evaluates the class `c (p ∘ σ)` at the initial
  vertex of a singular simplex `σ` of `p⁻¹(Xⁿ)`.

This file shows that they agree, and so do the resulting identifications of the row `t = 0` of the
first two pages. A zigzag of the bicomplex which ends in the row `t = 0` is a single cochain `a` of
the space of the vertical `0`-simplices, that is of the preimage of the pair. Its fibre classes are
the classes in `H⁰` of the fibres with the values `a σ` at the initial vertices of the simplices
`σ`, and there is no sign.

## Main results

* `TauCeti.TopCat.sectionCohomologyMap_mem_fiberCohomologyGraph`: over any pair of subsets of the
  base, a class with values in `H⁰` of the fibres and its evaluation at the points of the fibres are
  the ends of a zigzag.
* `TauCeti.TopCat.preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup_zero_inv`: for
  `t = 0`, the inverse of the first identification is the fibre-evaluation map.
* `TauCeti.TopCat.serreVerticalSimplicesFirstPageXIso_zero`: the two identifications of the row
  `t = 0` of the first page agree.
* `serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCochainComplexHomology_zero`, in the
  namespace `TauCeti.TopCat`: the same for the second page.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Convexity Topology Topology.RelCWComplex TauCeti.LocalCoefficientSystem
open TopCat.Hom
open scoped Simplicial

universe u

namespace TauCeti

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}

/-- A `0`-cochain of a space represents the class with the same values at the points. -/
private lemma mem_moduleCatClassGraph_zero_of_eval {X : TopCat.{u}}
    {c : (X.singularCochainComplex (ModuleCat.of R R) R M).X 0}
    {α : X.singularCohomology (ModuleCat.of R R) R M 0}
    (h : ∀ x : X, TopCat.cochainValue (TopCat.toSSetObj₀Equiv.symm x) c =
      singularCohomologyZeroEvalHom M x α) :
    (c, α) ∈ (X.singularCochainComplex (ModuleCat.of R R) R M).moduleCatClassGraph 0 := by
  obtain ⟨c', hc'⟩ := HomologicalComplex.exists_mem_moduleCatClassGraph α
  obtain rfl : c = c' := by
    refine TopCat.cochainValue_ext fun σ ↦ ?_
    obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective σ
    obtain ⟨z, rfl, rfl⟩ := (HomologicalComplex.mem_moduleCatClassGraph_iff rfl).1 hc'
    rw [HomologicalComplex.moduleCatKerHomologyClass_apply] at h
    refine (h x).trans ((singularCohomologyZeroEvalHom_homologyπ M x _).trans ?_)
    rw [TopCat.cochainValue_apply, cochainValuesEquiv_apply]
    exact congrArg (fun φ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X 0 ⟶ M ↦
      (SSet.ιChainComplex _ _ ≫ φ).hom (1 : R))
        (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)
  exact hc'

/-- The pullback along a flat section `s` of the class of a cochain `b` is the class of the cochain
whose value at a simplex `σ` is the image under `s` of the value of `b` at the image of `σ`. -/
private lemma exists_mem_moduleCatClassGraph_sectionCohomologyMap {P Q : TopPair.{u}} (f : P ⟶ Q)
    (K : LocalCoefficientSystem.{u, u, u} R Q.fst)
    (s : (pullback (TopPair.Hom.fst f).hom).obj K ⟶ (constantFunctor P.fst).obj M) {n : ℕ}
    {b : (Q.directCochainComplex K).X n} {β : Q.directCohomology K n}
    (h : (b, β) ∈ (Q.directCochainComplex K).moduleCatClassGraph n) :
    ∃ a, (a, TopPair.sectionCohomologyMap f K s n β) ∈
        (P.singularCochainComplex (ModuleCat.of R R) R M).moduleCatClassGraph n ∧
      ∀ σ : (TopCat.toSSet.obj P.fst) _⦋n⦌, TopPair.cochainValue σ a = s.app (initialVertex σ)
        (cochainComplexEval K n ((TopCat.toSSet.map (TopPair.Hom.fst f)).app _ σ)
          ((Q.directCochainComplexι K).f n b)) := by
  refine ⟨(P.directCochainComplexConstantMap M).f n
    ((P.directCochainComplexCoefficientMap s).f n ((TopPair.directCochainComplexMap f K).f n b)),
    ?_, fun σ ↦ ?_⟩
  · rw [TopPair.sectionCohomologyMap_def, TopPair.directCohomologyConstantIso_hom]
    exact HomologicalComplex.map_mem_moduleCatClassGraph _
      (HomologicalComplex.map_mem_moduleCatClassGraph _
        (HomologicalComplex.map_mem_moduleCatClassGraph _ h))
  · rw [TopPair.cochainValue_apply]
    -- Read the relative singular cochain as a cochain with values in the constant system.
    refine (congrArg (TopCat.cochainValue σ) (ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom
        (P.directCochainComplexConstantMap_comp_singularCochainComplexShortComplex_f M) n)
          _)).trans ?_
    refine (TopCat.cochainValue_apply σ _).trans ?_
    refine (congrArg (cochainValuesEquiv R M _ n · σ)
      (cochainComplexConstantIso_hom_f_apply P.fst M n _)).trans ?_
    refine (cochainValuesEquiv_cochainComplexConstantXEquiv P.fst M n _ σ).trans ?_
    -- Its value is the image under `s` of the value of the pullback of `b`.
    refine (congrArg (cochainComplexEval _ n σ)
      (P.directCochainComplexCoefficientMap_f_comp_directCochainComplexι_f_apply s n _)).trans ?_
    refine (cochainComplexCoefficientMap_eval s n _ σ).trans ?_
    refine congrArg (s.app (initialVertex σ)) ?_
    refine (congrArg (cochainComplexEval _ n σ)
      (TopPair.directCochainComplexMap_f_comp_directCochainComplexι_f_apply f K n b)).trans ?_
    exact cochainComplexPullback_eval _ K n _ σ

end TauCeti

namespace TauCeti.TopCat

section FiberComponents

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {hp : serreFibrations p}
  {R : Type u} [CommRing R] {M : ModuleCat.{u} R} {S' S : Set B}
  {L : LocalCoefficientSystem.{u, u, u} R (_root_.TopCat.of S)}
  (e : L ≅ serreFiberCohomologyLocalSystemOn S R hp M 0) (hS : S' ⊆ S) {n : ℕ}

/-- The value of a cochain at a simplex, evaluated at a point of the fibre over its initial vertex,
does not depend on how the simplex and the point are written. -/
private lemma eval_fiberCohomologyObjIso_congr (b : (cochainComplex L).X n)
    {σ σ' : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋n⦌} (h : σ = σ')
    (y : p.fiber (initialVertex σ).as.val) (y' : p.fiber (initialVertex σ').as.val)
    (hy : (y : E) = y') :
    singularCohomologyZeroEvalHom M y
        ((fiberCohomologyObjIso e (initialVertex σ)).hom (cochainComplexEval L n σ b)) =
      singularCohomologyZeroEvalHom M y'
        ((fiberCohomologyObjIso e (initialVertex σ')).hom (cochainComplexEval L n σ' b)) := by
  subst h
  obtain rfl : y = y' := Subtype.ext hy
  rfl

/-- **Evaluation at the points of the fibres relates the ends of zigzags.** Let `s` be the section
which evaluates the classes in `H⁰` of the fibres of a Serre fibration at the points of the total
space, over a pair `(S, S')` of subsets of the base. Then the pullback along `s` of a class `β` of
`(S, S')` with values in `H⁰` of the fibres, and `β`, are the ends of a zigzag of the bicomplex of
vertical simplices. -/
theorem sectionCohomologyMap_mem_fiberCohomologyGraph
    (f : p.preimagePair hS ⟶ TopPair.ofInclusion hS)
    (hf : ∀ x, p x.val = (TopPair.Hom.fst f x).val)
    (s : (pullback (TopPair.Hom.fst f).hom).obj L ⟶
      (constantFunctor (p.preimagePair hS).fst).obj M)
    (hs : ∀ x, s.app x = (fiberCohomologyObjIso e
      ((FundamentalGroupoid.map (TopPair.Hom.fst f).hom).obj x)).hom ≫
        singularCohomologyZeroEvalHom M ⟨x.as.val, hf x.as⟩)
    (β : (TopPair.ofInclusion hS).directCohomology L n) :
    (TopPair.sectionCohomologyMap f L s n β, β) ∈ fiberCohomologyGraph e hS n n := by
  obtain ⟨b, hb⟩ := HomologicalComplex.exists_mem_moduleCatClassGraph β
  obtain ⟨a, ha, hab⟩ := exists_mem_moduleCatClassGraph_sectionCohomologyMap f L s hb
  let c : p.verticalCochains hS M n 0 :=
    (TopPair.singularCochainComplexMap (p.vertexPairMap hS)).f n a
  have hc : (c, TopPair.singularCohomologyMap (p.vertexPairMap hS) n
      (TopPair.sectionCohomologyMap f L s n β)) ∈ p.verticalClassGraph hS n 0 :=
    HomologicalComplex.map_mem_moduleCatClassGraph _ ha
  have hcb : (c, b) ∈ fiberClassGraph e hS n := by
    refine mem_fiberClassGraph_iff.2 fun σ ↦ mem_moduleCatClassGraph_zero_of_eval fun x ↦ ?_
    rw [cochainValue_verticalSlice, liftsValue_apply, liftsClass_apply]
    refine (TopPair.cochainValue_singularCochainComplexMap (p.vertexPairMap hS) _ a).trans
      ((hab _).trans ?_)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (singularCohomologyMap_comp_singularCohomologyZeroEvalHom M _ x) _).symm
    -- The prism of `σ` and of a point `x` of its space of lifts is `x`, read as a simplex `ρ` of
    -- the preimage of `S`. It lies over `σ`.
    set τ := TopCat.toSSetObj₀Equiv.symm x
    let ρ := (TopCat.toSSet.map (TopPair.Hom.fst (p.vertexPairMap hS))).app _ (p.verticalPrism σ τ)
    -- The simplex `τ` is the constant one at `x`, by definition.
    have hτ (w) : TopCat.toSSetObjEquiv _ _ τ w = x := rfl
    have hρ (v) : (TopCat.toSSetObjEquiv _ _ ρ v).val = x.val v := by
      rw [TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply, vertexPairMap_fst]
      refine (coe_vertexEval_apply p S _).trans ((verticalPrism_apply p σ τ v _).trans ?_)
      rw [hτ]
    have hσ : (TopCat.toSSet.map (TopPair.Hom.fst f)).app _ ρ = σ := by
      refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun v ↦ Subtype.ext ?_)
      rw [TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply]
      exact (hf _).symm.trans ((congrArg p (hρ v)).trans (DFunLike.congr_fun x.property v))
    refine (ConcreteCategory.congr_hom (hs (initialVertex ρ)) _).trans
      (eval_fiberCohomologyObjIso_congr e _ hσ ⟨(initialVertex ρ).as.val, hf _⟩ _ ?_)
    exact (baseSimplex_single_zero ρ).symm.trans ((hρ _).trans
      (coe_liftsEval_apply p _ (baseSimplex_single_zero σ) x).symm)
  have hG := isVerticalClassGraph_fiberClassGraph e hS
  -- The cochain `c` is a zigzag on its own.
  obtain ⟨z, hz, hzc⟩ := HomologicalComplex₂.exists_mem_zigzag_of_top
    (K := p.verticalBicomplex hS M) (m := n) (n := n) (t := 0)
    (fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)) c (hG.exists_right_iff.1 ⟨b, hcb⟩) 0 (by
      rw [(p.exists_mem_verticalClassGraph_iff hS).1 ⟨_, hc⟩, HomologicalComplex₂.fromBelow_zero])
  exact mem_fiberCohomologyGraph_iff.2 ⟨z, b, hz, hzc ▸ hc, hzc ▸ hcb, hb⟩

end FiberComponents

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] (C : Set B) {D : Set B}
  [RelCWComplex C D] (hp : serreFibrations p) {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- **For `t = 0` the identification of the cohomology of the skeletal pairs is fibre evaluation.**
The inverse of `TauCeti.TopCat.preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup`, which
is constructed from the bicomplex of vertical simplices, is the fibre-evaluation map
`TauCeti.TopCat.serreFiberEvaluationMap`. -/
theorem preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup_zero_inv (n : ℕ) :
    (preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup C hp M 0 n n (add_zero n)).inv =
      serreFiberEvaluationMap p hp M C n := by
  refine ModuleCat.hom_ext (LinearMap.ext fun β ↦ ?_)
  refine (ConcreteCategory.bijective_of_isIso
    (preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup C hp M 0 n n (add_zero n)).hom).1
      (Eq.trans (Iso.inv_hom_id_apply _ β) (Eq.symm ?_))
  rw [preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup_hom_apply_eq_iff,
    serreFiberEvaluationMap_def]
  refine sectionCohomologyMap_mem_fiberCohomologyGraph _ _ (preimageSkeletonPairProj p C n)
    (fun _ ↦ rfl) _ (fun x ↦ ?_) β
  rw [serreSkeletonFiberEvaluation_app, fiberCohomologyObjIso_hom]
  -- The components of the comparison of iterated pullbacks are identities.
  let g := (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0 ⟨p x.as.val⟩).hom
  exact congrArg (· ≫ singularCohomologyZeroEvalHom M _) ((congrArg (· ≫ g)
    (skeletonFiberCohomologyIso_hom_app C hp M 0 (n + 1) _)).trans (Category.id_comp g)).symm

/-- **The two identifications of the row `t = 0` of the first page agree**: the one
which comes from the bicomplex of vertical simplices, and the one through the fibre-evaluation
map. -/
theorem serreVerticalSimplicesFirstPageXIso_zero (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n)
    (ht : st.2 = 0) :
    serreVerticalSimplicesFirstPageXIso C hp M 0 n n (add_zero n) st hs ht =
      serreFiberEvaluationFirstPageXIso C hp M n st hs ht := by
  refine Iso.ext_inv ?_
  rw [serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv,
    serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_inv,
    serreFiberEvaluationFirstPageXIso_inv,
    preimageSkeletonPairCohomologyIsoDirectCellularCochainGroup_zero_inv]

/-- **The two identifications of the row `t = 0` of the second page agree**: the one
which comes from the bicomplex of vertical simplices, and the one through the fibre-evaluation
map. -/
theorem serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCochainComplexHomology_zero
    (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCochainComplexHomology C hp M 0 n st
        hs ht =
      serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology C hp M n st hs ht := by
  refine Iso.ext_inv ((cancel_epi (HomologicalComplex.homologyπ _ n)).1 ?_)
  rw [homologyπ_comp_serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_inv]
  refine (homologyπ_comp_serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso_inv C _ _ n
    st hs ht).trans ?_
  congr 3
  exact congrArg (eqToHom _ ≫ ·) (congrArg Iso.inv
    (serreVerticalSimplicesFirstPageXIso_zero C hp M n st hs ht))

end TauCeti.TopCat
