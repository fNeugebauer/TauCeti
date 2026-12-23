/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Multiplicative
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cohomology
public import TauCeti.Topology.Category.TopCat.Pullback

/-!
# From the Serre spectral sequence to the multiplicative spectral sequence

Let `p : E ⟶ B` be a continuous map. The realization `|Sing B|` of the singular simplicial set of
`B` is a CW complex, and `B` receives from it the counit `ε : |Sing B| ⟶ B` of the adjunction
between realization and singular simplicial set. The base change `|Sing B| ×_B E ⟶ |Sing B|` of `p`
therefore has a cohomological Serre spectral sequence
(`TauCeti.TopCat.serreCohomologySpectralSequence`), that of the filtration of the cochains of
`|Sing B| ×_B E` by vanishing on the preimages of the skeleta of `|Sing B|`. This file maps it to
the multiplicative spectral sequence `TopCat.baseSkeletonSpectralSequence` of `p`.

A singular simplex `σ` of `E` has a canonical lift `(η(p ∘ σ), σ)` to `|Sing B| ×_B E`, where
`η : Sing B ⟶ Sing |Sing B|` is the unit; this is a map of simplicial sets
(`TopCat.toSSetRealizationPullback`), a section of the projection to `Sing E`. If `p ∘ σ` is a
degeneracy of a simplex of dimension `< s`, then `η(p ∘ σ)` lies in the realization of
`(Sing B).skeleton s`, which is the `(s - 1)`-skeleton of `|Sing B|`
(`SSet.range_toTop_map_skeleton_ι`). Pulling back cochains along the lift therefore respects the
filtrations. The argument applies to any space `P` over the realization `|X|` of a simplicial set
and any map `Y ⟶ Sing P` of simplicial sets compatible with a map `Y ⟶ X`, and is given in that
generality.

On the cohomology of `E`, the result is that a class whose pullback to `|Sing B| ×_B E` has
filtration `s` for the Serre spectral sequence has filtration `s` for the multiplicative one
(`TopCat.mem_homologyFiltration_of_singularCohomologyMap_pullbackSnd_mem_range`). It is not proved
here that the converse holds, or that the morphism of spectral sequences is an isomorphism on some
page when `p` is a Serre fibration.

## Main definitions

* `SSet.preimageSkeletonToBaseSkeletonSpectralSequence`: the morphism of spectral sequences for a
  space over the realization of a simplicial set.
* `TopCat.toSSetRealizationPullback`: the lift `Sing E ⟶ Sing (|Sing B| ×_B E)`.
* `TopCat.serreToBaseSkeletonSpectralSequence`: the morphism from the Serre spectral sequence of
  `|Sing B| ×_B E ⟶ |Sing B|` to the multiplicative spectral sequence of `p`.

## Main results

* `SSet.cochainComplexMap_mem_baseSkeletonFiltration_of_preimageSkeleton`: the pullback of cochains
  respects the filtrations.
* `SSet.homologyMap_mem_homologyFiltration_of_mem_range`: so does the pullback of cohomology.
* `TopCat.mem_homologyFiltration_of_singularCohomologyMap_pullbackSnd_mem_range`: the comparison of
  the two filtrations of the cohomology of `E`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés*, Ann. of Math. 54 (1951), 425–505.
* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Chapters 5 and 6.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex CochainComplex Opposite Simplicial Topology

universe w v u

namespace SSet

attribute [local instance] simplicialRealizationCW

variable {Y X : SSet.{w}} {P : TopCat.{w}} {π : Y ⟶ X} {q : P ⟶ |X|} {j : Y ⟶ TopCat.toSSet.obj P}

/-- Let `P` be a space over the realization `|X|` and `j : Y ⟶ Sing P` a map over
`X ⟶ Sing |X|`. If the image in `X` of a simplex `y` of `Y` is a degeneracy of a simplex of
dimension `< s`, then the singular simplex `j y` of `P` lies over the `(s - 1)`-skeleton of
`|X|`. -/
theorem range_toSSetObjEquiv_app_subset_preimageSkeleton
    (h : j ≫ TopCat.toSSet.map q = π ≫ sSetTopAdj.unit.app X) {s : ℤ} {n : ℕ} {y : Y _⦋n⦌}
    (hy : π.app _ y ∈ (X.skeleton s.toNat).obj (op ⦋n⦌)) :
    Set.range (P.toSSetObjEquiv _ (j.app _ y)) ⊆
      TauCeti.preimageSkeleton (Set.univ : Set |X|) q (s - 1) := by
  -- By naturality of the unit, the image of `j y` in `|X|` comes from `|X.skeleton s|`.
  have hq : (TopCat.toSSet.map q).app _ (j.app _ y) = (TopCat.toSSet.map
      (toTop.map (X.skeleton s.toNat).ι)).app _ ((sSetTopAdj.unit.app _).app _ ⟨π.app _ y, hy⟩) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) y).trans
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (sSetTopAdj.unit.naturality (X.skeleton s.toNat).ι) _) ⟨π.app _ y, hy⟩)
  rintro _ ⟨t, rfl⟩
  rw [TauCeti.mem_preimageSkeleton_iff, sub_add_cancel]
  exact (range_toTop_map_skeleton_ι X s.toNat).subset
    ⟨_, (DFunLike.congr_fun (congrArg (TopCat.toSSetObjEquiv _ _) hq) t).symm⟩

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*}
  [CommRing k] [Linear k C] {M : C}

/-- **Pulling back cochains respects the filtrations.** Let `P` be a space over the realization
`|X|` and `j : Y ⟶ Sing P` a map over `X ⟶ Sing |X|`. If a singular cochain of `P` vanishes on the
simplices lying over the `(s - 1)`-skeleton of `|X|`, then its pullback to `Y` has filtration `s`,
that is, vanishes on the simplices whose image in `X` is a degeneracy of a simplex of dimension
`< s`. -/
theorem cochainComplexMap_mem_baseSkeletonFiltration_of_preimageSkeleton
    (h : j ≫ TopCat.toSSet.map q = π ≫ sSetTopAdj.unit.app X) {s : ℤ} {n : ℕ}
    {φ : ((TopCat.toSSet.obj P).chainComplex R).X n ⟶ M}
    (hφ : ∀ σ, Set.range (P.toSSetObjEquiv _ σ) ⊆
        TauCeti.preimageSkeleton (Set.univ : Set |X|) q (s - 1) →
      (TopCat.toSSet.obj P).ιChainComplex σ ≫ φ = 0) :
    ((cochainComplexMap (k := k) j).f n).hom φ ∈ (baseSkeletonFiltration R k M π).F s n := by
  refine mem_baseSkeletonFiltration_iff.2 fun y hy ↦ ?_
  rw [cochainComplexMap_f_apply, ι_chainComplexMap_f_assoc]
  exact hφ _ (range_toSSetObjEquiv_app_subset_preimageSkeleton h hy)

/-- The pullback to `Y` of a cochain of `P` relative to the preimage of the `(s - 1)`-skeleton of
`|X|` has filtration `s`. -/
private theorem linearYonedaFunctor_map_singularChainComplexπ_comp_cochainComplexMap_mem
    (h : j ≫ TopCat.toSSet.map q = π ≫ sSetTopAdj.unit.app X) (s : ℤ) (n : ℕ)
    (c : ((TopPair.ofSubset (TauCeti.preimageSkeleton
      (Set.univ : Set |X|) q (s - 1))).singularCochainComplex R k M).X n) :
    (((TauCeti.ChainComplex.linearYonedaFunctor k M).map ((TopPair.ofSubset
      (TauCeti.preimageSkeleton (Set.univ : Set |X|) q (s - 1))).singularChainComplexπ R).op ≫
        cochainComplexMap j).f n).hom c ∈ (baseSkeletonFiltration R k M π).F s n :=
  cochainComplexMap_mem_baseSkeletonFiltration_of_preimageSkeleton h fun σ hσ ↦
    (TopPair.mem_range_linearYonedaFunctor_map_singularChainComplexπ_f_iff _ R k M n _).1
      ⟨c, rfl⟩ σ (by rwa [TopPair.range_ofSubset_map])

/-- The pullback of cochains along `j : Y ⟶ Sing P`, read in degrees `ℤ`, sends the cochains of `P`
vanishing on the preimage of the `(s - 1)`-skeleton of `|X|` into stage `s` of the filtration of the
cochains of `Y`. -/
theorem factors_extendSubobject_baseSkeletonFiltration
    (h : j ≫ TopCat.toSSet.map q = π ≫ sSetTopAdj.unit.app X) (s : ℤ) :
    ((baseSkeletonFiltration R k M π).extendSubobject s).Factors
      ((TauCeti.singularCochainFiltration R k M
          (TauCeti.preimageSkeleton (Set.univ : Set |X|) q) (s - 1)).arrow ≫
        extendMap (cochainComplexMap j) ComplexShape.embeddingUpNat) := by
  rw [← TauCeti.singularCochainFiltrationIso_hom_comp_singularCochainFiltrationι,
    Category.assoc, TauCeti.singularCochainFiltrationι_def]
  -- The cochains of the pair are those of its simplicial pair by definition, so the composite is
  -- rewritten through `congrArg`.
  exact Subobject.factors_of_factors_right _
    ((congrArg (Subobject.Factors _) (extendMap_comp _ _ _)).mp
      (SubmoduleFiltration.factors_extendSubobject_of_forall_mem _ s
        (linearYonedaFunctor_map_singularChainComplexπ_comp_cochainComplexMap_mem h s)))

variable (R k M) in
/-- **The morphism from the spectral sequence of the preimages of the skeleta.** Let `q : P ⟶ |X|`
be a space over the realization of `X` and `j : Y ⟶ Sing P` a map over `X ⟶ Sing |X|`. Pulling back
cochains along `j` induces a morphism from the cohomology spectral sequence of the filtration of `P`
by the preimages of the skeleta of `|X|` to the multiplicative spectral sequence of `π : Y ⟶ X`. For
example, `P` may be the realization of `Y`, and `j` the unit `Y ⟶ Sing |Y|`. -/
abbrev preimageSkeletonToBaseSkeletonSpectralSequence
    (h : j ≫ TopCat.toSSet.map q = π ≫ sSetTopAdj.unit.app X) :
    TauCeti.filteredSpaceCohomologySpectralSequence R k M
        (TauCeti.monotone_preimageSkeleton (C := (Set.univ : Set |X|)) q) ⟶
      baseSkeletonSpectralSequence R k M π :=
  decreasingFiltrationSpectralSequenceMap _ _
    (extendMap (cochainComplexMap j) ComplexShape.embeddingUpNat)
    (factors_extendSubobject_baseSkeletonFiltration h)

/-- **Pulling back cohomology respects the filtrations.** Let `q : P ⟶ |X|` be a space over the
realization of `X` and `j : Y ⟶ Sing P` a map over `X ⟶ Sing |X|`. A class of `Hⁿ(P)` coming from
the cohomology of `P` relative to the preimage of the `(s - 1)`-skeleton of `|X|` pulls back to a
class of filtration `s` of `Hⁿ(Y)`. -/
theorem homologyMap_mem_homologyFiltration_of_mem_range
    (h : j ≫ TopCat.toSSet.map q = π ≫ sSetTopAdj.unit.app X) {s : ℤ} {n : ℕ}
    {a : P.singularCohomology R k M n}
    (ha : a ∈ Set.range ((TopPair.ofSubset (TauCeti.preimageSkeleton (Set.univ : Set |X|) q
      (s - 1))).singularCohomologyπ R k M n)) :
    homologyMap (cochainComplexMap j) n a ∈
      (baseSkeletonFiltration R k M π).homologyFiltration s n := by
  obtain ⟨c, rfl⟩ := ha
  refine map_moduleCatHomologyImage_le (V := ⊤) _
    (Submodule.map_le_iff_le_comap.2 fun c _ ↦
      linearYonedaFunctor_map_singularChainComplexπ_comp_cochainComplexMap_mem h s n c)
    ⟨c, by rw [moduleCatHomologyImage_top]; exact Submodule.mem_top, ?_⟩
  exact ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp _ _ n) c

end SSet

namespace TopCat

open SSet

attribute [local instance] simplicialRealizationCW

section Lift

variable {E B : TopCat.{w}} (p : E ⟶ B)

/-- **The canonical lift of singular simplices to the pullback over `|Sing B|`**: the map
`Sing E ⟶ Sing (|Sing B| ×_B E)` sending a singular simplex `σ` of `E` to the pair of the simplex of
`|Sing B|` given by `p ∘ σ` and of `σ`. -/
def toSSetRealizationPullback :
    toSSet.obj E ⟶
      toSSet.obj (.of { x : |toSSet.obj B| × E // sSetTopAdj.counit.app B x.1 = p x.2 }) :=
  ((isPullback_pullbackSnd_pullbackFst (sSetTopAdj.counit.app B) p).map toSSet).lift (𝟙 _)
    (toSSet.map p ≫ sSetTopAdj.unit.app (toSSet.obj B))
    (by simp)

/-- The lift of singular simplices to the pullback is a section of the projection to `E`. -/
@[reassoc]
theorem toSSetRealizationPullback_comp_pullbackSnd :
    toSSetRealizationPullback p ≫ toSSet.map (pullbackSnd (sSetTopAdj.counit.app B) p) = 𝟙 _ :=
  IsPullback.lift_fst ..

/-- The lift of a singular simplex `σ` of `E` to the pullback lies over the simplex of `|Sing B|`
given by `p ∘ σ`. -/
@[reassoc]
theorem toSSetRealizationPullback_comp_pullbackFst :
    toSSetRealizationPullback p ≫ toSSet.map (pullbackFst (sSetTopAdj.counit.app B) p) =
      toSSet.map p ≫ sSetTopAdj.unit.app (toSSet.obj B) :=
  IsPullback.lift_snd ..

/-- **The multiplicative filtration contains the one pulled back from the Serre filtration of
`|Sing B| ×_B E`**, for every continuous map `p : E ⟶ B`. If the pullback of a class `a ∈ Hⁿ(E)` to
`|Sing B| ×_B E` comes from the cohomology relative to the preimage of the `(s - 1)`-skeleton of
`|Sing B|`, then `a` has filtration `s` for `TopCat.baseSkeletonFiltration`. -/
theorem mem_homologyFiltration_of_singularCohomologyMap_pullbackSnd_mem_range
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*}
    [CommRing k] [Linear k C] {M : C} {s : ℤ} {n : ℕ} {a : E.singularCohomology R k M n}
    (ha : TopCat.singularCohomologyMap (pullbackSnd (sSetTopAdj.counit.app B) p) n a ∈
      Set.range ((TopPair.ofSubset (TauCeti.preimageSkeleton (Set.univ : Set |toSSet.obj B|)
        (pullbackFst (sSetTopAdj.counit.app B) p) (s - 1))).singularCohomologyπ R k M n)) :
    a ∈ (baseSkeletonFiltration R k M p).homologyFiltration s n := by
  have hs := homologyMap_mem_homologyFiltration_of_mem_range
    (toSSetRealizationPullback_comp_pullbackFst p) ha
  rwa [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
    ← cochainComplexMap_comp,
    toSSetRealizationPullback_comp_pullbackSnd, cochainComplexMap_id,
    HomologicalComplex.homologyMap_id] at hs

end Lift

/-- **The morphism from the Serre spectral sequence to the multiplicative one.** For a continuous
map `p : E ⟶ B`, the cohomological Serre spectral sequence of the base change
`|Sing B| ×_B E ⟶ |Sing B|` of `p` maps to the multiplicative spectral sequence of `p`, by pulling
back singular cochains along the lift `TopCat.toSSetRealizationPullback` of singular simplices. -/
abbrev serreToBaseSkeletonSpectralSequence {E B : TopCat.{u}} (p : E ⟶ B) (R : Type u) [Ring R]
    (k : Type*) [CommRing k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) :
    TauCeti.TopCat.serreCohomologySpectralSequence (Set.univ : Set |toSSet.obj B|)
        (pullbackFst (sSetTopAdj.counit.app B) p) R k M ⟶
      baseSkeletonSpectralSequence (ModuleCat.of R R) k M p :=
  preimageSkeletonToBaseSkeletonSpectralSequence (ModuleCat.of R R) k M
    (toSSetRealizationPullback_comp_pullbackFst p)

end TopCat
