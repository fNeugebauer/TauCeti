/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CochainValues
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.VerticalSimplices.Bicomplex
public import TauCeti.AlgebraicTopology.Singular.Twisted.Transport
public import TauCeti.Topology.Homotopy.SerreFibration.LiftSpace

/-!
# The slices of the cochains of the vertical simplices

A singular `i`-simplex of the space of the vertical `q`-simplices of a map `p : E → B` is a map
`Δⁱ × Δ^q → E` whose composite with `p` depends only on the first variable. So it is the *prism* of
a singular `i`-simplex `σ` of `B` and of a singular `q`-simplex of the space of the lifts of `σ` to
`E`. Accordingly, a cochain of bidegree `(i, q)` of the bicomplex of vertical simplices
(`TopCat.Hom.verticalBicomplex`) amounts to a family of `q`-cochains of the spaces of lifts, indexed
by the simplices `σ`: its *slices*.

The vertical differential of the bicomplex is, up to sign, the coboundary of the slices, and the
horizontal differential is the alternating sum of the restrictions of the slices from the faces.

## Main definitions

* `TauCeti.TopCat.baseSimplex`: a singular simplex of a subset of the base, as a map to the base.
* `TopCat.Hom.verticalPrism`: the prism of a simplex of the base and of a simplex of its space of
  lifts.
* `TopCat.Hom.liftsFace`: restriction of the lifts of a simplex to a face.
* `TopCat.Hom.verticalSlice`: the slices of a cochain.

## Main results

* `TopCat.Hom.verticalPrism_bijective`: every singular simplex of the space of vertical simplices is
  a prism in exactly one way.
* `TopCat.Hom.exists_verticalSlice_eq`: the slices of a cochain may be prescribed.
* `TopCat.Hom.verticalSlice_dh`, `TopCat.Hom.verticalSlice_dv`: the slices of the two differentials.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
-/

public section

noncomputable section

open CategoryTheory Convexity Topology
open scoped Simplicial

universe u

namespace TauCeti.TopCat

variable {B : _root_.TopCat.{u}} {S' S : Set B} {i : ℕ}

/-- The map `Δⁱ → B` underlying a singular simplex of a subspace of `B`. -/
abbrev baseSimplex (σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i⦌) :
    C(StdSimplex ℝ (Fin (i + 1)), B) :=
  (ContinuousMap.subtypeVal S).comp (TopCat.toSSetObjEquiv _ _ σ)

/-- The initial vertex of a singular simplex of `S`, as a point of `B`. -/
lemma baseSimplex_single_zero (σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i⦌) :
    baseSimplex σ (.single 0) = (LocalCoefficientSystem.initialVertex σ).as.val :=
  congrArg (fun x : FundamentalGroupoid (_root_.TopCat.of S) ↦ x.as.val)
    (LocalCoefficientSystem.initialVertex_eq σ).symm

/-- A singular simplex of `S` has image in `S'` exactly when it comes from a singular simplex
of `S'`. -/
lemma range_baseSimplex_subset_iff (hS : S' ⊆ S)
    (σ : (TopCat.toSSet.obj (_root_.TopCat.of S)) _⦋i⦌) : Set.range (baseSimplex σ) ⊆ S' ↔
      σ ∈ Set.range ((TopCat.toSSet.map (TopPair.ofInclusion hS).map).app (.op ⦋i⦌)) := by
  refine Iff.trans ?_ ((TopPair.ofInclusion
    hS).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _ σ).symm
  rw [TopPair.range_ofInclusion_map hS, Set.range_subset_iff, Set.range_subset_iff]
  -- The two sides quantify over the same points of `B`, by the definition of `baseSimplex`.
  rfl

end TauCeti.TopCat

open TauCeti TauCeti.TopCat

namespace TopCat.Hom

variable {E B : TopCat.{u}} (p : E ⟶ B) {S' S : Set B} {i q : ℕ}

/-- A simplex `σ` of `B` and a `q`-simplex of lifts of `σ` to `E` amount to a map
`Δⁱ × Δ^q → E` over `σ`, that is to a singular `i`-simplex of the space of vertical
`q`-simplices. -/
def verticalPrism (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌)
    (τ : (TopCat.toSSet.obj (p.lifts (baseSimplex σ))) _⦋q⦌) :
    (TopCat.toSSet.obj (TopCat.of (p.verticalSimplicesProj q ⁻¹' S))) _⦋i⦌ :=
  have h (v : StdSimplex ℝ (Fin (i + 1))) (w : StdSimplex ℝ (Fin (q + 1))) :
      p ((TopCat.toSSetObjEquiv _ _ τ w).val v) = (TopCat.toSSetObjEquiv _ _ σ v).val :=
    DFunLike.congr_fun (TopCat.toSSetObjEquiv _ _ τ w).property v
  (TopCat.toSSetObjEquiv _ _).symm
    { toFun v := ⟨⟨⟨fun w ↦ (TopCat.toSSetObjEquiv _ _ τ w).val v, by fun_prop⟩,
          fun w w' ↦ (h v w).trans (h v w').symm⟩, by
        rw [Set.mem_preimage, verticalSimplicesProj_apply p _ (.single 0)]
        exact Set.mem_of_eq_of_mem (h v _) (TopCat.toSSetObjEquiv _ _ σ v).property⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        have h : Continuous fun x : StdSimplex ℝ (Fin (i + 1)) × StdSimplex ℝ (Fin (q + 1)) ↦
          (TopCat.toSSetObjEquiv _ _ τ x.2).val x.1 := by fun_prop
        exact ContinuousMap.continuous_of_continuous_uncurry _ h }

/-- The value of a prism. -/
lemma verticalPrism_apply (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌)
    (τ : (TopCat.toSSet.obj (p.lifts (baseSimplex σ))) _⦋q⦌) (v : StdSimplex ℝ (Fin (i + 1)))
    (w : StdSimplex ℝ (Fin (q + 1))) :
    (TopCat.toSSetObjEquiv _ _ (p.verticalPrism σ τ) v).val.val w =
      (TopCat.toSSetObjEquiv _ _ τ w).val v := (rfl)

/-- A singular simplex of the space of vertical simplices is determined by the map `Δⁱ × Δ^q → E`
which it amounts to. -/
lemma toSSet_verticalSimplices_ext
    {ρ ρ' : (TopCat.toSSet.obj (TopCat.of (p.verticalSimplicesProj q ⁻¹' S))) _⦋i⦌}
    (h : ∀ v w, (TopCat.toSSetObjEquiv _ _ ρ v).val.val w =
      (TopCat.toSSetObjEquiv _ _ ρ' v).val.val w) : ρ = ρ' :=
  (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun v ↦
    Subtype.ext (Subtype.ext (ContinuousMap.ext (h v))))

/-- Restriction of the lifts of a simplex of `B` to a face. -/
def liftsFace (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i + 1⦌) (j : Fin (i + 2)) :
    p.lifts (baseSimplex σ) ⟶
      p.lifts (baseSimplex ((TopCat.toSSet.obj (TopCat.of S)).δ j σ)) :=
  p.liftsRestrict (baseSimplex σ) ⟨StdSimplex.map j.succAbove, by fun_prop⟩

/-- The value of the restriction of a lift to a face. -/
@[simp] lemma coe_liftsFace_apply (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i + 1⦌) (j : Fin (i + 2))
    (s : p.lifts (baseSimplex σ)) (v : StdSimplex ℝ (Fin (i + 1))) :
    (p.liftsFace σ j s).val v = s.val (.map j.succAbove v) :=
  DFunLike.congr_fun (coe_liftsRestrict_apply p (baseSimplex σ) _ s) v

/-- The faces of a prism in the direction of the base. -/
lemma δ_verticalPrism (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i + 1⦌)
    (τ : (TopCat.toSSet.obj (p.lifts (baseSimplex σ))) _⦋q⦌) (j : Fin (i + 2)) :
    (TopCat.toSSet.obj _).δ j (p.verticalPrism σ τ) =
      p.verticalPrism ((TopCat.toSSet.obj _).δ j σ)
        ((TopCat.toSSet.map (p.liftsFace σ j)).app _ τ) := by
  refine toSSet_verticalSimplices_ext p fun v w ↦ ?_
  rw [TopCat.toSSetObjEquiv_δ_apply, verticalPrism_apply, verticalPrism_apply,
    TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply]
  exact (coe_liftsFace_apply p σ j _ v).symm

/-- The faces of a prism in the vertical direction. -/
lemma toSSet_map_verticalPrecomp_verticalPrism (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌)
    (τ : (TopCat.toSSet.obj (p.lifts (baseSimplex σ))) _⦋q + 1⦌) (j : Fin (q + 2)) :
    (TopCat.toSSet.map (TopCat.ofHom
        (p.verticalPrecomp S (StdSimplex.faceInclusion j)))).app _ (p.verticalPrism σ τ) =
      p.verticalPrism σ ((TopCat.toSSet.obj _).δ j τ) := by
  refine toSSet_verticalSimplices_ext p fun v w ↦ ?_
  rw [TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply, ConcreteCategory.hom_ofHom,
    coe_verticalPrecomp_apply, ContinuousMap.comp_apply, verticalPrism_apply, verticalPrism_apply,
    TopCat.toSSetObjEquiv_δ_apply, StdSimplex.faceInclusion_apply]

/-- Every singular simplex of the space of vertical simplices is a prism in exactly one way. -/
lemma verticalPrism_bijective : Function.Bijective
    fun x : (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌) ×
      ((TopCat.toSSet.obj (p.lifts (baseSimplex σ))) _⦋q⦌) ↦ p.verticalPrism x.1 x.2 := by
  constructor
  · rintro ⟨σ, τ⟩ ⟨σ', τ'⟩ h
    have h' (v w) : (TopCat.toSSetObjEquiv _ _ τ w).val v =
        (TopCat.toSSetObjEquiv _ _ τ' w).val v := by
      rw [← verticalPrism_apply p σ τ, ← verticalPrism_apply p σ' τ']
      exact congrArg (fun ρ : (TopCat.toSSet.obj (TopCat.of
        (p.verticalSimplicesProj q ⁻¹' S))) _⦋i⦌ ↦ (TopCat.toSSetObjEquiv _ _ ρ v).val.val w) h
    obtain rfl : σ = σ' := (TopCat.toSSetObjEquiv _ _).injective <| ContinuousMap.ext fun v ↦
      Subtype.ext <| (DFunLike.congr_fun
        (TopCat.toSSetObjEquiv _ _ τ (.single 0)).property v).symm.trans <|
          (congrArg p (h' v _)).trans <|
            DFunLike.congr_fun (TopCat.toSSetObjEquiv _ _ τ' (.single 0)).property v
    exact congrArg _ ((TopCat.toSSetObjEquiv _ _).injective <| ContinuousMap.ext fun w ↦
      Subtype.ext <| ContinuousMap.ext fun v ↦ h' v w)
  · intro ρ
    let f := TopCat.toSSetObjEquiv _ _ ρ
    refine ⟨⟨(TopCat.toSSetObjEquiv _ _).symm ⟨fun v ↦ ⟨p.verticalSimplicesProj q (f v).val,
      (f v).property⟩, by fun_prop⟩, (TopCat.toSSetObjEquiv _ _).symm
        ⟨fun w ↦ ⟨⟨fun v ↦ (f v).val.val w, by fun_prop⟩, ?_⟩, ?_⟩⟩, ?_⟩
    · exact ContinuousMap.ext fun v ↦ (verticalSimplicesProj_apply p (f v).val w).symm
    · refine Continuous.subtype_mk ?_ _
      have h : Continuous fun x : StdSimplex ℝ (Fin (q + 1)) × StdSimplex ℝ (Fin (i + 1)) ↦
        (f x.2).val.val x.1 := by fun_prop
      exact ContinuousMap.continuous_of_continuous_uncurry _ h
    · exact toSSet_verticalSimplices_ext p fun v w ↦ verticalPrism_apply p _ _ v w

/-! ### Slices -/

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R} (hS : S' ⊆ S)

/-- The slice, over a singular simplex `σ` of `S`, of a cochain of the pair of the vertical
`q`-simplices over `S' ⊆ S`: the `q`-cochain of the space of lifts of `σ` whose value on `τ` is the
value on the prism of `σ` and `τ`. -/
def verticalSlice (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌) :
    p.verticalCochains hS M i q →ₗ[R]
      ((p.lifts (baseSimplex σ)).singularCochainComplex (ModuleCat.of R R) R M).X q :=
  TopCat.cochainOfValues ∘ₗ LinearMap.pi fun τ ↦ TopPair.cochainValue (p.verticalPrism σ τ)

/-- The values of a slice. -/
lemma cochainValue_verticalSlice (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌)
    (c : p.verticalCochains hS M i q) (τ : (TopCat.toSSet.obj (p.lifts (baseSimplex σ))) _⦋q⦌) :
    TopCat.cochainValue τ (p.verticalSlice hS σ c) = TopPair.cochainValue (p.verticalPrism σ τ) c :=
  TopCat.cochainValue_cochainOfValues _ τ

/-- A cochain is determined by its slices. -/
lemma verticalSlice_ext {c c' : p.verticalCochains hS M i q}
    (h : ∀ σ, p.verticalSlice hS σ c = p.verticalSlice hS σ c') : c = c' :=
  TopPair.cochainValue_ext fun ρ ↦ by
    obtain ⟨⟨σ, τ⟩, rfl⟩ := (verticalPrism_bijective p).surjective ρ
    rw [← cochainValue_verticalSlice, h, cochainValue_verticalSlice]

/-- A prism lies over `S'` when its base does. -/
lemma range_verticalPrism_subset_iff (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌)
    (τ : (TopCat.toSSet.obj (p.lifts (baseSimplex σ))) _⦋q⦌) :
    Set.range (TopCat.toSSetObjEquiv _ _ (p.verticalPrism σ τ)) ⊆
      Set.range (p.verticalPair hS q).map ↔ Set.range (baseSimplex σ) ⊆ S' := by
  refine (TopPair.range_ofInclusion_map (Set.preimage_mono hS)).symm ▸
    Set.range_subset_iff.trans (Iff.trans (forall_congr' fun v ↦ ?_) Set.range_subset_iff.symm)
  rw [Set.mem_preimage, Set.mem_preimage, verticalSimplicesProj_apply p _ (.single 0),
    verticalPrism_apply]
  exact (DFunLike.congr_fun (TopCat.toSSetObjEquiv _ _ τ (.single 0)).property v) ▸ Iff.rfl

/-- The slices over the simplices of `S'` vanish. -/
lemma verticalSlice_eq_zero {σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌}
    (hσ : Set.range (baseSimplex σ) ⊆ S') (c : p.verticalCochains hS M i q) :
    p.verticalSlice hS σ c = 0 :=
  TopCat.cochainValue_ext fun τ ↦ by
    rw [cochainValue_verticalSlice, map_zero]
    exact TopPair.cochainValue_eq_zero c ((range_verticalPrism_subset_iff p hS σ τ).2 hσ)

/-- The slices of a cochain may be prescribed over the simplices which do not lie in `S'`. -/
lemma exists_verticalSlice_eq
    (f : ∀ σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌,
      ((p.lifts (baseSimplex σ)).singularCochainComplex (ModuleCat.of R R) R M).X q) :
    ∃ c : p.verticalCochains hS M i q,
      ∀ σ, ¬ Set.range (baseSimplex σ) ⊆ S' → p.verticalSlice hS σ c = f σ := by
  classical
  -- A cochain is a function on the prisms, that is on the pairs of a simplex and of a simplex of
  -- its space of lifts.
  let e := Equiv.ofBijective _ (verticalPrism_bijective p (S := S) (i := i) (q := q))
  let g (x : (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌) ×
      (TopCat.toSSet.obj (p.lifts (baseSimplex σ))) _⦋q⦌) : M :=
    if Set.range (baseSimplex x.1) ⊆ S' then 0 else TopCat.cochainValue x.2 (f x.1)
  have hg (σ τ) : g (e.symm (p.verticalPrism σ τ)) = g ⟨σ, τ⟩ :=
    congrArg g (e.symm_apply_apply ⟨σ, τ⟩)
  obtain ⟨c, hc⟩ := TopPair.exists_cochainValue_eq (P := p.verticalPair hS q) (g ∘ e.symm)
    fun ρ hρ ↦ by
      obtain ⟨⟨σ, τ⟩, rfl⟩ := (verticalPrism_bijective p).surjective ρ
      exact (hg σ τ).trans (ite_eq_left ((range_verticalPrism_subset_iff p hS σ τ).1 hρ))
  exact ⟨c, fun σ hσ ↦ TopCat.cochainValue_ext fun τ ↦ by
    rw [cochainValue_verticalSlice, hc]
    exact (hg σ τ).trans (ite_eq_right hσ)⟩

/-- The slices of the horizontal differential. -/
lemma verticalSlice_dh (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i + 1⦌)
    (c : p.verticalCochains hS M i q) :
    p.verticalSlice hS σ ((p.verticalBicomplex hS M).dh i q c) =
      ∑ j : Fin (i + 2), (-1 : ℤ) ^ (j : ℕ) • (TopCat.singularCochainComplexMap
        (p.liftsFace σ j)).f q (p.verticalSlice hS ((TopCat.toSSet.obj _).δ j σ) c) :=
  TopCat.cochainValue_ext fun τ ↦ by
    rw [cochainValue_verticalSlice, verticalBicomplex_dh, TopPair.cochainValue_d, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, TopCat.cochainValue_singularCochainComplexMap, cochainValue_verticalSlice]
    exact congrArg (fun ρ ↦ _ • TopPair.cochainValue ρ c) (δ_verticalPrism p σ τ j)

/-- The slices of the vertical differential. -/
lemma verticalSlice_dv (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌)
    (c : p.verticalCochains hS M i q) :
    p.verticalSlice hS σ ((p.verticalBicomplex hS M).dv i q c) = (-1 : ℤ) ^ i •
      ((p.lifts (baseSimplex σ)).singularCochainComplex (ModuleCat.of R R) R M).d q (q + 1)
        (p.verticalSlice hS σ c) :=
  TopCat.cochainValue_ext fun τ ↦ by
    rw [cochainValue_verticalSlice, map_zsmul, TopCat.cochainValue_d, verticalBicomplex_dv]
    refine (map_zsmul _ _ _).trans (congrArg _ ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun j _ ↦ (map_zsmul _ _ _).trans (congrArg _ ?_))))
    rw [TopPair.cochainValue_singularCochainComplexMap, cochainValue_verticalSlice,
      ← toSSet_map_verticalPrecomp_verticalPrism, verticalPairMap_fst]

/-- A cochain is a vertical cocycle when its slices are cocycles. -/
lemma dv_verticalBicomplex_eq_zero_iff {c : p.verticalCochains hS M i q} :
    (p.verticalBicomplex hS M).dv i q c = 0 ↔ ∀ σ, ((p.lifts (baseSimplex σ)).singularCochainComplex
      (ModuleCat.of R R) R M).d q (q + 1) (p.verticalSlice hS σ c) = 0 := by
  have h (σ) : p.verticalSlice hS σ ((p.verticalBicomplex hS M).dv i q c) = 0 ↔
      ((p.lifts (baseSimplex σ)).singularCochainComplex (ModuleCat.of R R) R M).d q (q + 1)
        (p.verticalSlice hS σ c) = 0 := by
    rw [verticalSlice_dv]
    rcases neg_one_pow_eq_or ℤ i with hi | hi <;> simp [hi]
  exact ⟨fun hc σ ↦ (h σ).1 (by rw [hc, map_zero]), fun hc ↦ verticalSlice_ext p hS fun σ ↦ by
    rw [(h σ).2 (hc σ), map_zero]⟩

end TopCat.Hom
