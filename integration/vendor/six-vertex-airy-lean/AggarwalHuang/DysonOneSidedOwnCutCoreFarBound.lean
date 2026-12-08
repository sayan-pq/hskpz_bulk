import AggarwalHuang.DysonFiveCentralMixedCellsReduction
import AggarwalHuang.DysonSourceCombinedCrossEnlargedCoreBound
import AggarwalHuang.DysonScaledNativeFiniteCutDiscrepancy
import AggarwalHuang.DysonCoreFarTypeIOneSidedBound
import AggarwalHuang.DysonCoreFarTypeIIPrincipalBound
import AggarwalHuang.DysonOffDiagonalFarCornersBound

/-! # Uniform `(Real.log P)^8` bound for the five central mixed covariance cells

Combines:
1. `dyson_source_five_central_mixed_cells_bound_by_own_principal` (center + cut discrepancy error),
2. Inner-annulus (`[-10*r, -r]`) decomposition via `dyson_halfPhase_window_combined_cross_enlarged_core_integrable_bound`
   and `scaled_native_own_core_cut_discrepancy_finite_far_integrable_bound`,
3. Outer-far (`[-T, -10*r]`) Type-I arbitrary-mask bounds (`DysonCoreFarTypeIOneSidedBound`)
   and Type-II principal bounds (`DysonCoreFarTypeIIPrincipalBound`) with zero reflected branch defect
   (`dyson_left_ten_far_arc_reflected_log_defect_zero_on_core`),
4. Exact `negConj` source reflection mapping the two right one-sided cells to the two left one-sided cells.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 8000000

/-! ### Part 1: Basic contour splitting, prefactor, and `negConj` reflection helpers -/

private theorem norm_dysonCovarianceOuterPrefactor_mul_two_pi_I_time_sq_le_one {t : ℝ} (ht : 0 < t) :
    ‖dysonCovarianceOuterPrefactor t * ((2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2)‖ ≤ 1 := by
  rw [show dysonCovarianceOuterPrefactor t * ((2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2) =
      (dysonCovarianceOuterPrefactor t * (t : ℂ) ^ 2) * (2 * Real.pi * I : ℂ) by ring,
    dysonCovarianceOuterPrefactor_mul_time_sq ht]
  simp only [norm_mul, norm_neg, norm_inv, norm_ofNat, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hPi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hPi3 : 1 ≤ Real.pi ^ 3 := one_le_pow₀ (by linarith only [hPi])
  have hEq : (16 * Real.pi ^ 4)⁻¹ * (2 * Real.pi) = (8 * Real.pi ^ 3)⁻¹ := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hEq]
  exact (inv_le_one₀ (by positivity)).mpr (by nlinarith only [hPi3])

private theorem c1DysonContourArc_four_reflected_split_left {l m u c d : ℝ}
    (h1 : l ≤ m) (h2 : m ≤ u) (hcd : c ≤ d)
    (Sa Sb : ℝ → ℂ) (hDb : Differentiable ℝ Sb) (hDCb : Continuous (deriv Sb))
    (hDa : Differentiable ℝ Sa) (hDCa : Continuous (deriv Sa)) (K : ℂ → ℂ → ℂ)
    (hI : ∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then (c1DysonContourArc Sb hDb hDCb l u).conjugate else c1DysonContourArc Sb hDb hDCb l u)
      (if f then (c1DysonContourArc Sa hDa hDCa c d).conjugate else c1DysonContourArc Sa hDa hDCa c d) K)
      ((volume.restrict (Ioc l u)).prod (volume.restrict (Ioc c d)))) :
    let U := c1DysonContourArc Sb hDb hDCb l u
    let U₁ := c1DysonContourArc Sb hDb hDCb l m
    let U₂ := c1DysonContourArc Sb hDb hDCb m u
    let V := c1DysonContourArc Sa hDa hDCa c d
    (∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then U₁.conjugate else U₁) (if f then V.conjugate else V) K)
      ((volume.restrict (Ioc l m)).prod (volume.restrict (Ioc c d)))) ∧
    (∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then U₂.conjugate else U₂) (if f then V.conjugate else V) K)
      ((volume.restrict (Ioc m u)).prod (volume.restrict (Ioc c d)))) ∧
    nativeFourReflectedDoubleIntegral U V K =
      nativeFourReflectedDoubleIntegral U₁ V K + nativeFourReflectedDoubleIntegral U₂ V K := by
  intro U U₁ U₂ V
  have hlu : l ≤ u := h1.trans h2
  have hI₁ (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then U₁.conjugate else U₁) (if f then V.conjugate else V) K)
      ((volume.restrict (Ioc l m)).prod (volume.restrict (Ioc c d))) :=
    (if e then U.conjugate else U).product_integrable_of_subarc_paths (if f then V.conjugate else V)
      (if e then U₁.conjugate else U₁) (if f then V.conjugate else V)
      le_rfl h1 h2 le_rfl hcd le_rfl (fun _ _ => by cases e <;> rfl) (fun _ _ => rfl) K (hI e f)
  have hI₂ (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then U₂.conjugate else U₂) (if f then V.conjugate else V) K)
      ((volume.restrict (Ioc m u)).prod (volume.restrict (Ioc c d))) :=
    (if e then U.conjugate else U).product_integrable_of_subarc_paths (if f then V.conjugate else V)
      (if e then U₂.conjugate else U₂) (if f then V.conjugate else V)
      h1 h2 le_rfl le_rfl hcd le_rfl (fun _ _ => by cases e <;> rfl) (fun _ _ => rfl) K (hI e f)
  have hSheet (e f : Bool) :
      (if e then U.conjugate else U).integral (fun z => (if f then V.conjugate else V).integral (K z)) =
      (if e then U₁.conjugate else U₁).integral (fun z => (if f then V.conjugate else V).integral (K z)) +
      (if e then U₂.conjugate else U₂).integral (fun z => (if f then V.conjugate else V).integral (K z)) := by
    rw [(if e then U.conjugate else U).double_integral_eq_product (if f then V.conjugate else V) hlu hcd K (hI e f),
      (if e then U₁.conjugate else U₁).double_integral_eq_product (if f then V.conjugate else V) h1 hcd K (hI₁ e f),
      (if e then U₂.conjugate else U₂).double_integral_eq_product (if f then V.conjugate else V) h2 hcd K (hI₂ e f)]
    have hK1 : dysonNativeProductKernel (if e then U₁.conjugate else U₁) (if f then V.conjugate else V) K =
        dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) K := by
      funext p; cases e <;> cases f <;> rfl
    have hK2 : dysonNativeProductKernel (if e then U₂.conjugate else U₂) (if f then V.conjugate else V) K =
        dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) K := by
      funext p; cases e <;> cases f <;> rfl
    rw [hK1, hK2, Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
    have hDisjInterval : Disjoint (Ioc l m) (Ioc m u) :=
      Set.disjoint_left.mpr fun _ hA hB => not_lt_of_ge hA.2 hB.1
    have hDisj : Disjoint (Ioc l m ×ˢ Ioc c d) (Ioc m u ×ˢ Ioc c d) :=
      hDisjInterval.set_prod_left _ _
    have hUnion : (Ioc l m ×ˢ Ioc c d) ∪ (Ioc m u ×ˢ Ioc c d) = Ioc l u ×ˢ Ioc c d := by
      rw [← Set.union_prod, Ioc_union_Ioc_eq_Ioc h1 h2]
    rw [← hUnion, setIntegral_union hDisj (measurableSet_Ioc.prod measurableSet_Ioc)]
    · rw [← hK1]; simpa only [IntegrableOn, Measure.prod_restrict] using hI₁ e f
    · rw [← hK2]; simpa only [IntegrableOn, Measure.prod_restrict] using hI₂ e f
  refine ⟨hI₁, hI₂, ?_⟩
  have h00 := hSheet false false; have h01 := hSheet false true
  have h10 := hSheet true false; have h11 := hSheet true true
  simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
  unfold nativeFourReflectedDoubleIntegral
  rw [h00, h01, h10, h11]; ring

private theorem c1DysonContourArc_four_reflected_split_right {a b l m u : ℝ}
    (hab : a ≤ b) (h1 : l ≤ m) (h2 : m ≤ u)
    (Sa Sb : ℝ → ℂ) (hDb : Differentiable ℝ Sb) (hDCb : Continuous (deriv Sb))
    (hDa : Differentiable ℝ Sa) (hDCa : Continuous (deriv Sa)) (K : ℂ → ℂ → ℂ)
    (hI : ∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then (c1DysonContourArc Sb hDb hDCb a b).conjugate else c1DysonContourArc Sb hDb hDCb a b)
      (if f then (c1DysonContourArc Sa hDa hDCa l u).conjugate else c1DysonContourArc Sa hDa hDCa l u) K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l u)))) :
    let U := c1DysonContourArc Sb hDb hDCb a b
    let V := c1DysonContourArc Sa hDa hDCa l u
    let V₁ := c1DysonContourArc Sa hDa hDCa l m
    let V₂ := c1DysonContourArc Sa hDa hDCa m u
    (∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V₁.conjugate else V₁) K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l m)))) ∧
    (∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V₂.conjugate else V₂) K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc m u)))) ∧
    nativeFourReflectedDoubleIntegral U V K =
      nativeFourReflectedDoubleIntegral U V₁ K + nativeFourReflectedDoubleIntegral U V₂ K := by
  intro U V V₁ V₂
  have hlu : l ≤ u := h1.trans h2
  have hI₁ (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V₁.conjugate else V₁) K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l m))) :=
    (if e then U.conjugate else U).product_integrable_of_subarc_paths (if f then V.conjugate else V)
      (if e then U.conjugate else U) (if f then V₁.conjugate else V₁)
      le_rfl hab le_rfl le_rfl h1 h2 (fun _ _ => rfl) (fun _ _ => by cases f <;> rfl) K (hI e f)
  have hI₂ (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V₂.conjugate else V₂) K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc m u))) :=
    (if e then U.conjugate else U).product_integrable_of_subarc_paths (if f then V.conjugate else V)
      (if e then U.conjugate else U) (if f then V₂.conjugate else V₂)
      le_rfl hab le_rfl h1 h2 le_rfl (fun _ _ => rfl) (fun _ _ => by cases f <;> rfl) K (hI e f)
  have hSheet (e f : Bool) :
      (if e then U.conjugate else U).integral (fun z => (if f then V.conjugate else V).integral (K z)) =
      (if e then U.conjugate else U).integral (fun z => (if f then V₁.conjugate else V₁).integral (K z)) +
      (if e then U.conjugate else U).integral (fun z => (if f then V₂.conjugate else V₂).integral (K z)) := by
    rw [(if e then U.conjugate else U).double_integral_eq_product (if f then V.conjugate else V) hab hlu K (hI e f),
      (if e then U.conjugate else U).double_integral_eq_product (if f then V₁.conjugate else V₁) hab h1 K (hI₁ e f),
      (if e then U.conjugate else U).double_integral_eq_product (if f then V₂.conjugate else V₂) hab h2 K (hI₂ e f)]
    have hK1 : dysonNativeProductKernel (if e then U.conjugate else U) (if f then V₁.conjugate else V₁) K =
        dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) K := by
      funext p; cases e <;> cases f <;> rfl
    have hK2 : dysonNativeProductKernel (if e then U.conjugate else U) (if f then V₂.conjugate else V₂) K =
        dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) K := by
      funext p; cases e <;> cases f <;> rfl
    rw [hK1, hK2, Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
    have hDisj : Disjoint (Ioc a b ×ˢ Ioc l m) (Ioc a b ×ˢ Ioc m u) :=
      Set.disjoint_left.mpr fun _ hA hB => not_lt_of_ge hA.2.2 hB.2.1
    have hUnion : (Ioc a b ×ˢ Ioc l m) ∪ (Ioc a b ×ˢ Ioc m u) = Ioc a b ×ˢ Ioc l u := by
      rw [← Set.prod_union, Ioc_union_Ioc_eq_Ioc h1 h2]
    rw [← hUnion, setIntegral_union hDisj (measurableSet_Ioc.prod measurableSet_Ioc)]
    · rw [← hK1]; simpa only [IntegrableOn, Measure.prod_restrict] using hI₁ e f
    · rw [← hK2]; simpa only [IntegrableOn, Measure.prod_restrict] using hI₂ e f
  refine ⟨hI₁, hI₂, ?_⟩
  have h00 := hSheet false false; have h01 := hSheet false true
  have h10 := hSheet true false; have h11 := hSheet true true
  simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
  unfold nativeFourReflectedDoubleIntegral
  rw [h00, h01, h10, h11]; ring

private theorem deriv_negConj_reverse (S : ℝ → ℂ) (hD : Differentiable ℝ S) (s : ℝ) :
    deriv (fun r => -conj (S (-r))) s = conj (deriv S (-s)) := by
  have h1 : HasDerivAt (fun r : ℝ => S (-r)) (-(deriv S (-s))) s := by
    have h := (hD (-s)).hasDerivAt.scomp s (hasDerivAt_neg s)
    simpa only [neg_one_smul, Function.comp_def] using! h
  have h2 : HasDerivAt (fun r : ℝ => Complex.conjCLE (S (-r))) (Complex.conjCLE (-(deriv S (-s)))) s :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s h1
  have h3 := h2.neg
  simpa only [Complex.conjCLE_apply, map_neg, neg_neg] using! h3.deriv

private theorem verticalGraphCutValue_negConj_eq_one_sub (G : VerticalGraph) {z : ℂ}
    (hNe : (G.path z.im).re ≠ z.re) :
    verticalGraphCutValue G.negConj (-conj z) = 1 - verticalGraphCutValue G z := by
  unfold verticalGraphCutValue
  have hIm : (-conj z).im = z.im := by simp only [Complex.neg_im, Complex.conj_im, neg_neg]
  have hPathRe : (G.negConj.path (-conj z).im).re = -(G.path z.im).re := by
    rw [hIm, VerticalGraph.negConj_path, Complex.neg_re, Complex.conj_re]
  have hZRe : (-conj z).re = -z.re := by simp only [Complex.neg_re, Complex.conj_re]
  rw [hPathRe, hZRe]
  by_cases h : (G.path z.im).re < z.re
  · have hNot : ¬(-(G.path z.im).re < -z.re) := by linarith only [h]
    simp only [h, hNot, if_true, if_false, sub_self]
  · have hGt : z.re < (G.path z.im).re := lt_of_le_of_ne (not_lt.mp h) hNe.symm
    have hYes : -(G.path z.im).re < -z.re := by linarith only [hGt]
    simp only [h, hYes, if_true, if_false, sub_zero]

private theorem dysonOneSidedFarOwnCutCrossExpansion_negConj_right {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b : ℝ) (first : Bool) {z₁ z₂ : ℂ}
    (hNe : if first then (GA.path z₂.im).re ≠ z₂.re else (GB.path z₁.im).re ≠ z₁.re) :
    dysonOneSidedFarOwnCutCrossExpansion (fun i => -x i) GB.negConj GA.negConj t (-b) (-a)
      (!first) true (-conj z₂) (-conj z₁) =
      conj (dysonOneSidedFarOwnCutCrossExpansion x GA GB t a b first false z₁ z₂) := by
  have hRa' := dysonRationalGraphCrossKernel_neg_conj_source x GB t b z₂ z₁
  have hEa' := dysonExponentialGraphCrossKernel_neg_conj_source x GB t b a z₁ z₂
  have hRb' := dysonRationalGraphCrossKernel_neg_conj_source x GA t a z₁ z₂
  have hEb' := dysonExponentialGraphCrossKernel_neg_conj_source x GA t a b z₂ z₁
  have hConjC : conj ((2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2) = -((2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  have hConjCut (G : VerticalGraph) (z : ℂ) : conj (verticalGraphCutValue G z) = verticalGraphCutValue G z := by
    unfold verticalGraphCutValue; split_ifs <;> simp
  cases first
  · simp only [Bool.false_eq_true, if_false] at hNe
    have hCut := verticalGraphCutValue_negConj_eq_one_sub GB hNe
    dsimp only [dysonOneSidedFarOwnCutCrossExpansion]
    simp only [Bool.not_false, Bool.false_eq_true, if_true, if_false]
    rw [hRa', hEa', hRb', hCut]
    simp only [map_sub, map_mul, map_add, map_one, hConjC, hConjCut]
    ring
  · simp only [if_true] at hNe
    have hCut := verticalGraphCutValue_negConj_eq_one_sub GA hNe
    dsimp only [dysonOneSidedFarOwnCutCrossExpansion]
    simp only [Bool.not_true, Bool.false_eq_true, if_true, if_false]
    rw [hRa', hEa', hEb', hCut]
    simp only [map_sub, map_mul, map_add, map_one, hConjC, hConjCut]
    ring

/-- Measure-preserving negConj-and-reverse transport for `nativeFourReflectedDoubleIntegral`
on `c1DysonContourArc`, requiring the reflection identity only a.e. on the product. -/
private theorem c1DysonContourArc_four_reflected_negConj_reverse {l₁ u₁ l₂ u₂ l₁' u₁' l₂' u₂' : ℝ}
    (h1 : l₁ ≤ u₁) (h2 : l₂ ≤ u₂)
    (hl₁' : l₁' = -u₂) (hu₁' : u₁' = -l₂) (hl₂' : l₂' = -u₁) (hu₂' : u₂' = -l₁)
    (Sb Sa Sb' Sa' : ℝ → ℂ)
    (hDb : Differentiable ℝ Sb) (hDCb : Continuous (deriv Sb))
    (hDa : Differentiable ℝ Sa) (hDCa : Continuous (deriv Sa))
    (hDb' : Differentiable ℝ Sb') (hDCb' : Continuous (deriv Sb'))
    (hDa' : Differentiable ℝ Sa') (hDCa' : Continuous (deriv Sa'))
    (hSb' : Sb' = fun s => -conj (Sa (-s))) (hSa' : Sa' = fun s => -conj (Sb (-s)))
    (K L : ℂ → ℂ → ℂ)
    (hReflAE : ∀ e f : Bool, ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))),
      L (-conj (dysonConjugateIf f (Sa p.2))) (-conj (dysonConjugateIf e (Sb p.1))) =
        conj (K (dysonConjugateIf e (Sb p.1)) (dysonConjugateIf f (Sa p.2))))
    (hI : ∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then (c1DysonContourArc Sb hDb hDCb l₁ u₁).conjugate else c1DysonContourArc Sb hDb hDCb l₁ u₁)
      (if f then (c1DysonContourArc Sa hDa hDCa l₂ u₂).conjugate else c1DysonContourArc Sa hDa hDCa l₂ u₂) K)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) :
    let U := c1DysonContourArc Sb hDb hDCb l₁ u₁
    let V := c1DysonContourArc Sa hDa hDCa l₂ u₂
    let U' := c1DysonContourArc Sb' hDb' hDCb' l₁' u₁'
    let V' := c1DysonContourArc Sa' hDa' hDCa' l₂' u₂'
    (∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then U'.conjugate else U') (if f then V'.conjugate else V') L)
      ((volume.restrict (Ioc l₁' u₁')).prod (volume.restrict (Ioc l₂' u₂')))) ∧
    nativeFourReflectedDoubleIntegral U V K = conj (nativeFourReflectedDoubleIntegral U' V' L) := by
  subst hl₁' hu₁' hl₂' hu₂' hSb' hSa'
  intro U V U' V'
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p => (-p.2, -p.1)
  have hMapNeg (a b : ℝ) : Measure.map (fun r : ℝ => -r) (volume.restrict (Ioc a b)) =
      volume.restrict (Ioc (-b) (-a)) := by
    have hMP := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hPre : (fun r : ℝ => -r) ⁻¹' Ico (-b) (-a) = Ioc a b := by
      ext r; simp only [mem_preimage, mem_Ico, mem_Ioc]; constructor <;> intro ⟨hA, hB⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← restrict_Ico_eq_restrict_Ioc (a := -b) (b := -a), ← hPre]
    exact (hMP.restrict_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding (Ico (-b) (-a))).map_eq
  have hMapΨ : Measure.map ψ ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) =
      (volume.restrict (Ioc (-u₂) (-l₂))).prod (volume.restrict (Ioc (-u₁) (-l₁))) := by
    have hComp : ψ = Prod.swap ∘ Prod.map (fun r : ℝ => -r) (fun r : ℝ => -r) := by funext ⟨x, y⟩; rfl
    rw [hComp, ← Measure.map_map measurable_swap (measurable_neg.prodMap measurable_neg),
      ← Measure.map_prod_map _ _ measurable_neg measurable_neg,
      hMapNeg l₁ u₁, hMapNeg l₂ u₂, Measure.prod_swap]
  have hMP : MeasurePreserving ψ ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))
      ((volume.restrict (Ioc (-u₂) (-l₂))).prod (volume.restrict (Ioc (-u₁) (-l₁)))) :=
    ⟨measurable_neg.comp measurable_snd |>.prodMk (measurable_neg.comp measurable_fst), hMapΨ⟩
  have hΨInv : Function.LeftInverse ψ ψ := fun ⟨x, y⟩ => by simp [ψ]
  have hMPInv : MeasurePreserving ψ ((volume.restrict (Ioc (-u₂) (-l₂))).prod (volume.restrict (Ioc (-u₁) (-l₁))))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) := by
    refine ⟨hMP.measurable, ?_⟩
    rw [← hMapΨ, Measure.map_map hMP.measurable hMP.measurable, hΨInv.comp_eq_id, Measure.map_id]
  have hEmbΨ : MeasurableEmbedding ψ :=
    ((Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.neg ℝ)).trans (Homeomorph.prodComm ℝ ℝ)).measurableEmbedding
  have hConjIf_negConj (e : Bool) (z : ℂ) : dysonConjugateIf e (-conj z) = -conj (dysonConjugateIf e z) := by
    cases e <;> simp [dysonConjugateIf]
  have hConjIf_conj (e : Bool) (z : ℂ) : dysonConjugateIf e (conj z) = conj (dysonConjugateIf e z) := by
    cases e <;> simp [dysonConjugateIf]
  have hSheet (e f : Bool) :
      Integrable (dysonNativeProductKernel (if f then U'.conjugate else U') (if e then V'.conjugate else V') L)
        ((volume.restrict (Ioc (-u₂) (-l₂))).prod (volume.restrict (Ioc (-u₁) (-l₁)))) ∧
      (if e then U.conjugate else U).integral (fun z => (if f then V.conjugate else V).integral (K z)) =
        conj ((if f then U'.conjugate else U').integral
          (fun w => (if e then V'.conjugate else V').integral (L w))) := by
    have hAE : ∀ᵐ p ∂((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))),
        dysonNativeProductKernel (if f then U'.conjugate else U') (if e then V'.conjugate else V') L (ψ p) =
          conj (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) K p) := by
      filter_upwards [hReflAE e f] with p hp
      have hUPath : (if e then U.conjugate else U).path p.1 = dysonConjugateIf e (Sb p.1) := by cases e <;> rfl
      have hVPath : (if f then V.conjugate else V).path p.2 = dysonConjugateIf f (Sa p.2) := by cases f <;> rfl
      have hUVel : (if e then U.conjugate else U).velocity p.1 = dysonConjugateIf e (deriv Sb p.1) := by cases e <;> rfl
      have hVVel : (if f then V.conjugate else V).velocity p.2 = dysonConjugateIf f (deriv Sa p.2) := by cases f <;> rfl
      have hU'Path : (if f then U'.conjugate else U').path (-p.2) = -conj (dysonConjugateIf f (Sa p.2)) := by
        have h1 : (if f then U'.conjugate else U').path (-p.2) = dysonConjugateIf f (-conj (Sa (-(-p.2)))) := by cases f <;> rfl
        rw [h1, neg_neg, hConjIf_negConj]
      have hV'Path : (if e then V'.conjugate else V').path (-p.1) = -conj (dysonConjugateIf e (Sb p.1)) := by
        have h1 : (if e then V'.conjugate else V').path (-p.1) = dysonConjugateIf e (-conj (Sb (-(-p.1)))) := by cases e <;> rfl
        rw [h1, neg_neg, hConjIf_negConj]
      have hU'Vel : (if f then U'.conjugate else U').velocity (-p.2) = conj (dysonConjugateIf f (deriv Sa p.2)) := by
        have h1 : (if f then U'.conjugate else U').velocity (-p.2) =
            dysonConjugateIf f (deriv (fun s => -conj (Sa (-s))) (-p.2)) := by cases f <;> rfl
        rw [h1, deriv_negConj_reverse Sa hDa (-p.2), neg_neg, hConjIf_conj]
      have hV'Vel : (if e then V'.conjugate else V').velocity (-p.1) = conj (dysonConjugateIf e (deriv Sb p.1)) := by
        have h1 : (if e then V'.conjugate else V').velocity (-p.1) =
            dysonConjugateIf e (deriv (fun s => -conj (Sb (-s))) (-p.1)) := by cases e <;> rfl
        rw [h1, deriv_negConj_reverse Sb hDb (-p.1), neg_neg, hConjIf_conj]
      dsimp only [dysonNativeProductKernel, ψ]
      rw [hU'Vel, hV'Vel, hU'Path, hV'Path, hUVel, hVVel, hUPath, hVPath, hp]
      simp only [map_mul]; ring
    have hCompI : Integrable (fun p => dysonNativeProductKernel
        (if f then U'.conjugate else U') (if e then V'.conjugate else V') L (ψ p))
        ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hI e f)).congr (hAE.mono fun _ h => h.symm)
    have hI' : Integrable (dysonNativeProductKernel
        (if f then U'.conjugate else U') (if e then V'.conjugate else V') L)
        ((volume.restrict (Ioc (-u₂) (-l₂))).prod (volume.restrict (Ioc (-u₁) (-l₁)))) := by
      have h := hMPInv.integrable_comp_of_integrable hCompI
      exact h.congr (ae_of_all _ fun p => by dsimp only [Function.comp_apply]; rw [hΨInv p])
    refine ⟨hI', ?_⟩
    rw [(if e then U.conjugate else U).double_integral_eq_product (if f then V.conjugate else V) h1 h2 K (hI e f),
      (if f then U'.conjugate else U').double_integral_eq_product (if e then V'.conjugate else V')
        (neg_le_neg h2) (neg_le_neg h1) L hI']
    rw [← hMP.integral_comp hEmbΨ (dysonNativeProductKernel
      (if f then U'.conjugate else U') (if e then V'.conjugate else V') L)]
    rw [integral_congr_ae hAE]
    have hConjInt := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hI e f)
    change _ = conj (∫ p, (Complex.conjCLE.toContinuousLinearMap) (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) K p) ∂_)
    rw [hConjInt]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_conj]; rfl
  refine ⟨fun e f => (hSheet f e).1, ?_⟩
  have h00 := (hSheet false false).2; have h01 := (hSheet false true).2
  have h10 := (hSheet true false).2; have h11 := (hSheet true true).2
  simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
  unfold nativeFourReflectedDoubleIntegral
  rw [h00, h01, h10, h11]
  simp only [map_add, map_sub]; ring

/-! ### Part 2: Core-vs-far Type-I and inner-annulus helpers -/

/-- The vertical-graph cut indicator along a real curve is measurable with norm `≤ 1`. -/
private theorem measurable_and_norm_le_one_verticalGraphCutValue_along (G : VerticalGraph)
    (S : ℝ → ℂ) (hS : Continuous S) :
    Measurable (fun s : ℝ => verticalGraphCutValue G (S s)) ∧
    ∀ s : ℝ, ‖verticalGraphCutValue G (S s)‖ ≤ 1 := by
  have hSet : MeasurableSet {s : ℝ | (G.path (S s).im).re < (S s).re} :=
    measurableSet_lt
      (Complex.continuous_re.comp (G.continuous_path.comp (Complex.continuous_im.comp hS))).measurable
      (Complex.continuous_re.comp hS).measurable
  refine ⟨Measurable.ite hSet measurable_const measurable_const, fun s => ?_⟩
  unfold verticalGraphCutValue; split_ifs <;> simp

/-! ### Part 3: Left-1 (`first = true, left = true`) own-cut core-far bound -/

theorem eventually_dyson_one_sided_left_first_bound {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (DA : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (u₀ v₀ : ℝ) (hv₀ : 0 < v₀) (hMass₀ : dysonHeightMass x u₀ v₀ = t⁻¹) (k₀ : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u₀ v₀) x (stieltjesSpectralPoint u₀ v₀)).im =
      Real.pi * ((k₀ : ℝ) + 1 / 2))
    (hWindowA : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₀ v₀| ≤ 1 / (24 * P ^ 4))
    (hWindowB : |dysonGraphEdge t x u₂ v₂ - dysonGraphEdge t x u₀ v₀| ≤ 1 / (24 * P ^ 4))
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| = (10000 * P ^ 10)⁻¹)
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hZeroA : Sa 0 = stieltjesSpectralPoint u₁ v₁) (hUpperA : ∀ s, 0 < (Sa s).im)
    (hPhaseA : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * s ^ 2 / 2 : ℝ) : ℂ))
    (hOwnA : ∀ s, (DA.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (hRightA : Tendsto (fun s => (Sa s).re) atTop atTop)
    (hLeftA : Tendsto (fun s => (Sa s).re) atBot atBot)
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb) (hDerivB : Continuous (deriv Sb))
    (hZeroB : Sb 0 = stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s, 0 < (Sb s).im)
    (hPhaseB : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * s ^ 2 / 2 : ℝ) : ℂ))
    (hOwnB : ∀ s, (DB.graph.path (Sb s).im).re < (Sb s).re ↔ 0 < s)
    (hRightB : Tendsto (fun s => (Sb s).re) atTop atTop)
    (hLeftB : Tendsto (fun s => (Sb s).re) atBot atBot) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let V₀ := c1DysonContourArc Sa hDiffA hDerivA (-ra) ra
    let G := dysonOneSidedFarOwnCutCrossExpansion x DA.graph DB.graph t a b true true
    ∀ᶠ T : ℝ in atTop,
      (∀ e f : Bool, Integrable (dysonNativeProductKernel
        (if e then (c1DysonContourArc Sb hDiffB hDerivB (-T) (-rb)).conjugate
          else c1DysonContourArc Sb hDiffB hDerivB (-T) (-rb))
        (if f then V₀.conjugate else V₀) G)
        ((volume.restrict (Ioc (-T) (-rb))).prod (volume.restrict (Ioc (-ra) ra)))) →
      ‖dysonCovarianceOuterPrefactor t *
        nativeFourReflectedDoubleIntegral (c1DysonContourArc Sb hDiffB hDerivB (-T) (-rb)) V₀ G‖ ≤
        (10 ^ 34 : ℝ) * (Real.log P) ^ 8 := by
  intro a b ra rb V₀ G
  let Csc : ℂ := (2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2
  have hP0 : 0 < P := by linarith only [hP]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog0 : 0 ≤ Real.log P := zero_le_one.trans hLog
  have hLog38 : (Real.log P) ^ 3 ≤ (Real.log P) ^ 8 := pow_le_pow_right₀ hLog (by norm_num)
  have hLog48 : (Real.log P) ^ 4 ≤ (Real.log P) ^ 8 := pow_le_pow_right₀ hLog (by norm_num)
  have hLog8 : 0 ≤ (Real.log P) ^ 8 := pow_nonneg hLog0 8
  have hPrefC : ‖dysonCovarianceOuterPrefactor t * Csc‖ ≤ 1 :=
    norm_dysonCovarianceOuterPrefactor_mul_two_pi_I_time_sq_le_one ht
  obtain ⟨hra, _⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hrb, hScaleB⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < ra at hra; change 0 < rb at hrb
  have hκ₂ : 0 < ‖dysonSaddleHessian x u₂ v₂‖ :=
    (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  -- Strict graph-side separation of `Sb` on `(-∞, -rb]` from both `DA.graph` and `DB.graph`
  have hSideA := (dyson_source_far_radial_strict_graph_sides x ht hv₁ hv₂ hMass₁ hMass₂
    hP hN hT hInv hA hAP hX ha hb hShift.le DA.graph DA.bounded_re DA.phase Sb hDiffB.continuous
    hUpperB hPhaseB hRightB hLeftB).2.1
  have hSideB := (dyson_source_far_radial_strict_graph_sides x ht hv₂ hv₂ hMass₂ hMass₂
    hP hN hT hInv hA hAP hX hb hb (by simp only [sub_self, abs_zero]; positivity) DB.graph DB.bounded_re DB.phase
    Sb hDiffB.continuous hUpperB hPhaseB hRightB hLeftB).2.1
  -- Inner annulus bound: `UL_in = Sb[-10*rb, -rb]` × `V₀ = Sa[-ra, ra]`
  let UL_in := c1DysonContourArc Sb hDiffB hDerivB (-(10 * rb)) (-rb)
  have hInnerBound : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_in V₀ G‖ ≤
      (10 ^ 26 : ℝ) * (Real.log P) ^ 4 := by
    obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Complex.continuous_re.comp hDiffB.continuous).continuousOn (s := Icc (-(10 * rb)) (10 * rb))
    obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Complex.continuous_re.comp hDiffA.continuous).continuousOn (s := Icc (-(10 * ra)) (10 * ra))
    let R₀ : ℝ := max (3 * P) (max Mb Ma) + 1
    have hR₀ : 3 * P < R₀ := by dsimp only [R₀]; linarith only [le_max_left (3 * P) (max Mb Ma)]
    have hL₀ : -R₀ < -(3 * P) := by linarith only [hR₀]
    have hEnl := dyson_halfPhase_window_combined_cross_enlarged_core_integrable_bound x ht hv₀ hMass₀ k₀ hHalf
      hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP hN hT hInv hA hAP hX hWindowA hWindowB
      (by simpa only [abs_sub_comm] using hShift) DA DB Sb Sa hDiffB hDiffA hDerivB hDerivA
      hUpperB hUpperA hPhaseB hPhaseA ha hb hR₀ hL₀
    let F₀ := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b R₀ (-R₀)
    let F_exp := dysonOneSidedFarCrossExpansion x DA.graph DB.graph t a b true true
    let E_disc := dysonOneSidedFarCoreCutDiscrepancy x DA.graph DB.graph t a b true
    have hF₀I (e f : Bool) : Integrable (dysonNativeProductKernel
        (if e then UL_in.conjugate else UL_in) (if f then V₀.conjugate else V₀) F₀)
        ((volume.restrict (Ioc (-(10 * rb)) (-rb))).prod (volume.restrict (Ioc (-ra) ra))) ∧
        (∫ p, ‖dysonCovarianceOuterPrefactor t * dysonNativeProductKernel
          (if e then UL_in.conjugate else UL_in) (if f then V₀.conjugate else V₀) F₀ p‖
          ∂((volume.restrict (Ioc (-(10 * rb)) (-rb))).prod (volume.restrict (Ioc (-ra) ra)))) ≤
          400000000000000000000000 * (Real.log P) ^ 3 := by
      let Ubig := c1DysonContourArc Sb hDiffB hDerivB (-(10 * rb)) (10 * rb)
      let Vbig := c1DysonContourArc Sa hDiffA hDerivA (-(10 * ra)) (10 * ra)
      have hSub : Ioc (-(10 * rb)) (-rb) ×ˢ Ioc (-ra) ra ⊆
          Ioc (-(10 * rb)) (10 * rb) ×ˢ Ioc (-(10 * ra)) (10 * ra) :=
        Set.prod_mono (fun q hq => ⟨hq.1, by linarith only [hq.2, hrb]⟩)
          (fun r hr => ⟨by linarith only [hr.1, hra], by linarith only [hr.2, hra]⟩)
      have hMeasLe : (volume.restrict (Ioc (-(10 * rb)) (-rb))).prod (volume.restrict (Ioc (-ra) ra)) ≤
          (volume.restrict (Ioc (-(10 * rb)) (10 * rb))).prod (volume.restrict (Ioc (-(10 * ra)) (10 * ra))) := by
        rw [Measure.prod_restrict, Measure.prod_restrict]; exact Measure.restrict_mono hSub le_rfl
      have hEqK : dysonNativeProductKernel (if e then UL_in.conjugate else UL_in)
          (if f then V₀.conjugate else V₀) F₀ =
          dysonNativeProductKernel (if e then Ubig.conjugate else Ubig)
            (if f then Vbig.conjugate else Vbig) F₀ := by
        funext p; cases e <;> cases f <;> rfl
      rw [hEqK]
      have hBig := hEnl.1 e f
      refine ⟨hBig.1.mono_measure hMeasLe, ?_⟩
      exact (integral_mono_measure hMeasLe (ae_of_all _ fun _ => norm_nonneg _)
        (hBig.1.const_mul _).norm).trans hBig.2
    have hF₀Norm : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_in V₀ F₀‖ ≤
        (2 * 10 ^ 24 : ℝ) * (Real.log P) ^ 3 := by
      have h := UL_in.norm_scaled_four_reflected_double_integral_le V₀ (by linarith only [hrb])
        (by linarith only [hra]) F₀ (dysonCovarianceOuterPrefactor t)
        (fun e f => (hF₀I e f).1) (fun e f => (hF₀I e f).2)
      exact h.trans (by nlinarith only [pow_nonneg hLog0 3])
    have hF₀EqF := UL_in.one_sided_far_cross_expansion x DA.graph DB.graph ht a b R₀ (-R₀) true true
      V₀ (by linarith only [hrb]) (by linarith only [hra])
      (fun y => by rw [DA.reflection, Complex.conj_re]) (fun y => by rw [DB.reflection, Complex.conj_re])
      (fun p _ i he => by have hi := congrArg Complex.im he; change (Sb p).im = 0 at hi; linarith only [hi, hUpperB p])
      (fun q _ i he => by have hi := congrArg Complex.im he; change (Sa q).im = 0 at hi; linarith only [hi, hUpperA q])
      (fun p hp => by
        have h1 := hMb p ⟨hp.1, by linarith only [hp.2, hrb]⟩
        rw [Real.norm_eq_abs] at h1
        change |(Sb p).re| ≤ Mb at h1
        change -R₀ < (Sb p).re ∧ (Sb p).re < R₀
        have h2 : Mb + 1 ≤ R₀ := by dsimp only [R₀]; linarith only [le_max_left Mb Ma, le_max_right (3 * P) (max Mb Ma)]
        exact ⟨by linarith only [(abs_le.mp h1).1, h2], by linarith only [(abs_le.mp h1).2, h2]⟩)
      (fun q hq => by
        have h1 := hMa q ⟨by linarith only [hq.1, hra], by linarith only [hq.2, hra]⟩
        rw [Real.norm_eq_abs] at h1
        change |(Sa q).re| ≤ Ma at h1
        change -R₀ < (Sa q).re ∧ (Sa q).re < R₀
        have h2 : Ma + 1 ≤ R₀ := by dsimp only [R₀]; linarith only [le_max_right Mb Ma, le_max_right (3 * P) (max Mb Ma)]
        exact ⟨by linarith only [(abs_le.mp h1).1, h2], by linarith only [(abs_le.mp h1).2, h2]⟩)
      (fun p hp _ _ => ⟨hSideA p hp.2, hSideB p hp.2⟩)
      (fun e f => (hF₀I e f).1)
    have hDisc := DA.native_four_own_core_cut_discrepancy_finite_far_bound DB k₁ k₂ hBand₁ hBand₂
      hP hN hT hInv hA hAP hX ha hb hShift.le hOrder.ne' hCenters
      Sa hDiffA hDerivA hUpperA hPhaseA hOwnA hRightA hLeftA
      Sb hDiffB hDerivB hZeroB hUpperB hPhaseB (10 * rb) (by linarith only [hrb]) true
    have hSplitE := UL_in.four_reflected_kernel_eq_add_of_integrable_error V₀
      (by linarith only [hrb]) (by linarith only [hra]) F_exp G E_disc
      (dysonOneSidedFarCrossExpansion_eq_own_cut_add_discrepancy x DA.graph DB.graph t a b true true)
      hF₀EqF.1 hDisc.1
    have hGEq : dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_in V₀ G =
        dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_in V₀ F₀ -
        dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_in V₀ E_disc := by
      rw [hF₀EqF.2, hSplitE.2]; ring
    rw [hGEq]
    have hEBound : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_in V₀ E_disc‖ ≤
        4 * ((10 ^ 25 : ℝ) * (Real.log P) ^ 4) := hDisc.2.1
    have hPow34 : (Real.log P) ^ 3 ≤ (Real.log P) ^ 4 := pow_le_pow_right₀ hLog (by norm_num)
    exact (norm_sub_le _ _).trans (by nlinarith only [hF₀Norm, hEBound, hPow34, pow_nonneg hLog0 4])
  -- Type-I bounds on `UL_out = Sb[-T, -10*rb]` × `V₀ = Sa[-ra, ra]`
  obtain ⟨hCutM, hCutB⟩ := measurable_and_norm_le_one_verticalGraphCutValue_along DA.graph Sa hDiffA.continuous
  let τ₁ : ℝ → ℂ := fun s => -(1 - verticalGraphCutValue DA.graph (Sa s))
  let τ₂ : ℝ → ℂ := fun s => verticalGraphCutValue DA.graph (Sa s)
  have hτ₁M : Measurable τ₁ := (measurable_const.sub hCutM).neg
  have hτ₁B (s : ℝ) : ‖τ₁ s‖ ≤ 1 := by
    dsimp only [τ₁]; unfold verticalGraphCutValue; split_ifs <;> simp
  have hTypeI_Ea (e f : Bool) := DA.native_exponential_arbitrary_mask_far_bound (hv₂ := hv₂) (hMass₂ := hMass₂)
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le hOrder.ne' hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA Sb hDiffB hZeroB hUpperB hPhaseB τ₁ hτ₁M hτ₁B e f true
  have hTypeI_Rb (e f : Bool) := DB.native_rational_arbitrary_mask_far_bound (hv₁ := hv₁) (hMass₁ := hMass₁)
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le hOrder.ne hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA Sb hDiffB hZeroB hUpperB hPhaseB τ₂ hCutM hCutB e f true
  -- Geometry of `-10 * rb` endpoint for `dyson_left_ten_far_arc_reflected_log_defect_zero_on_core`
  obtain ⟨_, hz₀Re, _, _, _⟩ := dyson_ten_left_endpoint_geometry x ht hv₂ hMass₂ k₂ hBand₂ hP
    DB.graph DB.at_saddle DB.phase Sb hDiffB.continuous hZeroB hUpperB hPhaseB hOwnB
  -- Type-II bound on `UL_out × V₀`
  have hTypeII := eventually_dyson_core_far_typeII_undamped_bound DA DB k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift.le hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA Sb hDiffB hDerivB hZeroB hUpperB hPhaseB hOwnB hLeftB
  have hLeftT : Tendsto (fun T : ℝ => (Sb (-T)).re) atTop atBot := hLeftB.comp tendsto_neg_atTop_atBot
  filter_upwards [eventually_ge_atTop (10 * rb), hLeftT.eventually_lt_atBot (u₁ - 4 * ra), hTypeII]
    with T hT10 hRemoteRe hTII hGI
  let UL := c1DysonContourArc Sb hDiffB hDerivB (-T) (-rb)
  let UL_out := c1DysonContourArc Sb hDiffB hDerivB (-T) (-(10 * rb))
  have hSplit := c1DysonContourArc_four_reflected_split_left (neg_le_neg hT10)
    (by linarith only [hrb]) (by linarith only [hra]) Sa Sb hDiffB hDerivB hDiffA hDerivA G hGI
  -- Bound the outer part `UL_out × V₀`
  let K_Ra : ℂ → ℂ → ℂ := fun z₁ z₂ => -Csc * dysonRationalGraphCrossKernel x t a DA.graph z₁ z₂
  let K_Ea : ℂ → ℂ → ℂ := fun z₁ z₂ =>
    Csc * (-(1 - verticalGraphCutValue DA.graph z₂) * dysonExponentialGraphCrossKernel x t a b DA.graph z₂ z₁)
  let K_Rb : ℂ → ℂ → ℂ := fun z₁ z₂ =>
    Csc * (verticalGraphCutValue DA.graph z₂ * dysonRationalGraphCrossKernel x t b DB.graph z₂ z₁)
  have hGDecomp (z₁ z₂ : ℂ) : G z₁ z₂ = K_Ra z₁ z₂ + (K_Ea z₁ z₂ + K_Rb z₁ z₂) := by
    dsimp only [G, dysonOneSidedFarOwnCutCrossExpansion, K_Ra, K_Ea, K_Rb, Csc]
    simp only [if_true]; ring
  -- Product integrability & L1 bounds for `K_Ea` and `K_Rb` on `UL_out × V₀`
  have hK_Ea (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then UL_out.conjugate else UL_out) (if f then V₀.conjugate else V₀) K_Ea)
      ((volume.restrict (Ioc (-T) (-(10 * rb)))).prod (volume.restrict (Ioc (-ra) ra))) ∧
      (∫ p, ‖dysonCovarianceOuterPrefactor t * dysonNativeProductKernel
        (if e then UL_out.conjugate else UL_out) (if f then V₀.conjugate else V₀) K_Ea p‖
        ∂((volume.restrict (Ioc (-T) (-(10 * rb)))).prod (volume.restrict (Ioc (-ra) ra)))) ≤
        (10 ^ 33 : ℝ) * (Real.log P) ^ 4 := by
    have hRes := (finite_ten_far_product_restrict_and_swap ra rb T ((10 ^ 33 : ℝ) * (Real.log P) ^ 4)
      true _ (hTypeI_Ea e f).1 (hTypeI_Ea e f).2).2
    have hEq : dysonNativeProductKernel (if e then UL_out.conjugate else UL_out)
        (if f then V₀.conjugate else V₀) K_Ea =
        fun p : ℝ × ℝ => Csc * dysonNativeExponentialCoreFarGraphKernel x DA.graph t a b Sa Sb τ₁ e f (p.2, p.1) := by
      funext p
      have hUPath : (if e then UL_out.conjugate else UL_out).path p.1 = dysonConjugateIf e (Sb p.1) := by cases e <;> rfl
      have hVPath : (if f then V₀.conjugate else V₀).path p.2 = dysonConjugateIf f (Sa p.2) := by cases f <;> rfl
      have hUVel : (if e then UL_out.conjugate else UL_out).velocity p.1 = dysonConjugateIf e (deriv Sb p.1) := by cases e <;> rfl
      have hVVel : (if f then V₀.conjugate else V₀).velocity p.2 = dysonConjugateIf f (deriv Sa p.2) := by cases f <;> rfl
      dsimp only [dysonNativeProductKernel, K_Ea, dysonNativeExponentialCoreFarGraphKernel, τ₁]
      rw [hUPath, hVPath, hUVel, hVVel,
        verticalGraphCutValue_dysonConjugateIf DA.graph (fun y => by rw [DA.reflection, Complex.conj_re]) f (Sa p.2)]
      ring
    have hI' : Integrable (dysonNativeProductKernel (if e then UL_out.conjugate else UL_out)
        (if f then V₀.conjugate else V₀) K_Ea)
        ((volume.restrict (Ioc (-T) (-(10 * rb)))).prod (volume.restrict (Ioc (-ra) ra))) := by
      rw [hEq]; exact hRes.1.const_mul Csc
    refine ⟨hI', ?_⟩
    have hDom (p : ℝ × ℝ) : ‖dysonCovarianceOuterPrefactor t * dysonNativeProductKernel
        (if e then UL_out.conjugate else UL_out) (if f then V₀.conjugate else V₀) K_Ea p‖ ≤
        ‖dysonNativeExponentialCoreFarGraphKernel x DA.graph t a b Sa Sb τ₁ e f (p.2, p.1)‖ := by
      rw [hEq, ← mul_assoc, norm_mul]
      exact (mul_le_mul_of_nonneg_right hPrefC (norm_nonneg _)).trans_eq (one_mul _)
    exact (integral_mono (hI'.const_mul _).norm hRes.1.norm hDom).trans hRes.2
  have hK_Rb (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then UL_out.conjugate else UL_out) (if f then V₀.conjugate else V₀) K_Rb)
      ((volume.restrict (Ioc (-T) (-(10 * rb)))).prod (volume.restrict (Ioc (-ra) ra))) ∧
      (∫ p, ‖dysonCovarianceOuterPrefactor t * dysonNativeProductKernel
        (if e then UL_out.conjugate else UL_out) (if f then V₀.conjugate else V₀) K_Rb p‖
        ∂((volume.restrict (Ioc (-T) (-(10 * rb)))).prod (volume.restrict (Ioc (-ra) ra)))) ≤
        (10 ^ 33 : ℝ) * (Real.log P) ^ 4 := by
    have hRes := (finite_ten_far_product_restrict_and_swap ra rb T ((10 ^ 33 : ℝ) * (Real.log P) ^ 4)
      true _ (hTypeI_Rb e f).1 (hTypeI_Rb e f).2).2
    have hEq : dysonNativeProductKernel (if e then UL_out.conjugate else UL_out)
        (if f then V₀.conjugate else V₀) K_Rb =
        fun p : ℝ × ℝ => Csc * dysonNativeRationalCoreFarGraphKernel x DB.graph t b Sa Sb τ₂ e f (p.2, p.1) := by
      funext p
      have hUPath : (if e then UL_out.conjugate else UL_out).path p.1 = dysonConjugateIf e (Sb p.1) := by cases e <;> rfl
      have hVPath : (if f then V₀.conjugate else V₀).path p.2 = dysonConjugateIf f (Sa p.2) := by cases f <;> rfl
      have hUVel : (if e then UL_out.conjugate else UL_out).velocity p.1 = dysonConjugateIf e (deriv Sb p.1) := by cases e <;> rfl
      have hVVel : (if f then V₀.conjugate else V₀).velocity p.2 = dysonConjugateIf f (deriv Sa p.2) := by cases f <;> rfl
      dsimp only [dysonNativeProductKernel, K_Rb, dysonNativeRationalCoreFarGraphKernel, τ₂]
      rw [hUPath, hVPath, hUVel, hVVel,
        verticalGraphCutValue_dysonConjugateIf DA.graph (fun y => by rw [DA.reflection, Complex.conj_re]) f (Sa p.2)]
      ring
    have hI' : Integrable (dysonNativeProductKernel (if e then UL_out.conjugate else UL_out)
        (if f then V₀.conjugate else V₀) K_Rb)
        ((volume.restrict (Ioc (-T) (-(10 * rb)))).prod (volume.restrict (Ioc (-ra) ra))) := by
      rw [hEq]; exact hRes.1.const_mul Csc
    refine ⟨hI', ?_⟩
    have hDom (p : ℝ × ℝ) : ‖dysonCovarianceOuterPrefactor t * dysonNativeProductKernel
        (if e then UL_out.conjugate else UL_out) (if f then V₀.conjugate else V₀) K_Rb p‖ ≤
        ‖dysonNativeRationalCoreFarGraphKernel x DB.graph t b Sa Sb τ₂ e f (p.2, p.1)‖ := by
      rw [hEq, ← mul_assoc, norm_mul]
      exact (mul_le_mul_of_nonneg_right hPrefC (norm_nonneg _)).trans_eq (one_mul _)
    exact (integral_mono (hI'.const_mul _).norm hRes.1.norm hDom).trans hRes.2
  -- Subtract the two Type-I terms to obtain integrability & decomposition of `K_Ra`
  have hK_I1 (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then UL_out.conjugate else UL_out) (if f then V₀.conjugate else V₀)
      (fun z₁ z₂ => K_Ea z₁ z₂ + K_Rb z₁ z₂))
      ((volume.restrict (Ioc (-T) (-(10 * rb)))).prod (volume.restrict (Ioc (-ra) ra))) :=
    ((hK_Ea e f).1.add (hK_Rb e f).1).congr (ae_of_all _ fun p => by
      dsimp only [Pi.add_apply, dysonNativeProductKernel]; ring)
  have hOutDecomp := UL_out.four_reflected_kernel_eq_add_of_integrable_error V₀
    (neg_le_neg hT10) (by linarith only [hra]) G K_Ra (fun z₁ z₂ => K_Ea z₁ z₂ + K_Rb z₁ z₂)
    hGDecomp hSplit.1 hK_I1
  have hSumTypeI : nativeFourReflectedDoubleIntegral UL_out V₀ (fun z₁ z₂ => K_Ea z₁ z₂ + K_Rb z₁ z₂) =
      nativeFourReflectedDoubleIntegral UL_out V₀ K_Ea +
      nativeFourReflectedDoubleIntegral UL_out V₀ K_Rb :=
    (UL_out.four_reflected_kernel_eq_add_of_integrable_error V₀ (neg_le_neg hT10) (by linarith only [hra])
      (fun z₁ z₂ => K_Ea z₁ z₂ + K_Rb z₁ z₂) K_Ea K_Rb (fun _ _ => rfl) hK_I1 (fun e f => (hK_Rb e f).1)).2
  have hEaNorm : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_out V₀ K_Ea‖ ≤
      4 * ((10 ^ 33 : ℝ) * (Real.log P) ^ 4) :=
    UL_out.norm_scaled_four_reflected_double_integral_le V₀ (neg_le_neg hT10) (by linarith only [hra])
      K_Ea (dysonCovarianceOuterPrefactor t) (fun e f => (hK_Ea e f).1) (fun e f => (hK_Ea e f).2)
  have hRbNorm : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_out V₀ K_Rb‖ ≤
      4 * ((10 ^ 33 : ℝ) * (Real.log P) ^ 4) :=
    UL_out.norm_scaled_four_reflected_double_integral_le V₀ (neg_le_neg hT10) (by linarith only [hra])
      K_Rb (dysonCovarianceOuterPrefactor t) (fun e f => (hK_Rb e f).1) (fun e f => (hK_Rb e f).2)
  -- Identify `nativeFourReflectedDoubleIntegral UL_out V₀ K_Ra` with the Type-II principal integral
  let Ra := dysonRationalGraphCrossKernel x t a DA.graph
  have hCscNe : -Csc ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht.ne')))
  have hRaI (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then UL_out.conjugate else UL_out) (if f then V₀.conjugate else V₀) Ra)
      ((volume.restrict (Ioc (-T) (-(10 * rb)))).prod (volume.restrict (Ioc (-ra) ra))) := by
    have h := (hOutDecomp.1 e f).const_mul (-Csc)⁻¹
    refine h.congr (ae_of_all _ fun p => ?_)
    dsimp only [dysonNativeProductKernel, K_Ra, Ra]
    rw [show (-Csc)⁻¹ * ((if e then UL_out.conjugate else UL_out).velocity p.1 *
        (if f then V₀.conjugate else V₀).velocity p.2 *
        (-Csc * dysonRationalGraphCrossKernel x t a DA.graph
          ((if e then UL_out.conjugate else UL_out).path p.1)
          ((if f then V₀.conjugate else V₀).path p.2))) =
        ((-Csc)⁻¹ * (-Csc)) * ((if e then UL_out.conjugate else UL_out).velocity p.1 *
        (if f then V₀.conjugate else V₀).velocity p.2 *
        dysonRationalGraphCrossKernel x t a DA.graph
          ((if e then UL_out.conjugate else UL_out).path p.1)
          ((if f then V₀.conjugate else V₀).path p.2)) by ring,
      inv_mul_cancel₀ hCscNe, one_mul]
  have hRaFact : nativeFourReflectedDoubleIntegral UL_out V₀ K_Ra =
      -Csc * (V₀.integral (nativeReflectedInnerSlice UL_out Ra) -
        V₀.conjugate.integral (nativeReflectedInnerSlice UL_out Ra)) := by
    have hSheet (e f : Bool) :
        (if e then UL_out.conjugate else UL_out).integral
          (fun z => (if f then V₀.conjugate else V₀).integral (K_Ra z)) =
        -Csc * (if f then V₀.conjugate else V₀).integral
          (fun v => (if e then UL_out.conjugate else UL_out).integral (fun z => Ra z v)) := by
      have hCM : (fun z => (if f then V₀.conjugate else V₀).integral (K_Ra z)) =
          fun z => -Csc * (if f then V₀.conjugate else V₀).integral (Ra z) := by
        funext z; exact (if f then V₀.conjugate else V₀).integral_const_mul_complex (-Csc) (Ra z)
      rw [hCM, (if e then UL_out.conjugate else UL_out).integral_const_mul_complex,
        ((if e then UL_out.conjugate else UL_out).transpose_product_integrable_and_double_integral_eq
          (if f then V₀.conjugate else V₀) (neg_le_neg hT10) (by linarith only [hra]) Ra (hRaI e f)).2]
    have h00 := hSheet false false; have h01 := hSheet false true
    have h10 := hSheet true false; have h11 := hSheet true true
    simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
    have hSub0 := UL_out.integral_reflectedInnerSlice_eq_sub V₀ (neg_le_neg hT10) (by linarith only [hra])
      Ra (hRaI false false) (hRaI true false)
    have hSub1 := UL_out.integral_reflectedInnerSlice_eq_sub V₀.conjugate (neg_le_neg hT10) (by linarith only [hra])
      Ra (hRaI false true) (hRaI true true)
    unfold nativeFourReflectedDoubleIntegral
    rw [h00, h01, h10, h11, hSub0, hSub1]; ring
  -- Pointwise identification of `nativeReflectedInnerSlice UL_out Ra` with `nativePrincipalRationalGraphArm` on `Ioo (-ra) ra \ {0}`
  have hDefect := dyson_left_ten_far_arc_reflected_log_defect_zero_on_core x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hInv hShift.le hCenters DA.graph DA.at_saddle DA.reflection
    Sa hDiffA hZeroA hUpperA hPhaseA Sb hDiffB hDerivB hUpperB hPhaseB hT10
    (fun q hq => hSideA q (by linarith only [hq.2, hrb])) hz₀Re hRemoteRe
  have hSliceEq (f : Bool) :
      (if f then V₀.conjugate else V₀).integral (nativeReflectedInnerSlice UL_out Ra) =
      (if f then V₀.conjugate else V₀).integral (nativePrincipalRationalGraphArm x t a DA.graph UL_out) := by
    unfold DysonContourArc.integral
    rw [intervalIntegral.integral_of_le (by linarith only [hra]),
      intervalIntegral.integral_of_le (by linarith only [hra]),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_ae measurableSet_Ioo
    have hNeZero : ∀ᵐ p : ℝ ∂volume, p ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hNeZero] with p hp0 hp
    have hPath : (if f then V₀.conjugate else V₀).path p = dysonConjugateIf f (Sa p) := by cases f <;> rfl
    rw [hPath]
    congr 1
    have hVG : (DA.graph.path (dysonConjugateIf f (Sa p)).im).re ≠ (dysonConjugateIf f (Sa p)).re := by
      intro he
      have hReEq : (DA.graph.path (Sa p).im).re = (Sa p).re := by
        cases f
        · exact he
        · simpa only [dysonConjugateIf, if_true, Complex.conj_im, DA.reflection, Complex.conj_re] using he
      have hPtEq : DA.graph.path (Sa p).im = Sa p := Complex.ext hReEq (DA.graph.im_path (Sa p).im)
      have hPhG := (DA.phase (Sa p).im (hUpperA p)).2
      rw [hPtEq, hPhaseA p] at hPhG
      simp only [Complex.add_re, Complex.ofReal_re] at hPhG
      have hκ₁ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ :=
        (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
      have hPos : 0 < ‖dysonSaddleHessian x u₁ v₁‖ * p ^ 2 / 2 := by positivity
      linarith only [hPhG, hPos]
    have hNoU (e' : Bool) : dysonConjugateIf f (Sa p) ∉ (if e' then UL_out.conjugate else UL_out).path ''
        Icc (-T) (-(10 * rb)) := by
      rintro ⟨q, hq, he⟩
      have hqFar : 10 * rb ≤ -q := by linarith only [hq.2]
      have hZFar : 100 * (P ^ 2)⁻¹ ≤ ‖finiteDysonPhase t b x (Sb q) -
          finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)‖ := by
        rw [hPhaseB q, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hSq : (10 * rb) ^ 2 ≤ q ^ 2 := by
          simpa only [neg_sq] using pow_le_pow_left₀ (by positivity) hqFar 2
        have hMul := mul_le_mul_of_nonneg_left hSq hκ₂.le
        change ‖dysonSaddleHessian x u₂ v₂‖ * rb ^ 2 / 2 = (P ^ 2)⁻¹ at hScaleB
        nlinarith only [hMul, hScaleB]
      have hSep := dyson_full_core_far_ascent_separation x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
        hP hInv hShift.le hCenters Sa hUpperA hPhaseA (abs_le.mpr ⟨hp.1.le, hp.2.le⟩) (hUpperB q).le hZFar e' f
      have hPathQ : (if e' then UL_out.conjugate else UL_out).path q = dysonConjugateIf e' (Sb q) := by cases e' <;> rfl
      rw [hPathQ] at he
      rw [he, sub_self, norm_zero] at hSep
      linarith only [hSep, hra]
    have hId := native_rational_graph_cross_slice_eq_principal_add_correction x ht a (neg_le_neg hT10)
      DA.graph UL_out DA.bounded_re DA.velocity_measurable DA.velocity_bound DA.reflection
      (dysonConjugateIf f (Sa p)) hVG (fun q hq => hSideA q (by linarith only [hq.2, hrb]))
      (hNoU false) (hNoU true)
    have hCorr0 : normalizedRationalGraphBranchCorrection x t a DA.graph UL_out (dysonConjugateIf f (Sa p)) = 0 := by
      unfold normalizedRationalGraphBranchCorrection
      rw [hDefect p hp f, mul_zero, zero_mul]
    rw [nativeReflectedInnerSlice, hId, hCorr0, add_zero]
  have hRaNorm : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_out V₀ K_Ra‖ ≤
      (10 ^ 32 : ℝ) * (Real.log P) ^ 8 := by
    have hS0 := hSliceEq false; have hS1 := hSliceEq true
    simp only [Bool.false_eq_true, if_false, if_true] at hS0 hS1
    rw [hRaFact, hS0, hS1]
    rw [show dysonCovarianceOuterPrefactor t * (-Csc *
        (V₀.integral (nativePrincipalRationalGraphArm x t a DA.graph UL_out) -
          V₀.conjugate.integral (nativePrincipalRationalGraphArm x t a DA.graph UL_out))) =
        -(dysonCovarianceOuterPrefactor t * Csc) *
        (V₀.integral (nativePrincipalRationalGraphArm x t a DA.graph UL_out) -
          V₀.conjugate.integral (nativePrincipalRationalGraphArm x t a DA.graph UL_out)) by ring,
      norm_mul, norm_neg]
    exact (mul_le_mul hPrefC hTII (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  -- Combine inner + outer (Type-I + Type-II)
  have hTotEq : dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL V₀ G =
      dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_in V₀ G +
      dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_out V₀ K_Ra +
      dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_out V₀ K_Ea +
      dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL_out V₀ K_Rb := by
    rw [hSplit.2.2, hOutDecomp.2, hSumTypeI]; ring
  rw [hTotEq]
  refine ((norm_add_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)).trans ?_
  nlinarith only [hInnerBound, hRaNorm, hEaNorm, hRbNorm, hLog48, hLog8]

/-! ### Part 4: Left-2 (`first = false, left = true`) own-cut core-far bound -/

theorem eventually_dyson_one_sided_left_second_bound {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (DA : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (u₀ v₀ : ℝ) (hv₀ : 0 < v₀) (hMass₀ : dysonHeightMass x u₀ v₀ = t⁻¹) (k₀ : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u₀ v₀) x (stieltjesSpectralPoint u₀ v₀)).im =
      Real.pi * ((k₀ : ℝ) + 1 / 2))
    (hWindowA : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₀ v₀| ≤ 1 / (24 * P ^ 4))
    (hWindowB : |dysonGraphEdge t x u₂ v₂ - dysonGraphEdge t x u₀ v₀| ≤ 1 / (24 * P ^ 4))
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| = (10000 * P ^ 10)⁻¹)
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hZeroA : Sa 0 = stieltjesSpectralPoint u₁ v₁) (hUpperA : ∀ s, 0 < (Sa s).im)
    (hPhaseA : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * s ^ 2 / 2 : ℝ) : ℂ))
    (hOwnA : ∀ s, (DA.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (hRightA : Tendsto (fun s => (Sa s).re) atTop atTop)
    (hLeftA : Tendsto (fun s => (Sa s).re) atBot atBot)
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb) (hDerivB : Continuous (deriv Sb))
    (hZeroB : Sb 0 = stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s, 0 < (Sb s).im)
    (hPhaseB : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * s ^ 2 / 2 : ℝ) : ℂ))
    (hOwnB : ∀ s, (DB.graph.path (Sb s).im).re < (Sb s).re ↔ 0 < s)
    (hRightB : Tendsto (fun s => (Sb s).re) atTop atTop)
    (hLeftB : Tendsto (fun s => (Sb s).re) atBot atBot) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let U₀ := c1DysonContourArc Sb hDiffB hDerivB (-rb) rb
    let G := dysonOneSidedFarOwnCutCrossExpansion x DA.graph DB.graph t a b false true
    ∀ᶠ T : ℝ in atTop,
      (∀ e f : Bool, Integrable (dysonNativeProductKernel
        (if e then U₀.conjugate else U₀)
        (if f then (c1DysonContourArc Sa hDiffA hDerivA (-T) (-ra)).conjugate
          else c1DysonContourArc Sa hDiffA hDerivA (-T) (-ra)) G)
        ((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-T) (-ra))))) →
      ‖dysonCovarianceOuterPrefactor t *
        nativeFourReflectedDoubleIntegral U₀ (c1DysonContourArc Sa hDiffA hDerivA (-T) (-ra)) G‖ ≤
        (10 ^ 34 : ℝ) * (Real.log P) ^ 8 := by
  intro a b ra rb U₀ G
  let Csc : ℂ := (2 * Real.pi * I : ℂ) * (t : ℂ) ^ 2
  have hP0 : 0 < P := by linarith only [hP]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog0 : 0 ≤ Real.log P := zero_le_one.trans hLog
  have hLog48 : (Real.log P) ^ 4 ≤ (Real.log P) ^ 8 := pow_le_pow_right₀ hLog (by norm_num)
  have hLog8 : 0 ≤ (Real.log P) ^ 8 := pow_nonneg hLog0 8
  have hPrefC : ‖dysonCovarianceOuterPrefactor t * Csc‖ ≤ 1 :=
    norm_dysonCovarianceOuterPrefactor_mul_two_pi_I_time_sq_le_one ht
  obtain ⟨hra, hScaleA⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hrb, _⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < ra at hra; change 0 < rb at hrb
  have hκ₁ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ :=
    (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hShiftRev : |b - a| ≤ (10000 * P ^ 10)⁻¹ := by simpa only [abs_sub_comm] using hShift.le
  have hCentersRev : ‖stieltjesSpectralPoint u₁ v₁ - stieltjesSpectralPoint u₂ v₂‖ ≤ 8 * P * |b - a| := by
    simpa only [norm_sub_rev, abs_sub_comm] using hCenters
  -- Strict graph-side separation of `Sa` on `(-∞, -ra]` from both `DA.graph` and `DB.graph`
  have hSideA := (dyson_source_far_radial_strict_graph_sides x ht hv₁ hv₁ hMass₁ hMass₁
    hP hN hT hInv hA hAP hX ha ha (by simp only [sub_self, abs_zero]; positivity) DA.graph DA.bounded_re DA.phase
    Sa hDiffA.continuous hUpperA hPhaseA hRightA hLeftA).2.1
  have hSideB := (dyson_source_far_radial_strict_graph_sides x ht hv₂ hv₁ hMass₂ hMass₁
    hP hN hT hInv hA hAP hX hb ha hShiftRev DB.graph DB.bounded_re DB.phase
    Sa hDiffA.continuous hUpperA hPhaseA hRightA hLeftA).2.1
  -- Inner annulus bound: `U₀ = Sb[-rb, rb]` × `VL_in = Sa[-10*ra, -ra]`
  let VL_in := c1DysonContourArc Sa hDiffA hDerivA (-(10 * ra)) (-ra)
  have hInnerBound : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_in G‖ ≤
      (10 ^ 26 : ℝ) * (Real.log P) ^ 4 := by
    obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Complex.continuous_re.comp hDiffB.continuous).continuousOn (s := Icc (-(10 * rb)) (10 * rb))
    obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Complex.continuous_re.comp hDiffA.continuous).continuousOn (s := Icc (-(10 * ra)) (10 * ra))
    let R₀ : ℝ := max (3 * P) (max Mb Ma) + 1
    have hR₀ : 3 * P < R₀ := by dsimp only [R₀]; linarith only [le_max_left (3 * P) (max Mb Ma)]
    have hL₀ : -R₀ < -(3 * P) := by linarith only [hR₀]
    have hEnl := dyson_halfPhase_window_combined_cross_enlarged_core_integrable_bound x ht hv₀ hMass₀ k₀ hHalf
      hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP hN hT hInv hA hAP hX hWindowA hWindowB
      (by simpa only [abs_sub_comm] using hShift) DA DB Sb Sa hDiffB hDiffA hDerivB hDerivA
      hUpperB hUpperA hPhaseB hPhaseA ha hb hR₀ hL₀
    let F₀ := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b R₀ (-R₀)
    let F_exp := dysonOneSidedFarCrossExpansion x DA.graph DB.graph t a b false true
    let E_disc := dysonOneSidedFarCoreCutDiscrepancy x DA.graph DB.graph t a b false
    have hF₀I (e f : Bool) : Integrable (dysonNativeProductKernel
        (if e then U₀.conjugate else U₀) (if f then VL_in.conjugate else VL_in) F₀)
        ((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-(10 * ra)) (-ra)))) ∧
        (∫ p, ‖dysonCovarianceOuterPrefactor t * dysonNativeProductKernel
          (if e then U₀.conjugate else U₀) (if f then VL_in.conjugate else VL_in) F₀ p‖
          ∂((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-(10 * ra)) (-ra))))) ≤
          400000000000000000000000 * (Real.log P) ^ 3 := by
      let Ubig := c1DysonContourArc Sb hDiffB hDerivB (-(10 * rb)) (10 * rb)
      let Vbig := c1DysonContourArc Sa hDiffA hDerivA (-(10 * ra)) (10 * ra)
      have hSub : Ioc (-rb) rb ×ˢ Ioc (-(10 * ra)) (-ra) ⊆
          Ioc (-(10 * rb)) (10 * rb) ×ˢ Ioc (-(10 * ra)) (10 * ra) :=
        Set.prod_mono (fun q hq => ⟨by linarith only [hq.1, hrb], by linarith only [hq.2, hrb]⟩)
          (fun r hr => ⟨hr.1, by linarith only [hr.2, hra]⟩)
      have hMeasLe : (volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-(10 * ra)) (-ra))) ≤
          (volume.restrict (Ioc (-(10 * rb)) (10 * rb))).prod (volume.restrict (Ioc (-(10 * ra)) (10 * ra))) := by
        rw [Measure.prod_restrict, Measure.prod_restrict]; exact Measure.restrict_mono hSub le_rfl
      have hEqK : dysonNativeProductKernel (if e then U₀.conjugate else U₀)
          (if f then VL_in.conjugate else VL_in) F₀ =
          dysonNativeProductKernel (if e then Ubig.conjugate else Ubig)
            (if f then Vbig.conjugate else Vbig) F₀ := by
        funext p; cases e <;> cases f <;> rfl
      rw [hEqK]
      have hBig := hEnl.1 e f
      refine ⟨hBig.1.mono_measure hMeasLe, ?_⟩
      exact (integral_mono_measure hMeasLe (ae_of_all _ fun _ => norm_nonneg _)
        (hBig.1.const_mul _).norm).trans hBig.2
    have hF₀Norm : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_in F₀‖ ≤
        (2 * 10 ^ 24 : ℝ) * (Real.log P) ^ 3 := by
      have h := U₀.norm_scaled_four_reflected_double_integral_le VL_in (by linarith only [hrb])
        (by linarith only [hra]) F₀ (dysonCovarianceOuterPrefactor t)
        (fun e f => (hF₀I e f).1) (fun e f => (hF₀I e f).2)
      exact h.trans (by nlinarith only [pow_nonneg hLog0 3])
    have hF₀EqF := U₀.one_sided_far_cross_expansion x DA.graph DB.graph ht a b R₀ (-R₀) false true
      VL_in (by linarith only [hrb]) (by linarith only [hra])
      (fun y => by rw [DA.reflection, Complex.conj_re]) (fun y => by rw [DB.reflection, Complex.conj_re])
      (fun p _ i he => by have hi := congrArg Complex.im he; change (Sb p).im = 0 at hi; linarith only [hi, hUpperB p])
      (fun q _ i he => by have hi := congrArg Complex.im he; change (Sa q).im = 0 at hi; linarith only [hi, hUpperA q])
      (fun p hp => by
        have h1 := hMb p ⟨by linarith only [hp.1, hrb], by linarith only [hp.2, hrb]⟩
        rw [Real.norm_eq_abs] at h1
        change |(Sb p).re| ≤ Mb at h1
        change -R₀ < (Sb p).re ∧ (Sb p).re < R₀
        have h2 : Mb + 1 ≤ R₀ := by dsimp only [R₀]; linarith only [le_max_left Mb Ma, le_max_right (3 * P) (max Mb Ma)]
        exact ⟨by linarith only [(abs_le.mp h1).1, h2], by linarith only [(abs_le.mp h1).2, h2]⟩)
      (fun q hq => by
        have h1 := hMa q ⟨hq.1, by linarith only [hq.2, hra]⟩
        rw [Real.norm_eq_abs] at h1
        change |(Sa q).re| ≤ Ma at h1
        change -R₀ < (Sa q).re ∧ (Sa q).re < R₀
        have h2 : Ma + 1 ≤ R₀ := by dsimp only [R₀]; linarith only [le_max_right Mb Ma, le_max_right (3 * P) (max Mb Ma)]
        exact ⟨by linarith only [(abs_le.mp h1).1, h2], by linarith only [(abs_le.mp h1).2, h2]⟩)
      (fun _ _ q hq => ⟨hSideA q hq.2, hSideB q hq.2⟩)
      (fun e f => (hF₀I e f).1)
    have hDisc := DB.native_four_own_core_cut_discrepancy_finite_far_bound DA k₂ k₁ hBand₂ hBand₁
      hP hN hT hInv hA hAP hX hb ha hShiftRev hOrder.ne hCentersRev
      Sb hDiffB hDerivB hUpperB hPhaseB hOwnB hRightB hLeftB
      Sa hDiffA hDerivA hZeroA hUpperA hPhaseA (10 * ra) (by linarith only [hra]) true
    have hSplitE := U₀.four_reflected_kernel_eq_add_of_integrable_error VL_in
      (by linarith only [hrb]) (by linarith only [hra]) F_exp G E_disc
      (dysonOneSidedFarCrossExpansion_eq_own_cut_add_discrepancy x DA.graph DB.graph t a b false true)
      hF₀EqF.1 hDisc.2.2.1
    have hGEq : dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_in G =
        dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_in F₀ -
        dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_in E_disc := by
      rw [hF₀EqF.2, hSplitE.2]; ring
    rw [hGEq]
    have hEBound : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_in E_disc‖ ≤
        4 * ((10 ^ 25 : ℝ) * (Real.log P) ^ 4) := hDisc.2.2.2
    have hPow34 : (Real.log P) ^ 3 ≤ (Real.log P) ^ 4 := pow_le_pow_right₀ hLog (by norm_num)
    exact (norm_sub_le _ _).trans (by nlinarith only [hF₀Norm, hEBound, hPow34, pow_nonneg hLog0 4])
  -- Type-I bounds on `U₀ = Sb[-rb, rb]` × `VL_out = Sa[-T, -10*ra]`
  obtain ⟨hCutM, hCutB⟩ := measurable_and_norm_le_one_verticalGraphCutValue_along DB.graph Sb hDiffB.continuous
  let τ₁ : ℝ → ℂ := fun s => -(1 - verticalGraphCutValue DB.graph (Sb s))
  let τ₂ : ℝ → ℂ := fun s => verticalGraphCutValue DB.graph (Sb s)
  have hτ₁M : Measurable τ₁ := (measurable_const.sub hCutM).neg
  have hτ₁B (s : ℝ) : ‖τ₁ s‖ ≤ 1 := by
    dsimp only [τ₁]; unfold verticalGraphCutValue; split_ifs <;> simp
  have hTypeI_Ra (e f : Bool) := DA.native_rational_arbitrary_mask_far_bound (hv₁ := hv₂) (hMass₁ := hMass₂)
    k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha hShiftRev hOrder.ne' hCentersRev
    Sb hDiffB hDerivB hUpperB hPhaseB Sa hDiffA hZeroA hUpperA hPhaseA τ₁ hτ₁M hτ₁B f e true
  have hTypeI_Eb (e f : Bool) := DB.native_exponential_arbitrary_mask_far_bound (hv₂ := hv₁) (hMass₂ := hMass₁)
    k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha hShiftRev hOrder.ne hCentersRev
    Sb hDiffB hDerivB hUpperB hPhaseB Sa hDiffA hZeroA hUpperA hPhaseA τ₂ hCutM hCutB f e true
  -- Geometry of `-10 * ra` endpoint for `dyson_left_ten_far_arc_reflected_log_defect_zero_on_core`
  obtain ⟨_, hw₀Re, _, _, _⟩ := dyson_ten_left_endpoint_geometry x ht hv₁ hMass₁ k₁ hBand₁ hP
    DA.graph DA.at_saddle DA.phase Sa hDiffA.continuous hZeroA hUpperA hPhaseA hOwnA
  -- Type-II bound on `U₀ × VL_out`
  have hTypeII := eventually_dyson_core_far_typeII_damped_bound DA DB k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift hOrder hCenters
    Sa hDiffA hDerivA hZeroA hUpperA hPhaseA hOwnA hLeftA Sb hDiffB hDerivB hUpperB hPhaseB
  have hLeftT : Tendsto (fun T : ℝ => (Sa (-T)).re) atTop atBot := hLeftA.comp tendsto_neg_atTop_atBot
  filter_upwards [eventually_ge_atTop (10 * ra), hLeftT.eventually_lt_atBot (u₂ - 4 * rb), hTypeII]
    with T hT10 hRemoteRe hTII hGI
  let VL := c1DysonContourArc Sa hDiffA hDerivA (-T) (-ra)
  let VL_out := c1DysonContourArc Sa hDiffA hDerivA (-T) (-(10 * ra))
  have hSplit := c1DysonContourArc_four_reflected_split_right (by linarith only [hrb])
    (neg_le_neg hT10) (by linarith only [hra]) Sa Sb hDiffB hDerivB hDiffA hDerivA G hGI
  -- Outer decomposition: `G = K_Ea + (K_Ra + K_Eb)`
  let K_Ea : ℂ → ℂ → ℂ := fun z₁ z₂ => -Csc * dysonExponentialGraphCrossKernel x t a b DA.graph z₂ z₁
  let K_Ra : ℂ → ℂ → ℂ := fun z₁ z₂ =>
    Csc * (-(1 - verticalGraphCutValue DB.graph z₁) * dysonRationalGraphCrossKernel x t a DA.graph z₁ z₂)
  let K_Eb : ℂ → ℂ → ℂ := fun z₁ z₂ =>
    Csc * (verticalGraphCutValue DB.graph z₁ * dysonExponentialGraphCrossKernel x t b a DB.graph z₁ z₂)
  have hGDecomp (z₁ z₂ : ℂ) : G z₁ z₂ = K_Ea z₁ z₂ + (K_Ra z₁ z₂ + K_Eb z₁ z₂) := by
    dsimp only [G, dysonOneSidedFarOwnCutCrossExpansion, K_Ea, K_Ra, K_Eb, Csc]
    simp only [Bool.false_eq_true, if_true, if_false]; ring
  have hK_Ra (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then U₀.conjugate else U₀) (if f then VL_out.conjugate else VL_out) K_Ra)
      ((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-T) (-(10 * ra))))) ∧
      (∫ p, ‖dysonCovarianceOuterPrefactor t * dysonNativeProductKernel
        (if e then U₀.conjugate else U₀) (if f then VL_out.conjugate else VL_out) K_Ra p‖
        ∂((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-T) (-(10 * ra)))))) ≤
        (10 ^ 33 : ℝ) * (Real.log P) ^ 4 := by
    have hRes := (finite_ten_far_product_restrict_and_swap rb ra T ((10 ^ 33 : ℝ) * (Real.log P) ^ 4)
      true _ (hTypeI_Ra e f).1 (hTypeI_Ra e f).2).1
    have hEq : dysonNativeProductKernel (if e then U₀.conjugate else U₀)
        (if f then VL_out.conjugate else VL_out) K_Ra =
        fun p : ℝ × ℝ => Csc * dysonNativeRationalCoreFarGraphKernel x DA.graph t a Sb Sa τ₁ f e p := by
      funext p
      have hUPath : (if e then U₀.conjugate else U₀).path p.1 = dysonConjugateIf e (Sb p.1) := by cases e <;> rfl
      have hVPath : (if f then VL_out.conjugate else VL_out).path p.2 = dysonConjugateIf f (Sa p.2) := by cases f <;> rfl
      have hUVel : (if e then U₀.conjugate else U₀).velocity p.1 = dysonConjugateIf e (deriv Sb p.1) := by cases e <;> rfl
      have hVVel : (if f then VL_out.conjugate else VL_out).velocity p.2 = dysonConjugateIf f (deriv Sa p.2) := by cases f <;> rfl
      dsimp only [dysonNativeProductKernel, K_Ra, dysonNativeRationalCoreFarGraphKernel, τ₁]
      rw [hUPath, hVPath, hUVel, hVVel,
        verticalGraphCutValue_dysonConjugateIf DB.graph (fun y => by rw [DB.reflection, Complex.conj_re]) e (Sb p.1)]
      ring
    have hI' : Integrable (dysonNativeProductKernel (if e then U₀.conjugate else U₀)
        (if f then VL_out.conjugate else VL_out) K_Ra)
        ((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-T) (-(10 * ra))))) := by
      rw [hEq]; exact hRes.1.const_mul Csc
    refine ⟨hI', ?_⟩
    have hDom (p : ℝ × ℝ) : ‖dysonCovarianceOuterPrefactor t * dysonNativeProductKernel
        (if e then U₀.conjugate else U₀) (if f then VL_out.conjugate else VL_out) K_Ra p‖ ≤
        ‖dysonNativeRationalCoreFarGraphKernel x DA.graph t a Sb Sa τ₁ f e p‖ := by
      rw [hEq, ← mul_assoc, norm_mul]
      exact (mul_le_mul_of_nonneg_right hPrefC (norm_nonneg _)).trans_eq (one_mul _)
    exact (integral_mono (hI'.const_mul _).norm hRes.1.norm hDom).trans hRes.2
  have hK_Eb (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then U₀.conjugate else U₀) (if f then VL_out.conjugate else VL_out) K_Eb)
      ((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-T) (-(10 * ra))))) ∧
      (∫ p, ‖dysonCovarianceOuterPrefactor t * dysonNativeProductKernel
        (if e then U₀.conjugate else U₀) (if f then VL_out.conjugate else VL_out) K_Eb p‖
        ∂((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-T) (-(10 * ra)))))) ≤
        (10 ^ 33 : ℝ) * (Real.log P) ^ 4 := by
    have hRes := (finite_ten_far_product_restrict_and_swap rb ra T ((10 ^ 33 : ℝ) * (Real.log P) ^ 4)
      true _ (hTypeI_Eb e f).1 (hTypeI_Eb e f).2).1
    have hEq : dysonNativeProductKernel (if e then U₀.conjugate else U₀)
        (if f then VL_out.conjugate else VL_out) K_Eb =
        fun p : ℝ × ℝ => Csc * dysonNativeExponentialCoreFarGraphKernel x DB.graph t b a Sb Sa τ₂ f e p := by
      funext p
      have hUPath : (if e then U₀.conjugate else U₀).path p.1 = dysonConjugateIf e (Sb p.1) := by cases e <;> rfl
      have hVPath : (if f then VL_out.conjugate else VL_out).path p.2 = dysonConjugateIf f (Sa p.2) := by cases f <;> rfl
      have hUVel : (if e then U₀.conjugate else U₀).velocity p.1 = dysonConjugateIf e (deriv Sb p.1) := by cases e <;> rfl
      have hVVel : (if f then VL_out.conjugate else VL_out).velocity p.2 = dysonConjugateIf f (deriv Sa p.2) := by cases f <;> rfl
      dsimp only [dysonNativeProductKernel, K_Eb, dysonNativeExponentialCoreFarGraphKernel, τ₂]
      rw [hUPath, hVPath, hUVel, hVVel,
        verticalGraphCutValue_dysonConjugateIf DB.graph (fun y => by rw [DB.reflection, Complex.conj_re]) e (Sb p.1)]
      ring
    have hI' : Integrable (dysonNativeProductKernel (if e then U₀.conjugate else U₀)
        (if f then VL_out.conjugate else VL_out) K_Eb)
        ((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-T) (-(10 * ra))))) := by
      rw [hEq]; exact hRes.1.const_mul Csc
    refine ⟨hI', ?_⟩
    have hDom (p : ℝ × ℝ) : ‖dysonCovarianceOuterPrefactor t * dysonNativeProductKernel
        (if e then U₀.conjugate else U₀) (if f then VL_out.conjugate else VL_out) K_Eb p‖ ≤
        ‖dysonNativeExponentialCoreFarGraphKernel x DB.graph t b a Sb Sa τ₂ f e p‖ := by
      rw [hEq, ← mul_assoc, norm_mul]
      exact (mul_le_mul_of_nonneg_right hPrefC (norm_nonneg _)).trans_eq (one_mul _)
    exact (integral_mono (hI'.const_mul _).norm hRes.1.norm hDom).trans hRes.2
  have hK_I1 (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then U₀.conjugate else U₀) (if f then VL_out.conjugate else VL_out)
      (fun z₁ z₂ => K_Ra z₁ z₂ + K_Eb z₁ z₂))
      ((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-T) (-(10 * ra))))) :=
    ((hK_Ra e f).1.add (hK_Eb e f).1).congr (ae_of_all _ fun p => by
      dsimp only [Pi.add_apply, dysonNativeProductKernel]; ring)
  have hOutDecomp := U₀.four_reflected_kernel_eq_add_of_integrable_error VL_out
    (by linarith only [hrb]) (neg_le_neg hT10) G K_Ea (fun z₁ z₂ => K_Ra z₁ z₂ + K_Eb z₁ z₂)
    hGDecomp hSplit.1 hK_I1
  have hSumTypeI : nativeFourReflectedDoubleIntegral U₀ VL_out (fun z₁ z₂ => K_Ra z₁ z₂ + K_Eb z₁ z₂) =
      nativeFourReflectedDoubleIntegral U₀ VL_out K_Ra +
      nativeFourReflectedDoubleIntegral U₀ VL_out K_Eb :=
    (U₀.four_reflected_kernel_eq_add_of_integrable_error VL_out (by linarith only [hrb]) (neg_le_neg hT10)
      (fun z₁ z₂ => K_Ra z₁ z₂ + K_Eb z₁ z₂) K_Ra K_Eb (fun _ _ => rfl) hK_I1 (fun e f => (hK_Eb e f).1)).2
  have hRaNorm : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_out K_Ra‖ ≤
      4 * ((10 ^ 33 : ℝ) * (Real.log P) ^ 4) :=
    U₀.norm_scaled_four_reflected_double_integral_le VL_out (by linarith only [hrb]) (neg_le_neg hT10)
      K_Ra (dysonCovarianceOuterPrefactor t) (fun e f => (hK_Ra e f).1) (fun e f => (hK_Ra e f).2)
  have hEbNorm : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_out K_Eb‖ ≤
      4 * ((10 ^ 33 : ℝ) * (Real.log P) ^ 4) :=
    U₀.norm_scaled_four_reflected_double_integral_le VL_out (by linarith only [hrb]) (neg_le_neg hT10)
      K_Eb (dysonCovarianceOuterPrefactor t) (fun e f => (hK_Eb e f).1) (fun e f => (hK_Eb e f).2)
  -- Identify `nativeFourReflectedDoubleIntegral U₀ VL_out K_Ea` with the damped Type-II principal integral
  let Ea := dysonExponentialGraphCrossKernel x t a b DA.graph
  have hCscNe : -Csc ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht.ne')))
  have hEaSwapI (f e : Bool) : Integrable (dysonNativeProductKernel
      (if f then VL_out.conjugate else VL_out) (if e then U₀.conjugate else U₀) Ea)
      ((volume.restrict (Ioc (-T) (-(10 * ra)))).prod (volume.restrict (Ioc (-rb) rb))) := by
    have h := ((hOutDecomp.1 e f).const_mul (-Csc)⁻¹).swap
    refine h.congr (ae_of_all _ fun p => ?_)
    dsimp only [Function.comp_apply, Prod.swap, dysonNativeProductKernel, K_Ea, Ea]
    rw [show (-Csc)⁻¹ * ((if e then U₀.conjugate else U₀).velocity p.2 *
        (if f then VL_out.conjugate else VL_out).velocity p.1 *
        (-Csc * dysonExponentialGraphCrossKernel x t a b DA.graph
          ((if f then VL_out.conjugate else VL_out).path p.1)
          ((if e then U₀.conjugate else U₀).path p.2))) =
        ((-Csc)⁻¹ * (-Csc)) * ((if f then VL_out.conjugate else VL_out).velocity p.1 *
        (if e then U₀.conjugate else U₀).velocity p.2 *
        dysonExponentialGraphCrossKernel x t a b DA.graph
          ((if f then VL_out.conjugate else VL_out).path p.1)
          ((if e then U₀.conjugate else U₀).path p.2)) by ring,
      inv_mul_cancel₀ hCscNe, one_mul]
  have hEaFact : nativeFourReflectedDoubleIntegral U₀ VL_out K_Ea =
      -Csc * (U₀.integral (nativeReflectedInnerSlice VL_out Ea) -
        U₀.conjugate.integral (nativeReflectedInnerSlice VL_out Ea)) := by
    have hSheet (e f : Bool) :
        (if e then U₀.conjugate else U₀).integral
          (fun z => (if f then VL_out.conjugate else VL_out).integral (K_Ea z)) =
        -Csc * (if e then U₀.conjugate else U₀).integral
          (fun v => (if f then VL_out.conjugate else VL_out).integral (fun z => Ea z v)) := by
      have hCM : (fun z => (if f then VL_out.conjugate else VL_out).integral (K_Ea z)) =
          fun z => -Csc * (if f then VL_out.conjugate else VL_out).integral (fun w => Ea w z) := by
        funext z; exact (if f then VL_out.conjugate else VL_out).integral_const_mul_complex (-Csc) (fun w => Ea w z)
      rw [hCM, (if e then U₀.conjugate else U₀).integral_const_mul_complex]
    have h00 := hSheet false false; have h01 := hSheet false true
    have h10 := hSheet true false; have h11 := hSheet true true
    simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
    have hSub0 := VL_out.integral_reflectedInnerSlice_eq_sub U₀ (neg_le_neg hT10) (by linarith only [hrb])
      Ea (hEaSwapI false false) (hEaSwapI true false)
    have hSub1 := VL_out.integral_reflectedInnerSlice_eq_sub U₀.conjugate (neg_le_neg hT10) (by linarith only [hrb])
      Ea (hEaSwapI false true) (hEaSwapI true true)
    unfold nativeFourReflectedDoubleIntegral
    rw [h00, h01, h10, h11, hSub0, hSub1]; ring
  -- Pointwise a.e. identification of `nativeReflectedInnerSlice VL_out Ea` with `nativePrincipalExponentialGraphArm`
  have hDefect := dyson_left_ten_far_arc_reflected_log_defect_zero_on_core x ht hv₂ hv₁ hMass₂ hMass₁
    k₂ k₁ hBand₂ hBand₁ hP hInv hShiftRev hCentersRev DB.graph DB.at_saddle DB.reflection
    Sb hDiffB hZeroB hUpperB hPhaseB Sa hDiffA hDerivA hUpperA hPhaseA hT10
    (fun q hq => hSideB q (by linarith only [hq.2, hra])) hw₀Re hRemoteRe
  have hSliceEq (e : Bool) :
      (if e then U₀.conjugate else U₀).integral (nativeReflectedInnerSlice VL_out Ea) =
      (if e then U₀.conjugate else U₀).integral (nativePrincipalExponentialGraphArm x t a b DA.graph VL_out) := by
    unfold DysonContourArc.integral
    rw [intervalIntegral.integral_of_le (by linarith only [hrb]),
      intervalIntegral.integral_of_le (by linarith only [hrb]),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_ae measurableSet_Ioo
    have hAvoid := DA.ae_radial_other_graph_avoidance (hv₁ := hv₂) hOrder.ne' Sb hDiffB hUpperB hPhaseB e
    filter_upwards [hAvoid] with p hpVG hp
    have hPath : (if e then U₀.conjugate else U₀).path p = dysonConjugateIf e (Sb p) := by cases e <;> rfl
    rw [hPath]
    congr 1
    have hNoV (f' : Bool) : dysonConjugateIf e (Sb p) ∉ (if f' then VL_out.conjugate else VL_out).path ''
        Icc (-T) (-(10 * ra)) := by
      rintro ⟨q, hq, he⟩
      have hqFar : 10 * ra ≤ -q := by linarith only [hq.2]
      have hZFar : 100 * (P ^ 2)⁻¹ ≤ ‖finiteDysonPhase t a x (Sa q) -
          finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)‖ := by
        rw [hPhaseA q, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hSq : (10 * ra) ^ 2 ≤ q ^ 2 := by
          simpa only [neg_sq] using pow_le_pow_left₀ (by positivity) hqFar 2
        have hMul := mul_le_mul_of_nonneg_left hSq hκ₁.le
        change ‖dysonSaddleHessian x u₁ v₁‖ * ra ^ 2 / 2 = (P ^ 2)⁻¹ at hScaleA
        nlinarith only [hMul, hScaleA]
      have hSep := dyson_full_core_far_ascent_separation x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁ hBand₂ hBand₁
        hP hInv hShiftRev hCentersRev Sb hUpperB hPhaseB (abs_le.mpr ⟨hp.1.le, hp.2.le⟩) (hUpperA q).le hZFar f' e
      have hPathQ : (if f' then VL_out.conjugate else VL_out).path q = dysonConjugateIf f' (Sa q) := by cases f' <;> rfl
      rw [hPathQ] at he
      rw [he, sub_self, norm_zero] at hSep
      linarith only [hSep, hrb]
    have hId := native_exponential_graph_cross_slice_eq_principal_add_correction x ht a b hOrder (neg_le_neg hT10)
      DA.graph VL_out DA.bounded_re DA.velocity_measurable DA.velocity_bound DA.reflection
      (dysonConjugateIf e (Sb p)) hpVG (fun q hq => hSideA q (by linarith only [hq.2, hra]))
      (hNoV false) (hNoV true)
    have hCorr0 : normalizedExponentialGraphBranchCorrection x t a b DA.graph VL_out (dysonConjugateIf e (Sb p)) = 0 := by
      unfold normalizedExponentialGraphBranchCorrection
      rw [hDefect p hp e, mul_zero, zero_mul]
    rw [nativeReflectedInnerSlice, hId, hCorr0, add_zero]
  have hEaNorm : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_out K_Ea‖ ≤
      (10 ^ 32 : ℝ) * (Real.log P) ^ 8 := by
    have hS0 := hSliceEq false; have hS1 := hSliceEq true
    simp only [Bool.false_eq_true, if_false, if_true] at hS0 hS1
    rw [hEaFact, hS0, hS1]
    rw [show dysonCovarianceOuterPrefactor t * (-Csc *
        (U₀.integral (nativePrincipalExponentialGraphArm x t a b DA.graph VL_out) -
          U₀.conjugate.integral (nativePrincipalExponentialGraphArm x t a b DA.graph VL_out))) =
        -(dysonCovarianceOuterPrefactor t * Csc) *
        (U₀.integral (nativePrincipalExponentialGraphArm x t a b DA.graph VL_out) -
          U₀.conjugate.integral (nativePrincipalExponentialGraphArm x t a b DA.graph VL_out)) by ring,
      norm_mul, norm_neg]
    exact (mul_le_mul hPrefC hTII (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hTotEq : dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL G =
      dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_in G +
      dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_out K_Ea +
      dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_out K_Ra +
      dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL_out K_Eb := by
    rw [hSplit.2.2, hOutDecomp.2, hSumTypeI]; ring
  rw [hTotEq]
  refine ((norm_add_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)).trans ?_
  nlinarith only [hInnerBound, hEaNorm, hRaNorm, hEbNorm, hLog48, hLog8]

/-! ### Part 5: Assembly of all five central mixed covariance cells -/

/-- Uniform `(Real.log P)^8` bound for the five central mixed covariance cells (`(1,1) + (0,1) + (2,1) + (1,0) + (1,2)`). -/
theorem eventually_dyson_five_central_mixed_cells_bound {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (DA : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (u₀ v₀ : ℝ) (hv₀ : 0 < v₀) (hMass₀ : dysonHeightMass x u₀ v₀ = t⁻¹) (k₀ : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u₀ v₀) x (stieltjesSpectralPoint u₀ v₀)).im =
      Real.pi * ((k₀ : ℝ) + 1 / 2))
    (hWindowA : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₀ v₀| ≤ 1 / (24 * P ^ 4))
    (hWindowB : |dysonGraphEdge t x u₂ v₂ - dysonGraphEdge t x u₀ v₀| ≤ 1 / (24 * P ^ 4))
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| = (10000 * P ^ 10)⁻¹)
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hZeroA : Sa 0 = stieltjesSpectralPoint u₁ v₁) (hUpperA : ∀ s, 0 < (Sa s).im)
    (hPhaseA : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * s ^ 2 / 2 : ℝ) : ℂ))
    (hOwnA : ∀ s, (DA.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (hRightA : Tendsto (fun s => (Sa s).re) atTop atTop)
    (hLeftA : Tendsto (fun s => (Sa s).re) atBot atBot)
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb) (hDerivB : Continuous (deriv Sb))
    (hZeroB : Sb 0 = stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s, 0 < (Sb s).im)
    (hPhaseB : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * s ^ 2 / 2 : ℝ) : ℂ))
    (hOwnB : ∀ s, (DB.graph.path (Sb s).im).re < (Sb s).re ↔ 0 < s)
    (hRightB : Tendsto (fun s => (Sb s).re) atTop atTop)
    (hLeftB : Tendsto (fun s => (Sb s).re) atBot atBot)
    (cL cR : ℝ → ℝ)
    (hLines : ∀ᶠ T in atTop, ∀ p ∈ Icc (-T) T,
      cL T < (Sb p).re ∧ (Sb p).re < cR T ∧ cL T < (Sa p).re ∧ (Sa p).re < cR T) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    ∀ᶠ T : ℝ in atTop,
      ∀ C : DysonCappedCombinedCovarianceData x DA.graph DB.graph t a b (cR T) (cL T) T
          Sb Sa hDiffB hDerivB hDiffA hDerivA,
      let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b (cR T) (cL T)
      let Center := nativeFourReflectedDoubleIntegral (c1DysonContourArc Sb hDiffB hDerivB (-rb) rb)
        (c1DysonContourArc Sa hDiffA hDerivA (-ra) ra) F
      let Original := dysonFourOneSidedIntegralSum Sb Sa hDiffB hDerivB hDiffA hDerivA ra rb T (fun _ _ => F)
      ‖dysonCovarianceOuterPrefactor t * (Center + Original)‖ ≤ (5 * 10 ^ 34 : ℝ) * (Real.log P) ^ 8 := by
  intro a b ra rb
  let xm : Fin (m + 1) → ℝ := fun i => -x i
  have hP0 : 0 < P := by linarith only [hP]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog0 : 0 ≤ Real.log P := zero_le_one.trans hLog
  have hLog48 : (Real.log P) ^ 4 ≤ (Real.log P) ^ 8 := pow_le_pow_right₀ hLog (by norm_num)
  have hLog8 : 0 ≤ (Real.log P) ^ 8 := pow_nonneg hLog0 8
  have hra := (dysonResidueRadialCutoff_properties x u₁ hv₁ hP0).1
  have hrb := (dysonResidueRadialCutoff_properties x u₂ hv₂ hP0).1
  change 0 < ra at hra; change 0 < rb at hrb
  have hEvenA (y : ℝ) : (DA.graph.path (-y)).re = (DA.graph.path y).re := by rw [DA.reflection, Complex.conj_re]
  have hEvenB (y : ℝ) : (DB.graph.path (-y)).re = (DB.graph.path y).re := by rw [DB.reflection, Complex.conj_re]
  -- Left-1 and Left-2 bounds on the original source
  have hL1 := eventually_dyson_one_sided_left_first_bound DA DB u₀ v₀ hv₀ hMass₀ k₀ hHalf
    hWindowA hWindowB k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hOrder hCenters
    Sa hDiffA hDerivA hZeroA hUpperA hPhaseA hOwnA hRightA hLeftA
    Sb hDiffB hDerivB hZeroB hUpperB hPhaseB hOwnB hRightB hLeftB
  have hL2 := eventually_dyson_one_sided_left_second_bound DA DB u₀ v₀ hv₀ hMass₀ k₀ hHalf
    hWindowA hWindowB k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hOrder hCenters
    Sa hDiffA hDerivA hZeroA hUpperA hPhaseA hOwnA hRightA hLeftA
    Sb hDiffB hDerivB hZeroB hUpperB hPhaseB hOwnB hRightB hLeftB
  -- Reflected source data for Right-1 and Right-2
  have hMassM₀ : dysonHeightMass xm (-u₀) v₀ = t⁻¹ := by rw [dysonHeightMass_neg_source]; exact hMass₀
  have hMassM₁ : dysonHeightMass xm (-u₁) v₁ = t⁻¹ := by rw [dysonHeightMass_neg_source]; exact hMass₁
  have hMassM₂ : dysonHeightMass xm (-u₂) v₂ = t⁻¹ := by rw [dysonHeightMass_neg_source]; exact hMass₂
  have hEdgeM₀ : dysonGraphEdge t xm (-u₀) v₀ = -dysonGraphEdge t x u₀ v₀ := dysonGraphEdge_neg_source x t u₀ v₀
  have hEdgeM₁ : dysonGraphEdge t xm (-u₁) v₁ = -a := dysonGraphEdge_neg_source x t u₁ v₁
  have hEdgeM₂ : dysonGraphEdge t xm (-u₂) v₂ = -b := dysonGraphEdge_neg_source x t u₂ v₂
  have hXM (i : Fin (m + 1)) : |xm i| ≤ A := by simpa only [xm, abs_neg] using hX i
  have hHalfM := dyson_saddle_half_phase_neg_source x ht hv₀ hMass₀ hX k₀ hHalf
  have hBandM₁ := dyson_saddle_quarter_band_neg_source x ht hv₁ hMass₁ hX k₁ hBand₁
  have hBandM₂ := dyson_saddle_quarter_band_neg_source x ht hv₂ hMass₂ hX k₂ hBand₂
  have hWindowM₁ : |dysonGraphEdge t xm (-u₁) v₁ - dysonGraphEdge t xm (-u₀) v₀| ≤ 1 / (24 * P ^ 4) := by
    rw [hEdgeM₁, hEdgeM₀, show -a - -dysonGraphEdge t x u₀ v₀ = -(a - dysonGraphEdge t x u₀ v₀) by ring, abs_neg]
    exact hWindowA
  have hWindowM₂ : |dysonGraphEdge t xm (-u₂) v₂ - dysonGraphEdge t xm (-u₀) v₀| ≤ 1 / (24 * P ^ 4) := by
    rw [hEdgeM₂, hEdgeM₀, show -b - -dysonGraphEdge t x u₀ v₀ = -(b - dysonGraphEdge t x u₀ v₀) by ring, abs_neg]
    exact hWindowB
  have hShiftM : |dysonGraphEdge t xm (-u₂) v₂ - dysonGraphEdge t xm (-u₁) v₁| = (10000 * P ^ 10)⁻¹ := by
    rw [hEdgeM₂, hEdgeM₁, show -b - -a = a - b by ring]; exact hShift
  have hOrderM : dysonGraphEdge t xm (-u₁) v₁ < dysonGraphEdge t xm (-u₂) v₂ := by
    rw [hEdgeM₁, hEdgeM₂]; linarith only [hOrder]
  have hPtM (u v : ℝ) : stieltjesSpectralPoint (-u) v = -conj (stieltjesSpectralPoint u v) := by
    simp only [stieltjesSpectralPoint, Complex.ofReal_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hCentersM : ‖stieltjesSpectralPoint (-u₁) v₁ - stieltjesSpectralPoint (-u₂) v₂‖ ≤
      8 * P * |dysonGraphEdge t xm (-u₂) v₂ - dysonGraphEdge t xm (-u₁) v₁| := by
    rw [hPtM u₁ v₁, hPtM u₂ v₂, hEdgeM₂, hEdgeM₁,
      show -conj (stieltjesSpectralPoint u₁ v₁) - -conj (stieltjesSpectralPoint u₂ v₂) =
        conj (stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁) by simp only [map_sub]; ring,
      Complex.norm_conj, show -b - -a = a - b by ring]
    exact hCenters
  have hHaM : |dysonGraphEdge t xm (-u₂) v₂| ≤ P := by rw [hEdgeM₂, abs_neg]; exact hb
  have hHbM : |dysonGraphEdge t xm (-u₁) v₁| ≤ P := by rw [hEdgeM₁, abs_neg]; exact ha
  let Sa' : ℝ → ℂ := fun s => -conj (Sb (-s))
  let Sb' : ℝ → ℂ := fun s => -conj (Sa (-s))
  have hDa' : Differentiable ℝ Sa' := (Complex.conjCLE.differentiable.comp (hDiffB.comp differentiable_neg)).neg
  have hDCa' : Continuous (deriv Sa') := by
    rw [show deriv Sa' = fun s => conj (deriv Sb (-s)) from funext (deriv_negConj_reverse Sb hDiffB)]
    exact Complex.continuous_conj.comp (hDerivB.comp continuous_neg)
  have hDb' : Differentiable ℝ Sb' := (Complex.conjCLE.differentiable.comp (hDiffA.comp differentiable_neg)).neg
  have hDCb' : Continuous (deriv Sb') := by
    rw [show deriv Sb' = fun s => conj (deriv Sa (-s)) from funext (deriv_negConj_reverse Sa hDiffA)]
    exact Complex.continuous_conj.comp (hDerivA.comp continuous_neg)
  have hNegB := dyson_neg_conjugate_radial_phase_and_ends x hv₂ Sb hDiffB.continuous hUpperB hPhaseB hRightB hLeftB
  have hNegA := dyson_neg_conjugate_radial_phase_and_ends x hv₁ Sa hDiffA.continuous hUpperA hPhaseA hRightA hLeftA
  have hZeroA' : Sa' 0 = stieltjesSpectralPoint (-u₂) v₂ := by
    dsimp only [Sa']; rw [neg_zero, hZeroB, hPtM]
  have hZeroB' : Sb' 0 = stieltjesSpectralPoint (-u₁) v₁ := by
    dsimp only [Sb']; rw [neg_zero, hZeroA, hPtM]
  have hOwnNe {u v : ℝ} (hv : 0 < v) {hM : dysonHeightMass x u v = t⁻¹}
      (D : DysonDescentGraphPhaseData x t u v ht hv hM) (S : ℝ → ℂ)
      (hUp : ∀ r, 0 < (S r).im)
      (hPh : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (S r) =
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
          ((‖dysonSaddleHessian x u v‖ * r ^ 2 / 2 : ℝ) : ℂ))
      {r : ℝ} (hr : r ≠ 0) : (D.graph.path (S r).im).re ≠ (S r).re := by
    intro he
    have hPt : D.graph.path (S r).im = S r := Complex.ext he (D.graph.im_path (S r).im)
    have hG := (D.phase (S r).im (hUp r)).2
    rw [hPt, hPh r] at hG
    simp only [Complex.add_re, Complex.ofReal_re] at hG
    have hκ : 0 < ‖dysonSaddleHessian x u v‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
    have hPos : 0 < ‖dysonSaddleHessian x u v‖ * r ^ 2 / 2 := by positivity
    linarith only [hG, hPos]
  have hOwnA' (s : ℝ) : (DB.negConj.graph.path (Sa' s).im).re < (Sa' s).re ↔ 0 < s := by
    have hIm : (Sa' s).im = (Sb (-s)).im := by simp only [Sa', Complex.neg_im, Complex.conj_im, neg_neg]
    rw [DB.negConj_graph, hIm, VerticalGraph.negConj_path]
    simp only [Sa', Complex.neg_re, Complex.conj_re]
    constructor
    · intro h
      have hLt : (Sb (-s)).re < (DB.graph.path (Sb (-s)).im).re := by linarith only [h]
      by_contra hLe; push_neg at hLe
      rcases lt_or_eq_of_le hLe with hsNeg | rfl
      · have hPos : 0 < -s := neg_pos.mpr hsNeg
        linarith only [hLt, (hOwnB (-s)).mpr hPos]
      · rw [neg_zero, hZeroB, stieltjesSpectralPoint_im, DB.at_saddle] at hLt
        exact lt_irrefl _ hLt
    · intro hs
      have hNeg : -s ≠ 0 := neg_ne_zero.mpr hs.ne'
      have hNotGt : ¬((DB.graph.path (Sb (-s)).im).re < (Sb (-s)).re) := fun h => by
        linarith only [hs, (hOwnB (-s)).mp h]
      have hNe := hOwnNe hv₂ DB Sb hUpperB hPhaseB hNeg
      have hLt : (Sb (-s)).re < (DB.graph.path (Sb (-s)).im).re := lt_of_le_of_ne (not_lt.mp hNotGt) hNe.symm
      linarith only [hLt]
  have hOwnB' (s : ℝ) : (DA.negConj.graph.path (Sb' s).im).re < (Sb' s).re ↔ 0 < s := by
    have hIm : (Sb' s).im = (Sa (-s)).im := by simp only [Sb', Complex.neg_im, Complex.conj_im, neg_neg]
    rw [DA.negConj_graph, hIm, VerticalGraph.negConj_path]
    simp only [Sb', Complex.neg_re, Complex.conj_re]
    constructor
    · intro h
      have hLt : (Sa (-s)).re < (DA.graph.path (Sa (-s)).im).re := by linarith only [h]
      by_contra hLe; push_neg at hLe
      rcases lt_or_eq_of_le hLe with hsNeg | rfl
      · have hPos : 0 < -s := neg_pos.mpr hsNeg
        linarith only [hLt, (hOwnA (-s)).mpr hPos]
      · rw [neg_zero, hZeroA, stieltjesSpectralPoint_im, DA.at_saddle] at hLt
        exact lt_irrefl _ hLt
    · intro hs
      have hNeg : -s ≠ 0 := neg_ne_zero.mpr hs.ne'
      have hNotGt : ¬((DA.graph.path (Sa (-s)).im).re < (Sa (-s)).re) := fun h => by
        linarith only [hs, (hOwnA (-s)).mp h]
      have hNe := hOwnNe hv₁ DA Sa hUpperA hPhaseA hNeg
      have hLt : (Sa (-s)).re < (DA.graph.path (Sa (-s)).im).re := lt_of_le_of_ne (not_lt.mp hNotGt) hNe.symm
      linarith only [hLt]
  have hCutM₁ : dysonResidueRadialCutoff xm (-u₁) v₁ P = ra := by
    unfold dysonResidueRadialCutoff; rw [dysonSaddleHessian_neg_source, Complex.norm_conj]; rfl
  have hCutM₂ : dysonResidueRadialCutoff xm (-u₂) v₂ P = rb := by
    unfold dysonResidueRadialCutoff; rw [dysonSaddleHessian_neg_source, Complex.norm_conj]; rfl
  -- Left-2 on negated source bounds Right-1; Left-1 on negated source bounds Right-2
  have hR1Mirror := eventually_dyson_one_sided_left_second_bound DB.negConj DA.negConj
    (-u₀) v₀ hv₀ hMassM₀ ((m + 1) - (k₀ + 1)) hHalfM hWindowM₂ hWindowM₁
    ((m + 1) - (k₂ + 1)) ((m + 1) - (k₁ + 1)) hBandM₂ hBandM₁
    hP hN hT hInv hA hAP hXM hHaM hHbM hShiftM hOrderM hCentersM
    Sa' hDa' hDCa' hZeroA' hNegB.2.1 hNegB.2.2.1 hOwnA' hNegB.2.2.2.1 hNegB.2.2.2.2
    Sb' hDb' hDCb' hZeroB' hNegA.2.1 hNegA.2.2.1 hOwnB' hNegA.2.2.2.1 hNegA.2.2.2.2
  have hR2Mirror := eventually_dyson_one_sided_left_first_bound DB.negConj DA.negConj
    (-u₀) v₀ hv₀ hMassM₀ ((m + 1) - (k₀ + 1)) hHalfM hWindowM₂ hWindowM₁
    ((m + 1) - (k₂ + 1)) ((m + 1) - (k₁ + 1)) hBandM₂ hBandM₁
    hP hN hT hInv hA hAP hXM hHaM hHbM hShiftM hOrderM hCentersM
    Sa' hDa' hDCa' hZeroA' hNegB.2.1 hNegB.2.2.1 hOwnA' hNegB.2.2.2.1 hNegB.2.2.2.2
    Sb' hDb' hDCb' hZeroB' hNegA.2.1 hNegA.2.2.1 hOwnB' hNegA.2.2.2.1 hNegA.2.2.2.2
  -- Simultaneous real-capped far arcs for `Sb` and `Sa` (needed by `dyson_source_five_central_mixed_cells_bound_by_own_principal`)
  have hCappedB := eventually_exists_dyson_source_simultaneous_real_capped_far_arcs x ht hv₁ hv₂ hMass₁ hMass₂
    hP hN hT hInv hA hAP hX ha hb hShift.le DA.graph DA.bounded_re DA.phase DB.graph DB.bounded_re DB.phase
    Sb hDiffB hDerivB hUpperB hPhaseB hRightB hLeftB
  have hCappedA := eventually_exists_dyson_source_simultaneous_real_capped_far_arcs x ht hv₂ hv₁ hMass₂ hMass₁
    hP hN hT hInv hA hAP hX hb ha (by simpa only [abs_sub_comm] using hShift.le)
    DB.graph DB.bounded_re DB.phase DA.graph DA.bounded_re DA.phase
    Sa hDiffA hDerivA hUpperA hPhaseA hRightA hLeftA
  have hRightT : Tendsto (fun T : ℝ => (Sa T).re) atTop atTop := hRightA
  have hLeftT : Tendsto (fun T : ℝ => (Sa (-T)).re) atTop atBot := hLeftA.comp tendsto_neg_atTop_atBot
  filter_upwards [eventually_ge_atTop (max ra rb), hLines, hRightT.eventually_gt_atTop (3 * P),
    hLeftT.eventually_lt_atBot (-(3 * P)), hCappedB, hCappedA, hL1, hL2, hR1Mirror, hR2Mirror]
    with T hTMax hLineT hAR hAL hCapB hCapA hB1 hB2 hBR1 hBR2 C
  have hTa : ra ≤ T := (le_max_left ra rb).trans hTMax
  have hTb : rb ≤ T := (le_max_right ra rb).trans hTMax
  have hT0 : 0 ≤ T := hra.le.trans hTa
  have hcR : 3 * P < cR T := by
    have h1 := (hLineT T ⟨by linarith only [hT0], le_rfl⟩).2.2.2
    linarith only [h1, hAR]
  have hcL : cL T < -(3 * P) := by
    have h1 := (hLineT (-T) ⟨le_rfl, by linarith only [hT0]⟩).2.2.1
    linarith only [h1, hAL]
  obtain ⟨hOrdB, Lb, Rb, hLb1, hLb2, hRb1, hRb2, hLbData, hRbData, hLbCap, hLbRad, hRbRad, hRbCap⟩ := hCapB
  obtain ⟨hOrdA, La, Ra', hLa1, hLa2, hRa1, hRa2, hLaData, hRaData, hLaCap, hLaRad, hRaRad, hRaCap⟩ := hCapA
  let Cb : DysonRealCappedFarArcPair Sb DB.graph DA.graph rb T :=
    { order := hOrdB, leftArc := Lb, rightArc := Rb,
      left_start := hLb1, left_end := hLb2, right_start := hRb1, right_end := hRb2,
      left_data := fun q hq => ⟨(hLbData q hq).1, (hLbData q hq).2.2, (hLbData q hq).2.1⟩,
      right_data := fun q hq => ⟨(hRbData q hq).1, (hRbData q hq).2.2, (hRbData q hq).2.1⟩,
      left_cap := hLbCap, left_radial := hLbRad, right_radial := hRbRad, right_cap := hRbCap }
  let Ca : DysonRealCappedFarArcPair Sa DA.graph DB.graph ra T :=
    { order := hOrdA, leftArc := La, rightArc := Ra',
      left_start := hLa1, left_end := hLa2, right_start := hRa1, right_end := hRa2,
      left_data := fun q hq => ⟨(hLaData q hq).1, (hLaData q hq).2.2, (hLaData q hq).2.1⟩,
      right_data := fun q hq => ⟨(hRaData q hq).1, (hRaData q hq).2.2, (hRaData q hq).2.1⟩,
      left_cap := hLaCap, left_radial := hLaRad, right_radial := hRaRad, right_cap := hRaCap }
  have hRed := dyson_source_five_central_mixed_cells_bound_by_own_principal DA DB k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift.le hOrder.ne' hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA hOwnA hRightA hLeftA
    Sb hDiffB hDerivB hZeroB hUpperB hPhaseB hZeroA hOwnB hRightB hLeftB
    T hTa hTb (cR T) (cL T) C Cb Ca
    (fun p hp => ⟨(hLineT p hp).1, (hLineT p hp).2.1⟩)
    (fun p hp => ⟨(hLineT p hp).2.2.1, (hLineT p hp).2.2.2⟩)
    u₀ v₀ hv₀ hMass₀ k₀ hHalf hWindowA hWindowB hShift hcR hcL
  -- Extract product integrability of the 4 one-sided own-cut kernels from `C.radial_nine_far_cell_cross_expansion`
  have hFar (i j : Fin 3) (h : (i, j) ≠ (1, 1)) := C.radial_nine_far_cell_cross_expansion Cb Ca
    ht hra.le hrb.le hEvenA hEvenB hUpperB hUpperA
    (fun p hp => ⟨(hLineT p hp).1, (hLineT p hp).2.1⟩)
    (fun p hp => ⟨(hLineT p hp).2.2.1, (hLineT p hp).2.2.2⟩) i j h
  have hErr1 (left : Bool) := DA.native_four_own_core_cut_discrepancy_finite_far_bound DB k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le hOrder.ne' hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA hOwnA hRightA hLeftA Sb hDiffB hDerivB hZeroB hUpperB hPhaseB T hTb left
  have hErr2 (left : Bool) := DB.native_four_own_core_cut_discrepancy_finite_far_bound DA k₂ k₁
    hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha
    (by simpa only [abs_sub_comm] using hShift.le) hOrder.ne
    (by simpa only [norm_sub_rev, abs_sub_comm] using hCenters)
    Sb hDiffB hDerivB hUpperB hPhaseB hOwnB hRightB hLeftB Sa hDiffA hDerivA hZeroA hUpperA hPhaseA T hTa left
  let G := dysonOneSidedFarOwnCutCrossExpansion x DA.graph DB.graph t a b
  let U₀ := c1DysonContourArc Sb hDiffB hDerivB (-rb) rb
  let V₀ := c1DysonContourArc Sa hDiffA hDerivA (-ra) ra
  let UL := c1DysonContourArc Sb hDiffB hDerivB (-T) (-rb)
  let UR := c1DysonContourArc Sb hDiffB hDerivB rb T
  let VL := c1DysonContourArc Sa hDiffA hDerivA (-T) (-ra)
  let VR := c1DysonContourArc Sa hDiffA hDerivA ra T
  have hGI_L1 : ∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then UL.conjugate else UL) (if f then V₀.conjugate else V₀) (G true true))
      ((volume.restrict (Ioc (-T) (-rb))).prod (volume.restrict (Ioc (-ra) ra))) :=
    (UL.four_reflected_kernel_eq_add_of_integrable_error V₀ (neg_le_neg hTb) (neg_le_self hra.le) _ _ _
      (dysonOneSidedFarCrossExpansion_eq_own_cut_add_discrepancy x DA.graph DB.graph t a b true true)
      (by simpa only [UL, V₀, dysonRadialThreeBlocks, dysonMixedNineFarFirst, dysonMixedNineFarLeft,
            threePieceIntervalMeasure, threePieceIntervalLower, threePieceIntervalUpper,
            Fin.reduceFinMk, ne_eq, decide_true, decide_false, if_true, if_false] using! (hFar 0 1 (by decide)).1)
      (hErr1 true).1).1
  have hGI_R1 : ∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then UR.conjugate else UR) (if f then V₀.conjugate else V₀) (G true false))
      ((volume.restrict (Ioc rb T)).prod (volume.restrict (Ioc (-ra) ra))) :=
    (UR.four_reflected_kernel_eq_add_of_integrable_error V₀ hTb (neg_le_self hra.le) _ _ _
      (dysonOneSidedFarCrossExpansion_eq_own_cut_add_discrepancy x DA.graph DB.graph t a b true false)
      (by simpa only [UR, V₀, dysonRadialThreeBlocks, dysonMixedNineFarFirst, dysonMixedNineFarLeft,
            threePieceIntervalMeasure, threePieceIntervalLower, threePieceIntervalUpper,
            Fin.reduceFinMk, ne_eq, decide_true, decide_false, if_true, if_false] using! (hFar 2 1 (by decide)).1)
      (hErr1 false).1).1
  have hGI_L2 : ∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then U₀.conjugate else U₀) (if f then VL.conjugate else VL) (G false true))
      ((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-T) (-ra)))) :=
    (U₀.four_reflected_kernel_eq_add_of_integrable_error VL (neg_le_self hrb.le) (neg_le_neg hTa) _ _ _
      (dysonOneSidedFarCrossExpansion_eq_own_cut_add_discrepancy x DA.graph DB.graph t a b false true)
      (by simpa only [U₀, VL, dysonRadialThreeBlocks, dysonMixedNineFarFirst, dysonMixedNineFarLeft,
            threePieceIntervalMeasure, threePieceIntervalLower, threePieceIntervalUpper,
            Fin.reduceFinMk, ne_eq, decide_true, decide_false, if_true, if_false] using! (hFar 1 0 (by decide)).1)
      (hErr2 true).2.2.1).1
  have hGI_R2 : ∀ e f : Bool, Integrable (dysonNativeProductKernel
      (if e then U₀.conjugate else U₀) (if f then VR.conjugate else VR) (G false false))
      ((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc ra T))) :=
    (U₀.four_reflected_kernel_eq_add_of_integrable_error VR (neg_le_self hrb.le) hTa _ _ _
      (dysonOneSidedFarCrossExpansion_eq_own_cut_add_discrepancy x DA.graph DB.graph t a b false false)
      (by simpa only [U₀, VR, dysonRadialThreeBlocks, dysonMixedNineFarFirst, dysonMixedNineFarLeft,
            threePieceIntervalMeasure, threePieceIntervalLower, threePieceIntervalUpper,
            Fin.reduceFinMk, ne_eq, decide_true, decide_false, if_true, if_false] using! (hFar 1 2 (by decide)).1)
      (hErr2 false).2.2.1).1
  -- Bound Left-1 and Left-2
  have hNormL1 : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UL V₀ (G true true)‖ ≤
      (10 ^ 34 : ℝ) * (Real.log P) ^ 8 := hB1 hGI_L1
  have hNormL2 : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VL (G false true)‖ ≤
      (10 ^ 34 : ℝ) * (Real.log P) ^ 8 := hB2 hGI_L2
  -- Bound Right-1 via `negConj` reflection to Left-2 of negated source
  have hConjPref : conj (dysonCovarianceOuterPrefactor t) = dysonCovarianceOuterPrefactor t := by
    unfold dysonCovarianceOuterPrefactor
    have h1 : (((2 * Real.pi * t : ℝ) : ℂ)⁻¹ * (2 * Real.pi * I : ℂ)⁻¹) ^ 2 =
        -((4 * Real.pi ^ 2 * t : ℝ) : ℂ)⁻¹ ^ 2 := by
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast; field_simp [hπ, htc, Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring
    rw [h1]; simp only [map_neg, map_pow, map_inv₀, Complex.conj_ofReal]
  have hNormR1 : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral UR V₀ (G true false)‖ ≤
      (10 ^ 34 : ℝ) * (Real.log P) ^ 8 := by
    let GM := dysonOneSidedFarOwnCutCrossExpansion xm DB.negConj.graph DA.negConj.graph t
      (dysonGraphEdge t xm (-u₂) v₂) (dysonGraphEdge t xm (-u₁) v₁) false true
    have hTrans := c1DysonContourArc_four_reflected_negConj_reverse
      (l₁' := -dysonResidueRadialCutoff xm (-u₁) v₁ P) (u₁' := dysonResidueRadialCutoff xm (-u₁) v₁ P)
      (l₂' := -T) (u₂' := -dysonResidueRadialCutoff xm (-u₂) v₂ P)
      hTb (neg_le_self hra.le) (by rw [hCutM₁]) (by rw [hCutM₁, neg_neg]) rfl (by rw [hCutM₂])
      Sb Sa Sb' Sa' hDiffB hDerivB hDiffA hDerivA hDb' hDCb' hDa' hDCa' rfl rfl (G true false) GM
      (fun e f => by
        have hNe0 : ∀ᵐ r : ℝ ∂volume.restrict (Ioc (-ra) ra), r ≠ 0 :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae hNe0] with p hp0
        have hNeG : (DA.graph.path (dysonConjugateIf f (Sa p.2)).im).re ≠ (dysonConjugateIf f (Sa p.2)).re := by
          cases f
          · exact hOwnNe hv₁ DA Sa hUpperA hPhaseA hp0
          · simpa only [dysonConjugateIf, if_true, Complex.conj_im, DA.reflection, Complex.conj_re] using
              hOwnNe hv₁ DA Sa hUpperA hPhaseA hp0
        dsimp only [GM, G, xm]
        rw [hEdgeM₂, hEdgeM₁, DB.negConj_graph, DA.negConj_graph]
        exact dysonOneSidedFarOwnCutCrossExpansion_negConj_right x DA.graph DB.graph t a b true hNeG)
      hGI_R1
    have hB := hBR1 hTrans.1
    rw [hTrans.2, ← hConjPref, ← map_mul, Complex.norm_conj]
    exact hB
  -- Bound Right-2 via `negConj` reflection to Left-1 of negated source
  have hNormR2 : ‖dysonCovarianceOuterPrefactor t * nativeFourReflectedDoubleIntegral U₀ VR (G false false)‖ ≤
      (10 ^ 34 : ℝ) * (Real.log P) ^ 8 := by
    let GM := dysonOneSidedFarOwnCutCrossExpansion xm DB.negConj.graph DA.negConj.graph t
      (dysonGraphEdge t xm (-u₂) v₂) (dysonGraphEdge t xm (-u₁) v₁) true true
    have hTrans := c1DysonContourArc_four_reflected_negConj_reverse
      (l₁' := -T) (u₁' := -dysonResidueRadialCutoff xm (-u₁) v₁ P)
      (l₂' := -dysonResidueRadialCutoff xm (-u₂) v₂ P) (u₂' := dysonResidueRadialCutoff xm (-u₂) v₂ P)
      (neg_le_self hrb.le) hTa rfl (by rw [hCutM₁]) (by rw [hCutM₂]) (by rw [hCutM₂, neg_neg])
      Sb Sa Sb' Sa' hDiffB hDerivB hDiffA hDerivA hDb' hDCb' hDa' hDCa' rfl rfl (G false false) GM
      (fun e f => by
        have hNe0 : ∀ᵐ q : ℝ ∂volume.restrict (Ioc (-rb) rb), q ≠ 0 :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hNe0] with p hp0
        have hNeG : (DB.graph.path (dysonConjugateIf e (Sb p.1)).im).re ≠ (dysonConjugateIf e (Sb p.1)).re := by
          cases e
          · exact hOwnNe hv₂ DB Sb hUpperB hPhaseB hp0
          · simpa only [dysonConjugateIf, if_true, Complex.conj_im, DB.reflection, Complex.conj_re] using
              hOwnNe hv₂ DB Sb hUpperB hPhaseB hp0
        dsimp only [GM, G, xm]
        rw [hEdgeM₂, hEdgeM₁, DB.negConj_graph, DA.negConj_graph]
        exact dysonOneSidedFarOwnCutCrossExpansion_negConj_right x DA.graph DB.graph t a b false hNeG)
      hGI_R2
    have hB := hBR2 hTrans.1
    rw [hTrans.2, ← hConjPref, ← map_mul, Complex.norm_conj]
    exact hB
  -- Sum all four one-sided terms and combine with `hRed`
  have hPrinBound : ‖dysonCovarianceOuterPrefactor t *
      dysonFourOneSidedIntegralSum Sb Sa hDiffB hDerivB hDiffA hDerivA ra rb T G‖ ≤
      (4 * 10 ^ 34 : ℝ) * (Real.log P) ^ 8 := by
    dsimp only [dysonFourOneSidedIntegralSum]
    rw [mul_add, mul_add, mul_add]
    refine ((norm_add_le _ _).trans (add_le_add_left
      ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)).trans ?_
    nlinarith only [hNormL1, hNormR1, hNormL2, hNormR2, hLog8]
  exact hRed.trans (by nlinarith only [hPrinBound, hLog48, hLog8])

end
end AggarwalHuang
