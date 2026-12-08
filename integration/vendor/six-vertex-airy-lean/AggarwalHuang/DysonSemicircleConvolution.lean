import AggarwalHuang.StieltjesMeasureUniqueness
import AggarwalHuang.DysonEmpiricalConvergence
import AggarwalHuang.DysonPhaseHeightGraph

/-!
# The finite Dyson height graph is the empirical semicircle-convolution graph
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped ENNReal

noncomputable section

theorem dysonEmpiricalLaw_ne_zero {m : ℕ} (x : Fin (m+1) → ℝ) :
    (dysonEmpiricalLaw x : Measure ℝ) ≠ 0 := IsProbabilityMeasure.ne_zero _

theorem ae_bound_dysonEmpiricalLaw {m : ℕ} {x : Fin (m+1) → ℝ} {R : ℝ}
    (hR : ∀ i, |x i| ≤ R) : ∀ᵐ y ∂(dysonEmpiricalLaw x : Measure ℝ), |y| ≤ R := by
  change ∀ᵐ y ∂((Measure.uniformOfFinset Finset.univ).map x), |y| ≤ R
  rw [ae_map_iff (Measurable.of_discrete (f := x)).aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)]
  exact ae_of_all _ hR

theorem stieltjesHeightIntegral_dysonEmpiricalLaw {m : ℕ} (x : Fin (m+1) → ℝ) (s v : ℝ) :
    stieltjesHeightIntegral (dysonEmpiricalLaw x : Measure ℝ) s v = dysonHeightMass x s v/criticalCount m := by
  unfold stieltjesHeightIntegral
  rw [integral_dysonEmpiricalLaw x (by unfold stieltjesQuadraticDenominator; fun_prop)]
  unfold dysonHeightMass criticalCount dysonDistanceSq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [stieltjesQuadraticDenominator,stieltjesSpectralPoint_re,stieltjesSpectralPoint_im,
    ← neg_sub (s:ℝ) (x i),neg_sq]

theorem stieltjesTransform_dysonEmpiricalLaw {m : ℕ} (x : Fin (m+1) → ℝ) (w : ℂ) :
    stieltjesTransform (dysonEmpiricalLaw x : Measure ℝ) w =
      (∑ i, ((x i:ℂ)-w)⁻¹)/(criticalCount m:ℂ) := by
  unfold stieltjesTransform stieltjesPowerIntegral
  have hf : Measurable (stieltjesPowerIntegrand 1 w) :=
    (((Complex.continuous_ofReal.sub continuous_const).measurable.inv).pow_const 1)
  rw [integral_dysonEmpiricalLaw_smul x hf.aestronglyMeasurable]
  simp only [stieltjesPowerIntegrand]
  simp only [Complex.real_smul, pow_one, criticalCount]
  push_cast
  ring

theorem re_stieltjesTransform_dysonEmpiricalLaw {m : ℕ} (x : Fin (m+1) → ℝ) (s v : ℝ) :
    (stieltjesTransform (dysonEmpiricalLaw x : Measure ℝ) (stieltjesSpectralPoint s v)).re =
      -dysonHeightFirst x s v/criticalCount m := by
  rw [stieltjesTransform_dysonEmpiricalLaw,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,dysonHeightFirst,div_eq_mul_inv]
  congr 1
  change Complex.reCLM (∑ i, ((x i:ℂ)-stieltjesSpectralPoint s v)⁻¹) = _
  rw [map_sum Complex.reCLM]
  change (∑ i, (((x i:ℂ)-stieltjesSpectralPoint s v)⁻¹).re) = _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.inv_re,normSq_sub_real_eq_stieltjesQuadraticDenominator,Complex.sub_re,
    Complex.ofReal_re,stieltjesQuadraticDenominator,stieltjesSpectralPoint_re,stieltjesSpectralPoint_im,
    dysonDistanceSq]
  rw [← neg_sub (s:ℝ) (x i),neg_sq,neg_div,div_eq_mul_inv]

private theorem stieltjesVerticalRoot_dysonEmpiricalLaw_zero {m : ℕ} (x : Fin (m+1) → ℝ)
    {s c : ℝ} (hD : ∀ i, 0 < dysonDistanceSq (s-x i) 0)
    (hMass : dysonHeightMass x s 0/criticalCount m ≤ c) :
    stieltjesVerticalRoot (dysonEmpiricalLaw x : Measure ℝ) c s = 0 := by
  by_contra! hn
  let μ : Measure ℝ := dysonEmpiricalLaw x
  let w := stieltjesVerticalRoot μ c s
  have hw : 0 < w := lt_of_le_of_ne (stieltjesVerticalRoot_nonneg μ c s) (Ne.symm hn)
  have hM := stieltjesHeightIntegral_verticalRoot_eq hw
  change stieltjesHeightIntegral (dysonEmpiricalLaw x : Measure ℝ) s w = c at hM
  rw [stieltjesHeightIntegral_dysonEmpiricalLaw] at hM
  have hB : dysonHeightMass x s w < dysonHeightMass x s 0 := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    exact inv_strictAnti₀ (hD i) (by unfold dysonDistanceSq; nlinarith only [sq_pos_of_pos hw])
  have hC := div_lt_div_of_pos_right hB (criticalCount_pos m)
  rw [hM] at hC
  exact hMass.not_gt hC

private theorem stieltjesVerticalRoot_dysonEmpiricalLaw_eq {m : ℕ} (x : Fin (m+1) → ℝ)
    {s v c : ℝ} (hv : 0 ≤ v) (hD : ∀ i, 0 < dysonDistanceSq (s-x i) v)
    (hMass : dysonHeightMass x s v/criticalCount m = c) :
    stieltjesVerticalRoot (dysonEmpiricalLaw x : Measure ℝ) c s = v := by
  rcases hv.eq_or_lt with hv | hv
  · subst v
    exact stieltjesVerticalRoot_dysonEmpiricalLaw_zero x hD hMass.le
  · exact stieltjesVerticalRoot_eq_of_witness (dysonEmpiricalLaw_ne_zero x) hv
      ((stieltjesHeightIntegral_dysonEmpiricalLaw x s v).trans hMass)

/-- The Dyson graph with Brownian variance `t` is the characteristic boundary for the
empirical probability measure convolved with a semicircle of variance `t*(m+1)`. -/
theorem dysonGraphEdge_eq_stieltjesBoundaryCoordinate
    {m : ℕ} (x : Fin (m+1) → ℝ) {t s v : ℝ} (hv : 0 ≤ v)
    (hD : ∀ i, 0 < dysonDistanceSq (s-x i) v) (hMass : dysonHeightMass x s v = t⁻¹) :
    stieltjesBoundaryCoordinate (dysonEmpiricalLaw x : Measure ℝ) (t*criticalCount m) s =
      dysonGraphEdge t x s v := by
  let c := criticalCount m
  have hc := criticalCount_pos m
  have hm : dysonHeightMass x s v/c = (t*c)⁻¹ := by
    rw [hMass,mul_inv_rev,div_eq_mul_inv,mul_comm]
  have hV := stieltjesVerticalRoot_dysonEmpiricalLaw_eq x hv hD hm
  dsimp only [c] at hV
  simp only [stieltjesBoundaryCoordinate,stieltjesBoundaryPoint,hV,stieltjesCharacteristic,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    stieltjesSpectralPoint_re,re_stieltjesTransform_dysonEmpiricalLaw,dysonGraphEdge]
  field_simp [hc.ne']
  ring

theorem semicircleConvolutionDensity_at_dysonGraphEdge
    {m : ℕ} (x : Fin (m+1) → ℝ) {t s v : ℝ} (ht : 0 < t) (hv : 0 ≤ v)
    (hD : ∀ i, 0 < dysonDistanceSq (s-x i) v) (hMass : dysonHeightMass x s v = t⁻¹) :
    semicircleConvolutionDensity (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (dysonGraphEdge t x s v) = v/(t*criticalCount m*Real.pi) := by
  let μ : Measure ℝ := dysonEmpiricalLaw x
  let τ := t*criticalCount m
  have hτ : 0 < τ := mul_pos ht (criticalCount_pos m)
  have hμ : μ ≠ 0 := dysonEmpiricalLaw_ne_zero x
  have hm : dysonHeightMass x s v/criticalCount m = τ⁻¹ := by
    rw [hMass,show τ = t*criticalCount m from rfl,mul_inv_rev,div_eq_mul_inv,mul_comm]
  have hV := stieltjesVerticalRoot_dysonEmpiricalLaw_eq x hv hD hm
  have hY := dysonGraphEdge_eq_stieltjesBoundaryCoordinate x hv hD hMass
  rw [semicircleConvolutionDensity_eq_verticalRoot]
  have hi : stieltjesSubordinationReal μ hμ hτ (dysonGraphEdge t x s v:ℂ) = s := by
    rw [stieltjesSubordinationReal,dif_neg (by simp),Complex.ofReal_re,← hY]
    exact (stieltjesBoundaryOrderIso μ hμ hτ).symm_apply_apply s
  rw [hi,hV]

theorem semicircleConvolutionDensity_eq_zero_above_dysonEdge
    {m : ℕ} (x : Fin (m+1) → ℝ) {t b y : ℝ} (ht : 0 < t) (hb : ∀ i, x i < b)
    (hMass : dysonHeightMass x b 0 = t⁻¹) (hy : dysonGraphEdge t x b 0 ≤ y) :
    semicircleConvolutionDensity (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) y = 0 := by
  let μ : Measure ℝ := dysonEmpiricalLaw x
  let τ := t*criticalCount m
  have hτ : 0 < τ := mul_pos ht (criticalCount_pos m)
  have hμ : μ ≠ 0 := dysonEmpiricalLaw_ne_zero x
  let s := stieltjesSubordinationReal μ hμ hτ (y:ℂ)
  have hD (a : ℝ) (ha : b ≤ a) (i : Fin (m+1)) : 0 < dysonDistanceSq (a-x i) 0 := by
    unfold dysonDistanceSq
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr ((hb i).trans_le ha))) (sq_nonneg _)
  have he := dysonGraphEdge_eq_stieltjesBoundaryCoordinate x (v := 0) le_rfl (hD b le_rfl) hMass
  have hS : b ≤ s := by
    change stieltjesBoundaryCoordinate μ τ b = dysonGraphEdge t x b 0 at he
    rw [← he] at hy
    have hs : s = (stieltjesBoundaryOrderIso μ hμ hτ).symm y := by
      simp [s,stieltjesSubordinationReal]
    rw [hs]
    exact (stieltjesBoundaryOrderIso μ hμ hτ).le_symm_apply.mpr hy
  have hMs : dysonHeightMass x s 0 ≤ dysonHeightMass x b 0 := by
    apply Finset.sum_le_sum
    intro i _
    apply inv_anti₀ (hD b le_rfl i)
    unfold dysonDistanceSq
    exact add_le_add_left (pow_le_pow_left₀ (sub_nonneg.mpr (hb i).le)
      (sub_le_sub_right hS _) 2) _
  have hBound : dysonHeightMass x s 0/criticalCount m ≤ τ⁻¹ :=
    (div_le_div_of_nonneg_right hMs (criticalCount_pos m).le).trans_eq (by
      rw [hMass,show τ = t*criticalCount m from rfl,div_eq_mul_inv,mul_inv_rev,mul_comm])
  rw [semicircleConvolutionDensity_eq_verticalRoot,
    stieltjesVerticalRoot_dysonEmpiricalLaw_zero x (hD s hS) hBound,zero_div]

end

end AggarwalHuang
