import SixVertexJams.GeometricContourCoefficient

/-! # Fourier coefficient of the forward geometric transition -/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory SixVertexJams.SchurProcess

noncomputable section

/-- The convolution coefficient of the forward negative-binomial increments. -/
def pngForwardCoefficient (a : ℝ) (P Q : ℕ) (x : ℤ) : ℝ :=
  ∑' ij : ℕ × ℕ, if (ij.1 : ℤ)-ij.2 = x then
    geometricTransferCoeff a P ij.1 * geometricTransferCoeff a Q ij.2 else 0

theorem pngCircularWave_div_eq {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {p q p' q' : ℕ} (hp : p ≤ p') (hq : q' ≤ q) (x y : ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    pngCircularWave a p q x z / pngCircularWave a p' q' y z =
      ((1-a : ℝ) : ℂ)^((p'-p)+(q-q')) * z^(y-x) *
        (1-(a : ℂ)/z)⁻¹^(p'-p) * (1-(a : ℂ)*z)⁻¹^(q-q') := by
  let P := p'-p
  let Q := q-q'
  have hP : p'=p+P := by unfold P; omega
  have hQ : q=q'+Q := by unfold Q; omega
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  let C : ℂ := 1-(a : ℂ)
  let L : ℂ := 1-(a : ℂ)/z
  let U : ℂ := 1-(a : ℂ)*z
  have hC : C ≠ 0 := by
    unfold C
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact (sub_pos.mpr ha').ne' 
  have hL : L ≠ 0 := by
    intro h
    have hE := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, hz, div_one] at hE
    linarith
  have hU : U ≠ 0 := by
    intro h
    have hE := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, hz, mul_one] at hE
    linarith
  have hC' : C^((q : ℤ)-p) / C^((q' : ℤ)-p') = C^(P+Q) := by
    rw [← zpow_sub₀ hC, ← zpow_natCast]
    congr 1
    omega
  have hZ : z^(-x)/z^(-y) = z^(y-x) := by
    rw [← zpow_sub₀ hz₀]
    congr 1
    ring
  have hL' : L^p/L^p' = L⁻¹^P := by
    rw [hP, pow_add, inv_pow]
    field_simp [hL]
  have hU' : U^q'/U^q = U⁻¹^Q := by
    rw [hQ, pow_add, inv_pow]
    field_simp [hU]
  rw [Complex.ofReal_sub, Complex.ofReal_one]
  change C^((q : ℤ)-p)*z^(-x)*(L^p/U^q)/(C^((q' : ℤ)-p')*z^(-y)*(L^p'/U^q')) =
    C^(P+Q)*z^(y-x)*L⁻¹^P*U⁻¹^Q
  rw [mul_div_mul_comm, mul_div_mul_comm, hC', hZ, div_div_div_comm, hL',
    div_eq_mul_inv (L⁻¹^P), inv_div, hU']
  ring

set_option maxHeartbeats 2400000 in
/-- The unit-circle transition integral extracts one coefficient of the
product of two geometric transfer series. -/
theorem pngUnscaledTransition_eq_forwardCoeff {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {p q p' q' : ℕ} (hp : p ≤ p') (hq : q' ≤ q) (x y : ℤ) :
    pngUnscaledTransition a p q x p' q' y 0 =
      (1-a)^((p'-p)+(q-q')) * pngForwardCoefficient a (p'-p) (q-q') (y-x) := by
  let P := p'-p
  let Q := q-q'
  let Z := pngContourCircle 0
  let μ := (volume : Measure ℝ).restrict pngAngularInterval
  have hZ (t : ℝ) : ‖Z t‖ = 1 := by simp [Z,norm_pngContourCircle]
  have hNZ (t : ℝ) : Z t ≠ 0 := pngContourCircle_ne_zero _ _
  let C := (1-a)^(P+Q)
  let F (ij : ℕ × ℕ) (t : ℝ) :=
    ((geometricTransferCoeff a P ij.1*geometricTransferCoeff a Q ij.2 : ℝ) : ℂ) *
      Z t ^ ((y-x)+((ij.2 : ℤ)-ij.1))
  have hNorm (ij : ℕ × ℕ) (t : ℝ) : ‖F ij t‖ =
      geometricTransferCoeff a P ij.1*geometricTransferCoeff a Q ij.2 := by
    unfold F
    rw [norm_mul, norm_zpow, hZ, one_zpow, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (geometricTransferCoeff_nonneg ha.le _ _) (geometricTransferCoeff_nonneg ha.le _ _))]
  have hAbs : Summable (fun ij : ℕ × ℕ => geometricTransferCoeff a P ij.1*geometricTransferCoeff a Q ij.2) := by
    apply summable_mul_of_summable_norm
    · simpa only [Real.norm_of_nonneg (geometricTransferCoeff_nonneg ha.le _ _)] using
        summable_geometricTransferCoeff ha.le ha' P
    · simpa only [Real.norm_of_nonneg (geometricTransferCoeff_nonneg ha.le _ _)] using
        summable_geometricTransferCoeff ha.le ha' Q
  have hM (ij : ℕ × ℕ) : Continuous (F ij) :=
    continuous_const.mul ((continuous_pngContourCircle 0).zpow₀ _ (fun t => Or.inl (hNZ t)))
  have hK : IsCompact pngAngularInterval := isCompact_Icc
  have hInt (ij : ℕ × ℕ) : Integrable (F ij) μ := (hM ij).continuousOn.integrableOn_compact hK
  have hSum : Summable (fun ij => ∫ t, ‖F ij t‖ ∂μ) := by
    simp_rw [hNorm, integral_const, smul_eq_mul]
    exact hAbs.mul_left _
  have hSum' : Summable (fun ij => ∫ t, F ij t ∂μ) :=
    (Summable.of_nonneg_of_le (fun ij => norm_nonneg _) (fun ij => norm_integral_le_integral_norm _) hSum).of_norm
  have hF (t : ℝ) :
      pngCircularWave a p q x (Z t)/pngCircularWave a p' q' y (Z t) =
        (C : ℂ) * ∑' ij, F ij t := by
    rw [pngCircularWave_div_eq ha ha' hp hq x y (hZ t)]
    have hL : a*‖(Z t)⁻¹‖ < 1 := by rw [norm_inv,hZ,inv_one,mul_one]; exact ha'
    have hU : a*‖Z t‖ < 1 := by rw [hZ,mul_one]; exact ha'
    have h₁ := geometricTransferCoeff_hasSum_mul_pow ha.le (Z t)⁻¹ hL P
    have h₂ := geometricTransferCoeff_hasSum_mul_pow ha.le (Z t) hU Q
    let f (i : ℕ) := (geometricTransferCoeff a P i : ℂ)*(Z t)⁻¹^i
    let g (j : ℕ) := (geometricTransferCoeff a Q j : ℂ)*Z t^j
    have hf : Summable (fun i => ‖f i‖) := summable_norm_geometricTransferCoeff_mul_pow ha.le _ hL P
    have hg : Summable (fun j => ‖g j‖) := summable_norm_geometricTransferCoeff_mul_pow ha.le _ hU Q
    have hS := hf.of_norm.tsum_mul_tsum hg.of_norm (summable_mul_of_summable_norm hf hg)
    change HasSum f _ at h₁
    change HasSum g _ at h₂
    have hsg : (1-(a : ℂ)* (Z t)⁻¹)⁻¹^P*(1-(a : ℂ)*Z t)⁻¹^Q =
        ∑' ij : ℕ × ℕ, f ij.1*g ij.2 := by rwa [h₁.tsum_eq,h₂.tsum_eq] at hS
    rw [← Complex.ofReal_pow]
    change (C : ℂ)*Z t^(y-x)*(1-(a : ℂ)/Z t)⁻¹^P*(1-(a : ℂ)*Z t)⁻¹^Q = _
    rw [div_eq_mul_inv (a : ℂ) (Z t), mul_assoc ((C : ℂ)*Z t^(y-x)), hsg, mul_assoc (C : ℂ)]
    congr 1
    rw [← tsum_mul_left]
    apply tsum_congr
    intro ij
    unfold F f g
    rw [zpow_add₀ (hNZ t), zpow_sub₀ (hNZ t) (ij.2 : ℤ) (ij.1 : ℤ),
      zpow_natCast, zpow_natCast, inv_pow]
    push_cast
    ring
  have hTerm (ij : ℕ × ℕ) :
      (∫ t, F ij t ∂μ).re =
      (2*Real.pi) * (if (ij.1 : ℤ)-ij.2 = y-x then
        geometricTransferCoeff a P ij.1*geometricTransferCoeff a Q ij.2 else 0) := by
    have he : (y-x)+((ij.2 : ℤ)-ij.1)=0 ↔ (ij.1 : ℤ)-ij.2=y-x := by omega
    unfold μ F Z
    rw [integral_const_mul, integral_pngContourCircle_zpow, if_congr he rfl rfl]
    split_ifs <;> push_cast <;> simp [Complex.mul_re] <;> ring
  unfold pngUnscaledTransition
  have hμ : MeasurableSet pngAngularInterval := measurableSet_Icc
  rw [integral_indicator hμ]
  change (∫ t, pngCircularWave a p q x (Z t)/pngCircularWave a p' q' y (Z t) ∂μ).re/(2*Real.pi) = _
  simp_rw [hF]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hInt hSum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_tsum hSum']
  simp_rw [hTerm, tsum_mul_left]
  unfold pngForwardCoefficient
  field_simp [Real.pi_ne_zero]
  rfl

end

end SixVertexJams.GeometricLPP
