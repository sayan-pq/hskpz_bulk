import AggarwalHuang.DysonCovarianceCrossSourceReflection
import AggarwalHuang.DysonNegConjugatePhaseCurve

/-! # Exact source reflection for the two normalized local cross kernels -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

def dysonNormalizedGraphResidueKernel {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b cL : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁*
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹*
    gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂*
      gaussianTwoPoleResidueDifference GB (dysonStartingPolynomial x) t b cL z₁ z₂

def dysonNormalizedResidueGraphKernel {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b cR : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁*
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹*
    gaussianTwoPoleResidueDifference GA (dysonStartingPolynomial x) t a cR z₁ z₂*
      gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b z₁ z₂

theorem dysonCovarianceGraphResidueCrossOuterKernel_eq_time_sq_normalized {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cL : ℝ) (z₁ z₂ : ℂ) :
    dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL z₁ z₂=
      (t:ℂ)^2*dysonNormalizedGraphResidueKernel x GA GB t a b cL z₁ z₂ := by
  unfold dysonCovarianceGraphResidueCrossOuterKernel dysonNormalizedGraphResidueKernel
  rw [mul_inv_rev]
  ring

theorem dysonCovarianceResidueGraphCrossOuterKernel_eq_time_sq_normalized {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR : ℝ) (z₁ z₂ : ℂ) :
    dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR z₁ z₂=
      (t:ℂ)^2*dysonNormalizedResidueGraphKernel x GA GB t a b cR z₁ z₂ := by
  unfold dysonCovarianceResidueGraphCrossOuterKernel dysonNormalizedResidueGraphKernel
  rw [mul_inv_rev]
  ring

theorem dysonNormalizedGraphResidueKernel_neg_conj_source {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR : ℝ) (z₁ z₂ : ℂ)
    (hA₁ : (GA.path z₁.im).re ≠ z₁.re) (hA₂ : (GA.path z₂.im).re ≠ z₂.re)
    (hR₁ : cR ≠ z₁.re) (hR₂ : cR ≠ z₂.re) :
    dysonNormalizedGraphResidueKernel (fun i => -x i) GB.negConj GA.negConj
      t (-b) (-a) (-cR) (-conj z₂) (-conj z₁)=
        conj (dysonNormalizedResidueGraphKernel x GA GB t a b cR z₁ z₂) := by
  have h := dysonCovarianceGraphResidueCrossOuterKernel_neg_conj_source x GA GB t a b cR z₁ z₂ hA₁ hA₂ hR₁ hR₂
  rw [dysonCovarianceGraphResidueCrossOuterKernel_eq_time_sq_normalized,
    dysonCovarianceResidueGraphCrossOuterKernel_eq_time_sq_normalized,map_mul,map_pow,Complex.conj_ofReal] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht.ne')) h

theorem dyson_saddle_half_phase_neg_source {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v A : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (hSource : ∀ i,|x i| ≤ A) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) :
    (finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u) v) (fun i => -x i)
      (stieltjesSpectralPoint (-u) v)).im=Real.pi*((((m+1)-(k+1):ℕ):ℝ)+1/2) := by
  have hRange := im_finiteDysonPhase_at_saddle_mem_count_interval x ht hv hSource hMass
  have hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4 := by rw [hHalf];norm_num
  have hk : k < m+1 := (phase_quarter_band_reflection hRange.2 hBand).1
  have hPoint : stieltjesSpectralPoint (-u) v= -conj (stieltjesSpectralPoint u v) := by
    simp only [stieltjesSpectralPoint,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  rw [dysonGraphEdge_neg_source,hPoint,finiteDysonPhase_neg_conj_source x t _
    (by simpa only [stieltjesSpectralPoint_im] using hv)]
  simp only [Complex.add_im,Complex.conj_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,add_zero,mul_one]
  rw [hHalf,Nat.cast_sub (Nat.succ_le_of_lt hk)]
  simp only [Nat.cast_succ]
  ring

end
end AggarwalHuang
