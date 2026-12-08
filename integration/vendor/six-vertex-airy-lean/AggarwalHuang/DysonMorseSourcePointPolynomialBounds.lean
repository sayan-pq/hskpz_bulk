import AggarwalHuang.DysonMorseCorePolynomialBudget

/-! # Actual band saddle neighborhoods have polynomial position and positive-height bounds -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem norm_dyson_mass_saddle_le_two_commonCap {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v E P : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (hGraph : dysonGraphEdge t x u v=E) (hP : 0 ≤ P) (hN : criticalCount m ≤ P)
    (hT : t ≤ P) (hE : |E| ≤ P) : ‖stieltjesSpectralPoint u v‖ ≤ 2*P := by
  have hNorm := norm_stieltjesSubordination_sub_le_sqrt_mass (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (z := (E:ℂ)) (by simp)
  simp only [show (dysonEmpiricalLaw x : Measure ℝ).real univ=1 by simp,mul_one] at hNorm
  rw [←hGraph,stieltjesSubordination_at_dysonSaddle x ht hv hMass,hGraph] at hNorm
  have hProd := mul_le_mul hT hN (criticalCount_pos m).le hP
  have hRoot : Real.sqrt (t*criticalCount m) ≤ P :=
    Real.sqrt_le_iff.mpr ⟨hP,by nlinarith only [hProd]⟩
  have hTri := norm_add_le (stieltjesSpectralPoint u v-(E:ℂ)) (E:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hTri
  linarith only [hTri,hNorm,hRoot,hE]

theorem dyson_band_morse_source_point_commonCap_bounds {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v E P : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (hGraph : dysonGraphEdge t x u v=E) (k : ℕ)
    (hBand : |(finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P) (hE : |E| ≤ P)
    {z : ℂ} (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400)) :
    ‖z‖ ≤ 3*P ∧ (8*P)⁻¹ ≤ z.im := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hV := dysonSaddle_height_le_commonCap x ht hv hMass hP0.le hN hT
  have hS := norm_dyson_mass_saddle_le_two_commonCap x ht hv hMass hGraph hP0.le hN hT hE
  have hDist : ‖z-stieltjesSpectralPoint u v‖ < v/400 := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
  have hTri := norm_add_le (z-stieltjesSpectralPoint u v) (stieltjesSpectralPoint u v)
  rw [sub_add_cancel] at hTri
  have hIm := Complex.abs_im_le_norm (z-stieltjesSpectralPoint u v)
  simp only [Complex.sub_im,stieltjesSpectralPoint_im] at hIm
  have hHalf : v/2 ≤ z.im := by linarith only [(abs_le.mp hIm).1,hDist,hv]
  have hHeight : Real.sqrt t/4 ≤ v :=
    (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv hMass k (by rw [hGraph];exact hBand)).le
  have hRoot := inv_commonCap_le_sqrt_time ht hP hInv
  refine ⟨by linarith only [hDist,hTri,hS,hV,hP0],?_⟩
  calc
    _ = P⁻¹/8 := by field_simp
    _ ≤ Real.sqrt t/8 := div_le_div_of_nonneg_right hRoot (by norm_num)
    _ ≤ v/2 := by linarith only [hHeight]
    _ ≤ _ := hHalf

end
end AggarwalHuang
