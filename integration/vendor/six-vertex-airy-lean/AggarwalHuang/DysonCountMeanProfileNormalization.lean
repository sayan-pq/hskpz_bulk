import AggarwalHuang.ClosedDysonGeneralCountMean
import AggarwalHuang.RandomEmpiricalConvolutionProfile

/-! # Exact mass normalization of the proved general count mean for profiles -/
namespace AggarwalHuang
open Set MeasureTheory
open SixVertexJams.Dyson
noncomputable section

theorem empirical_semicircleConvolution_mass_scale {m : ℕ} (x : Fin (m+1) → ℝ)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) :
    semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x : Measure ℝ))
      (smul_dysonEmpiricalLaw_ne_zero x hM) hτ=
      M.toNNReal • semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero x) (mul_pos hτ hM) := by
  exact (randomEmpiricalConvolutionProfile_measure_eq (fun _ : Unit => x) hM hτ ()).symm.trans
    (randomEmpiricalConvolutionProfile_measure_eq_smul (fun _ : Unit => x) hM hτ ())

theorem abs_closedDysonCountMean_profile_error_le_commonCap {m k : ℕ}
    {t A P : ℝ} (ht : 0 < t) (hk : 0 < k) (x : closedChamber (m+1))
    (hA : 0 ≤ A) (hX : ∀ i,|x.val i| ≤ A) (hP : 1 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P) (hAP : A ≤ P) :
    let M := criticalCount m/(k:ℝ)
    let hM := div_pos (criticalCount_pos m) (Nat.cast_pos.mpr hk)
    let ν := semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x.val : Measure ℝ))
      (smul_dysonEmpiricalLaw_ne_zero x.val hM) (mul_pos ht (Nat.cast_pos.mpr hk))
    ∀ s : ℝ,|closedDysonCountMean t x s-(k:ℝ)*ν.real (Ici s)| ≤
      24*(Real.log 768+6*Real.log (10*P))+313 := by
  intro M hM ν s
  have hK : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hTime : (t*(k:ℝ))*M=t*criticalCount m := by dsimp only [M];field_simp
  have hScale := empirical_semicircleConvolution_mass_scale x.val hM (mul_pos ht (Nat.cast_pos.mpr hk))
  have hCount : (k:ℝ)*ν.real (Ici s)=criticalCount m*
      (semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x.val : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero x.val) (mul_pos ht (criticalCount_pos m))).real (Ioi s) := by
    change (k:ℝ)*(semicircleFreeConvolutionMeasure _ _ _).real (Ici s)=_
    rw [hScale,measureReal_nnreal_smul_apply,Real.coe_toNNReal M hM.le]
    simp only [semicircleFreeConvolutionMeasure_real_Ioi_eq_Ici]
    dsimp only [M]
    field_simp
  rw [hCount]
  exact abs_closedDysonCountMean_error_le_commonCap ht x hA hX hP hN hT hInvT hAP s

theorem abs_closedDysonCountMean_profile_error_le_polynomial_sources {m k : ℕ}
    {t D : ℝ} (ht : 0 < t) (hk : 0 < k) (x : closedChamber (m+1))
    (hN : 2 ≤ criticalCount m) (hD : 1 ≤ D)
    (hX : ∀ i,|x.val i| ≤ (criticalCount m)^D)
    (hT : t ≤ (criticalCount m)^D) (hInvT : t⁻¹ ≤ (criticalCount m)^D) :
    let M := criticalCount m/(k:ℝ)
    let hM := div_pos (criticalCount_pos m) (Nat.cast_pos.mpr hk)
    let ν := semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x.val : Measure ℝ))
      (smul_dysonEmpiricalLaw_ne_zero x.val hM) (mul_pos ht (Nat.cast_pos.mpr hk))
    ∀ s : ℝ,|closedDysonCountMean t x s-(k:ℝ)*ν.real (Ici s)| ≤
      4096*D*Real.log (criticalCount m) := by
  intro M hM ν s
  have hOne : 1 ≤ criticalCount m := by linarith only [hN]
  have hCountPower : criticalCount m ≤ (criticalCount m)^D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hOne hD
  exact (abs_closedDysonCountMean_profile_error_le_commonCap ht hk x
    (Real.rpow_nonneg (criticalCount_pos m).le _) hX (hOne.trans hCountPower)
    hCountPower hT hInvT le_rfl s).trans
    (dyson_countMean_commonCap_prefactor_le_log_count hN
      (Real.rpow_pos_of_pos (criticalCount_pos m) _) hD le_rfl)

end
end AggarwalHuang
