import AggarwalHuang.DysonFreeConvolutionPhase

/-! # The actual saddle phase lies between zero and the total source count -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem im_finiteDysonPhase_at_saddle_mem_count_interval {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hSource : ∀ i,|x i| ≤ A) (hMass : dysonHeightMass x u v=t⁻¹) :
    0 ≤ (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ≤
        ((m+1:ℕ):ℝ)*Real.pi := by
  let μ : Measure ℝ := dysonEmpiricalLaw x
  let hμ := dysonEmpiricalLaw_ne_zero x
  let hτ := mul_pos ht (criticalCount_pos m)
  let ν := semicircleFreeConvolutionMeasure μ hμ hτ
  letI : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [semicircleFreeConvolutionMeasure_univ μ hμ hτ (ae_bound_dysonEmpiricalLaw hSource)]
    exact measure_univ⟩
  have hPhase := im_finiteDysonPhase_at_saddle_eq_freeConvolution_tail x ht hv hSource hMass
  change (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
    Real.pi*criticalCount m*ν.real (Ioi (dysonGraphEdge t x u v)) at hPhase
  rw [hPhase]
  constructor
  · exact mul_nonneg (mul_nonneg Real.pi_pos.le (criticalCount_pos m).le) measureReal_nonneg
  · have h := mul_le_mul_of_nonneg_left
      (measureReal_le_one (μ:=ν) (s:=Ioi (dysonGraphEdge t x u v)))
      (mul_nonneg Real.pi_pos.le (criticalCount_pos m).le)
    exact h.trans_eq (by simp only [mul_one,criticalCount,Nat.cast_add,Nat.cast_one];ring)

end
end AggarwalHuang
