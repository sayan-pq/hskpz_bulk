import AggarwalHuang.PhaseCoordinateCauchyIntegrability
import AggarwalHuang.DysonPhasePairLogDistance
import AggarwalHuang.DysonPhaseLocalInverse
import AggarwalHuang.DysonSteepPhaseCycle

/-! # Actual finite Dyson phase curves satisfy the Cauchy coordinate comparison

Compactness supplies the radius and positive height. The genuine phase
derivative bound supplies the comparison constant; no curve-separation
or finite Cauchy integrability premise is added.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_finite_ascent_cauchy_integrable_of_meromorphic_phase
    {n : ℕ} (x : Fin n → ℝ) {t a b c d : ℝ} (ht : 0 < t) (E : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (U V : ℝ → ℂ)
    (hU : Measurable U) (hV : Measurable V)
    (hUC : ContinuousOn U (Icc a b)) (hVC : ContinuousOn V (Icc c d))
    (hUU : ∀ q ∈ Icc a b,0 < (U q).im) (hVU : ∀ r ∈ Icc c d,0 < (V r).im)
    (offset : ℂ)
    (hPhase : ∀ q ∈ Icc a b,finiteDysonPhase t E x (U q)=offset+(q:ℂ))
    (hIm : ∀ᵐ r ∂volume.restrict (Icc c d),(finiteDysonPhase t E x (V r)-offset).im ≠ 0)
    (hMero : MeromorphicOn (fun r => (finiteDysonPhase t E x (V r)-offset).im) (uIcc c d)) :
    Integrable (fun p : ℝ × ℝ => (U p.1-V p.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  let K := U '' Icc a b ∪ V '' Icc c d
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hUC).union
    (isCompact_Icc.image_of_continuousOn hVC)
  have hKN : K.Nonempty := ⟨U a,Or.inl (mem_image_of_mem _ (left_mem_Icc.mpr hab))⟩
  have hUpper (z : ℂ) (hz : z ∈ K) : 0 < z.im := by
    rcases hz with ⟨q,hq,rfl⟩|⟨r,hr,rfl⟩
    · exact hUU q hq
    · exact hVU r hr
  obtain ⟨z₀,hz₀,hMin⟩ := hK.exists_isMinOn hKN Complex.continuous_im.continuousOn
  let h := z₀.im
  have hh : 0 < h := hUpper z₀ hz₀
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
  let R := max B 0+|E|+1
  have hR : 0 ≤ R := by dsimp only [R];positivity
  have hER : |E| ≤ R := by dsimp only [R];linarith only [le_max_right B 0]
  have hNorm (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ R := by
    have hZ : ‖z‖ ≤ B := by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using hB z hz
    exact hZ.trans (by dsimp only [R];linarith only [le_max_left B 0,abs_nonneg E])
  have hHeight (z : ℂ) (hz : z ∈ K) : h ≤ z.im := hMin hz
  let ψ := fun r => finiteDysonPhase t E x (V r)-offset
  have hψ : Measurable ψ := ((measurable_finiteDysonPhase x t E).comp hV).sub measurable_const
  have hψC : ContinuousOn ψ (Icc c d) :=
    ((differentiableOn_finiteDysonPhase_upper x ht E).continuousOn.comp hVC hVU).sub continuousOn_const
  let L := 2*R/t+(n:ℝ)/h
  have hL : 0 ≤ L := add_nonneg (div_nonneg (mul_nonneg (by norm_num) hR) ht.le)
    (div_nonneg (Nat.cast_nonneg n) hh.le)
  apply integrable_curve_cauchy_of_complex_coordinate hcd hL U V ψ hU hV hψ hψC hIm hMero
  intro q hq r hr
  have hUmem : U q ∈ K := Or.inl (mem_image_of_mem _ hq)
  have hVmem : V r ∈ K := Or.inr (mem_image_of_mem _ hr)
  have hDist := norm_finiteDysonPhase_sub_le_on_upper_ball x ht hh hER
    (hNorm _ hUmem) (hNorm _ hVmem) (hHeight _ hUmem) (hHeight _ hVmem)
  rw [hPhase q hq] at hDist
  have hEq : offset+(q:ℂ)-finiteDysonPhase t E x (V r)=(q:ℂ)-ψ r := by dsimp only [ψ];ring
  rw [hEq] at hDist
  exact hDist

end
end AggarwalHuang
