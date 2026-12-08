import AggarwalHuang.HalfQuarticMovingEndpointTail
import AggarwalHuang.DysonFarStripPhasePolynomialBound
import AggarwalHuang.DysonWeightedVerticalAscentCap

/-! # Actual Dyson ascent endpoints satisfy the polynomial growth needed for tail decay -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem eventually_dyson_ascent_phase_le_real_sq {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E A : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ)) :
    ∃ L : ℝ,0 < L ∧ ∀ᶠ q in atTop,q.val ≤ L*|(Z q).re|^2 := by
  obtain ⟨L,hL,hBound⟩ := eventually_norm_finiteDysonPhase_sub_le_real_sq x ht E A hSource offset Z
    (tendsto_abs_re_shifted_ascent_atTop x ht E offset Z hUpper hPhase)
    (tendsto_shifted_dyson_ascent_height_zero x ht E offset Z hUpper hPhase)
  refine ⟨L,hL,hBound.mono fun q hq => ?_⟩
  have hEq : finiteDysonPhase t E x (Z q)-offset=(q.val:ℂ) := by rw [hPhase];ring
  have hqPos : 0 < q.val := q.property
  simpa only [hEq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hqPos] using hq

theorem dyson_ascent_moving_endpoint_log_tail_tendsto_zero {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E A : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ))
    (B C₀ : ℝ) (hC₀ : 0 ≤ C₀) (c : Ioi (0:ℝ) → ℝ)
    (hOffset : ∀ᶠ q in atTop,q.val/2 ≤ c q ∧ c q ≤ 2*q.val) :
    (∀ᶠ q in atTop,IntegrableOn (fun r => halfExponentialQuarticPoleWeight r*
      (C₀+100*q.val+11*r+|Real.log (|r-c q|)|))
      (Ioi (|(Z q).re|/2-B)) volume) ∧
    Tendsto (fun q => ∫ r in Ioi (|(Z q).re|/2-B),halfExponentialQuarticPoleWeight r*
      (C₀+100*q.val+11*r+|Real.log (|r-c q|)|)) atTop (𝓝 0) := by
  let R := fun q : Ioi (0:ℝ) => |(Z q).re|/2-B
  have hReal := tendsto_abs_re_shifted_ascent_atTop x ht E offset Z hUpper hPhase
  have hR : Tendsto R atTop atTop := by
    apply tendsto_atTop.2
    intro K
    filter_upwards [hReal.eventually_ge_atTop (2*(K+B))] with q hq
    dsimp only [R]
    linarith only [hq]
  obtain ⟨L,hL,hBound⟩ := eventually_dyson_ascent_phase_le_real_sq x ht E A hSource offset Z hUpper hPhase
  have hQ : Tendsto (fun q : Ioi (0:ℝ) => q.val) atTop atTop := tendsto_Ioi_atTop.mp tendsto_id
  apply tendsto_halfQuartic_large_endpoint_tail_of_polynomial_growth R c
    (fun q => C₀+100*q.val) hR (A:=C₀+1600*L) (B:=32*L) 2 2
  filter_upwards [hBound,hOffset,hR.eventually_ge_atTop 1,
    hReal.eventually_ge_atTop (4*B),hQ.eventually_ge_atTop (2:ℝ)]
    with q hq hc hR1 hFar hq2
  have hR0 : 0 ≤ R q := zero_le_one.trans hR1
  have hX4 : |(Z q).re| ≤ 4*R q := by dsimp only [R];linarith only [hFar]
  have hSq := pow_le_pow_left₀ (abs_nonneg (Z q).re) hX4 2
  have hqR : q.val ≤ 16*L*(R q)^2 := by
    have h := mul_le_mul_of_nonneg_left hSq hL.le
    nlinarith only [hq,h]
  have hOne : 1 ≤ (R q)^2 := one_le_pow₀ hR1
  have hBase := mul_le_mul_of_nonneg_left hOne hC₀
  have hqPos : 0 < q.val := q.property
  refine ⟨by linarith only [hc.1,hq2],by positivity,?_,?_⟩
  · nlinarith only [hBase,hqR]
  · nlinarith only [hc.2,hqR]

end
end AggarwalHuang
