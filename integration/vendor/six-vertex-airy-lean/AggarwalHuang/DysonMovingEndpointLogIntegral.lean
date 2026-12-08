import AggarwalHuang.DysonAscentMovingEndpointTail
import AggarwalHuang.ReflectedRemoteLogCoreConvergence
import AggarwalHuang.MovingCoreTailIntegral

/-! # Joining core convergence and source-controlled tails for a moving endpoint -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

theorem dyson_moving_endpoint_log_integral_tendsto_zero {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E A : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ))
    (ε : ℝ) (hε : 0 < ε) (H V : ℝ → ℂ) (hH : IntegrableOn H (Ioi ε) volume)
    (hV : Measurable V) (B : ℝ)
    (hVBound : ∀ᵐ r ∂volume.restrict (Ioi ε),‖V r‖ ≤ B+r)
    (hNonreal : ∀ᵐ r ∂volume.restrict (Ioi ε),(V r).im ≠ 0)
    (C₀ M : ℝ) (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M)
    (hHPoint : ∀ᵐ r ∂volume.restrict (Ioi ε),‖H r‖ ≤ M*halfExponentialQuarticPoleWeight r)
    (c : Ioi (0:ℝ) → ℝ)
    (hOffset : ∀ᶠ q in atTop,q.val/2 ≤ c q ∧ c q ≤ 2*q.val)
    (hLog : ∀ᶠ q in atTop,∀ᵐ r ∂volume.restrict (Ioi ε),
      ‖Complex.log (V r-Z q)‖+‖Complex.log (V r-conj (Z q))‖ ≤
        4*(C₀+100*q.val+11*r+|Real.log (|r-c q|)|)) :
    (∀ᶠ q in atTop,IntegrableOn
      (fun r => H r*(Complex.log (V r-Z q)-Complex.log (V r-conj (Z q)))) (Ioi ε) volume) ∧
    Tendsto (fun q => ∫ r in Ioi ε,
      ‖H r*(Complex.log (V r-Z q)-Complex.log (V r-conj (Z q)))‖) atTop (𝓝 0) ∧
    Tendsto (fun q => ∫ r in Ioi ε,
      H r*(Complex.log (V r-Z q)-Complex.log (V r-conj (Z q)))) atTop (𝓝 0) := by
  let μ := volume.restrict (Ioi ε)
  let R := fun q : Ioi (0:ℝ) => |(Z q).re|/2-B
  let K := fun q : Ioi (0:ℝ) => fun r =>
    H r*(Complex.log (V r-Z q)-Complex.log (V r-conj (Z q)))
  let F := fun q : Ioi (0:ℝ) => fun r => halfExponentialQuarticPoleWeight r*
    (C₀+100*q.val+11*r+|Real.log (|r-c q|)|)
  let g := fun q : Ioi (0:ℝ) => (Ioi (R q)).indicator (fun r => (4*M)*F q r)
  have hReal := tendsto_abs_re_shifted_ascent_atTop x ht E offset Z hUpper hPhase
  have hHeight := tendsto_shifted_dyson_ascent_height_zero x ht E offset Z hUpper hPhase
  obtain ⟨hCoreI,hCoreMass,_⟩ := reflected_remote_log_core_l1_tendsto_zero H V hH hV B hVBound hNonreal Z hReal hHeight
  obtain ⟨hFI,hFMass⟩ := dyson_ascent_moving_endpoint_log_tail_tendsto_zero x ht E A hSource offset Z hUpper hPhase B C₀ hC₀ c hOffset
  have hR : Tendsto R atTop atTop := by
    apply tendsto_atTop.2
    intro L
    filter_upwards [hReal.eventually_ge_atTop (2*(L+B))] with q hq
    dsimp only [R]
    linarith only [hq]
  have hgI : ∀ᶠ q in atTop,Integrable (g q) μ := by
    filter_upwards [hFI] with q hq
    have h : Integrable (g q) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (hq.const_mul (4*M))
    exact h.integrableOn
  have hgMass : Tendsto (fun q => ∫ r,g q r ∂μ) atTop (𝓝 0) := by
    have h := hFMass.const_mul (4*M)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [hR.eventually_ge_atTop ε] with q hq
    dsimp only [g,μ]
    rw [integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (show Ioi (R q) ⊆ Ioi ε from fun r hr => hq.trans_lt hr),
      integral_const_mul]
  have hKM : ∀ᶠ q in atTop,AEStronglyMeasurable (K q) μ := Eventually.of_forall fun q => by
    have hL : Measurable (fun r => Complex.log (V r-Z q)-Complex.log (V r-conj (Z q))) :=
      (Complex.measurable_log.comp (hV.sub measurable_const)).sub
        (Complex.measurable_log.comp (hV.sub measurable_const))
    exact hH.aestronglyMeasurable.mul hL.aestronglyMeasurable
  have hTailBound : ∀ᶠ q in atTop,∀ᵐ r ∂μ,‖(Ioi (R q)).indicator (K q) r‖ ≤ g q r := by
    filter_upwards [hLog] with q hq
    filter_upwards [hq,hHPoint,ae_restrict_mem measurableSet_Ioi] with r hL hHP hr
    by_cases hTail : r ∈ Ioi (R q)
    · dsimp only [g]
      rw [Set.indicator_of_mem hTail,Set.indicator_of_mem hTail]
      have hr0 : 0 ≤ r := (hε.trans hr).le
      have hDiff := (norm_sub_le (Complex.log (V r-Z q)) (Complex.log (V r-conj (Z q)))).trans hL
      have h := mul_le_mul hHP hDiff (norm_nonneg _)
        (mul_nonneg hM (halfExponentialQuarticPoleWeight_nonneg hr0))
      change ‖H r*(Complex.log (V r-Z q)-Complex.log (V r-conj (Z q)))‖ ≤ _
      rw [norm_mul]
      exact h.trans_eq (by dsimp only [F];ring)
    · dsimp only [g]
      rw [Set.indicator_of_notMem hTail,Set.indicator_of_notMem hTail,norm_zero]
  exact moving_core_tail_integral_tendsto_zero K R g hKM hCoreI hCoreMass hgI hTailBound hgMass

end
end AggarwalHuang
