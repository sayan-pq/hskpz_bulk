import AggarwalHuang.DysonCountWeakContinuity
import AggarwalHuang.DysonConvolutionTailContinuity
import AggarwalHuang.SmallSupportDysonLogVariance

/-!
# Passing actual count estimates to repeated Dyson sources

Strict-source count variance and mean-versus-free-convolution bounds
pass through genuine source limits.  In particular the proved uniform
small-source variance estimate also holds for closed sources.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped Topology

noncomputable section

theorem closedDysonCountVariance_le_of_strictSourceLimit {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : 0 < t) (X : ℕ → strictChamber n) (x : closedChamber n)
    (hX : Tendsto (fun j => (X j).val) atTop (𝓝 x.val)) (s V : ℝ)
    (hBound : ∀ᶠ j in atTop,deformedDysonCountVariance t (X j).val s ≤ V) :
    closedDysonCountVariance t x s ≤ V := by
  let Y (j : ℕ) : closedChamber n := ⟨(X j).val,(X j).property.monotone⟩
  have hY : Tendsto Y atTop (𝓝 x) := tendsto_subtype_rng.mpr hX
  apply le_of_tendsto (tendsto_closedDysonCountVariance ht Y hY s)
  filter_upwards [hBound] with j hj
  simpa only [Y,closedDysonCountVariance_strict hn ht] using hj

theorem closedDysonCountVariance_le_of_strictApprox {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : 0 < t) (x : closedChamber n) (s V : ℝ)
    (hBound : ∀ᶠ j in atTop,
      deformedDysonCountVariance t (strictBridgeEndpointApprox x j).val s ≤ V) :
    closedDysonCountVariance t x s ≤ V :=
  closedDysonCountVariance_le_of_strictSourceLimit hn ht (strictBridgeEndpointApprox x) x
    (tendsto_strictBridgeEndpointApprox x) s V hBound

theorem abs_closedDysonCountMean_sub_convolutionTail_le_of_strictSourceLimit
    {m : ℕ} {t M τ : ℝ} (ht : 0 < t) (hM : 0 < M) (hτ : 0 < τ)
    (X : ℕ → strictChamber (m+1)) (x : closedChamber (m+1))
    (hX : Tendsto (fun j => (X j).val) atTop (𝓝 x.val)) (s k E : ℝ)
    (hBound : ∀ᶠ j in atTop,
      |deformedDysonCountMean t (X j).val s-k*
        (semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw (X j).val : Measure ℝ))
          (smul_dysonEmpiricalLaw_ne_zero (X j).val hM) hτ).real (Ici s)| ≤ E) :
    |closedDysonCountMean t x s-k*
      (semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero x.val hM) hτ).real (Ici s)| ≤ E := by
  let Y (j : ℕ) : closedChamber (m+1) := ⟨(X j).val,(X j).property.monotone⟩
  have hY : Tendsto Y atTop (𝓝 x) := tendsto_subtype_rng.mpr hX
  have hMean := tendsto_closedDysonCountMean ht Y hY s
  have hTail := tendsto_empiricalConvolution_tail hM hτ (fun j => (X j).val) hX s
  apply le_of_tendsto ((hMean.sub (hTail.const_mul k)).abs)
  filter_upwards [hBound] with j hj
  simpa only [Y,closedDysonCountMean_strict (by omega : 1 ≤ m+1) ht] using hj

theorem abs_closedDysonCountMean_sub_convolutionTail_le_of_strictApprox
    {m : ℕ} {t M τ : ℝ} (ht : 0 < t) (hM : 0 < M) (hτ : 0 < τ)
    (x : closedChamber (m+1)) (s k E : ℝ)
    (hBound : ∀ᶠ j in atTop,
      |deformedDysonCountMean t (strictBridgeEndpointApprox x j).val s-k*
        (semicircleFreeConvolutionMeasure
          (M.toNNReal • (dysonEmpiricalLaw (strictBridgeEndpointApprox x j).val : Measure ℝ))
          (smul_dysonEmpiricalLaw_ne_zero (strictBridgeEndpointApprox x j).val hM) hτ).real (Ici s)| ≤ E) :
    |closedDysonCountMean t x s-k*
      (semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero x.val hM) hτ).real (Ici s)| ≤ E :=
  abs_closedDysonCountMean_sub_convolutionTail_le_of_strictSourceLimit ht hM hτ
    (strictBridgeEndpointApprox x) x (tendsto_strictBridgeEndpointApprox x) s k E hBound

theorem abs_closedDysonCountMean_sub_convolutionOpenTail_le_of_strictApprox
    {m : ℕ} {t M τ : ℝ} (ht : 0 < t) (hM : 0 < M) (hτ : 0 < τ)
    (x : closedChamber (m+1)) (s k E : ℝ)
    (hBound : ∀ᶠ j in atTop,
      |deformedDysonCountMean t (strictBridgeEndpointApprox x j).val s-k*
        (semicircleFreeConvolutionMeasure
          (M.toNNReal • (dysonEmpiricalLaw (strictBridgeEndpointApprox x j).val : Measure ℝ))
          (smul_dysonEmpiricalLaw_ne_zero (strictBridgeEndpointApprox x j).val hM) hτ).real (Ioi s)| ≤ E) :
    |closedDysonCountMean t x s-k*
      (semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero x.val hM) hτ).real (Ioi s)| ≤ E := by
  simp_rw [semicircleFreeConvolutionMeasure_real_Ioi_eq_Ici] at hBound ⊢
  exact abs_closedDysonCountMean_sub_convolutionTail_le_of_strictApprox ht hM hτ x s k E hBound

theorem eventually_smallSupport_strictBridgeEndpointApprox {n : ℕ} (x : closedChamber n)
    (hx : ∀ i,|x.val i| ≤ (1/200:ℝ)) :
    ∀ᶠ j in atTop,∀ i,|(strictBridgeEndpointApprox x j).val i| ≤ (1/100:ℝ) := by
  apply eventually_all.mpr
  intro i
  have hCoord := (tendsto_pi_nhds.mp (tendsto_strictBridgeEndpointApprox x)) i
  have hAbs := (continuous_abs.tendsto (x.val i)).comp hCoord
  have hMargin : |x.val i| < (1/100:ℝ) := by linarith only [hx i]
  exact (hAbs.eventually (Iio_mem_nhds hMargin)).mono fun _ hj => hj.le

/-- The full actual count variance bound remains valid for repeated
starting coordinates.  The smaller support radius leaves room for
strict approximations inside the proved analytic support radius. -/
theorem exists_smallSupport_closedDysonCountVariance_logSquare_bound :
    ∃ (K : ℕ) (C : ℝ),2 ≤ K ∧ 0 < C ∧ ∀ (m : ℕ),K ≤ m+1 →
      ∀ x : closedChamber (m+1),(∀ i,|x.val i| ≤ (1/200:ℝ)) →
      ∀ s : ℝ,closedDysonCountVariance (criticalCount m)⁻¹ x s ≤ C*(Real.log (criticalCount m))^2 := by
  obtain ⟨K,C,hK,hC,hBound⟩ := exists_smallSupport_dysonCountVariance_logSquare_bound
  refine ⟨K,C,hK,hC,?_⟩
  intro m hm x hx s
  apply closedDysonCountVariance_le_of_strictApprox (hK.trans hm)
    (inv_pos.mpr (criticalCount_pos m)) x s (C*(Real.log (criticalCount m))^2)
  filter_upwards [eventually_smallSupport_strictBridgeEndpointApprox x hx] with j hj
  exact hBound m hm (strictBridgeEndpointApprox x j).property hj s

end
end AggarwalHuang
