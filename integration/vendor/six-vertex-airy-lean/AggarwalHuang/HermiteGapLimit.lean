import AggarwalHuang.HermiteGapProbability

/-!
# Actual finite-time gaps converge at the soft edge

The admissibility cutoff disappears at each fixed correlation order.
The common Hadamard majorant still controls all orders at once.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Airy SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

private theorem finiteHermiteRegionIntegral_norm_le {T : Finset ℝ} {A : Set (T × ℝ)}
    (hA : MeasurableSet A) (n k : ℕ)
    (hI : Integrable
      ((Set.univ.pi fun _ : Fin k => A).indicator (rescaledHermiteCorrelationDensity T n k))
      (Measure.pi fun _ : Fin k => finiteTimeIntensity T)) :
    |finiteHermiteRegionIntegral T A n k| ≤
      ∫ z, ‖(Set.univ.pi fun _ : Fin k => A).indicator
        (rescaledHermiteCorrelationDensity T n k) z‖
        ∂Measure.pi fun _ : Fin k => finiteTimeIntensity T := by
  let μ := Measure.pi fun _ : Fin k => finiteTimeIntensity T
  let D := Set.univ.pi (fun _ : Fin k => A)
  have hD : MeasurableSet D := MeasurableSet.univ_pi fun _ => hA
  let f := D.indicator (finiteHermiteCorrelationDensity T n k)
  let g := D.indicator (rescaledHermiteCorrelationDensity T n k)
  have hMeas : Measurable f := (measurable_finiteHermiteCorrelationDensity T n k).indicator hD
  have hDom (z : Fin k → T × ℝ) : ‖f z‖ ≤ ‖g z‖ := by
    by_cases hz : z ∈ D
    · rw [show f z = finiteHermiteCorrelationDensity T n k z from indicator_of_mem hz _,
        show g z = rescaledHermiteCorrelationDensity T n k z from indicator_of_mem hz _]
      unfold finiteHermiteCorrelationDensity
      split
      · exact le_rfl
      · simp
    · have hF : f z = 0 := indicator_of_notMem hz _
      rw [hF,norm_zero]
      exact norm_nonneg _
  have hI' : Integrable f μ := hI.norm.mono' hMeas.aestronglyMeasurable (ae_of_all _ hDom)
  unfold finiteHermiteRegionIntegral
  rw [← integral_indicator hD,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm f).trans (integral_mono_ae hI'.norm hI.norm (ae_of_all _ hDom))

theorem tendsto_finiteHermiteRegionFredholm {T : Finset ℝ} {A : Set (T × ℝ)}
    (hA : MeasurableSet A) {a : ℝ} (hAbove : ∀ z ∈ A, a ≤ z.2) :
    Tendsto (fun n : ℕ => ∑' k : ℕ, (-1:ℝ)^k *
      (finiteHermiteRegionIntegral T A n k/(k.factorial:ℝ))) atTop
      (𝓝 (∑' k : ℕ, (-1:ℝ)^k * (regionCorrelationIntegral T A k/(k.factorial:ℝ)))) := by
  obtain ⟨hPt,B,hB,hMaj⟩ := rescaledHermiteRegionIntegral_L1_limit hA hAbove
  apply tendsto_tsum_of_dominated_convergence (summable_fredholmMajorant hB)
  · intro k
    have hLim : Tendsto (fun n : ℕ => finiteHermiteRegionIntegral T A n k) atTop
        (𝓝 (regionCorrelationIntegral T A k)) := by
      apply (hPt k).congr'
      filter_upwards [eventually_ge_atTop k] with n hk
      simp [finiteHermiteRegionIntegral,rescaledHermiteRegionIntegral,finiteHermiteCorrelationDensity_eq_of_le T hk]
    exact (hLim.div_const _).const_mul _
  · filter_upwards [hMaj] with n hn k
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_div,Real.norm_eq_abs,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right
      ((finiteHermiteRegionIntegral_norm_le hA n k (hn k).1).trans (hn k).2) (Nat.cast_nonneg _)

/-- The gap probabilities of the actual soft-edge observations tend
to the extended Airy Fredholm series, without using an Airy law. -/
theorem tendsto_softEdgeGapProbability {T : Finset ℝ} {m : ℕ}
    (e : Fin (m+1) ≃ T) (ht : StrictMono (fun i => (e i).val))
    {A : Set (T × ℝ)} (hA : MeasurableSet A) {a : ℝ} (hAbove : ∀ z ∈ A, a ≤ z.2) :
    Tendsto (fun n : ℕ => ((hermitianBridgeFamilyMeasure n) (softEdgeGapEvent n e A)).toReal) atTop
      (𝓝 (∑' k : ℕ, (-1:ℝ)^k * (regionCorrelationIntegral T A k/(k.factorial:ℝ)))) := by
  apply (tendsto_finiteHermiteRegionFredholm hA hAbove).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (softEdgeGapProbability_eq_fredholm hn e ht hA).symm

end

end AggarwalHuang
