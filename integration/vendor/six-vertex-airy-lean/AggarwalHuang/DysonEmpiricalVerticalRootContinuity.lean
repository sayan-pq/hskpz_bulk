import AggarwalHuang.StieltjesRootThreshold
import AggarwalHuang.DysonSemicircleConvolution

/-!
# Joint source continuity of the empirical Stieltjes vertical root

This includes zero-height edges and merging components. Positive test
heights avoid the singular zero-height expression at source atoms.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

/-- At positive test height the empirical height integral is jointly
continuous in all source points and in the real spectral parameter. -/
theorem continuous_empirical_stieltjesHeightIntegral {m : ℕ}
    {v : ℝ} (hv : 0 < v) :
    Continuous (fun p : (Fin (m+1) → ℝ) × ℝ =>
      stieltjesHeightIntegral (dysonEmpiricalLaw p.1 : Measure ℝ) p.2 v) := by
  simp_rw [stieltjesHeightIntegral_dysonEmpiricalLaw]
  apply Continuous.div_const
  unfold dysonHeightMass
  apply continuous_finsetSum
  intro i _
  have hD : Continuous (fun p : (Fin (m+1) → ℝ) × ℝ => (p.2 - p.1 i)^2 + v^2) := by
    fun_prop
  exact hD.inv₀ fun p => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)).ne'

/-- The empirical vertical root is jointly continuous in the source
configuration and real spectral coordinate, including its zero-height set. -/
theorem continuous_empirical_stieltjesVerticalRoot {m : ℕ}
    {c : ℝ} (hc : 0 < c) :
    Continuous (fun p : (Fin (m+1) → ℝ) × ℝ =>
      stieltjesVerticalRoot (dysonEmpiricalLaw p.1 : Measure ℝ) c p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases haNeg : a < 0
    · exact Filter.Eventually.of_forall fun q => haNeg.trans_le (stieltjesVerticalRoot_nonneg _ _ _)
    · let v := (a+stieltjesVerticalRoot (dysonEmpiricalLaw p.1 : Measure ℝ) c p.2)/2
      have haNon : 0 ≤ a := le_of_not_gt haNeg
      have hav : a < v := by dsimp only [v]; linarith only [ha]
      have hv : 0 < v := haNon.trans_lt hav
      have hvRoot : v < stieltjesVerticalRoot (dysonEmpiricalLaw p.1 : Measure ℝ) c p.2 := by
        dsimp only [v]
        linarith only [ha]
      have hMass := (lt_stieltjesVerticalRoot_iff (dysonEmpiricalLaw_ne_zero p.1) hc hv).mp hvRoot
      have hNear := (continuous_empirical_stieltjesHeightIntegral hv).continuousAt.tendsto.eventually
        (Ioi_mem_nhds hMass)
      filter_upwards [hNear] with q hq
      exact hav.trans ((lt_stieltjesVerticalRoot_iff (dysonEmpiricalLaw_ne_zero q.1) hc hv).mpr hq)
  · intro b hb
    have hbPos : 0 < b := (stieltjesVerticalRoot_nonneg _ _ _).trans_lt hb
    have hMass := (stieltjesVerticalRoot_lt_iff (dysonEmpiricalLaw_ne_zero p.1) hc hbPos).mp hb
    have hNear := (continuous_empirical_stieltjesHeightIntegral hbPos).continuousAt.tendsto.eventually
      (Iio_mem_nhds hMass)
    filter_upwards [hNear] with q hq
    exact (stieltjesVerticalRoot_lt_iff (dysonEmpiricalLaw_ne_zero q.1) hc hbPos).mpr hq

/-- In particular the random-source vertical root is jointly Borel
measurable, so its construction introduces no measurable-selection premise. -/
theorem measurable_empirical_stieltjesVerticalRoot {m : ℕ}
    {c : ℝ} (hc : 0 < c) :
    Measurable (fun p : (Fin (m+1) → ℝ) × ℝ =>
      stieltjesVerticalRoot (dysonEmpiricalLaw p.1 : Measure ℝ) c p.2) :=
  (continuous_empirical_stieltjesVerticalRoot hc).measurable

end
end AggarwalHuang
