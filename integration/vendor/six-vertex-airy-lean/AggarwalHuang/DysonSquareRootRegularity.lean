import AggarwalHuang.DysonSquareRootMeasure
import Mathlib.MeasureTheory.Measure.Support

/-!
# The support and edge regularity in Assumption 4.26
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped ENNReal Interval Topology

noncomputable section

private theorem squareRootEdgeSurvival_strict {x y : ℝ}
    (hx : -dysonSquareRootCutoff ≤ x) (hy : y ≤ 0) (hxy : x < y) :
    squareRootEdgeSurvival y < squareRootEdgeSurvival x := by
  have hy0 : 0 ≤ -y / dysonSquareRootCutoff :=
    div_nonneg (neg_nonneg.mpr hy) dysonSquareRootCutoff_pos.le
  have hdiv := div_lt_div_of_pos_right (neg_lt_neg hxy) dysonSquareRootCutoff_pos
  have hx1 : -x / dysonSquareRootCutoff ≤ 1 :=
    (div_le_iff₀ dysonSquareRootCutoff_pos).mpr (by linarith)
  simp only [squareRootEdgeSurvival, max_eq_right hy0, max_eq_right (hy0.trans hdiv.le),
    min_eq_right hx1, min_eq_right (hdiv.le.trans hx1)]
  exact Real.rpow_lt_rpow hy0 hdiv (by norm_num)

theorem squareRootEdgeMeasure_support :
    squareRootEdgeMeasure.support = Icc (-dysonSquareRootCutoff) 0 := by
  have hfull : squareRootEdgeMeasure (Icc (-dysonSquareRootCutoff) 0) = 1 := by
    rw [squareRootEdgeMeasure_Icc (neg_nonpos.mpr dysonSquareRootCutoff_pos.le)]
    simp [squareRootEdgeSurvival, dysonSquareRootCutoff_pos.ne']
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_Icc
    rw [mem_ae_iff, prob_compl_eq_one_sub measurableSet_Icc, hfull, tsub_self]
  · have hInterior : Ioo (-dysonSquareRootCutoff) 0 ⊆ squareRootEdgeMeasure.support := by
      intro x hx
      apply (Metric.nhds_basis_ball.mem_measureSupport).mpr
      intro ε hε
      let d := min (ε/2) (-x/2)
      have hd : 0 < d := lt_min (by positivity) (by linarith [hx.2])
      have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
      have hd0 : x+d ≤ 0 := by linarith [min_le_right (ε/2) (-x/2), hx.2]
      have hsub : Icc x (x+d) ⊆ Metric.ball x ε := by
        intro y hy
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
        linarith [hy.2]
      exact (by
        rw [squareRootEdgeMeasure_Icc (by linarith : x ≤ x+d), ENNReal.ofReal_pos]
        exact sub_pos.mpr (squareRootEdgeSurvival_strict hx.1.le hd0 (by linarith)) :
        0 < squareRootEdgeMeasure (Icc x (x+d))).trans_le (measure_mono hsub)
    rw [← closure_Ioo (neg_lt_zero.mpr dysonSquareRootCutoff_pos).ne]
    exact closure_minimal hInterior Measure.isClosed_support

/-- The regularized reciprocal second moment in (4.17). -/
def squareRootEdgeRegularizedMoment (s ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (((s-y)^2+ε^2)⁻¹) ∂squareRootEdgeMeasure

private theorem depthMeasure_interval_lower {a ε : ℝ} (hε : 0 < ε)
    (ha : ε/2 ≤ a) (hC : a+ε/2 ≤ dysonSquareRootCutoff) :
    ENNReal.ofReal (dysonSquareRootPrefactor*Real.sqrt (ε/2)*(ε/2)) ≤
      squareRootDepthMeasure (Ioc a (a+ε/2)) := by
  rw [squareRootDepthMeasure, withDensity_apply _ measurableSet_Ioc,
    ENNReal.ofReal_mul (mul_nonneg dysonSquareRootPrefactor_pos.le (Real.sqrt_nonneg _))]
  have hpt : ∀ᵐ y ∂(volume.restrict (Ioc a (a+ε/2))),
      ENNReal.ofReal (dysonSquareRootPrefactor*Real.sqrt (ε/2)) ≤
        ENNReal.ofReal (squareRootDepthDensity y) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := a+ε/2))]
      with y hy
    have hy' : y ∈ Ioc (0:ℝ) dysonSquareRootCutoff :=
      ⟨(by linarith : 0 < a).trans hy.1, hy.2.trans hC⟩
    rw [squareRootDepthDensity, indicator_of_mem hy']
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (ha.trans hy.1.le)) dysonSquareRootPrefactor_pos.le)
  have h := lintegral_mono_ae hpt
  rwa [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, add_sub_cancel_left] at h

private theorem regularizedMoment_lower {s ε : ℝ} (hε : 0 < ε)
    (hεC : ε ≤ dysonSquareRootCutoff) (hs : s ∈ Icc (-dysonSquareRootCutoff) 0) :
    ENNReal.ofReal (dysonSquareRootPrefactor/8 / Real.sqrt (ε/2)) ≤
      squareRootEdgeRegularizedMoment s ε := by
  let a := max (ε/2) (min (-s) (dysonSquareRootCutoff-ε/2))
  have ha : ε/2 ≤ a := le_max_left _ _
  have hC : a+ε/2 ≤ dysonSquareRootCutoff := by
    exact (le_sub_iff_add_le).mp (max_le (by linarith) (min_le_right _ _))
  have hL : -s-ε/2 ≤ a := by
    refine (le_min (by linarith) (by linarith [hs.1])).trans (le_max_right _ _)
  have hR : a ≤ -s+ε/2 := by
    apply max_le (by linarith [hs.2])
    exact (min_le_left _ _).trans (by linarith)
  let K := (2*ε^2)⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  unfold squareRootEdgeRegularizedMoment squareRootEdgeMeasure
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  have hpt (y : ℝ) : (Ioc a (a+ε/2)).indicator (fun _ => ENNReal.ofReal K) y ≤
      ENNReal.ofReal (((s - -y)^2+ε^2)⁻¹) := by
    by_cases hy : y ∈ Ioc a (a+ε/2)
    · rw [indicator_of_mem hy]
      apply ENNReal.ofReal_le_ofReal
      apply inv_anti₀ (by positivity : 0 < (s - -y)^2+ε^2)
      have hy1 : -ε ≤ s - -y := by linarith [hy.1]
      have hy2 : s - -y ≤ ε := by linarith [hy.2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (sub_nonneg.mpr hy1)]
    · rw [indicator_of_notMem hy]
      exact zero_le
  have hI := lintegral_mono (μ := squareRootDepthMeasure) hpt
  rw [lintegral_indicator measurableSet_Ioc, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at hI
  refine le_trans ?_ (le_trans (mul_le_mul_right (depthMeasure_interval_lower hε ha hC) _) hI)
  rw [← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  have hS := Real.sq_sqrt (by positivity : 0 ≤ ε/2)
  have hSpos : 0 < Real.sqrt (ε/2) := Real.sqrt_pos.2 (by positivity)
  dsimp only [K]
  rw [div_le_iff₀ hSpos]
  calc
    dysonSquareRootPrefactor / 8 =
        (2*ε^2)⁻¹ * (dysonSquareRootPrefactor * (ε/2)*(ε/2)) := by
      field_simp [hε.ne']
      ring
    _ = ((2*ε^2)⁻¹ * (dysonSquareRootPrefactor*Real.sqrt (ε/2)*(ε/2))) *
        Real.sqrt (ε/2) := by
      calc
        _ = (2*ε^2)⁻¹ * (dysonSquareRootPrefactor * (Real.sqrt (ε/2))^2*(ε/2)) := by rw [hS]
        _ = _ := by ring
    _ ≤ _ := le_rfl

/-- The divergence holds uniformly on the entire support. -/
theorem squareRootEdge_regularizedMoment_uniform :
    ∀ q : ℝ≥0∞, q < ⊤ → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ s ∈ squareRootEdgeMeasure.support, q ≤ squareRootEdgeRegularizedMoment s ε := by
  intro q hq
  have hδ : 0 < (dysonSquareRootPrefactor/(8*(q.toReal+1)))^2 := by
    exact sq_pos_of_pos (div_pos dysonSquareRootPrefactor_pos (by positivity))
  let d := min dysonSquareRootCutoff ((dysonSquareRootPrefactor/(8*(q.toReal+1)))^2)
  have hd : 0 < d := lt_min dysonSquareRootCutoff_pos hδ
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)]
    with ε he he' s hs
  have hε : 0 < ε := he
  have heD : ε < d := he'
  have heC : ε ≤ dysonSquareRootCutoff := heD.le.trans (min_le_left _ _)
  rw [squareRootEdgeMeasure_support] at hs
  refine le_trans ?_ (regularizedMoment_lower hε heC hs)
  rw [← ENNReal.ofReal_toReal hq.ne]
  apply ENNReal.ofReal_le_ofReal
  have hQ : 0 < 8*(q.toReal+1) := by positivity
  have hP : 0 < dysonSquareRootPrefactor/(8*(q.toReal+1)) :=
    div_pos dysonSquareRootPrefactor_pos hQ
  have hS : Real.sqrt (ε/2) ≤ dysonSquareRootPrefactor/(8*(q.toReal+1)) := by
    refine Real.sqrt_le_iff.mpr ⟨hP.le, ?_⟩
    linarith [heD.le.trans (min_le_right dysonSquareRootCutoff ((dysonSquareRootPrefactor/(8*(q.toReal+1)))^2))]
  have hSpos : 0 < Real.sqrt (ε/2) := Real.sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ hSpos]
  have hB := (le_div_iff₀ hQ).mp hS
  nlinarith [ENNReal.toReal_nonneg (a := q)]

/-- Assumption (4.17) with the limit evaluated at every support point. -/
theorem tendsto_squareRootEdgeRegularizedMoment {s : ℝ}
    (hs : s ∈ squareRootEdgeMeasure.support) :
    Tendsto (squareRootEdgeRegularizedMoment s) (𝓝[>] (0 : ℝ)) (𝓝 ⊤) := by
  apply ENNReal.tendsto_nhds_top
  intro n
  have h := squareRootEdge_regularizedMoment_uniform (↑(n+1) : ℝ≥0∞) (by simp)
  filter_upwards [h] with ε he
  exact (by exact_mod_cast Nat.lt_succ_self n : (↑n : ℝ≥0∞) < ↑(n+1)).trans_le (he s hs)

end

end AggarwalHuang
