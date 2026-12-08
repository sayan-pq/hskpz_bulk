import AggarwalHuang.SmallSupportDysonExpandedOuterVariance

/-!
# Scalar scale and logarithm budgets for the small-source variance

The microscopic contour scale and all integration logarithms are
controlled by the same particle-count logarithm.  No source-dependent
constants enter these estimates.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem smallSupport_variance_microscopic_scales {N : ℝ} (hN : 0 < N) :
    let ε := N^(-(1/3:ℝ))
    let δ := 30*N^(-(2/3:ℝ))
    N*ε^3=1 ∧ 60*ε^2=2*δ ∧ 0 < δ := by
  intro ε δ
  have hCube : ε^3=N⁻¹ := by
    dsimp only [ε]
    rw [← Real.rpow_natCast,← Real.rpow_mul hN.le]
    norm_num [Real.rpow_neg_one]
  have hSquare : ε^2=N^(-(2/3:ℝ)) := by
    dsimp only [ε]
    rw [← Real.rpow_natCast,← Real.rpow_mul hN.le]
    norm_num
  exact ⟨by rw [hCube,mul_inv_cancel₀ hN.ne'],by dsimp only [δ]; rw [hSquare]; ring,
    (microscopic_edgeCutoff_rpow hN).1⟩

theorem smallSupport_variance_log_count_lower {N : ℝ} (hN : 2 ≤ N) :
    (1/2:ℝ) ≤ Real.log N := by
  have hTwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have hMono := Real.log_le_log (by norm_num : (0:ℝ) < 2) hN
  norm_num at hTwo
  exact hTwo.trans hMono

theorem smallSupport_variance_logSquare_lower {N : ℝ} (hN : 2 ≤ N) :
    (1/4:ℝ) ≤ (Real.log N)^2 := by
  have hLog := smallSupport_variance_log_count_lower hN
  nlinarith only [hLog]

/-- The local kernel budget is uniform over every window of width at
most one, including both the edge and the bulk sectors. -/
theorem smallSupport_variance_window_log_le_logSquare {N w : ℝ} (hN : 2 ≤ N)
    (hw : 0 ≤ w) (hwUpper : w ≤ 1) :
    0 ≤ Real.log (1+N*w) ∧ Real.log (1+N*w) ≤ 4*(Real.log N)^2 := by
  have hNP : 0 < N := by linarith only [hN]
  have hProduct := mul_nonneg hNP.le hw
  have hArg : 1 ≤ 1+N*w := by linarith only [hProduct]
  have hNW : N*w ≤ N := by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hwUpper hNP.le
  have hArgUpper : 1+N*w ≤ N^2 := by nlinarith only [hN,hNW]
  have hLog := Real.log_le_log (zero_lt_one.trans_le hArg) hArgUpper
  rw [Real.log_pow] at hLog
  have hLower := smallSupport_variance_log_count_lower hN
  refine ⟨Real.log_nonneg hArg,?_⟩
  norm_num at hLog
  nlinarith only [hLog,hLower,sq_nonneg (Real.log N-1/2)]

theorem smallSupport_variance_local_log_le_logSquare {N d : ℝ} (hN : 2 ≤ N)
    (hd : 0 ≤ d) (hdUpper : d ≤ 1) :
    0 ≤ Real.log (1+N*d/2) ∧ Real.log (1+N*d/2) ≤ 4*(Real.log N)^2 := by
  have hNP : 0 < N := by linarith only [hN]
  have hArg : 1 ≤ 1+N*d/2 := by
    have hProduct := mul_nonneg hNP.le hd
    linarith only [hProduct]
  have hArgUpper : 1+N*d/2 ≤ N := by nlinarith only [hN,hdUpper,hd]
  have hLog := Real.log_le_log (zero_lt_one.trans_le hArg) hArgUpper
  have hLower := smallSupport_variance_log_count_lower hN
  refine ⟨Real.log_nonneg hArg,hLog.trans ?_⟩
  nlinarith only [hLower,sq_nonneg (Real.log N-1/2)]

theorem smallSupport_variance_cutoff_log_bounds {N d D : ℝ} (hN : 2 ≤ N)
    (hδd : 30*N^(-(2/3:ℝ)) ≤ d/2) (hDepth : 2*d ≤ D) (hD : D ≤ 1) :
    let δ := 30*N^(-(2/3:ℝ))
    (0 ≤ Real.log (d/δ) ∧ Real.log (d/δ) ≤ Real.log N) ∧
    (0 ≤ Real.log (D/d) ∧ Real.log (D/d) ≤ Real.log N) ∧
    (0 ≤ Real.log (1+N*d/2) ∧ Real.log (1+N*d/2) ≤ 4*(Real.log N)^2) := by
  intro δ
  have hNP : 0 < N := by linarith only [hN]
  have hδ : 0 < δ := (microscopic_edgeCutoff_rpow hNP).1
  have hd : 0 < d := by change δ ≤ d/2 at hδd; linarith only [hδd,hδ]
  have hDP : 0 < D := by linarith only [hDepth,hd]
  have hδd' : δ ≤ d := by change δ ≤ d/2 at hδd; linarith only [hδd,hd]
  have hdUpper : d ≤ 1 := by linarith only [hDepth,hD]
  have hLogCut := log_microscopic_edgeCutoff_le (by linarith only [hN] : 1 ≤ N)
  change Real.log (6/δ) ≤ Real.log N at hLogCut
  have hdRatio : 1 ≤ d/δ := (le_div_iff₀ hδ).mpr (by simpa using hδd')
  have hDRatio : 1 ≤ D/d := (le_div_iff₀ hd).mpr (by nlinarith only [hDepth,hd])
  have hdRatioUpper : d/δ ≤ 6/δ := div_le_div_of_nonneg_right (by linarith only [hdUpper]) hδ.le
  have hDRatioUpper : D/d ≤ 6/δ := by
    apply (div_le_div_iff₀ hd hδ).mpr
    have hMul := mul_le_mul_of_nonneg_right hD hδ.le
    nlinarith only [hMul,hδd',hd]
  exact ⟨⟨Real.log_nonneg hdRatio,
      (Real.log_le_log (zero_lt_one.trans_le hdRatio) hdRatioUpper).trans hLogCut⟩,
    ⟨Real.log_nonneg hDRatio,
      (Real.log_le_log (zero_lt_one.trans_le hDRatio) hDRatioUpper).trans hLogCut⟩,
    smallSupport_variance_local_log_le_logSquare hN hd.le hdUpper⟩

theorem smallSupport_variance_full_cutoff_log_bounds {N : ℝ} (hN : 2 ≤ N)
    (hδ : 30*N^(-(2/3:ℝ)) ≤ 1) :
    0 ≤ Real.log (6/(30*N^(-(2/3:ℝ)))) ∧
      Real.log (6/(30*N^(-(2/3:ℝ)))) ≤ Real.log N := by
  have hNP : 0 < N := by linarith only [hN]
  have hδP := (microscopic_edgeCutoff_rpow hNP).1
  refine ⟨Real.log_nonneg ((le_div_iff₀ hδP).mpr ?_),
    log_microscopic_edgeCutoff_le (by linarith only [hN])⟩
  linarith only [hδ]

theorem smallSupport_variance_log_product_le_logSquare {N d D : ℝ} (hN : 2 ≤ N)
    (hδd : 30*N^(-(2/3:ℝ)) ≤ d/2) (hDepth : 2*d ≤ D) (hD : D ≤ 1) :
    0 ≤ Real.log (d/(30*N^(-(2/3:ℝ))))*Real.log (D/d) ∧
      Real.log (d/(30*N^(-(2/3:ℝ))))*Real.log (D/d) ≤ (Real.log N)^2 := by
  obtain ⟨hFirst,hSecond,_⟩ := smallSupport_variance_cutoff_log_bounds hN hδd hDepth hD
  refine ⟨mul_nonneg hFirst.1 hSecond.1,?_⟩
  simpa only [pow_two] using mul_le_mul hFirst.2 hSecond.2 hSecond.1
    (Real.log_nonneg (by linarith only [hN] : 1 ≤ N))

theorem smallSupport_variance_bulk_log_le_logSquare {N η d : ℝ} (hN : 2 ≤ N)
    (hη : 0 < η) (hηUpper : η < 1) (hd : 0 ≤ d) (hdUpper : d ≤ η/3840) :
    0 ≤ Real.log (1+N*d/2) ∧ Real.log (1+N*d/2) ≤ 4*(Real.log N)^2 := by
  have hBulk : η/3840 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith only [hηUpper]⟩
  exact smallSupport_variance_local_log_le_logSquare hN hd (hdUpper.trans hBulk.2)

/-- A fixed bulk sector and the doubled microscopic contour band are
simultaneously valid after a source-independent particle cutoff. -/
theorem exists_smallSupport_variance_scale_cutoff {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ n : ℕ,K ≤ n →
      30*(n:ℝ)^(-(2/3:ℝ)) ≤ η/2 ∧ 60*(n:ℝ)^(-(2/3:ℝ)) < 1/768 := by
  have hLim : Tendsto (fun n : ℕ => 30*(n:ℝ)^(-(2/3:ℝ))) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero,Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).comp
        tendsto_natCast_atTop_atTop).const_mul 30)
  have hEvent := (hLim.eventually (gt_mem_nhds (by linarith only [hη] : (0:ℝ) < η/2))).and
    eventually_expanded_microscopic_edgeCutoff_small
  obtain ⟨K,hK⟩ := eventually_atTop.mp hEvent
  refine ⟨max K 2,le_max_right _ _,?_⟩
  intro n hn
  have h := hK n ((le_max_left _ _).trans hn)
  exact ⟨h.1.le,h.2.2⟩

end
end AggarwalHuang
