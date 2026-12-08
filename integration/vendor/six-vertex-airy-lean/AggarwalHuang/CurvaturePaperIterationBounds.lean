import AggarwalHuang.CurvatureIterationFinalError

/-!
# The complete second group of scale bounds in Lemma 17.5
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

def curvatureInitialTolerance (δ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt δ+(Real.log (n:ℝ))⁻¹

structure CurvatureIterationPaperScaleBounds (c₀ C₀ δ₀ : ℝ) (n : ℕ) : Prop where
  last_pos : 1 ≤ curvatureIterationLast δ₀ n
  index_lower : (Real.log (n:ℝ))^(1/3:ℝ) ≤ (curvatureIterationLast δ₀ n:ℝ)
  index_upper : (curvatureIterationLast δ₀ n:ℝ) ≤ Real.sqrt (Real.log (n:ℝ))
  aspect_lower : Real.exp ((Real.log (n:ℝ))^(1/6:ℝ)) ≤
    curvatureIterationAspect δ₀ (curvatureIterationLast δ₀ n)
  aspect_upper : curvatureIterationAspect δ₀ (curvatureIterationLast δ₀ n) ≤
    Real.exp (Real.sqrt (Real.log (n:ℝ)))
  rank_lower : (n:ℝ)^(-(1/25000:ℝ)) ≤
    (curvatureIterationRank n (curvatureIterationLast δ₀ n):ℝ)/(n:ℝ)
  error_lower : curvatureIterationBoundaryError c₀ C₀ δ₀ (curvatureIterationLast δ₀ n-1) ≤
    curvatureIterationError c₀ C₀ δ₀ n (curvatureIterationLast δ₀ n-1)
  error_upper : curvatureIterationError c₀ C₀ δ₀ n (curvatureIterationLast δ₀ n-1) ≤
    2*(n:ℝ)^(-(13/15:ℝ))

theorem eventually_curvatureInitialTolerance_bounds :
    ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Ioo (0:ℝ) (1/64),
      (Real.log (n:ℝ))⁻¹ ≤ curvatureInitialTolerance δ n ∧
      curvatureInitialTolerance δ n ≤ 1/4 := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hLog.eventually_ge_atTop 8] with n hn
  intro δ hδ
  have hInv : (Real.log (n:ℝ))⁻¹ ≤ 1/8 := by
    simpa only [Function.comp_def, one_div] using inv_anti₀ (by norm_num : (0:ℝ)<8) hn
  have hRoot : Real.sqrt δ ≤ 1/8 := by
    have hSq := Real.sq_sqrt hδ.1.le
    have hNonneg := Real.sqrt_nonneg δ
    nlinarith only [hSq,hNonneg,hδ.2]
  exact ⟨le_add_of_nonneg_left (Real.sqrt_nonneg δ),by
    dsimp only [curvatureInitialTolerance]
    linarith only [hInv,hRoot]⟩

theorem eventually_curvatureIteration_paper_scales {c₀ C₀ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀) :
    ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Ioo (0:ℝ) (1/64),
      CurvatureIterationPaperScaleBounds c₀ C₀ (curvatureInitialTolerance δ n) n := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_curvatureInitialTolerance_bounds,
    eventually_curvatureIteration_width_lower,eventually_curvatureIterationLast_lower,
    eventually_curvatureIterationLast_rank_lower,eventually_curvatureIterationLast_aspect_bounds,
    eventually_curvatureIterationLast_error hc hC,hLog.eventually_ge_atTop 1]
    with n hInit hWidth hLast hRank hAspect hError hLog₁
  intro δ hδ
  let δ₀ := curvatureInitialTolerance δ n
  have hBounds := hInit δ hδ
  have hδPos : 0 < δ₀ := (inv_pos.mpr (zero_lt_one.trans_le hLog₁)).trans_le hBounds.1
  have hδOne : δ₀ ≤ 1 := hBounds.2.trans (by norm_num)
  have hStart := hWidth hBounds.1 hδOne 0 (by
    simpa only [Function.comp_def, Nat.cast_zero] using mul_nonneg (by norm_num : (0:ℝ)≤2)
      (Real.rpow_nonneg (zero_le_one.trans hLog₁) (1/3:ℝ)))
  have hLow := hLast hBounds.1 hδOne
  have hAspectBounds := hAspect hBounds.1 hBounds.2
  have hErrorBounds := hError hBounds.1 hBounds.2
  refine ⟨?_,hLow,curvatureIterationLast_le_sqrt_log hδPos hδOne hStart,
    hAspectBounds.1,hAspectBounds.2,hRank hδPos hδOne hStart,hErrorBounds.1,hErrorBounds.2⟩
  have hOne := (Real.one_le_rpow hLog₁ (by norm_num : (0:ℝ)≤1/3)).trans hLow
  exact_mod_cast hOne

end

end AggarwalHuang
