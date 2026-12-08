import AggarwalHuang.CurvatureIterationParameterBounds
import AggarwalHuang.CurvaturePaperIterationBounds

/-!
# The curvature iteration bounds in Lemma 17.5
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

structure CurvatureLemma175Bounds (c₀ C₀ δ₀ : ℝ) (n : ℕ) : Prop where
  scale_bounds : CurvatureIterationPaperScaleBounds c₀ C₀ δ₀ n
  total_bounds : ∀ k : ℕ, (k:ℝ) ≤ (Real.log (n:ℝ))^(3/4:ℝ) →
    curvatureIterationError c₀ C₀ δ₀ n k ≤ curvatureIterationTotalError c₀ C₀ δ₀ n k ∧
    curvatureIterationTotalError c₀ C₀ δ₀ n k ≤ Real.sqrt δ₀/2
  parameter_bounds : ∀ k : ℕ, 1 ≤ k → k ≤ curvatureIterationLast δ₀ n →
    |Real.log (curvatureIterationError c₀ C₀ δ₀ n (k-1))|^20 ≤ 4*curvatureIterationAspect δ₀ k/3 ∧
    4*curvatureIterationAspect δ₀ k/3 ≤
      (curvatureIterationError c₀ C₀ δ₀ n (k-1))^(-(1/5000:ℝ))

theorem curvature_iteration_lemma175 {c₀ C₀ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Ioo (0:ℝ) c,
      CurvatureLemma175Bounds c₀ C₀ (curvatureInitialTolerance δ n) n := by
  obtain ⟨c₁,hc₁,hc₁One,hTotal⟩ := exists_curvatureIteration_total_bound hc hC
  obtain ⟨c₂,hc₂,hc₂One,hParameter⟩ := exists_curvatureIteration_parameter_bounds hc hC
  let d := min c₁ (min c₂ (1/4))
  have hd : 0 < d := lt_min hc₁ (lt_min hc₂ (by norm_num))
  let c := min (1/64) ((d/2)^2)
  have hcPos : 0 < c := by
    dsimp only [c]
    exact lt_min (by norm_num : (0:ℝ)<1/64) (sq_pos_of_pos (by positivity : 0 < d/2))
  have hcOne : c < 1 := (min_le_left (1/64:ℝ) ((d/2)^2)).trans_lt (by norm_num : (1/64:ℝ)<1)
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hInv : Tendsto (fun n : ℕ => (Real.log (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hLog
  refine ⟨c,hcPos,hcOne,?_⟩
  filter_upwards [hTotal,hParameter,eventually_curvatureIteration_paper_scales hc hC,
    hInv.eventually_lt_const (by positivity : 0 < d/2)] with n hTotal hParameter hScale hSmall
  intro δ hδ
  let δ₀ := curvatureInitialTolerance δ n
  have hδScale : δ ∈ Ioo (0:ℝ) (1/64) := ⟨hδ.1,hδ.2.trans_le (min_le_left _ _)⟩
  have hRoot : Real.sqrt δ < d/2 := by
    have hBound : δ < (d/2)^2 := hδ.2.trans_le (min_le_right _ _)
    have hSq := Real.sq_sqrt hδ.1.le
    have hNonneg := Real.sqrt_nonneg δ
    nlinarith only [hBound,hSq,hNonneg,hd]
  have hδ₀ : 0 < δ₀ := by
    unfold δ₀ curvatureInitialTolerance
    have hRootPos := Real.sqrt_pos.mpr hδ.1
    exact add_pos_of_pos_of_nonneg hRootPos (inv_nonneg.mpr (Real.log_natCast_nonneg n))
  have hδ₀d : δ₀ < d := by
    dsimp only [δ₀,curvatureInitialTolerance]
    linarith only [hRoot,hSmall]
  have hLow : (Real.log (n:ℝ))⁻¹ ≤ δ₀ := le_add_of_nonneg_left (Real.sqrt_nonneg δ)
  have hIn₁ : δ₀ ∈ Ioo (0:ℝ) c₁ := ⟨hδ₀,hδ₀d.trans_le (min_le_left _ _)⟩
  have hIn₂ : δ₀ ∈ Ioo (0:ℝ) c₂ :=
    ⟨hδ₀,hδ₀d.trans_le ((min_le_right c₁ (min c₂ (1/4))).trans (min_le_left c₂ (1/4)))⟩
  exact ⟨hScale δ hδScale,hTotal δ₀ hIn₁ hLow,hParameter δ₀ hIn₂ hLow⟩

end

end AggarwalHuang
