import AggarwalHuang.CurvatureIterationTotalSplit
import AggarwalHuang.CurvatureIterationNoiseBudget

/-!
# The cumulative error bound in Lemma 17.5
-/

namespace AggarwalHuang

open Filter Finset Set
open scoped Topology

noncomputable section

theorem curvature_smallTolerance_budget {δ₀ : ℝ} (hδ : 0 < δ₀) (hSmall : δ₀ ≤ 1/256) :
    δ₀^(3/4:ℝ)+δ₀/3 ≤ (3/8:ℝ)*Real.sqrt δ₀ := by
  have hQuarter : δ₀^(1/4:ℝ) ≤ 1/4 := by
    calc
      _ ≤ (1/256:ℝ)^(1/4:ℝ) := Real.rpow_le_rpow hδ.le hSmall (by norm_num)
      _ = ((1/4:ℝ)^4)^(1/4:ℝ) := by norm_num
      _ = 1/4 := by rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤1/4)]; norm_num
  have hFirst : δ₀^(3/4:ℝ) ≤ Real.sqrt δ₀/4 := by
    rw [show (3/4:ℝ)=1/2+1/4 by norm_num,Real.rpow_add hδ,← Real.sqrt_eq_rpow]
    have h := mul_le_mul_of_nonneg_left hQuarter (Real.sqrt_nonneg δ₀)
    linarith only [h]
  have hSq := Real.sq_sqrt hδ.le
  have hRoot₀ := Real.sqrt_nonneg δ₀
  have hRoot : Real.sqrt δ₀ ≤ 1/16 := by nlinarith only [hSq,hRoot₀,hSmall]
  have hProduct := mul_nonneg hRoot₀ (sub_nonneg.mpr hRoot)
  nlinarith only [hFirst,hProduct,hSq]

theorem curvatureIterationError_le_total {c₀ C₀ δ₀ : ℝ} (hC : 0 < C₀) (hδ : 0 ≤ δ₀)
    (n k : ℕ) (hTotal : curvatureIterationTotalError c₀ C₀ δ₀ n k ≤ 1) :
    curvatureIterationError c₀ C₀ δ₀ n k ≤ curvatureIterationTotalError c₀ C₀ δ₀ n k := by
  have hE : 0 < curvatureIterationError c₀ C₀ δ₀ n k := by
    unfold curvatureIterationError curvatureIterationBoundaryError
    exact add_pos_of_pos_of_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hω := curvatureIterationHeight_pos k
  have hω₁ : curvatureIterationHeight k ≤ 1 := (curvatureIterationHeight_le_quarter k).trans (by norm_num)
  have hInv : 1 ≤ (curvatureIterationHeight k)⁻¹ := by
    simpa only [inv_one] using inv_anti₀ hω hω₁
  have hTerm : (curvatureIterationError c₀ C₀ δ₀ n k)^(3/4:ℝ) ≤
      (curvatureIterationHeight k)⁻¹*(curvatureIterationError c₀ C₀ δ₀ n k)^(3/4:ℝ) :=
    le_mul_of_one_le_left (Real.rpow_nonneg hE.le _) hInv
  have hSum : (curvatureIterationHeight k)⁻¹*(curvatureIterationError c₀ C₀ δ₀ n k)^(3/4:ℝ) ≤
      ∑ j ∈ range (k+1), (curvatureIterationHeight j)⁻¹*(curvatureIterationError c₀ C₀ δ₀ n j)^(3/4:ℝ) :=
    single_le_sum (fun j _ => mul_nonneg (inv_nonneg.mpr (curvatureIterationHeight_pos j).le)
      (Real.rpow_nonneg (by unfold curvatureIterationError curvatureIterationBoundaryError; positivity) _))
      (mem_range.mpr (Nat.lt_succ_self k))
  have hPower : (curvatureIterationError c₀ C₀ δ₀ n k)^(3/4:ℝ) ≤
      curvatureIterationTotalError c₀ C₀ δ₀ n k :=
    (hTerm.trans hSum).trans (le_add_of_nonneg_left (Real.rpow_nonneg hδ _))
  have hOne : curvatureIterationError c₀ C₀ δ₀ n k ≤ 1 := by
    have h := (Real.rpow_le_one_iff_of_pos hE).mp (hPower.trans hTotal)
    rcases h with h | h
    · norm_num at h
    · exact h.1
  exact (Real.self_le_rpow_of_le_one hE.le hOne (by norm_num : (3/4:ℝ)≤1)).trans hPower

theorem exists_curvatureIteration_total_bound {c₀ C₀ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ δ₀ ∈ Ioo (0:ℝ) c, (Real.log (n:ℝ))⁻¹ ≤ δ₀ →
      ∀ k : ℕ, (k:ℝ) ≤ (Real.log (n:ℝ))^(3/4:ℝ) →
        curvatureIterationError c₀ C₀ δ₀ n k ≤ curvatureIterationTotalError c₀ C₀ δ₀ n k ∧
        curvatureIterationTotalError c₀ C₀ δ₀ n k ≤ Real.sqrt δ₀/2 := by
  obtain ⟨c₁,hc₁,hc₁One,hBoundary⟩ := exists_curvatureBoundary_geometric_bound hc hC
  let c := min c₁ (1/256)
  have hcPos : 0 < c := lt_min hc₁ (by norm_num)
  have hcOne : c < 1 := (min_le_left _ _).trans_lt hc₁One
  refine ⟨c,hcPos,hcOne,?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_curvatureIterationNoise_budget,hLog.eventually_gt_atTop 0]
    with n hNoise hLog₀
  intro δ₀ hδ hLow k hk
  have hSmall : δ₀ ≤ 1/256 := hδ.2.le.trans (min_le_right _ _)
  have hBoundary' := hBoundary δ₀ ⟨hδ.1,hδ.2.trans_le (min_le_left _ _)⟩
  have hSplit := curvatureIterationTotalError_split hC.le hδ.1.le n k (fun j _ => hBoundary' j)
  have hLowRoot : (Real.log (n:ℝ))^(-(1/2:ℝ)) ≤ Real.sqrt δ₀ := by
    have h := Real.rpow_le_rpow (inv_nonneg.mpr hLog₀.le) hLow (by norm_num : (0:ℝ)≤1/2)
    rw [Real.inv_rpow hLog₀.le,← Real.rpow_neg hLog₀.le,← Real.sqrt_eq_rpow] at h
    exact h
  have hError : curvatureIterationTotalError c₀ C₀ δ₀ n k ≤ Real.sqrt δ₀/2 := by
    have hTolerance := curvature_smallTolerance_budget hδ.1 hSmall
    have hNoise' := hNoise k hk
    linarith only [hSplit,hTolerance,hNoise',hLowRoot]
  have hRoot : Real.sqrt δ₀ ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith only [hSmall]
  exact ⟨curvatureIterationError_le_total hC hδ.1.le n k
    (hError.trans (by linarith only [hRoot])),hError⟩

end

end AggarwalHuang
