import AggarwalHuang.CurvatureTerminalTrace
import AggarwalHuang.CurvatureIterationScales

/-!
# Accumulating the derivative perturbations over the curvature scales
-/

namespace AggarwalHuang

open Set

noncomputable section

theorem curvatureTerminalTrace_adjacent_secondDeriv {F G : ℝ × ℝ → ℝ}
    {k : ℕ} {s E : ℝ}
    (hF : ContDiffAt ℝ 2 F ((curvatureIterationHeight (k+1))⁻¹*s,0))
    (hG : ContDiffAt ℝ 2 G ((curvatureIterationHeight k)⁻¹*s,0))
    (hError : |inverseHeightSecondT F ((curvatureIterationHeight (k+1))⁻¹*s,0)-
        (1/4:ℝ)*inverseHeightSecondT G ((curvatureIterationHeight k)⁻¹*s,0)| ≤ E) :
    |deriv (deriv (curvatureTerminalTrace F (curvatureIterationHeight (k+1)))) s-
        deriv (deriv (curvatureTerminalTrace G (curvatureIterationHeight k))) s| ≤
      4*(curvatureIterationHeight k)⁻¹*E := by
  rw [secondDeriv_curvatureTerminalTrace (curvatureIterationHeight_pos (k+1)).ne' hF,
    secondDeriv_curvatureTerminalTrace (curvatureIterationHeight_pos k).ne' hG]
  have h := mul_le_mul_of_nonneg_left hError
    (inv_nonneg.mpr (curvatureIterationHeight_pos (k+1)).le)
  have hInv : (curvatureIterationHeight (k+1))⁻¹ = 4*(curvatureIterationHeight k)⁻¹ := by
    rw [curvatureIterationHeight_succ,inv_div,div_eq_mul_inv]
  calc
    _ = (curvatureIterationHeight (k+1))⁻¹*
      |inverseHeightSecondT F ((curvatureIterationHeight (k+1))⁻¹*s,0)-
        (1/4:ℝ)*inverseHeightSecondT G ((curvatureIterationHeight k)⁻¹*s,0)| := by
      calc
        _ = |(curvatureIterationHeight (k+1))⁻¹*
          (inverseHeightSecondT F ((curvatureIterationHeight (k+1))⁻¹*s,0)-
            (1/4:ℝ)*inverseHeightSecondT G ((curvatureIterationHeight k)⁻¹*s,0))| := by
          congr 1
          rw [hInv]
          ring
        _ = _ := by rw [abs_mul,abs_of_pos (inv_pos.mpr (curvatureIterationHeight_pos (k+1)))]
    _ ≤ _ := by simpa only [hInv,mul_assoc] using h

theorem curvatureIteration_secondDeriv_accumulation {δ₀ δ : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀One : δ₀ ≤ 1) (C c₀ C₀ : ℝ) (n K : ℕ)
    (f : ℕ → ℝ → ℝ)
    (hBase : ∀ s : ℝ, |s| ≤ curvatureIterationWidth δ₀ 0/3 →
      |deriv (deriv (f 0)) s+Real.sqrt 2| ≤ δ)
    (hStep : ∀ k < K, ∀ s : ℝ, |s| ≤ curvatureIterationWidth δ₀ (k+1)/3 →
      |deriv (deriv (f (k+1))) s-deriv (deriv (f k)) s| ≤
        4*C*(curvatureIterationHeight k)⁻¹*(curvatureIterationError c₀ C₀ δ₀ n k)^(3/4:ℝ)) :
    ∀ s : ℝ, |s| ≤ curvatureIterationWidth δ₀ K/3 →
      |deriv (deriv (f K)) s+Real.sqrt 2| ≤ δ+
        4*C*∑ j ∈ Finset.range K,
          (curvatureIterationHeight j)⁻¹*(curvatureIterationError c₀ C₀ δ₀ n j)^(3/4:ℝ) := by
  intro s hs
  have hWidth (k : ℕ) (hk : k ≤ K) : |s| ≤ curvatureIterationWidth δ₀ k/3 :=
    hs.trans (div_le_div_of_nonneg_right (antitone_curvatureIterationWidth hδ₀ hδ₀One hk)
      (by norm_num : (0:ℝ)≤3))
  have hAll : ∀ k ≤ K, |deriv (deriv (f k)) s+Real.sqrt 2| ≤ δ+
      4*C*∑ j ∈ Finset.range k,
        (curvatureIterationHeight j)⁻¹*(curvatureIterationError c₀ C₀ δ₀ n j)^(3/4:ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using hBase s (hWidth 0 (Nat.zero_le K))
    | succ k ih =>
      intro hk
      have hPrev := ih (Nat.le_of_succ_le hk)
      have hCurrent := hStep k (Nat.lt_of_succ_le hk) s (hWidth (k+1) hk)
      have hTriangle := (abs_add_le (deriv (deriv (f (k+1))) s-deriv (deriv (f k)) s)
        (deriv (deriv (f k)) s+Real.sqrt 2)).trans (add_le_add hCurrent hPrev)
      rw [Finset.sum_range_succ]
      convert hTriangle using 1 <;> ring
  exact hAll K le_rfl

theorem curvatureIteration_secondDeriv_total_bound {δ₀ δ C c₀ C₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀One : δ₀ ≤ 1) (hC : 0 ≤ C) (n K : ℕ) (hK : 1 ≤ K)
    (f : ℕ → ℝ → ℝ)
    (hBase : ∀ s : ℝ, |s| ≤ curvatureIterationWidth δ₀ 0/3 →
      |deriv (deriv (f 0)) s+Real.sqrt 2| ≤ δ)
    (hStep : ∀ k < K, ∀ s : ℝ, |s| ≤ curvatureIterationWidth δ₀ (k+1)/3 →
      |deriv (deriv (f (k+1))) s-deriv (deriv (f k)) s| ≤
        4*C*(curvatureIterationHeight k)⁻¹*(curvatureIterationError c₀ C₀ δ₀ n k)^(3/4:ℝ)) :
    ∀ s : ℝ, |s| ≤ curvatureIterationWidth δ₀ K/3 →
      |deriv (deriv (f K)) s+Real.sqrt 2| ≤
        δ+4*C*curvatureIterationTotalError c₀ C₀ δ₀ n (K-1) := by
  intro s hs
  have h := curvatureIteration_secondDeriv_accumulation hδ₀ hδ₀One C c₀ C₀ n K f hBase hStep s hs
  have hSum : (∑ j ∈ Finset.range K,
      (curvatureIterationHeight j)⁻¹*(curvatureIterationError c₀ C₀ δ₀ n j)^(3/4:ℝ)) ≤
        curvatureIterationTotalError c₀ C₀ δ₀ n (K-1) := by
    unfold curvatureIterationTotalError
    rw [Nat.sub_add_cancel hK]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hδ₀.le _)
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 4*C)) δ)

end

end AggarwalHuang
