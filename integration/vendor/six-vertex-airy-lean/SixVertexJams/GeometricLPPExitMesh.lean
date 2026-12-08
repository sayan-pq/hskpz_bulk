import SixVertexJams.GeometricLPPExitScores

/-!
# Selecting lattice exits at fixed rescaled observation times
-/

namespace SixVertexJams.GeometricLPP

open Set Filter
open scoped ENNReal Topology

noncomputable section

theorem tendsto_geometricEdgeHorizontal_succ {q : ℝ} (hq : 0 < q) (h₁ : q < 1) :
    Tendsto (fun n : ℕ => geometricEdgeHorizontal q (n+1)) atTop atTop := by
  have hN : Tendsto (fun n : ℕ => (n+1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun n : ℕ => (n+1 : ℝ) ^ (2/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (2/3 : ℝ))).comp hN
  simpa only [geometricEdgeHorizontal, Nat.cast_add, Nat.cast_one] using
    hPow.const_mul_atTop (mul_pos (by norm_num) (geometricHorizontalScale_pos hq h₁))

theorem tendsto_geometricEdgeHorizontal_div_size (q : ℝ) :
    Tendsto (fun n : ℕ => geometricEdgeHorizontal q (n+1) / (n+1 : ℝ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n+1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hR := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/3 : ℝ))).comp hN
  have h := hR.const_mul (2 * geometricHorizontalScale q)
  rw [mul_zero] at h
  apply h.congr
  intro n
  have hn : 0 < (n+1 : ℝ) := by positivity
  simp only [Function.comp_apply, geometricEdgeHorizontal, Nat.cast_add, Nat.cast_one]
  rw [show -(1/3 : ℝ) = 2/3 - 1 by norm_num, Real.rpow_sub hn, Real.rpow_one]
  ring

def meshExitAt (q : ℝ) (n : ℕ) (t : ℝ) : AxisEntrance n n :=
  let j : Fin (n+1) := ⟨min n ⌊|t| * geometricEdgeHorizontal q (n+1)⌋₊,
    Nat.lt_succ_of_le (min_le_left _ _)⟩
  if t < 0 then Sum.inl j else Sum.inr j

/-- On every fixed compact scale the closest mesh exit is eventually
available, with the usual lattice rounding error. -/
theorem eventually_meshExitAt_error {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (t : ℝ) :
    ∀ᶠ n in atTop, |exitTime q n (meshExitAt q n t) - t| ≤
      1 / geometricEdgeHorizontal q (n+1) := by
  let H (n : ℕ) := geometricEdgeHorizontal q (n+1)
  have h := (tendsto_geometricEdgeHorizontal_div_size q).const_mul |t|
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num), eventually_ge_atTop 1]
      with n hn hN
  have hH : 0 < H n := geometricEdgeHorizontal_pos hq h₁ (Nat.succ_pos n)
  change |t| * (H n / (n+1 : ℝ)) < 1/2 at hn
  have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hN
  have hX : |t| * H n ≤ n := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (n+1 : ℝ))] at hn
    linarith
  let u : ℝ := |t| * H n
  have hu : 0 ≤ u := mul_nonneg (abs_nonneg _) hH.le
  have hF : ⌊u⌋₊ ≤ n := by exact_mod_cast (Nat.floor_le hu).trans hX
  have hA : 0 ≤ (⌊u⌋₊ : ℝ) + 1 - u := sub_nonneg.mpr (Nat.lt_floor_add_one u).le
  have hB : (⌊u⌋₊ : ℝ) + 1 - u ≤ 1 := by linarith only [Nat.floor_le hu]
  have hErr : abs (((⌊u⌋₊ : ℝ) + 1) / H n - |t|) ≤ 1 / H n := by
    rw [div_sub' hH.ne', abs_div, abs_of_pos hH]
    rw [mul_comm (H n) |t|]
    change |(⌊u⌋₊ : ℝ) + 1 - u| / H n ≤ _
    rw [abs_of_nonneg hA]
    exact div_le_div_of_nonneg_right hB hH.le
  unfold meshExitAt
  split_ifs with ht
  · change |(-(↑(min n ⌊u⌋₊) + 1)) / H n - t| ≤ _
    rw [min_eq_right hF]
    have he : (-(↑⌊u⌋₊ + 1)) / H n - t = -(((⌊u⌋₊ : ℝ) + 1) / H n - |t|) := by
      rw [abs_of_neg ht, neg_div]
      ring
    rwa [he, abs_neg]
  · change |((↑(min n ⌊u⌋₊) + 1)) / H n - t| ≤ _
    rw [min_eq_right hF]
    simpa only [abs_of_nonneg (le_of_not_gt ht)] using hErr

theorem tendsto_exitTime_meshExitAt {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (t : ℝ) :
    Tendsto (fun n => exitTime q n (meshExitAt q n t)) atTop (𝓝 t) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hUpper : Tendsto (fun n : ℕ => 1 / geometricEdgeHorizontal q (n+1)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp (tendsto_geometricEdgeHorizontal_succ hq h₁)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using eventually_meshExitAt_error hq h₁ t) hUpper

end

end SixVertexJams.GeometricLPP
