import AggarwalHuang.CurveDoublePoleLogCrossratio
import Mathlib.Topology.Algebra.Order.Field

/-! # The reflected real log ratio vanishes at a separated real endpoint -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section

theorem abs_norm_sub_conj_sub_norm_sub_le (w z : ℂ) :
    |‖w-conj z‖-‖w-z‖| ≤ 2*|z.im| := by
  have h := abs_norm_sub_norm_le (w-conj z) (w-z)
  rw [show (w-conj z)-(w-z) = ((2*z.im:ℝ):ℂ)*I by
    apply Complex.ext
    · simp
    · simp; ring] at h
  simpa only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using h

theorem tendsto_curveLogDistanceRatio_zero_of_height_zero_of_separated
    {α : Type*} {F : Filter α} (W Z : α → ℂ) {d : ℝ} (hd : 0 < d)
    (hHeight : Tendsto (fun q => (Z q).im) F (𝓝 0))
    (hGap : ∀ᶠ q in F, d ≤ ‖W q-Z q‖) :
    Tendsto (fun q => curveLogDistanceRatio (W q) (Z q)) F (𝓝 0) := by
  let R (q : α) := ‖W q-conj (Z q)‖/‖W q-Z q‖
  have hBound : ∀ᶠ q in F, |R q-1| ≤ 2*|(Z q).im|/d := by
    filter_upwards [hGap] with q hq
    have hN : 0 < ‖W q-Z q‖ := hd.trans_le hq
    calc
      _ = |(‖W q-conj (Z q)‖-‖W q-Z q‖)/‖W q-Z q‖| := by
        dsimp only [R]
        congr 1
        field_simp
      _ = |‖W q-conj (Z q)‖-‖W q-Z q‖|/‖W q-Z q‖ := by
        rw [abs_div,abs_of_pos hN]
      _ ≤ (2*|(Z q).im|)/‖W q-Z q‖ :=
        div_le_div_of_nonneg_right (abs_norm_sub_conj_sub_norm_sub_le (W q) (Z q)) hN.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hd hq
  have hUpper : Tendsto (fun q => 2*|(Z q).im|/d) F (𝓝 0) := by
    simpa only [abs_zero,mul_zero,zero_div] using (hHeight.abs.const_mul 2).div_const d
  have hAbs : Tendsto (fun q => |R q-1|) F (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hBound hUpper
  have hR : Tendsto R F (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hAbs)
  have hLog : Tendsto (fun q => -Real.log (R q)) F (𝓝 0) := by
    simpa only [Real.log_one,neg_zero] using
      ((Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hR).neg
  apply hLog.congr'
  filter_upwards [hGap,hR.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with q hq hRPos
  have hN : ‖W q-Z q‖ ≠ 0 := (hd.trans_le hq).ne'
  have hD : ‖W q-conj (Z q)‖ ≠ 0 := by
    intro hZero
    change 0 < ‖W q-conj (Z q)‖/‖W q-Z q‖ at hRPos
    rw [hZero,zero_div] at hRPos
    exact lt_irrefl _ hRPos
  dsimp only [curveLogDistanceRatio,R]
  rw [Real.log_div hD hN]
  ring

theorem tendsto_curveLogDistanceRatio_zero_of_height_zero_of_norm_atTop
    {α : Type*} {F : Filter α} (W Z : α → ℂ)
    (hHeight : Tendsto (fun q => (Z q).im) F (𝓝 0))
    (hGap : Tendsto (fun q => ‖W q-Z q‖) F atTop) :
    Tendsto (fun q => curveLogDistanceRatio (W q) (Z q)) F (𝓝 0) :=
  tendsto_curveLogDistanceRatio_zero_of_height_zero_of_separated W Z (by norm_num : (0:ℝ) < 1)
    hHeight (hGap.eventually_ge_atTop 1)

end
end AggarwalHuang
