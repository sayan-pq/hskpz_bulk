module

public import HalfSpaceKPZ.Polymer.BrownianRatioBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The moving bound-phase scales in the stationary comparison -/

public section

open Filter Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem log_one_add_le_two_sqrt {b : ℝ} (hb : 0 ≤ b) : log (1+b) ≤ 2*sqrt b := by
  have h₁ : 1+b ≤ (1+sqrt b)^2 := by
    nlinarith [sq_sqrt hb,sqrt_nonneg b]
  have hlog : log (1+sqrt b) ≤ sqrt b := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1+sqrt b by positivity)
  calc
    _ ≤ log ((1+sqrt b)^2) := log_le_log (by positivity) h₁
    _ = 2*log (1+sqrt b) := by rw [log_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog zero_le_two

/-- Under the moving bound-phase hypotheses, the variance scale diverges
and dominates both logarithmic window terms and the inverse drift. -/
theorem movingBoundPhaseRatioScales (b t x : ℕ → ℝ) {η : ℝ} (hη : 0 < η)
    (ht : Tendsto t atTop atTop)
    (hb : ∀ᶠ N in atTop, 0 < b N)
    (hbt : Tendsto (fun N ↦ b N*(t N)^(1/3:ℝ)) atTop atTop)
    (hx : ∀ᶠ N in atTop, η*(b N*t N) ≤ b N*t N-x N) :
    let d (N : ℕ) := sqrt (b N*t N-x N)
    Tendsto d atTop atTop ∧ Tendsto (fun N ↦ b N*d N) atTop atTop ∧
      Tendsto (fun N ↦ log (stationaryRatioWindow (b N))/d N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ log (2/b N)/d N) atTop (𝓝 0) := by
  intro d
  let r (N : ℕ) := (t N)^(1/3:ℝ)
  have hr : Tendsto r atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp ht
  have hd0 : ∀ᶠ N in atTop, 0 < b N*t N-x N := by
    filter_upwards [hb,ht.eventually_gt_atTop 0,hx] with N hbn htn hn
    exact (mul_pos hη (mul_pos hbn htn)).trans_le hn
  have hdR : ∀ᶠ N in atTop, sqrt η*r N ≤ d N := by
    filter_upwards [hb,ht.eventually_gt_atTop 0,hbt.eventually_ge_atTop 1,hx,hd0]
      with N hbn htn hbr hgap hdn
    have hr₀ : 0 < r N := rpow_pos_of_pos htn _
    have hr3 : (r N)^3 = t N := by
      unfold r
      rw [← rpow_mul_natCast htn.le]
      norm_num
    apply (sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) hr₀.le) (sqrt_nonneg _)).mp
    change (sqrt η*r N)^2 ≤ (sqrt (b N*t N-x N))^2
    rw [mul_pow,sq_sqrt hη.le,sq_sqrt hdn.le]
    calc
      _ = 1*(η*(r N)^2) := (one_mul _).symm
      _ ≤ (b N*r N)*(η*(r N)^2) := mul_le_mul_of_nonneg_right hbr (by positivity)
      _ = η*(b N*t N) := by rw [← hr3]; ring
      _ ≤ _ := hgap
  have hd : Tendsto d atTop atTop := tendsto_atTop_mono' _ hdR (hr.const_mul_atTop (sqrt_pos.2 hη))
  have hbd : Tendsto (fun N ↦ b N*d N) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hbt.const_mul_atTop (sqrt_pos.2 hη))
    filter_upwards [hb,hdR] with N hbn hdn
    change sqrt η*(b N*r N) ≤ b N*d N
    simpa only [mul_left_comm (b N)] using mul_le_mul_of_nonneg_left hdn hbn.le
  have hdpos := hd.eventually_gt_atTop 0
  have hsB : Tendsto (fun N ↦ sqrt (b N)/d N) atTop (𝓝 0) := by
    have hs := (tendsto_sqrt_atTop.comp ht).const_mul_atTop (sqrt_pos.2 hη)
    have hh := hs.const_div_atTop 1
    refine squeeze_zero' (Eventually.of_forall fun N ↦ div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ?_ hh
    filter_upwards [hb,ht.eventually_gt_atTop 0,hx,hdpos] with N hbn htn hgap hdn
    change sqrt (b N)/d N ≤ 1/(sqrt η*sqrt (t N))
    apply (div_le_div_iff₀ hdn (mul_pos (sqrt_pos.2 hη) (sqrt_pos.2 htn))).mpr
    rw [one_mul]
    calc
      _ = sqrt (η*(b N*t N)) := by rw [sqrt_mul hη.le,sqrt_mul hbn.le]; ring
      _ ≤ _ := sqrt_le_sqrt hgap
  have hLt : Tendsto (fun N ↦ log (t N)/d N) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).tendsto_div_nhds_zero).comp ht
    have hh : Tendsto (fun N ↦ log (t N)/(sqrt η*r N)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,zero_div,div_div,mul_comm (sqrt η),r] using h.div_const (sqrt η)
    refine squeeze_zero' ?_ ?_ hh
    · filter_upwards [ht.eventually_ge_atTop 1,hdpos] with N htn hdn
      exact div_nonneg (log_nonneg htn) hdn.le
    · filter_upwards [ht.eventually_ge_atTop 1,hdR] with N htn hdn
      exact div_le_div_of_nonneg_left (log_nonneg htn)
        (mul_pos (sqrt_pos.2 hη) (rpow_pos_of_pos (by linarith : 0 < t N) _)) hdn
  have hLb : Tendsto (fun N ↦ log (1+b N)/d N) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero,mul_div_assoc] using hsB.const_mul 2)
    · filter_upwards [hb,hdpos] with N hbn hdn
      exact div_nonneg (log_nonneg (by linarith)) hdn.le
    · filter_upwards [hb,hdpos] with N hbn hdn
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (log_one_add_le_two_sqrt hbn.le) hdn.le
  refine ⟨hd,hbd,?_ ,?_⟩
  · have hLn : Tendsto (fun N ↦ -(log (1+b N)/d N)) atTop (𝓝 0) := by simpa only [neg_zero] using hLb.neg
    refine hLn.congr' ?_
    filter_upwards [hb] with N hbn
    simp only [stationaryRatioWindow,one_div,log_inv,neg_div]
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hsum := ((hd.const_div_atTop (log 2)).add (hsB.const_mul 2)).add (hLt.const_mul (1/3))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa only [mul_zero,zero_add] using hsum)
    filter_upwards [hb,ht.eventually_ge_atTop 1,hbt.eventually_ge_atTop 1,hdpos] with N hbn htn hbr hdn
    rw [norm_div,Real.norm_of_nonneg hdn.le,Real.norm_eq_abs]
    have hlog : |log (b N)| ≤ 2*sqrt (b N)+(1/3)*log (t N) := by
      by_cases h : 1 ≤ b N
      · rw [abs_of_nonneg (log_nonneg h)]
        have hh := (log_le_log hbn (show b N ≤ 1+b N by linarith)).trans (log_one_add_le_two_sqrt hbn.le)
        linarith [log_nonneg htn]
      · rw [abs_of_nonpos (log_nonpos hbn.le (le_of_not_ge h))]
        have hh : 0 ≤ log (b N*r N) := log_nonneg hbr
        rw [log_mul hbn.ne' (rpow_pos_of_pos (by linarith : 0 < t N) (1/3:ℝ)).ne',
          show log (r N) = (1/3)*log (t N) by unfold r; rw [log_rpow (by linarith : 0 < t N)]] at hh
        linarith [sqrt_nonneg (b N)]
    have habs : |log (2/b N)| ≤ log 2+ (2*sqrt (b N)+(1/3)*log (t N)) := by
      rw [log_div two_ne_zero hbn.ne']
      have h := abs_sub (log 2) (log (b N))
      rw [abs_of_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 2))] at h
      exact h.trans (add_le_add_right hlog _)
    have hdiv := div_le_div_of_nonneg_right habs hdn.le
    rw [add_div,add_div,mul_div_assoc,mul_div_assoc] at hdiv
    change _ ≤ log 2/d N+2*(sqrt (b N)/d N)+(1/3)*(log (t N)/d N)
    linarith

end HalfSpaceKPZ.Polymer
