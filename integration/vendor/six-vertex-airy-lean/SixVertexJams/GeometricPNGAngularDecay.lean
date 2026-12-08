import SixVertexJams.GeometricPNGContourScaling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Angular decay along geometric PNG contours -/

namespace SixVertexJams.GeometricLPP

open Filter
open scoped Topology

noncomputable section

def pngAngularRate (b : ℝ) : ℝ := 2 * b / (1 - b)^2

def pngAngularLog (b θ : ℝ) : ℝ :=
  Real.log (1 + pngAngularRate b * (1 - Real.cos θ)) / 2

private theorem pngAngularRate_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ pngAngularRate b :=
  div_nonneg (by positivity) (sq_nonneg _)

private theorem pngAngularRate_sub_ge {p m : ℝ} (hm : 0 ≤ m) (hmp : m ≤ p) (hp : p < 1) :
    2 * (p - m) ≤ pngAngularRate p - pngAngularRate m := by
  have hm' : 0 < 1 - m := by linarith
  have hp' : 0 < 1 - p := by linarith
  have hDen : (1 - p)^2 ≤ (1 - m)^2 :=
    pow_le_pow_left₀ hp'.le (by linarith) _
  have h₁ : 2 * p / (1 - m)^2 ≤ 2 * p / (1 - p)^2 :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (hm.trans hmp)) (pow_pos hp' _) hDen
  have h₂ : 2 * (p - m) ≤ 2 * (p - m) / (1 - m)^2 := by
    apply (le_div_iff₀ (pow_pos hm' _)).mpr
    exact mul_le_of_le_one_right (by linarith) (by
      have h := pow_le_pow_left₀ hm'.le (by linarith : 1 - m ≤ 1) 2
      simpa only [one_pow] using h)
  rw [pngAngularRate, pngAngularRate]
  linarith [show 2 * (p - m) / (1 - m)^2 = 2 * p / (1 - m)^2 - 2 * m / (1 - m)^2 by ring]

private theorem pngAngularRate_mono {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c < 1) :
    pngAngularRate b ≤ pngAngularRate c := by
  linarith [pngAngularRate_sub_ge hb hbc hc]

theorem pngAngularLog_nonneg {b : ℝ} (hb : 0 ≤ b) (θ : ℝ) : 0 ≤ pngAngularLog b θ := by
  unfold pngAngularLog
  exact div_nonneg (Real.log_nonneg (by
    linarith [mul_nonneg (pngAngularRate_nonneg hb) (sub_nonneg.mpr (Real.cos_le_one θ))])) (by norm_num)

theorem pngAngularLog_le {b : ℝ} (hb : 0 ≤ b) (θ : ℝ) :
    pngAngularLog b θ ≤ pngAngularRate b * (1 - Real.cos θ) / 2 := by
  have hp : 0 < 1 + pngAngularRate b * (1 - Real.cos θ) := by
    linarith [mul_nonneg (pngAngularRate_nonneg hb) (sub_nonneg.mpr (Real.cos_le_one θ))]
  unfold pngAngularLog
  linarith [Real.log_le_sub_one_of_pos hp]

theorem pngAngularLog_sub_ge {m p b : ℝ} (hm : 0 ≤ m) (hmp : m ≤ p) (hpb : p ≤ b)
    (hb : b < 1) (θ : ℝ) :
    (p - m) / (1 + 2 * pngAngularRate b) * (1 - Real.cos θ) ≤
      pngAngularLog p θ - pngAngularLog m θ := by
  let d := 1 - Real.cos θ
  let X := 1 + pngAngularRate p * d
  let Y := 1 + pngAngularRate m * d
  let C := 1 + 2 * pngAngularRate b
  have hd : 0 ≤ d := sub_nonneg.mpr (Real.cos_le_one θ)
  have hd' : d ≤ 2 := by dsimp only [d]; linarith [Real.neg_one_le_cos θ]
  have hX : 0 < X := by
    dsimp only [X]
    linarith [mul_nonneg (pngAngularRate_nonneg (hm.trans hmp)) hd]
  have hY : 0 < Y := by
    dsimp only [Y]
    linarith [mul_nonneg (pngAngularRate_nonneg hm) hd]
  have hXC : X ≤ C := by
    dsimp only [X, C]
    linarith [mul_le_mul (pngAngularRate_mono (hm.trans hmp) hpb hb) hd' hd
      (pngAngularRate_nonneg (hm.trans (hmp.trans hpb)))]
  have hLower : 2 * (p - m) * d ≤ X - Y := by
    dsimp only [X, Y]
    linarith [mul_le_mul_of_nonneg_right (pngAngularRate_sub_ge hm hmp (hpb.trans_lt hb)) hd]
  have hRatio : 2 * (p - m) * d / C ≤ (X - Y) / X := by
    calc
      _ ≤ 2 * (p - m) * d / X :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hmp)) hd) hX hXC
      _ ≤ _ := div_le_div_of_nonneg_right hLower hX.le
  have hLog := Real.one_sub_inv_le_log_of_pos (div_pos hX hY)
  have hLog' : (X - Y) / X ≤ Real.log X - Real.log Y := by
    calc
      _ = 1 - Y / X := by rw [sub_div, div_self hX.ne']
      _ ≤ _ := by rwa [inv_div, Real.log_div hX.ne' hY.ne'] at hLog
  change (p - m) / C * d ≤ Real.log X / 2 - Real.log Y / 2
  have hI := hRatio.trans hLog'
  rw [show 2 * (p - m) * d / C = 2 * ((p - m) / C * d) by ring] at hI
  linarith

private theorem png_circle_norm_sq (b θ : ℝ) :
    ‖1 - (b : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (1 - b)^2 + 2 * b * (1 - Real.cos θ) := by
  rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.add_re, Complex.one_im, Complex.sub_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add,
    sub_zero, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_im]
  calc
    _ = 1 - 2*b*Real.cos θ + b^2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

theorem pngLog_re_circle {a η : ℝ} (ha : 0 < a) (hb : a * Real.exp η < 1) (θ : ℝ) :
    (pngLog a ((η : ℂ) + (θ : ℂ) * Complex.I)).re =
      Real.log (1 - a * Real.exp η) + pngAngularLog (a * Real.exp η) θ := by
  let b := a * Real.exp η
  have hp : 0 < b := mul_pos ha (Real.exp_pos _)
  have hp' : 0 < 1 - b := sub_pos.mpr hb
  have hE : (a : ℂ) * Complex.exp ((η : ℂ) + (θ : ℂ) * Complex.I) =
      (b : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_mul]
    ring
  let v := ‖1 - (b : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
  have hv : 0 < v := by
    have hSq := png_circle_norm_sq b θ
    have hm := mul_nonneg (show 0 ≤ 2 * b by positivity) (sub_nonneg.mpr (Real.cos_le_one θ))
    have hsp := pow_pos hp' 2
    have hnn : 0 ≤ v := norm_nonneg _
    change v^2 = _ at hSq
    nlinarith only [hSq, hm, hsp, hnn]
  have hDiv : v^2 / (1 - b)^2 = 1 + pngAngularRate b * (1 - Real.cos θ) := by
    rw [show v^2 = _ from png_circle_norm_sq b θ, pngAngularRate]
    field_simp [hp'.ne']
  have h := congrArg Real.log hDiv
  rw [Real.log_div (pow_ne_zero _ hv.ne') (pow_ne_zero _ hp'.ne'), Real.log_pow, Real.log_pow] at h
  rw [pngLog, hE, Complex.log_re]
  change Real.log v = Real.log (1 - b) + pngAngularLog b θ
  unfold pngAngularLog
  push_cast at h
  linarith

private theorem pngAngularLog_neg (b θ : ℝ) : pngAngularLog b (-θ) = pngAngularLog b θ := by
  simp only [pngAngularLog, Real.cos_neg]

private theorem pngLog_re_radial {a η : ℝ} (ha : 0 < a) (hb : a * Real.exp η < 1) :
    (pngLog a (η : ℂ)).re = Real.log (1 - a * Real.exp η) := by
  simpa [pngAngularLog] using pngLog_re_circle ha hb 0

theorem pngPhase_re_sub_radial {a η n u x : ℝ} (ha : 0 < a)
    (hp : a * Real.exp η < 1) (hm : a * Real.exp (-η) < 1) (θ : ℝ) :
    (pngPhase a n u x ((η : ℂ) + (θ : ℂ) * Complex.I)).re - (pngPhase a n u x (η : ℂ)).re =
      -n * (pngAngularLog (a * Real.exp η) θ - pngAngularLog (a * Real.exp (-η)) θ) +
      u * (pngAngularLog (a * Real.exp η) θ + pngAngularLog (a * Real.exp (-η)) θ) := by
  have he : -((η : ℂ) + (θ : ℂ) * Complex.I) =
      ((-η : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hneg : -(η : ℂ) = ((-η : ℝ) : ℂ) := Complex.ofReal_neg η |>.symm
  unfold pngPhase pngOddPhase pngEvenPhase
  rw [he, hneg]
  simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, zero_mul, mul_zero, sub_zero, add_zero]
  rw [pngLog_re_circle ha hp, pngLog_re_circle ha hm, pngLog_re_radial ha hp, pngLog_re_radial ha hm,
    pngAngularLog_neg]
  ring

/-- Uniform control of the angular part of the normalized contour wave.
The signed time displacement appears only through its absolute value. -/
theorem pngPhase_re_sub_radial_le {a b η n u x : ℝ} (ha : 0 < a) (hb : b < 1)
    (hη : 0 ≤ η) (hpb : a * Real.exp η ≤ b) (hn : 0 ≤ n) (θ : ℝ) :
    (pngPhase a n u x ((η : ℂ) + (θ : ℂ) * Complex.I)).re - (pngPhase a n u x (η : ℂ)).re ≤
      (-n * (a * η) / (1 + 2 * pngAngularRate b) + |u| * pngAngularRate b) *
        (1 - Real.cos θ) := by
  let p := a * Real.exp η
  let m := a * Real.exp (-η)
  let C := 1 + 2 * pngAngularRate b
  let d := 1 - Real.cos θ
  have hm : 0 ≤ m := (mul_pos ha (Real.exp_pos _)).le
  have hmp : m ≤ p := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le
  have hC : 0 < C := by
    unfold C
    linarith [pngAngularRate_nonneg (hm.trans (hmp.trans hpb))]
  have hd : 0 ≤ d := sub_nonneg.mpr (Real.cos_le_one θ)
  have hDiff : a * η ≤ p - m := by
    have h1 : a * (1 + η) ≤ p := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp η) ha.le
    have h2 : m ≤ a := mul_le_of_le_one_right ha.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hη))
    linarith
  have hLower : a * η / C * d ≤ pngAngularLog p θ - pngAngularLog m θ :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hDiff hC.le) hd).trans
      (pngAngularLog_sub_ge hm hmp hpb hb θ)
  have hUpper : pngAngularLog p θ + pngAngularLog m θ ≤ pngAngularRate b * d := by
    have hp : pngAngularLog p θ ≤ pngAngularRate b * d / 2 :=
      (pngAngularLog_le (hm.trans hmp) θ).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pngAngularRate_mono (hm.trans hmp) hpb hb) hd) (by norm_num))
    have hm' : pngAngularLog m θ ≤ pngAngularRate b * d / 2 :=
      (pngAngularLog_le hm θ).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pngAngularRate_mono hm (hmp.trans hpb) hb) hd) (by norm_num))
    linarith
  have hLog : 0 ≤ pngAngularLog p θ + pngAngularLog m θ :=
    add_nonneg (pngAngularLog_nonneg (hm.trans hmp) θ) (pngAngularLog_nonneg hm θ)
  rw [pngPhase_re_sub_radial ha (hpb.trans_lt hb) (hmp.trans_lt (hpb.trans_lt hb)) θ]
  change -n * (pngAngularLog p θ - pngAngularLog m θ) +
      u * (pngAngularLog p θ + pngAngularLog m θ) ≤
    (-n * (a * η) / C + |u| * pngAngularRate b) * d
  calc
    _ ≤ (-n) * (a * η / C * d) + |u| * (pngAngularRate b * d) :=
      add_le_add (mul_le_mul_of_nonpos_left hLower (neg_nonpos.mpr hn))
        ((mul_le_mul_of_nonneg_right (le_abs_self u) hLog).trans
          (mul_le_mul_of_nonneg_left hUpper (abs_nonneg _)))
    _ = _ := by ring

end

end SixVertexJams.GeometricLPP
