import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# A non-tangential cone at a real zero

A continuous nonvanishing real leading coefficient prevents the purely
imaginary level set of a finite-order zero from approaching tangentially
to the real axis. No holomorphic extension is needed beyond the explicit
local factorization.
-/
namespace AggarwalHuang
open Set Filter Complex
open scoped Topology
noncomputable section

lemma norm_sub_one_le_two_im_of_unit {z : ℂ} (hz : ‖z‖=1)
    (hi : 0 ≤ z.im) (hr : 0 ≤ z.re) : ‖z-1‖ ≤ 2*z.im := by
  have hRe : z.re ≤ 1 := (z.re_le_norm).trans_eq hz
  have hSum := Complex.norm_le_abs_re_add_abs_im z
  rw [hz,abs_of_nonneg hr,abs_of_nonneg hi] at hSum
  have h := Complex.norm_le_abs_re_add_abs_im (z-1)
  simp only [sub_re,one_re,sub_im,one_im,sub_zero] at h
  rw [abs_of_nonpos (sub_nonpos.mpr hRe),abs_of_nonneg hi] at h
  linarith

lemma norm_add_one_le_two_im_of_unit {z : ℂ} (hz : ‖z‖=1)
    (hi : 0 ≤ z.im) (hr : z.re ≤ 0) : ‖z+1‖ ≤ 2*z.im := by
  have hRe : -1 ≤ z.re := by
    have h := Complex.abs_re_le_norm z
    rw [hz] at h
    exact (abs_le.mp h).1
  have hSum := Complex.norm_le_abs_re_add_abs_im z
  rw [hz,abs_of_nonpos hr,abs_of_nonneg hi] at hSum
  have h := Complex.norm_le_abs_re_add_abs_im (z+1)
  simp only [add_re,one_re,add_im,one_im,add_zero] at h
  rw [abs_of_nonneg (by linarith : 0 ≤ z.re+1),abs_of_nonneg hi] at h
  linarith

lemma exists_unit_direction_re_pow_mul_ne_zero (d : ℕ) (b0 : ℂ)
    (hb : b0 ≠ 0) (hReal : b0.im=0) :
    ∃ ε : ℝ,0 < ε ∧ ∀ z b : ℂ,‖z‖=1 → 0 ≤ z.im →
      2*z.im < ε → ‖b-b0‖ < ε → (z^d*b).re ≠ 0 := by
  have hRe : b0.re ≠ 0 := by
    intro h
    apply hb
    apply Complex.ext <;> simp_all
  let H (p : ℂ × ℂ) : ℝ := (p.1^d*p.2).re
  have hH : Continuous H := Complex.continuous_re.comp ((continuous_fst.pow d).mul continuous_snd)
  have hPlus : H (1,b0) ≠ 0 := by simpa [H] using hRe
  have hMinus : H (-1,b0) ≠ 0 := by
    have h : ((((-1:ℝ)^d:ℝ):ℂ)*b0).re ≠ 0 := by
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hRe
    simpa [H] using h
  have hOpen : IsOpen {p : ℂ × ℂ | H p ≠ 0} := isOpen_ne_fun hH continuous_const
  obtain ⟨εp,hεp,hP⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hPlus)
  obtain ⟨εm,hεm,hM⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hMinus)
  refine ⟨min εp εm,lt_min hεp hεm,?_⟩
  intro z b hz hi hIm hB
  have hBp : dist b b0 < εp := by
    rw [dist_eq_norm]
    exact hB.trans_le (min_le_left _ _)
  have hBm : dist b b0 < εm := by
    rw [dist_eq_norm]
    exact hB.trans_le (min_le_right _ _)
  by_cases hr : 0 ≤ z.re
  · change H (z,b) ≠ 0
    apply hP
    change dist (z,b) (1,b0) < εp
    rw [Prod.dist_eq]
    apply max_lt
    · rw [dist_eq_norm]
      exact (norm_sub_one_le_two_im_of_unit hz hi hr).trans_lt
        (hIm.trans_le (min_le_left _ _))
    · exact hBp
  · change H (z,b) ≠ 0
    apply hM
    change dist (z,b) (-1,b0) < εm
    rw [Prod.dist_eq]
    apply max_lt
    · rw [dist_eq_norm,sub_neg_eq_add]
      exact (norm_add_one_le_two_im_of_unit hz hi (le_of_not_ge hr)).trans_lt
        (hIm.trans_le (min_le_right _ _))
    · exact hBm

/-- A local finite-order factorization at a real point gives a genuine
non-tangential bound for the upper-half purely imaginary level set. -/
theorem exists_real_zero_imaginary_level_cone
    (F g : ℂ → ℂ) (a : ℝ) (d : ℕ)
    (hFactor : ∀ᶠ w in 𝓝 (a:ℂ),F w=(w-(a:ℂ))^d*g w)
    (hg : ContinuousAt g (a:ℂ)) (hNonzero : g (a:ℂ) ≠ 0)
    (hReal : (g (a:ℂ)).im=0) :
    ∃ δ K : ℝ,0 < δ ∧ 0 < K ∧ ∀ w : ℂ,0 < w.im →
      0 < ‖w-(a:ℂ)‖ → ‖w-(a:ℂ)‖ < δ → (F w).re=0 →
      ‖w-(a:ℂ)‖ ≤ K*w.im := by
  obtain ⟨ε,hε,hDirection⟩ := exists_unit_direction_re_pow_mul_ne_zero d (g (a:ℂ)) hNonzero hReal
  obtain ⟨δg,hδg,hG⟩ := Metric.continuousAt_iff.mp hg ε hε
  obtain ⟨δf,hδf,hF⟩ := Metric.mem_nhds_iff.mp hFactor
  refine ⟨min δg δf,2/ε,lt_min hδg hδf,div_pos (by norm_num) hε,?_⟩
  intro w hw hr hSmall hZero
  let r : ℝ := ‖w-(a:ℂ)‖
  let z : ℂ := (w-(a:ℂ))/(r:ℂ)
  have hr0 : 0 < r := hr
  have hRN : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hz : ‖z‖=1 := by
    dsimp only [z]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,div_self hr0.ne']
  have hzIm : z.im=w.im/r := by simp [z,Complex.div_ofReal_im]
  have hzPos : 0 < z.im := by rw [hzIm];exact div_pos hw hr0
  have hBg : ‖g w-g (a:ℂ)‖ < ε := by
    have h := hG (show dist w (a:ℂ) < δg by
      rw [dist_eq_norm]
      exact hSmall.trans_le (min_le_left _ _))
    simpa only [dist_eq_norm] using h
  have hFactorW : F w=(w-(a:ℂ))^d*g w :=
    hF (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hSmall.trans_le (min_le_right _ _))
  have hZ : (z^d*g w).re=0 := by
    have hW : w-(a:ℂ)=(r:ℂ)*z := by dsimp [z];field_simp
    rw [hFactorW,hW,mul_pow,mul_assoc] at hZero
    have hRealMul : (((r:ℂ)^d)*(z^d*g w)).re=r^d*(z^d*g w).re := by
      rw [←Complex.ofReal_pow]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [hRealMul] at hZero
    exact (mul_eq_zero.mp hZero).resolve_left (pow_ne_zero _ hr0.ne')
  have hEps : ε ≤ 2*z.im := le_of_not_gt (fun h =>
    hDirection z (g w) hz hzPos.le h hBg hZ)
  rw [hzIm] at hEps
  dsimp only [r] at *
  have h : ε*‖w-(a:ℂ)‖ ≤ 2*w.im := by
    have hh := (le_div_iff₀ hr).mp (show ε ≤ (2*w.im)/‖w-(a:ℂ)‖ by
      simpa only [mul_div_assoc] using hEps)
    exact hh
  have hh := (le_div_iff₀ hε).mpr (show ‖w-(a:ℂ)‖*ε ≤ 2*w.im by nlinarith)
  simpa only [div_mul_eq_mul_div,mul_div_assoc] using hh

end
end AggarwalHuang
