import AggarwalHuang.GUECountMeanIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Classical count margins around a shifted semicircle quantile
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

def unscaledSemicircleCount (n : ℕ) (s : ℝ) : ℝ :=
  (n:ℝ)*semicircleSurvival (s/Real.sqrt (n:ℝ))

def unscaledSemicircleDensity (n : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt ((n:ℝ)-s^2/4)/Real.pi

theorem unscaledSemicircleCount_sub_eq_integral {n : ℕ} (hn : 0 < n) {a b : ℝ} :
    unscaledSemicircleCount n a-unscaledSemicircleCount n b =
      ∫ x in a..b, unscaledSemicircleDensity n x := by
  have hC : Continuous (unscaledSemicircleDensity n) := by unfold unscaledSemicircleDensity; fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ := volume) 0 a) (hC.intervalIntegrable (μ := volume) a b)
  unfold unscaledSemicircleCount
  rw [mul_semicircleSurvival_eq_sub_integral hn a,mul_semicircleSurvival_eq_sub_integral hn b]
  change (n:ℝ)/2-(∫ x in 0..a, unscaledSemicircleDensity n x)-
    ((n:ℝ)/2-(∫ x in 0..b, unscaledSemicircleDensity n x)) = _
  linarith only [h]

theorem unscaledSemicircleCount_classical {n : ℕ} (hn : 0 < n) {j : ℝ}
    (hq : j/(n:ℝ) ∈ Icc (0:ℝ) 1) :
    unscaledSemicircleCount n
      (Real.sqrt (n:ℝ)*semicircleLocation (j/(n:ℝ))) = j := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have hS : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr h
  unfold unscaledSemicircleCount
  rw [mul_comm (Real.sqrt (n:ℝ)),mul_div_cancel_right₀ _ hS.ne',
    (semicircleLocation_spec hq).2,mul_div_cancel₀ _ h.ne']

/-- The near-edge classical depth in a polynomial form convenient for
quantitative count and variance estimates. -/
theorem unscaledSemicircle_depth_mul_cube_ge {n : ℕ} (hn : 0 < n) {j : ℝ}
    (hq : j/(n:ℝ) ∈ Icc (0:ℝ) (1/2)) :
    let S := Real.sqrt (n:ℝ)
    let d := 2*S-S*semicircleLocation (j/(n:ℝ))
    0 ≤ d ∧ j^2 ≤ S*d^3 := by
  intro S d
  let u := 2-semicircleLocation (j/(n:ℝ))
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have h₂ : S^2 = (n:ℝ) := Real.sq_sqrt hN.le
  have hq₁ : j/(n:ℝ) ∈ Icc (0:ℝ) 1 := ⟨hq.1,hq.2.trans (by norm_num)⟩
  have hu : 0 ≤ u := sub_nonneg.mpr (semicircleLocation_spec hq₁).1.2
  have hdu : d = S*u := by unfold d u; ring
  have hπ : (2:ℝ)/(3*Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith [Real.pi_gt_three])
  have hq₂ : j/(n:ℝ) ≤ u^(3/2:ℝ) := (semicircleLocation_depth_bounds_near_edge hq).2.trans
    (mul_le_of_le_one_left (Real.rpow_nonneg hu _) hπ)
  have hSq := pow_le_pow_left₀ hq.1 hq₂ 2
  rw [← Real.rpow_mul_natCast hu,show (3/2:ℝ)*(2:ℕ) = (3:ℕ) by norm_num,Real.rpow_natCast,div_pow] at hSq
  refine ⟨hdu ▸ mul_nonneg hS hu,?_⟩
  have hJ := (div_le_iff₀ (pow_pos hN 2)).mp hSq
  calc
    j^2 ≤ u^3*(n:ℝ)^2 := hJ
    _ = S*d^3 := by rw [hdu,← h₂]; ring

/-- A shift by (b) around a near-edge quantile changes the classical
expected count by at least the local lower density times (b). -/
theorem unscaledSemicircleCount_shift_margin {n : ℕ} (hn : 0 < n) {j b : ℝ}
    (hq : j/(n:ℝ) ∈ Icc (0:ℝ) (1/2)) :
    let S := Real.sqrt (n:ℝ)
    let γ := S*semicircleLocation (j/(n:ℝ))
    let d := 2*S-γ
    0 ≤ b → b ≤ d/2 → 0 ≤ γ-b →
    unscaledSemicircleCount n (γ+b)+b*Real.sqrt (S*d)/(2*Real.pi) ≤ j ∧
      j+b*Real.sqrt (S*d)/(2*Real.pi) ≤ unscaledSemicircleCount n (γ-b) := by
  intro S γ d hb hbd hγb
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hS : 0 < S := Real.sqrt_pos.mpr hN
  have ht : S^2 = (n:ℝ) := Real.sq_sqrt hN.le
  have hd : 0 ≤ d := by linarith only [hb,hbd]
  let c := Real.sqrt (S*d)/(2*Real.pi)
  have hL (x : ℝ) (hx : x ∈ Icc (γ-b) (γ+b)) : c ≤ unscaledSemicircleDensity n x := by
    have hx₀ : 0 ≤ x := hγb.trans hx.1
    have h1 : d/2 ≤ 2*S-x := by unfold d at *; linarith only [hx.2,hbd]
    have h2 : 2*S ≤ 2*S+x := by linarith only [hx₀]
    have hI := mul_le_mul h1 h2 (by positivity : 0 ≤ 2*S) (by linarith only [h1,hd])
    have hSx : S*d/4 ≤ (n:ℝ)-x^2/4 := by nlinarith only [hI,ht]
    have hRoot : Real.sqrt (S*d)/2 ≤ Real.sqrt ((n:ℝ)-x^2/4) := by
      have h := Real.sqrt_le_sqrt hSx
      have h' : Real.sqrt (S*d/4) = Real.sqrt (S*d)/2 := by
        rw [Real.sqrt_div (mul_nonneg hS.le hd),show (4:ℝ) = 2^2 by norm_num,
          Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      exact h'.symm ▸ h
    unfold c unscaledSemicircleDensity
    have h := div_le_div_of_nonneg_right hRoot Real.pi_pos.le
    exact (by rw [div_div] at h; exact h)
  have hC : Continuous (unscaledSemicircleDensity n) := by unfold unscaledSemicircleDensity; fun_prop
  have hAt : unscaledSemicircleCount n γ = j :=
    unscaledSemicircleCount_classical hn ⟨hq.1,hq.2.trans (by norm_num)⟩
  have hi₁ := intervalIntegral.integral_mono_on (show γ ≤ γ+b by linarith only [hb])
    intervalIntegrable_const (hC.intervalIntegrable (μ := volume) γ (γ+b)) (fun x hx =>
      hL x ⟨(show γ-b ≤ γ by linarith only [hb]).trans hx.1,hx.2⟩)
  have hi₂ := intervalIntegral.integral_mono_on (show γ-b ≤ γ by linarith only [hb])
    intervalIntegrable_const (hC.intervalIntegrable (μ := volume) (γ-b) γ) (fun x hx =>
      hL x ⟨hx.1,hx.2.trans (show γ ≤ γ+b by linarith only [hb])⟩)
  rw [intervalIntegral.integral_const,← unscaledSemicircleCount_sub_eq_integral hn,hAt,
    add_sub_cancel_left,smul_eq_mul] at hi₁
  rw [intervalIntegral.integral_const,← unscaledSemicircleCount_sub_eq_integral hn,hAt,
    sub_sub_cancel,smul_eq_mul] at hi₂
  have heq : b*Real.sqrt (S*d)/(2*Real.pi) = b*c := by unfold c; ring
  rw [heq]
  exact ⟨by linarith only [hi₁],by linarith only [hi₂]⟩

/-- The shifted count variance's separated term is bounded by the
dimension-to-classical-rank ratio. -/
theorem unscaledSemicircle_variance_ratio_le {n : ℕ} (hn : 0 < n) {j : ℝ} (hj : 0 < j)
    (hq : j/(n:ℝ) ∈ Icc (0:ℝ) (1/2)) {g : ℝ} (hg : 0 < g)
    (hClose : Real.sqrt (n:ℝ)*(2-semicircleLocation (j/(n:ℝ)))/2 ≤ g) :
    let S := Real.sqrt (n:ℝ)
    S*Real.sqrt (S*g)/g^2 ≤ 3*(n:ℝ)/j := by
  intro S
  let d := S*(2-semicircleLocation (j/(n:ℝ)))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hS : 0 < S := Real.sqrt_pos.mpr hn'
  have hS₂ : S^2 = (n:ℝ) := Real.sq_sqrt hn'.le
  have hd := unscaledSemicircle_depth_mul_cube_ge hn hq
  dsimp only at hd
  have hD : d = 2*S-S*semicircleLocation (j/(n:ℝ)) := by unfold d; ring
  rw [← hD] at hd
  have hCl : d ≤ 2*g := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp hClose |>.trans_eq (mul_comm _ _)
  have hD' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.1 hCl 3) hS.le
  have hJ : j^2 ≤ 8*S*g^3 := hd.2.trans (hD'.trans_eq (by ring))
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt (show 0 ≤ S*g by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right hJ (show 0 ≤ S^3*g by positivity)
  rw [← hS₂]
  have h' : 0 ≤ S^4*g^4 := by positivity
  nlinarith only [h,h']

end
end AggarwalHuang
