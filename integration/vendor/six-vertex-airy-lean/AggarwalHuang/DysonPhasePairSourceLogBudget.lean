import AggarwalHuang.DysonPhasePairLogBudget
import AggarwalHuang.DysonPhaseQuantitativeInfinity

/-!
# Source-controlled radii in the logarithmic steep-contour bound
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

def dysonPhasePairRadiusBase (n : ℕ) (t E A : ℝ) (c : ℂ) : ℝ :=
  3+A+3*|E|+16*t*((n:ℝ)+1)+16*t*(n:ℝ)*(A+Real.pi)+‖c‖

theorem dysonPhasePairRadiusBase_bounds {n : ℕ} {t E A : ℝ}
    (ht : 0 ≤ t) (hA : 0 ≤ A) (c : ℂ) :
    1 ≤ dysonPhasePairRadiusBase n t E A c ∧ |E| ≤ dysonPhasePairRadiusBase n t E A c := by
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have h₁ : 0 ≤ 16*t*((n:ℝ)+1) := by positivity
  have h₂ : 0 ≤ 16*t*(n:ℝ)*(A+Real.pi) := by positivity
  unfold dysonPhasePairRadiusBase
  constructor <;> nlinarith only [hA,h₁,h₂,abs_nonneg E,norm_nonneg c]

theorem norm_steep_pair_le_source_radius {n : ℕ} (x : Fin n → ℝ)
    {t E A q r : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (hq : 0 ≤ q) (hr : 0 ≤ r) {c w z : ℂ}
    (hW : finiteDysonPhase t E x w=c-(q:ℂ))
    (hZ : finiteDysonPhase t E x z=c+(r:ℂ)) :
    ‖w‖ ≤ dysonPhasePairRadiusBase n t E A c+(q+r) ∧
      ‖z‖ ≤ dysonPhasePairRadiusBase n t E A c+(q+r) := by
  have hPhaseW : ‖finiteDysonPhase t E x w‖ ≤ ‖c‖+q := by
    rw [hW]
    have h := norm_sub_le c (q:ℂ)
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq] using h
  have hPhaseZ : ‖finiteDysonPhase t E x z‖ ≤ ‖c‖+r := by
    rw [hZ]
    have h := norm_add_le c (r:ℂ)
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using h
  have hNormW := norm_finiteDysonPhase_sublevel_le_polynomial ht hA
    (add_nonneg (norm_nonneg c) hq) x hX hPhaseW
  have hNormZ := norm_finiteDysonPhase_sublevel_le_polynomial ht hA
    (add_nonneg (norm_nonneg c) hr) x hX hPhaseZ
  unfold dysonPhasePairRadiusBase
  constructor <;> nlinarith only [hNormW,hNormZ,hq,hr,abs_nonneg E]

theorem dyson_steep_pair_log_distance_budget_of_source_bound {n : ℕ} (x : Fin n → ℝ)
    {t E A H a q r ε : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (hH : 0 < H) (ha : 0 ≤ a) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hqr : ε ≤ q+r) {c w z : ℂ}
    (hwIm : H*Real.exp (-a*(q+r)) ≤ w.im)
    (hzIm : H*Real.exp (-a*(q+r)) ≤ z.im)
    (hW : finiteDysonPhase t E x w=c-(q:ℂ))
    (hZ : finiteDysonPhase t E x z=c+(r:ℂ)) :
    let B := dysonPhasePairRadiusBase n t E A c
    |Real.log ‖w-z‖| ≤ max (Real.log (2*B)) (Real.log (2*B/t+(n:ℝ)/H))-
      Real.log ε+(a+2)*(q+r) := by
  obtain ⟨hB,hE⟩ := dysonPhasePairRadiusBase_bounds ht.le hA c
  obtain ⟨hw,hz⟩ := norm_steep_pair_le_source_radius x ht hA hX hq hr hW hZ
  exact dyson_steep_pair_log_distance_budget_of_cutoff x ht hB hH ha hE hw hz hwIm hzIm
    hε hε₁ hqr hW hZ

theorem dyson_cross_pair_log_distance_budget {B H a s : ℝ} (hB : 1 ≤ B)
    (hH : 0 < H) (ha : 0 ≤ a) (hs : 0 ≤ s) {w z : ℂ}
    (hw : ‖w‖ ≤ B+s) (hz : ‖z‖ ≤ B+s)
    (hwIm : H*Real.exp (-a*s) ≤ w.im) (hzIm : 0 ≤ z.im) :
    0 < ‖w-star z‖ ∧ |Real.log ‖w-star z‖| ≤
      max (Real.log (2*B)) (-Real.log H)+(a+1)*s := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hHeight : 0 < H*Real.exp (-a*s) := mul_pos hH (Real.exp_pos _)
  have hLower : H*Real.exp (-a*s) ≤ ‖w-star z‖ := by
    have h := Complex.im_le_norm (w-star z)
    rw [show (w-star z).im=w.im+z.im by simp [Complex.star_def]] at h
    linarith only [h,hwIm,hzIm]
  have hDist : 0 < ‖w-star z‖ := hHeight.trans_le hLower
  have hNorm : ‖w-star z‖ ≤ 2*(B+s) := by
    have h := norm_sub_le w (star z)
    rw [norm_star] at h
    linarith only [h,hw,hz]
  have hLogLower := Real.log_le_log hHeight hLower
  rw [Real.log_mul hH.ne' (Real.exp_ne_zero _),Real.log_exp] at hLogLower
  have hRadius : B+s ≤ B*(1+s) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) hs]
  have hLogUpper := Real.log_le_log hDist
    (hNorm.trans (mul_le_mul_of_nonneg_left hRadius (by norm_num : (0:ℝ)≤2)))
  rw [show 2*(B*(1+s))=(2*B)*(1+s) by ring,
    Real.log_mul (by positivity : 2*B ≠ 0) (by positivity : 1+s ≠ 0)] at hLogUpper
  have hLogOne := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+s)
  refine ⟨hDist,abs_le.mpr ⟨?_,?_⟩⟩
  · have hMax := le_max_right (Real.log (2*B)) (-Real.log H)
    linarith only [hLogLower,hMax,hs]
  · have hMax := le_max_left (Real.log (2*B)) (-Real.log H)
    nlinarith only [hLogUpper,hLogOne,hMax,mul_nonneg ha hs]

end

end AggarwalHuang
