import AggarwalHuang.ContinuumEdgeDensity
import Mathlib.Analysis.Complex.Basic

/-!
# The characteristic Taylor equation gives the density at the edge

The density is the negative imaginary part of the characteristic coordinate.
For a coordinate in the lower half-plane, factorization of its square
selects the correct root and bounds its error without a branch convention.
-/

namespace AggarwalHuang

open Complex

noncomputable section

/-- In the lower half-plane, a vector whose square is close to `-b²`
is close to `-b i`, with the stated error. -/
theorem norm_add_imaginary_of_square {w : ℂ} {b e : ℝ}
    (hb : 0 < b) (hw : w.im ≤ 0) (hSq : ‖w^2 + (b:ℂ)^2‖ ≤ e) :
    ‖w + (b:ℂ)*Complex.I‖ ≤ e/b := by
  have hbDist : b ≤ ‖w-(b:ℂ)*Complex.I‖ := by
    have hIm := Complex.abs_im_le_norm (w-(b:ℂ)*Complex.I)
    simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero] at hIm
    rw [abs_of_nonpos (by linarith only [hw,hb])] at hIm
    linarith only [hIm,hw]
  have hFactor : (w+(b:ℂ)*Complex.I)*(w-(b:ℂ)*Complex.I) = w^2+(b:ℂ)^2 := by
    calc
      _ = w^2-(b:ℂ)^2*Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hP : ‖w+(b:ℂ)*Complex.I‖ * ‖w-(b:ℂ)*Complex.I‖ ≤ e := by
    rw [← norm_mul,hFactor]
    exact hSq
  exact (le_div_iff₀ hb).mpr
    ((mul_le_mul_of_nonneg_left hbDist (norm_nonneg _)).trans hP)

/-- Characteristic Taylor expansion at a depth `r` with quadratic
coefficient `D` and cubic error. This is the fixed-time estimate in
the proof of Lemma 10.8. -/
theorem density_estimate_of_characteristic_quadratic
    {w E : ℂ} {r D s ρ K : ℝ}
    (hr : 0 < r) (hD : 0 < D) (hs : 0 < s)
    (hIm : w.im ≤ 0)
    (hEq : (r:ℂ) = -(D:ℂ)*w^2-E)
    (hErr : ‖E‖ ≤ K*r^(3/2:ℝ))
    (hDensity : ρ = -w.im/(Real.pi*s)) :
    |ρ - Real.sqrt r/(Real.sqrt D*(Real.pi*s))| ≤
      (K/(Real.sqrt D*(Real.pi*s)))*r := by
  let b := Real.sqrt r/Real.sqrt D
  have hR : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hS : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hb : 0 < b := div_pos hR hS
  have hπ : 0 < Real.pi*s := mul_pos Real.pi_pos hs
  have hbs : D*b^2 = r := by
    dsimp [b]
    rw [div_pow,Real.sq_sqrt hr.le,Real.sq_sqrt hD.le]
    exact mul_div_cancel₀ _ hD.ne'
  have hbs' : (D:ℂ)*(b:ℂ)^2 = (r:ℂ) := by exact_mod_cast hbs
  have hZ : (D:ℂ)*(w^2+(b:ℂ)^2) = -E := by
    rw [mul_add,hbs',hEq]
    ring
  have hNorm : D*‖w^2+(b:ℂ)^2‖ ≤ K*r^(3/2:ℝ) := by
    have h := congrArg norm hZ
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hD.le,norm_neg] at h
    exact h.le.trans hErr
  have hRoot := norm_add_imaginary_of_square hb hIm
    ((le_div_iff₀ hD).mpr (by simpa only [mul_comm] using hNorm))
  have hImErr : |-w.im-b| ≤ (K*r^(3/2:ℝ)/D)/b := by
    have hh := Complex.abs_im_le_norm (w+(b:ℂ)*Complex.I)
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero] at hh
    have hAbs : |-w.im-b| = |w.im+b| := by rw [show -w.im-b = -(w.im+b) by ring,abs_neg]
    exact (hAbs.le.trans hh).trans hRoot
  have hPow : r^(3/2:ℝ) = r*Real.sqrt r := by
    rw [Real.sqrt_eq_rpow]
    nth_rewrite 2 [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    norm_num
  have hRHS : (K*r^(3/2:ℝ)/D)/b = (K/Real.sqrt D)*r := by
    rw [hPow]
    dsimp [b]
    have h := Real.sq_sqrt hD.le
    apply (div_eq_iff (div_ne_zero hR.ne' hS.ne')).mpr
    field_simp
    rw [h]
  have hLHS : ρ - Real.sqrt r/(Real.sqrt D*(Real.pi*s)) =
      (-w.im-b)/(Real.pi*s) := by
    rw [hDensity,sub_div]
    dsimp [b]
    ring
  rw [hRHS] at hImErr
  rw [hLHS,abs_div,abs_of_pos hπ]
  calc
    _ ≤ ((K/Real.sqrt D)*r)/(Real.pi*s) := div_le_div_of_nonneg_right hImErr hπ.le
    _ = _ := by ring

private theorem densityCoefficient_of_curvature {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    (Real.sqrt ((4*c*s^2)⁻¹) * (Real.pi*s))⁻¹ = 2*Real.sqrt c/Real.pi := by
  rw [Real.sqrt_inv,Real.sqrt_mul (by positivity : (0:ℝ) ≤ 4*c),Real.sqrt_sq hs.le,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  field_simp [Real.pi_ne_zero,(Real.sqrt_pos.mpr hc).ne']

private theorem abs_sqrt_sub_sqrt_le {c c₀ : ℝ} (hc : 0 ≤ c) (hc₀ : 0 < c₀) :
    |Real.sqrt c-Real.sqrt c₀| ≤ |c-c₀| / Real.sqrt c₀ := by
  have h := Real.sqrt_pos.mpr hc₀
  have hs : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hEq : (Real.sqrt c-Real.sqrt c₀)*(Real.sqrt c+Real.sqrt c₀) = c-c₀ := by
    nlinarith only [Real.sq_sqrt hc,Real.sq_sqrt hc₀.le]
  apply (le_div_iff₀ h).mpr
  calc
    _ ≤ |Real.sqrt c-Real.sqrt c₀| * (Real.sqrt c+Real.sqrt c₀) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) (abs_nonneg _)
    _ = _ := by rw [← abs_of_nonneg (add_nonneg hs h.le),← abs_mul,hEq]

/-- The precise bound feeding Lemma 10.8. The quadratic coefficient
`D=s F''/2=(4 c s²)⁻¹` comes from (10.41), where `c=-γ''/2`.
The curvature variation controls the time-dependence of the coefficient. -/
theorem density_estimate_of_characteristic
    {w E : ℂ} {r s ρ c c₀ cMax K P τ : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hcMax : c ≤ cMax) (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hCurv : |c-c₀| ≤ P*|τ|) (hIm : w.im ≤ 0)
    (hEq : (r:ℂ) = -(((4*c*s^2)⁻¹:ℝ):ℂ)*w^2-E)
    (hErr : ‖E‖ ≤ K*r^(3/2:ℝ))
    (hDensity : ρ = -w.im/(Real.pi*s)) :
    |ρ - (2*Real.sqrt c₀/Real.pi)*Real.sqrt r| ≤
      ((K*(2*Real.sqrt cMax/Real.pi)) + (2*P/(Real.pi*Real.sqrt c₀))) *
        (|τ| * Real.sqrt r+r) := by
  let D : ℝ := (4*c*s^2)⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  have hQ := density_estimate_of_characteristic_quadratic hr hD hs hIm hEq hErr hDensity
  have hCoeff : (Real.sqrt D*(Real.pi*s))⁻¹ = 2*Real.sqrt c/Real.pi :=
    densityCoefficient_of_curvature hc hs
  rw [div_eq_mul_inv (Real.sqrt r),div_eq_mul_inv K,hCoeff,mul_comm (Real.sqrt r)] at hQ
  have hSqrt := (abs_sqrt_sub_sqrt_le hc.le hc₀).trans
    (div_le_div_of_nonneg_right hCurv (Real.sqrt_nonneg c₀))
  have hCoef : |2*Real.sqrt c/Real.pi - 2*Real.sqrt c₀/Real.pi| ≤
      (2*P/(Real.pi*Real.sqrt c₀))*|τ| := by
    rw [show 2*Real.sqrt c/Real.pi - 2*Real.sqrt c₀/Real.pi =
      (2/Real.pi)*(Real.sqrt c-Real.sqrt c₀) by ring,abs_mul,
      abs_of_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)]
    exact (mul_le_mul_of_nonneg_left hSqrt (by positivity)).trans_eq (by ring)
  have hProfile : |(2*Real.sqrt c/Real.pi - 2*Real.sqrt c₀/Real.pi)*Real.sqrt r| ≤
      (2*P/(Real.pi*Real.sqrt c₀))*|τ| * Real.sqrt r := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg r)]
    exact mul_le_mul_of_nonneg_right hCoef (Real.sqrt_nonneg r)
  have hA : K*(2*Real.sqrt c/Real.pi) ≤ K*(2*Real.sqrt cMax/Real.pi) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcMax) (by norm_num)) Real.pi_pos.le) hK
  have hB : 0 ≤ K*(2*Real.sqrt cMax/Real.pi) := by positivity
  have hC : 0 ≤ 2*P/(Real.pi*Real.sqrt c₀) := by positivity
  calc
    _ ≤ |ρ-(2*Real.sqrt c/Real.pi)*Real.sqrt r| +
        |(2*Real.sqrt c/Real.pi)*Real.sqrt r - (2*Real.sqrt c₀/Real.pi)*Real.sqrt r| := by
      rw [show ρ - 2*Real.sqrt c₀/Real.pi*Real.sqrt r =
        (ρ-(2*Real.sqrt c/Real.pi)*Real.sqrt r)+
          (2*Real.sqrt c/Real.pi*Real.sqrt r-2*Real.sqrt c₀/Real.pi*Real.sqrt r) by ring]
      exact abs_add_le _ _
    _ ≤ K*(2*Real.sqrt c/Real.pi)*r + (2*P/(Real.pi*Real.sqrt c₀))*|τ| * Real.sqrt r := by
      rw [← sub_mul]
      exact add_le_add hQ hProfile
    _ ≤ _ := by
      have hn := mul_le_mul_of_nonneg_right hA hr.le
      have hm := mul_nonneg hB (mul_nonneg (abs_nonneg τ) (Real.sqrt_nonneg r))
      have hp := mul_nonneg hC hr.le
      ring_nf at hn hm hp ⊢
      linarith only [hn,hm,hp]

end

end AggarwalHuang
