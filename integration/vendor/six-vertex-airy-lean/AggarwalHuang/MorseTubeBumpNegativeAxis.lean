import AggarwalHuang.DysonMorseNegativeCoordinate
import AggarwalHuang.MorseTubeConvexSignedBump

/-! # The genuine bumped source connector stays close to its negative Morse axis -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1400000

theorem norm_add_radius_le_tenth_of_negative_square_root {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hRe : z.re ≤ -r/8) (hSquare : ‖z^2-((r^2:ℝ):ℂ)‖ ≤ r^2/100) :
    ‖z+(r:ℂ)‖ ≤ r/10 := by
  rcases complex_near_one_of_two_square_roots hr hSquare with hPos|hNeg
  · have h := (Complex.abs_re_le_norm (z-(r:ℂ))).trans hPos
    simp only [Complex.sub_re,Complex.ofReal_re] at h
    linarith only [(abs_le.mp h).1,hRe,hr]
  · exact hNeg

theorem morseTubeConvexSignedBump_near_negative_axis {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : ‖z+(r:ℂ)‖ ≤ r/10) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    ‖morseTubeConvexSignedBump r z q+(r:ℂ)‖ ≤ r/8 := by
  let w := morseTubeBumpWeight q
  have hw : 0 ≤ w ∧ w ≤ 1/100 := by
    have h0 := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
    have h1 : q*(1-q) ≤ 1 := by nlinarith only [hq.2,sq_nonneg q]
    exact ⟨div_nonneg h0 (by norm_num),by dsimp only [w,morseTubeBumpWeight];linarith only [h1]⟩
  have hw1 : 0 ≤ 1-w := by linarith only [hw.2]
  have hSign : |morseTubeBumpSign z|=1 := by
    unfold morseTubeBumpSign
    split_ifs <;> norm_num
  have hAux : ‖morseTubeBumpAux r z‖ ≤ r := by
    have h := Complex.norm_le_abs_re_add_abs_im (morseTubeBumpAux r z)
    simp only [morseTubeBumpAux,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,sub_zero,
      add_zero,mul_one,zero_add,abs_div,abs_neg,abs_mul,hSign,abs_of_pos hr,one_mul] at h
    norm_num at h
    simpa only [morseTubeBumpAux,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat] using h
  have hAuxPlus : ‖morseTubeBumpAux r z+(r:ℂ)‖ ≤ 2*r := by
    have h := norm_add_le (morseTubeBumpAux r z) (r:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at h
    linarith only [h,hAux]
  have hLinear : morseTubeBumpLinear r z q+(r:ℂ)=(q:ℂ)*(z+(r:ℂ)) := by
    unfold morseTubeBumpLinear
    push_cast
    ring
  have hLinearNorm : ‖morseTubeBumpLinear r z q+(r:ℂ)‖ ≤ r/10 := by
    rw [hLinear,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq.1]
    exact (mul_le_mul_of_nonneg_left hz hq.1).trans (by nlinarith only [hq.2,hr])
  have hDecomp : morseTubeConvexSignedBump r z q+(r:ℂ)=
      ((1-w:ℝ):ℂ)*(morseTubeBumpLinear r z q+(r:ℂ))+
        (w:ℂ)*(morseTubeBumpAux r z+(r:ℂ)) := by
    dsimp only [morseTubeConvexSignedBump,w]
    push_cast
    ring
  rw [hDecomp]
  calc
    _ ≤ ‖((1-w:ℝ):ℂ)*(morseTubeBumpLinear r z q+(r:ℂ))‖+
        ‖(w:ℂ)*(morseTubeBumpAux r z+(r:ℂ))‖ := norm_add_le _ _
    _ = (1-w)*‖morseTubeBumpLinear r z q+(r:ℂ)‖+w*‖morseTubeBumpAux r z+(r:ℂ)‖ := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg hw1,abs_of_nonneg hw.1]
    _ ≤ (1-w)*(r/10)+w*(2*r) := add_le_add
      (mul_le_mul_of_nonneg_left hLinearNorm hw1) (mul_le_mul_of_nonneg_left hAuxPlus hw.1)
    _ ≤ r/8 := by
      have h := mul_le_mul_of_nonneg_right hw.2 hr.le
      nlinarith only [h,hr]

end
end AggarwalHuang
