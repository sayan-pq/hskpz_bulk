import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Height-normalized velocity near a negative real multiple

A non-tangential point direction and a rescaled velocity close to a
negative real constant give a uniform height-normalized velocity bound.
-/

namespace AggarwalHuang

open Complex

noncomputable section

theorem norm_heightNormalizedVelocity_le_of_near_negative_real
    {z V S : ℂ} {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hz : 0 < z.im)
    (hCone : ‖z‖ ≤ K*z.im) (hV : V=z*S)
    (hClose : ‖S+(c:ℂ)‖ ≤ c/(2*K)) :
    V.im < 0 ∧ ‖V/(V.im:ℂ)‖ ≤ 4*K := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hDen : 0 < 2*K := by positivity
  have hFraction : c/(2*K) ≤ c := (div_le_iff₀ hDen).mpr (by nlinarith only [hK,hc.le])
  have hS : ‖S‖ ≤ 2*c := by
    have h := norm_add_le (S+(c:ℂ)) (-(c:ℂ))
    rw [add_neg_cancel_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc] at h
    linarith only [h,hClose,hFraction]
  have hErr : ‖V+(c:ℂ)*z‖ ≤ c*z.im/2 := by
    calc
      _ = ‖z‖*‖S+(c:ℂ)‖ := by rw [hV,show z*S+(c:ℂ)*z=z*(S+(c:ℂ)) by ring,norm_mul]
      _ ≤ (K*z.im)*(c/(2*K)) := mul_le_mul hCone hClose (norm_nonneg _) (mul_nonneg hKpos.le hz.le)
      _ = _ := by field_simp
  have hIm : V.im ≤ -(c*z.im/2) := by
    have h := (Complex.abs_im_le_norm (V+(c:ℂ)*z)).trans hErr
    rw [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at h
    linarith only [(abs_le.mp h).2]
  have hVneg : V.im < 0 := hIm.trans_lt (neg_neg_of_pos (by positivity : 0 < c*z.im/2))
  refine ⟨hVneg,?_⟩
  have hNorm : ‖V‖ ≤ 2*c*K*z.im := by
    rw [hV,norm_mul]
    calc
      _ ≤ (K*z.im)*(2*c) := mul_le_mul hCone hS (norm_nonneg _) (mul_nonneg hKpos.le hz.le)
      _ = _ := by ring
  have hAbs : c*z.im/2 ≤ |V.im| := by
    rw [abs_of_neg hVneg]
    linarith only [hIm]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
  apply (div_le_iff₀ (abs_pos.mpr hVneg.ne)).mpr
  have h := mul_le_mul_of_nonneg_left hAbs (by positivity : 0 ≤ 4*K)
  nlinarith only [hNorm,h]

end
end AggarwalHuang
