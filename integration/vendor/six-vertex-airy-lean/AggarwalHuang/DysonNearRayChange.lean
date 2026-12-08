import AggarwalHuang.DysonLocalRayLimit
import AggarwalHuang.DysonSteepContour

/-!
# Exact change of variables on the finite outgoing rays
-/

namespace AggarwalHuang

open Complex MeasureTheory Set

noncomputable section

theorem dysonSteepArc_nearRay_eq_localIntegral {a b r h σ : ℝ}
    (hr : 0 < r) (hh : 0 < h) (γ : DysonContourArc a b) (v d : ℝ → ℝ)
    (hPath : γ.path = fun s : ℝ => (s:ℂ)+I*((σ*dysonSteepHeight b r v s:ℝ):ℂ))
    (hVelocity : γ.velocity = fun s : ℝ =>
      1+I*((σ*dysonSteepHeightVelocity b r v d s:ℝ):ℂ))
    (Φ : ℂ → ℂ) (W : ℂ) :
    let B := 1-I*((σ*Real.sqrt 3:ℝ):ℂ)
    (∫ s in b-r..b, γ.velocity s * Complex.exp (-Φ ((γ.path s-(b:ℂ))/(h:ℂ))) /
      ((b:ℂ)+(h:ℂ)*W-γ.path s)) =
      dysonLocalRayIntegral r h Φ B W := by
  intro B
  rw [← intervalIntegral_dysonLocalRay_eq hr.le hh Φ B W]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le (sub_le_self b hr.le)]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
  have hG := dysonSteepHeight_eq_ray hr hs.1.le v
  have hD := dysonSteepHeightVelocity_eq_ray hr hs.1 v d
  have hW : γ.velocity s = B := by
    rw [hVelocity]
    dsimp only [B]
    rw [hD,mul_neg,ofReal_neg,mul_neg,sub_eq_add_neg]
  let ξ := (b-s)/h
  have hPoint : γ.path s = (b:ℂ)-(h:ℂ)*(B*(ξ:ℂ)) := by
    rw [hPath]
    dsimp only [B,ξ]
    rw [hG]
    push_cast
    field_simp [ofReal_ne_zero.mpr hh.ne']
    ring
  have hShift : (γ.path s-(b:ℂ))/(h:ℂ) = -(B*(ξ:ℂ)) := by
    rw [hPoint]
    field_simp [ofReal_ne_zero.mpr hh.ne']
    ring
  have hDiff : (b:ℂ)+(h:ℂ)*W-γ.path s = (h:ℂ)*(W+B*(ξ:ℂ)) := by
    rw [hPoint]
    ring
  dsimp only
  rw [hW,hShift,hDiff]

end

end AggarwalHuang
