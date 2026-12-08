import AggarwalHuang.DysonMorseGraphCutOrientation
import AggarwalHuang.ComplexNearbyMorseDirections
import AggarwalHuang.DysonNearbySaddleHessian

/-! # A negative first-chart tube has negative compatible second-chart projection -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1800000

theorem negative_axis_projection_transfer {r : ℝ} (hr : 0 < r)
    {w s₁ s₂ C₁ C₂ c e : ℂ} (hc : ‖c‖=1) (hNear : ‖e-c‖ ≤ (1/7:ℝ))
    (hCenters : ‖s₂-s₁‖ ≤ r/100)
    (hE₁ : ‖C₁-(w-s₁)‖ ≤ (1/8:ℝ)*‖w-s₁‖)
    (hE₂ : ‖C₂-(w-s₂)‖ ≤ (1/8:ℝ)*‖w-s₂‖)
    (hAxis : ‖C₁+(r:ℂ)*c‖ ≤ r/8) :
    ‖C₂+(r:ℂ)*e‖ ≤ 3*r/4 ∧ (C₂/e).re ≤ -r/8 := by
  have hNormC₁ : ‖C₁‖ ≤ 9*r/8 := by
    have h := norm_sub_le (C₁+(r:ℂ)*c) ((r:ℂ)*c)
    rw [add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hc,mul_one] at h
    linarith only [h,hAxis]
  have hD₁ : ‖w-s₁‖ ≤ 9*r/7 := by
    have h := norm_sub_le C₁ (C₁-(w-s₁))
    rw [sub_sub_cancel] at h
    linarith only [h,hNormC₁,hE₁]
  have hD₂ : ‖w-s₂‖ ≤ 9*r/7+r/100 := by
    have h := norm_sub_le_norm_sub_add_norm_sub w s₁ s₂
    rw [norm_sub_rev s₁ s₂] at h
    linarith only [h,hD₁,hCenters]
  have hCenterRev : ‖s₁-s₂‖ ≤ r/100 := by simpa only [norm_sub_rev] using hCenters
  have hDirection : ‖(r:ℂ)*(e-c)‖ ≤ r/7 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hNear hr.le).trans_eq (by ring)
  have hDecomp : C₂+(r:ℂ)*e=
      ((C₂-(w-s₂))-(C₁-(w-s₁)))+(C₁+(r:ℂ)*c)+(s₁-s₂)+(r:ℂ)*(e-c) := by ring
  have hBound : ‖C₂+(r:ℂ)*e‖ ≤ 3*r/4 := by
    rw [hDecomp]
    calc
      _ ≤ (‖C₂-(w-s₂)‖+‖C₁-(w-s₁)‖)+‖C₁+(r:ℂ)*c‖+‖s₁-s₂‖+‖(r:ℂ)*(e-c)‖ := by
        have h₁ := norm_add_le (((C₂-(w-s₂))-(C₁-(w-s₁)))+(C₁+(r:ℂ)*c)+(s₁-s₂)) ((r:ℂ)*(e-c))
        have h₂ := norm_add_le (((C₂-(w-s₂))-(C₁-(w-s₁)))+(C₁+(r:ℂ)*c)) (s₁-s₂)
        have h₃ := norm_add_le ((C₂-(w-s₂))-(C₁-(w-s₁))) (C₁+(r:ℂ)*c)
        have h₄ := norm_sub_le (C₂-(w-s₂)) (C₁-(w-s₁))
        linarith only [h₁,h₂,h₃,h₄]
      _ ≤ 3*r/4 := by linarith only [hE₁,hE₂,hAxis,hCenterRev,hDirection,hD₁,hD₂,hr]
  have heNorm : (6/7:ℝ) ≤ ‖e‖ := by
    have h := norm_sub_le e (e-c)
    rw [sub_sub_cancel,hc] at h
    linarith only [h,hNear]
  have hePos : 0 < ‖e‖ := by linarith only [heNorm]
  have heNe : e ≠ 0 := norm_pos_iff.mp hePos
  have hNormQuot : ‖C₂/e+(r:ℂ)‖ ≤ 7*r/8 := by
    rw [show C₂/e+(r:ℂ)=(C₂+(r:ℂ)*e)/e by field_simp,norm_div]
    apply (div_le_iff₀ hePos).mpr
    have h := mul_le_mul_of_nonneg_left heNorm (show 0 ≤ 7*r/8 by positivity)
    linarith only [h,hBound]
  have hReal := (Complex.re_le_norm (C₂/e+(r:ℂ))).trans hNormQuot
  simp only [Complex.add_re,Complex.ofReal_re] at hReal
  exact ⟨hBound,by linarith only [hReal]⟩

theorem dysonMorseCoordinate_descent_real_projection_eq_zero_of_positive_direction
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v κ : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    {e w : ℂ} (hκ : 0 < κ) (he : e ≠ 0)
    (hDirection : dysonSaddleHessian x u v*e^2=(κ:ℂ))
    (hw : w ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hIm : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hRe : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re) :
    (dysonSaddleMorseCoordinate x t u v w/e).re=0 := by
  let q := (finiteDysonPhase t (dysonGraphEdge t x u v) x w-
    finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re
  have hq : q ≤ 0 := by dsimp only [q];rw [Complex.sub_re];linarith only [hRe]
  have hLarge : w ∈ Metric.ball (stieltjesSpectralPoint u v) (v/100) := by
    rw [Metric.mem_ball,dist_eq_norm] at hw ⊢
    linarith only [hw,hv]
  have hPhase := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 w hLarge
  have hValue : dysonSaddleHessian x u v*(dysonSaddleMorseCoordinate x t u v w)^2/2=(q:ℂ) := by
    rw [←hPhase]
    apply Complex.ext
    · rfl
    · change (finiteDysonPhase t (dysonGraphEdge t x u v) x w).im-
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=0
      rw [hIm,sub_self]
  have hSq := complex_quadratic_axis_coordinate_sq (σ:=1) (by norm_num) hκ he
    (by simpa only [one_mul] using hDirection) (by simpa only [one_mul] using hValue)
  exact re_eq_zero_of_complex_sq_eq_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hq]) hκ.le) hSq

theorem dysonMorse_negative_projection_transfer {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ r : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hr : 0 < r) {c e w : ℂ} (hc : ‖c‖=1) (hNear : ‖e-c‖ ≤ (1/7:ℝ))
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r/100)
    (hw₁ : w ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hw₂ : w ∈ Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hAxis : ‖dysonSaddleMorseCoordinate x t u₁ v₁ w+(r:ℂ)*c‖ ≤ r/8) :
    (dysonSaddleMorseCoordinate x t u₂ v₂ w/e).re ≤ -r/8 := by
  have hs₁ : stieltjesSpectralPoint u₁ v₁ ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) :=
    Metric.mem_ball_self (by positivity)
  have hs₂ : stieltjesSpectralPoint u₂ v₂ ∈ Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400) :=
    Metric.mem_ball_self (by positivity)
  have hE₁ := norm_dysonMorseCoordinate_pair_linear_error_le x ht hv₁ hMass₁ hs₁ hw₁
  have hE₂ := norm_dysonMorseCoordinate_pair_linear_error_le x ht hv₂ hMass₂ hs₂ hw₂
  have hZero₁ : dysonSaddleMorseCoordinate x t u₁ v₁ (stieltjesSpectralPoint u₁ v₁)=0 :=
    (dysonSaddleMorseCoordinate_properties x ht hv₁ hMass₁).2.1
  have hZero₂ : dysonSaddleMorseCoordinate x t u₂ v₂ (stieltjesSpectralPoint u₂ v₂)=0 :=
    (dysonSaddleMorseCoordinate_properties x ht hv₂ hMass₂).2.1
  rw [hZero₁,sub_zero] at hE₁
  rw [hZero₂,sub_zero] at hE₂
  exact (negative_axis_projection_transfer hr hc hNear hCenters hE₁ hE₂ hAxis).2

end
end AggarwalHuang
