import AggarwalHuang.DysonCenteredKernelPhase
import AggarwalHuang.DysonNearRayChange
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Exact centered scaling of the finite deformed kernel
-/

namespace AggarwalHuang

open Complex MeasureTheory Set SixVertexJams.Dyson

noncomputable section

def dysonCenteredPhase {n : ℕ} (x : Fin n → ℝ) (T y b h : ℝ) (w : ℂ) : ℂ :=
  finiteDysonPhase T y x ((b:ℂ)+(h:ℂ)*w)-finiteDysonPhase T y x b

theorem measurable_dysonCenteredPhase {n : ℕ} (x : Fin n → ℝ) (T y b h : ℝ) :
    Measurable (dysonCenteredPhase x T y b h) := by
  have hPhase : Measurable (finiteDysonPhase T y x) := by
    unfold finiteDysonPhase
    apply Measurable.add (by fun_prop)
    apply Finset.measurable_sum
    intro i _
    exact Complex.measurable_log.comp (by fun_prop)
  unfold dysonCenteredPhase
  exact (hPhase.comp (by fun_prop)).sub_const _

theorem dysonCenteredPhase_recover {n : ℕ} (x : Fin n → ℝ) (T y b : ℝ)
    {h : ℝ} (hh : 0 < h) (w : ℂ) :
    dysonCenteredPhase x T y b h ((w-(b:ℂ))/(h:ℂ)) =
      finiteDysonPhase T y x w-finiteDysonPhase T y x b := by
  unfold dysonCenteredPhase
  rw [show (b:ℂ)+(h:ℂ)*((w-(b:ℂ))/(h:ℂ)) = w by
    field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
    ring]

def dysonScaledCenteredKernel {n : ℕ} (x : Fin n → ℝ) (T b E h u v : ℝ) : ℂ :=
  let y := E+T/h*u
  let z := E+T/h*v
  ((T/h:ℝ):ℂ) * Complex.exp (-finiteDysonPhase T y x b) *
    (dysonDeformedKernel T x y z:ℂ)*Complex.exp (finiteDysonPhase T z x b)

theorem dysonScaledCenteredKernel_eq_contour {a b : ℝ} (hab : a < b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} [Nonempty (Fin n)]
    {T h : ℝ} (hT : 0 < T) (hh : 0 < h) {x : Fin n → ℝ}
    (hx : StrictMono x) (hInside : ∀ i, x i ∈ Ioo a b) (E u v : ℝ) :
    dysonScaledCenteredKernel x T b E h u v =
      (2*Real.pi:ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹ * ∫ τ : ℝ,
        let W := 1+I*(τ:ℂ)
        let y := E+T/h*u
        let z := E+T/h*v
        Γ.integral (fun q =>
          Complex.exp (dysonCenteredPhase x T y b h W-
            dysonCenteredPhase x T z b h ((q-(b:ℂ))/(h:ℂ)))/((b:ℂ)+(h:ℂ)*W-q)) := by
  let y := E+T/h*u
  let z := E+T/h*v
  let C := (Real.sqrt (2*Real.pi*T))⁻¹
  let P := dysonStartingPolynomial x
  let w (a : ℝ) := (((b+h:ℝ):ℂ)+(a:ℂ)*I)
  let U (a : ℝ) := ((w a)-(b:ℂ))/(h:ℂ)
  let A := Complex.exp (finiteDysonPhase T y x b)
  let B := Complex.exp (finiteDysonPhase T z x b)
  let g (a : ℝ) := Γ.integral fun q =>
    Complex.exp (dysonCenteredPhase x T y b h (U a)-
      dysonCenteredPhase x T z b h ((q-(b:ℂ))/(h:ℂ)))/(w a-q)
  have hw (a : ℝ) : (w a).re = b+h := by simp [w,Complex.add_re,Complex.mul_re]
  have hW (a : ℝ) (i : Fin n) : w a ≠ (x i:ℂ) := by
    intro he
    have h := congrArg Complex.re he
    rw [hw,Complex.ofReal_re] at h
    linarith [(hInside i).2]
  have hL (i : Fin n) : (x i:ℂ) ∉ Γ.lower.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun s hs => (Γ.lower_im_neg s hs).ne)
  have hU (i : Fin n) : (x i:ℂ) ∉ Γ.upper.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun s hs => (Γ.upper_im_pos s hs).ne')
  have hPoint (a₀ : ℝ) (γ : DysonContourArc a b)
      (hq : ∀ i, (x i:ℂ) ∉ γ.path '' Icc a b)
      (hRe : ∀ s ∈ Icc a b, (γ.path s).re ≤ b) :
      EqOn (fun q => Complex.exp ((w a₀-(y:ℂ))^2/((2*T:ℝ):ℂ)) *
        (complexHeatDensity T ((z:ℂ)-q)*P.eval (w a₀)/((w a₀-q)*P.eval q)))
        (fun q => ((C:ℂ)*A*B⁻¹)*
          (Complex.exp (dysonCenteredPhase x T y b h (U a₀)-
            dysonCenteredPhase x T z b h ((q-(b:ℂ))/(h:ℂ)))/(w a₀-q)))
        (γ.path '' Icc a b) := by
    rintro q ⟨s,hs,rfl⟩
    dsimp only
    rw [mul_comm (Complex.exp _),dysonHeatContour_integrand_eq_phase x T y z
      (hW a₀) (fun i he => hq i (he ▸ mem_image_of_mem _ hs))
      (fun he => by have h := congrArg Complex.re he; rw [hw] at h; linarith [hRe s hs]),
      Complex.real_smul,dysonCenteredPhase_exp_gauge x T y z b]
    dsimp only [A,B,C,U]
    rw [dysonCenteredPhase_recover x T y b hh,dysonCenteredPhase_recover x T z b hh]
    ring
  have hInner (a₀ : ℝ) :
      Γ.integral (fun q => complexHeatDensity T ((z:ℂ)-q)*P.eval (w a₀)/
        ((w a₀-q)*P.eval q)) * Complex.exp ((w a₀-(y:ℂ))^2/((2*T:ℝ):ℂ)) =
        ((C:ℂ)*A*B⁻¹)*g a₀ := by
    rw [mul_comm,← Γ.integral_const_mul]
    rw [Γ.integral_congr hab.le (hPoint a₀ Γ.lower hL Γ.lower_re_le)
      (hPoint a₀ Γ.upper hU Γ.upper_re_le),Γ.integral_const_mul]
  have hRaw :
      (dysonDeformedKernel T x y z:ℂ) =
        (C:ℂ)*((2*Real.pi*I:ℂ)⁻¹*(((C:ℂ)*A*B⁻¹)*∫ a₀ : ℝ, g a₀)) := by
    rw [dysonDeformedKernel_eq_shiftedVertical_enclosingContour hab Γ hT hx hInside y z (b+h)
      (lt_add_of_pos_right _ hh),Complex.real_smul]
    congr 2
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ hInner
  have hNorm : (C:ℂ)*(C:ℂ) = ((2*Real.pi*T:ℝ):ℂ)⁻¹ := by
    rw [← pow_two,← ofReal_pow,← ofReal_inv]
    congr 1
    dsimp only [C]
    rw [inv_pow,Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hT.le)]
  have hC : (∫ a₀ : ℝ, g a₀) = (h:ℂ)*∫ τ : ℝ, g (h*τ) := by
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hh),Complex.real_smul,ofReal_inv,
      ← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'),one_mul]
  have hCoord (τ : ℝ) : U (h*τ) = 1+I*(τ:ℂ) := by
    dsimp only [U,w]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
    ring
  have hPos (τ : ℝ) : w (h*τ) = (b:ℂ)+(h:ℂ)*(1+I*(τ:ℂ)) := by
    dsimp only [w]
    push_cast
    ring
  have hIntegral : (∫ τ : ℝ, g (h*τ)) = ∫ τ : ℝ,
      let W := 1+I*(τ:ℂ)
      Γ.integral (fun q => Complex.exp (dysonCenteredPhase x T y b h W-
        dysonCenteredPhase x T z b h ((q-(b:ℂ))/(h:ℂ)))/((b:ℂ)+(h:ℂ)*W-q)) := by
    apply integral_congr_ae
    exact ae_of_all _ fun τ => by dsimp only [g]; rw [hCoord,hPos]
  have hConst :
      ((T/h:ℝ):ℂ)*(C:ℂ)*(C:ℂ)*(h:ℂ) = (2*Real.pi:ℂ)⁻¹ := by
    rw [mul_assoc (((T/h:ℝ):ℂ)),hNorm]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hT.ne',Complex.ofReal_ne_zero.mpr hh.ne',
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  change ((T/h:ℝ):ℂ)*Complex.exp (-finiteDysonPhase T y x b)*
    (dysonDeformedKernel T x y z:ℂ)*B = _
  rw [hRaw,Complex.exp_neg]
  change ((T/h:ℝ):ℂ)*A⁻¹ * ((C:ℂ)*((2*Real.pi*I:ℂ)⁻¹*(((C:ℂ)*A*B⁻¹)*∫ a₀, g a₀)))*B = _
  rw [hC]
  have hCancel : A⁻¹*A = 1 := inv_mul_cancel₀ (Complex.exp_ne_zero _)
  have hCancel' : B⁻¹*B = 1 := inv_mul_cancel₀ (Complex.exp_ne_zero _)
  calc
    _ = (((T/h:ℝ):ℂ)*(C:ℂ)*(C:ℂ)*(h:ℂ))*((2*Real.pi*I:ℂ)⁻¹*
        ((A⁻¹*A)*(B⁻¹*B)))*(∫ τ : ℝ, g (h*τ)) := by ring
    _ = _ := by
      rw [hConst,hCancel,hCancel',mul_one,mul_one,hIntegral]

end

end AggarwalHuang
