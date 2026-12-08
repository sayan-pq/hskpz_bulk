import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Combining a signed reflected pole bound with absolutely integrable Gaussian errors -/
namespace AggarwalHuang
open Complex MeasureTheory
noncomputable section
set_option maxHeartbeats 700000

theorem signed_pole_gaussian_assembly {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (K P G : Bool → α → ℂ) {BP BG₀ BG₁ : ℝ}
    (hEq : ∀ e,∀ᵐ p ∂μ,K e p=P e p-G e p)
    (hP : ∀ e,Integrable (P e) μ) (hG : ∀ e,Integrable (G e) μ)
    (hBP : |(∫ p,P false p-P true p ∂μ).re| ≤ BP)
    (hBG₀ : (∫ p,‖G false p‖ ∂μ) ≤ BG₀) (hBG₁ : (∫ p,‖G true p‖ ∂μ) ≤ BG₁) :
    (∀ e,Integrable (K e) μ) ∧
      |(∫ p,K false p-K true p ∂μ).re| ≤ BP+BG₀+BG₁ := by
  have hKI (e : Bool) : Integrable (K e) μ := by
    apply ((hP e).sub (hG e)).congr
    filter_upwards [hEq e] with p hp
    exact hp.symm
  refine ⟨hKI,?_⟩
  have hE : (fun p => K false p-K true p)=ᵐ[μ]
      (fun p => (P false p-P true p)-G false p+G true p) := by
    filter_upwards [hEq false,hEq true] with p h₀ h₁
    rw [h₀,h₁]
    ring
  let Q := fun p => P false p-P true p
  have hQ : Integrable Q μ := (hP false).sub (hP true)
  have hIntegral : (∫ p,K false p-K true p ∂μ)=(∫ p,Q p ∂μ)-(∫ p,G false p ∂μ)+(∫ p,G true p ∂μ) := by
    rw [integral_congr_ae hE]
    change (∫ p,(Q-G false+G true) p ∂μ)=_
    calc
      _ = (∫ p,(Q-G false) p ∂μ)+(∫ p,G true p ∂μ) := by
        simpa only [Pi.add_apply] using integral_add (hQ.sub (hG false)) (hG true)
      _ = _ := congrArg (fun z : ℂ => z+(∫ p,G true p ∂μ))
        (by simpa only [Pi.sub_apply] using integral_sub hQ (hG false))
  have h₀ : |(∫ p,G false p ∂μ).re| ≤ BG₀ :=
    ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)).trans hBG₀
  have h₁ : |(∫ p,G true p ∂μ).re| ≤ BG₁ :=
    ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)).trans hBG₁
  rw [hIntegral,Complex.add_re,Complex.sub_re]
  have hAbsSub (x y : ℝ) : |x-y| ≤ |x|+|y| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)
  calc
    _ ≤ |(∫ p,Q p ∂μ).re|+|(∫ p,G false p ∂μ).re|+|(∫ p,G true p ∂μ).re| :=
      (abs_add_le _ _).trans (add_le_add_left (hAbsSub _ _) _)
    _ ≤ BP+BG₀+BG₁ := add_le_add (add_le_add hBP h₀) h₁

end
end AggarwalHuang
