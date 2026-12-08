import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The complex phase of the geometric PNG kernel

For homogeneous weights with geometric parameter `a²`, the split
contour kernel has factors built from `log (1 - a exp w)`. In logarithmic
coordinates its phase separates into an odd cubic term, an even quadratic
term from the time displacement, and the linear spatial displacement.
-/

namespace SixVertexJams.GeometricLPP

open Filter Asymptotics
open scoped Topology

noncomputable section

def pngLog (a : ℝ) (w : ℂ) : ℂ := Complex.log (1 - (a : ℂ) * Complex.exp w)

def pngHeightConstant (a : ℝ) : ℝ := 2 * a / (1 - a)

def pngCubicConstant (a : ℝ) : ℝ := a * (1 + a) / (1 - a)^3

def pngQuadraticConstant (a : ℝ) : ℝ := a / (1 - a)^2

private theorem pngLog_analytic {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    AnalyticAt ℂ (pngLog a) 0 := by
  unfold pngLog
  have h : AnalyticAt ℂ (fun w : ℂ => 1 - (a : ℂ) * Complex.exp w) 0 := by fun_prop
  apply h.clog
  rw [Complex.exp_zero, mul_one, sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by simpa [abs_of_pos ha] using ha')

theorem pngLog_derivatives {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    iteratedDeriv 1 (pngLog a) 0 = -(a : ℂ) / (1 - (a : ℂ)) ∧
    iteratedDeriv 2 (pngLog a) 0 = -(pngQuadraticConstant a : ℂ) ∧
    iteratedDeriv 3 (pngLog a) 0 = -(pngCubicConstant a : ℂ) := by
  let p (w : ℂ) := (a : ℂ) * Complex.exp w
  let d₁ (w : ℂ) := -(p w) / (1 - p w)
  let d₂ (w : ℂ) := -(p w) / (1 - p w)^2
  let d₃ (w : ℂ) := -(p w * (1 + p w)) / (1 - p w)^3
  have hp₀ : p 0 = (a : ℂ) := by simp [p]
  have hp (w : ℂ) : HasDerivAt p (p w) w := (Complex.hasDerivAt_exp w).const_mul _
  have hNear : ∀ᶠ w in 𝓝 (0 : ℂ), ‖p w‖ < 1 := by
    apply (hp 0).continuousAt.norm.eventually_lt continuousAt_const
    simpa [hp₀, abs_of_pos ha] using ha'
  have hSlit (w : ℂ) (hw : ‖p w‖ < 1) : 1 - p w ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by simpa using hw)
  have hLog (w : ℂ) (hw : ‖p w‖ < 1) : HasDerivAt (pngLog a) (d₁ w) w := by
    simpa [pngLog, d₁] using (((hasDerivAt_const w (1 : ℂ)).sub (hp w)).clog (hSlit w hw))
  have hD₁ (w : ℂ) (hw : ‖p w‖ < 1) : HasDerivAt d₁ (d₂ w) w := by
    have h := Complex.slitPlane_ne_zero (hSlit w hw)
    apply (((hp w).neg).div ((hasDerivAt_const w (1 : ℂ)).sub (hp w)) h).congr_deriv
    simp only [d₂, zero_sub, Pi.sub_apply, Pi.neg_apply]
    field_simp [h]
    ring
  have hD₂ (w : ℂ) (hw : ‖p w‖ < 1) : HasDerivAt d₂ (d₃ w) w := by
    have h := Complex.slitPlane_ne_zero (hSlit w hw)
    apply (((hp w).neg).div (((hasDerivAt_const w (1 : ℂ)).sub (hp w)).pow 2)
      (pow_ne_zero _ h)).congr_deriv
    simp only [d₃, zero_sub, show (2 - 1 : ℕ) = 1 by decide, pow_one, Nat.cast_ofNat,
      Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]
    field_simp [h]
    ring
  have h₁ : deriv (pngLog a) =ᶠ[𝓝 (0 : ℂ)] d₁ := hNear.mono fun w hw => (hLog w hw).deriv
  have h₂ : iteratedDeriv 2 (pngLog a) =ᶠ[𝓝 (0 : ℂ)] d₂ := by
    filter_upwards [h₁.deriv, hNear] with w hh hw
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hh, (hD₁ w hw).deriv]
  have h₃ : iteratedDeriv 3 (pngLog a) =ᶠ[𝓝 (0 : ℂ)] d₃ := by
    filter_upwards [h₂.deriv, hNear] with w hh hw
    rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, hh, (hD₂ w hw).deriv]
  rw [iteratedDeriv_one, h₁.eq_of_nhds, h₂.eq_of_nhds, h₃.eq_of_nhds]
  simp only [d₁, d₂, d₃, hp₀, pngQuadraticConstant, pngCubicConstant]
  push_cast
  simp [neg_div]

private theorem analyticAt_pngTaylor {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (n : ℕ) :
    (fun w => F w - ∑ i ∈ Finset.range n, ((i.factorial : ℂ)⁻¹ * iteratedDeriv i F 0) * w^i)
      =O[𝓝 0] fun w => ‖w‖^n := by
  obtain ⟨p, r, h⟩ := hF
  have hp (w : ℂ) (i : ℕ) : p i (fun _ : Fin i => w) =
      ((i.factorial : ℂ)⁻¹ * iteratedDeriv i F 0) * w^i := by
    have hi := h.factorial_smul (y := w) i
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at hi
    have hf : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    calc
      _ = (i.factorial : ℂ)⁻¹ * ((i.factorial : ℂ) * p i (fun _ : Fin i => w)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]
      _ = _ := by rw [hi]; ring
  have hP : HasFPowerSeriesAt F p 0 := ⟨r, h⟩
  simpa only [zero_add, FormalMultilinearSeries.partialSum, hp] using hP.isBigO_sub_partialSum_pow n

theorem pngLog_taylor {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (fun w => pngLog a w - pngLog a 0 +
      (a : ℂ) / (1 - a) * w + (pngQuadraticConstant a : ℂ) / 2 * w^2 +
      (pngCubicConstant a : ℂ) / 6 * w^3)
      =O[𝓝 0] fun w => ‖w‖^4 := by
  obtain ⟨h₁, h₂, h₃⟩ := pngLog_derivatives ha ha'
  convert analyticAt_pngTaylor (pngLog_analytic ha ha') 4 using 1
  funext w
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  simp [iteratedDeriv_zero, h₁, h₂, h₃, Nat.factorial]
  ring

def pngOddPhase (a : ℝ) (w : ℂ) : ℂ :=
  pngLog a (-w) - pngLog a w - (pngHeightConstant a : ℂ) * w

def pngEvenPhase (a : ℝ) (w : ℂ) : ℂ :=
  pngLog a (-w) + pngLog a w - 2 * pngLog a 0

theorem pngOddPhase_remainder {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (fun w => pngOddPhase a w - (pngCubicConstant a : ℂ) / 3 * w^3)
      =O[𝓝 0] fun w => ‖w‖^4 := by
  have h := pngLog_taylor ha ha'
  have hn : Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg : Continuous (fun w : ℂ => -w)).continuousAt.tendsto (x := 0)
  have h' : (fun w => pngLog a (-w) - pngLog a 0 +
      (a : ℂ) / (1 - a) * (-w) + (pngQuadraticConstant a : ℂ) / 2 * (-w)^2 +
      (pngCubicConstant a : ℂ) / 6 * (-w)^3) =O[𝓝 0] fun w => ‖w‖^4 := by
    simpa only [Function.comp_def, norm_neg] using h.comp_tendsto hn
  have h'' := h'.sub h
  convert h'' using 1
  funext w
  simp only [pngOddPhase, pngHeightConstant]
  push_cast
  ring

theorem pngEvenPhase_remainder {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (fun w => pngEvenPhase a w + (pngQuadraticConstant a : ℂ) * w^2)
      =O[𝓝 0] fun w => ‖w‖^4 := by
  have h := pngLog_taylor ha ha'
  have hn : Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg : Continuous (fun w : ℂ => -w)).continuousAt.tendsto (x := 0)
  have h' : (fun w => pngLog a (-w) - pngLog a 0 +
      (a : ℂ) / (1 - a) * (-w) + (pngQuadraticConstant a : ℂ) / 2 * (-w)^2 +
      (pngCubicConstant a : ℂ) / 6 * (-w)^3) =O[𝓝 0] fun w => ‖w‖^4 := by
    simpa only [Function.comp_def, norm_neg] using h.comp_tendsto hn
  have h'' := h'.add h
  convert h'' using 1
  funext w
  simp only [pngEvenPhase]
  ring

end

end SixVertexJams.GeometricLPP
