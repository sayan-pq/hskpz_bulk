import AggarwalHuang.StieltjesDerivatives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Derivative of the inverse characteristic on the real axis
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

def stieltjesCharacteristic (μ : Measure ℝ) (τ : ℝ) (w : ℂ) : ℂ :=
  w-(τ:ℂ)*stieltjesTransform μ w

theorem hasDerivAt_stieltjesCharacteristic (μ : Measure ℝ) [IsFiniteMeasure μ] (τ : ℝ)
    {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (stieltjesCharacteristic μ τ)
      (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ w) w := by
  have h : HasDerivAt (stieltjesTransform μ) (stieltjesInverseSquareIntegral μ w) w := by
    simpa only [stieltjesTransform,stieltjesInverseSquareIntegral,stieltjesPowerIntegral,
      stieltjesPowerIntegrand,Nat.zero_add,Nat.cast_one,one_mul] using
      hasDerivAt_stieltjesPowerIntegral μ 0 hw
  exact (hasDerivAt_id w).sub (h.const_mul (τ:ℂ))

theorem hasDerivAt_inverseStieltjesCharacteristic
    (μ : Measure ℝ) [IsFiniteMeasure μ] (τ : ℝ) {w : ℝ → ℂ} {x : ℝ}
    (hw : 0 < (w x).im) (hCont : ContinuousAt w x)
    (hEq : ∀ᶠ y in 𝓝 x, stieltjesCharacteristic μ τ (w y) = (y:ℂ))
    (hNZ : 1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (w x) ≠ 0) :
    HasDerivAt w (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (w x))⁻¹ x := by
  let F := stieltjesCharacteristic μ τ
  let U := {z : ℂ | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hDiff : DifferentiableOn ℂ F U := fun z hz =>
    (hasDerivAt_stieltjesCharacteristic μ τ hz).differentiableAt.differentiableWithinAt
  have hHol : ContDiffAt ℂ 1 F (w x) :=
    (hDiff.analyticAt (hU.mem_nhds hw)).contDiffAt
  have hF := hasDerivAt_stieltjesCharacteristic μ τ hw
  have hF' := hF.hasFDerivAt_equiv hNZ
  let G := hHol.toOpenPartialHomeomorph F hF' one_ne_zero
  have hSrc : w x ∈ G.source := hHol.mem_toOpenPartialHomeomorph_source hF' one_ne_zero
  have hAt : F (w x) = (x:ℂ) := hEq.self_of_nhds
  have hTarget : (x:ℂ) ∈ G.target :=
    hAt ▸ hHol.image_mem_toOpenPartialHomeomorph_target hF' one_ne_zero
  have hIx : G.symm (x:ℂ) = w x := by
    rw [← hAt]
    exact G.left_inv hSrc
  have hDeriv : HasDerivAt G.symm (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (w x))⁻¹ (x:ℂ) := by
    apply G.hasDerivAt_symm hTarget hNZ
    rw [hIx]
    exact hF
  have hN : ∀ᶠ y in 𝓝 x, w y ∈ G.source :=
    hCont.preimage_mem_nhds (G.open_source.mem_nhds hSrc)
  have he : w =ᶠ[𝓝 x] (fun y : ℝ => G.symm (y:ℂ)) := by
    filter_upwards [hN,hEq] with y hy he
    change F (w y) = (y:ℂ) at he
    rw [← he]
    exact (G.left_inv hy).symm
  exact hDeriv.comp_ofReal.congr_of_eventuallyEq he

/-- The characteristic stability estimate (24.50) gives the cubic
density modulus used in the lower bound part of Lemma 24.7. -/
theorem abs_deriv_density_le_of_stieltjesCharacteristic
    (μ : Measure ℝ) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ) {w : ℝ → ℂ} {x : ℝ}
    (hw : 0 < (w x).im) (hCont : ContinuousAt w x)
    (hEq : ∀ᶠ y in 𝓝 x, stieltjesCharacteristic μ τ (w y) = (y:ℂ))
    {α : ℝ} (hα : 0 < α)
    (hStability : α*((w x).im)^2 ≤ ‖1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (w x)‖) :
    let ρ := fun y => (w y).im/(Real.pi*τ)
    DifferentiableAt ℝ ρ x ∧
      |deriv ρ x| ≤ ((Real.pi*τ)^3*α)⁻¹/(ρ x)^2 := by
  intro ρ
  let D := 1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (w x)
  have hp : 0 < Real.pi*τ := mul_pos Real.pi_pos hτ
  have hαw : 0 < α*((w x).im)^2 := mul_pos hα (pow_pos hw 2)
  have hNZ : D ≠ 0 := norm_pos_iff.mp (hαw.trans_le hStability)
  have hDeriv := hasDerivAt_inverseStieltjesCharacteristic μ τ hw hCont hEq hNZ
  have hIm : HasDerivAt (fun y => (w y).im) (D⁻¹).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hDeriv
  have hρ : HasDerivAt ρ ((D⁻¹).im/(Real.pi*τ)) x := hIm.div_const _
  refine ⟨hρ.differentiableAt,?_⟩
  rw [hρ.deriv,abs_div,abs_of_pos hp]
  have hn := (Complex.abs_im_le_norm D⁻¹).trans_eq (norm_inv D)
  refine (div_le_div_of_nonneg_right
    (hn.trans ((inv_le_inv₀ (hαw.trans_le hStability) hαw).mpr hStability)) hp.le).trans_eq ?_
  change (α * (w x).im^2)⁻¹/(Real.pi*τ) = _/((w x).im/(Real.pi*τ))^2
  field_simp [hα.ne',hp.ne',hw.ne']

end

end AggarwalHuang
