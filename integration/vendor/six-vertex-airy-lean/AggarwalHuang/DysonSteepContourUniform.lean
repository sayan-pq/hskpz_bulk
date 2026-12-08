import AggarwalHuang.DysonFarArcBound
import AggarwalHuang.DysonContourSplit

/-!
# Uniform estimates for the finite Dyson contour deformation
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Topology ComplexConjugate

noncomputable section

theorem dysonSaddleStep_time_div (m : ℕ) (t : ℝ) :
    (t / criticalCount m) / dysonSaddleStep m = t * dysonSaddleStep m ^ 2 := by
  have hN := (criticalCount_pos m).ne'
  have hh := (dysonSaddleStep_pos m).ne'
  have hCube := dysonSaddleStep_cube m
  rw [div_div, div_eq_iff (mul_ne_zero hN hh)]
  calc
    t = t * (dysonSaddleStep m ^ 3 * criticalCount m) := by
      rw [hCube, inv_mul_cancel₀ hN, mul_one]
    _ = _ := by ring

theorem integral_norm_dysonSteepArcVelocity_le {a b r W V L K : ℝ}
    (hab : a ≤ b) (hWidth : b - a ≤ W) (hK : 0 ≤ K)
    (hDeriv : ∀ s : ℝ, |deriv (dysonSteepCutoff b r) s| ≤ K)
    {v d : ℝ → ℝ} (hv : Continuous v) (hvB : ∀ s ∈ Icc a b, 0 ≤ v s ∧ v s ≤ V)
    (hd : IntervalIntegrable d volume a b) (hD : (∫ s in a..b, |d s|) ≤ L)
    (γ : DysonContourArc a b) {σ : ℝ} (hσ : |σ| = 1)
    (hVelocity : γ.velocity = fun s : ℝ => 1 + I *
      ((σ * dysonSteepHeightVelocity b r v d s : ℝ) : ℂ)) :
    (∫ s in a..b, ‖γ.velocity s‖) ≤ W + ((K * (V + Real.sqrt 3 * W) + Real.sqrt 3) * W + L) := by
  have hvInt : IntervalIntegrable (fun s => |dysonSteepHeightVelocity b r v d s|) volume a b :=
    (intervalIntegrable_dysonSteepHeightVelocity hab hv hd).abs
  have hBound (s : ℝ) : ‖γ.velocity s‖ ≤ 1 + |dysonSteepHeightVelocity b r v d s| := by
    rw [hVelocity]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_one,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_mul,hσ,one_mul]
  have hInt := intervalIntegral.integral_mono_on hab γ.intervalIntegrable_velocity.norm
    ((intervalIntegrable_const (c := (1:ℝ))).add hvInt) (fun s _ => hBound s)
  rw [intervalIntegral.integral_add (intervalIntegrable_const (c := (1:ℝ))) hvInt,
    intervalIntegral.integral_const,smul_eq_mul,mul_one] at hInt
  exact hInt.trans (add_le_add hWidth
    (integral_abs_dysonSteepHeightVelocity_le hab hWidth hK hDeriv hv hvB hd hD))

theorem integral_norm_dysonSteepArcVelocity_initial_le {a b r L : ℝ}
    (ha : a ≤ b - r) (hr : 0 ≤ r) (γ : DysonContourArc a b)
    (hFull : (∫ s in a..b, ‖γ.velocity s‖) ≤ L) :
    (∫ s in a..b-r, ‖γ.velocity s‖) ≤ L := by
  have hEnd := sub_le_self b hr
  have hInt := γ.intervalIntegrable_velocity.norm
  have hLeft := hInt.mono_set
    (by rw [uIcc_of_le ha,uIcc_of_le (ha.trans hEnd)]; exact Icc_subset_Icc_right hEnd)
  have hRight := hInt.mono_set
    (by rw [uIcc_of_le hEnd,uIcc_of_le (ha.trans hEnd)]; exact Icc_subset_Icc_left ha)
  rw [← intervalIntegral.integral_add_adjacent_intervals hLeft hRight] at hFull
  exact (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hEnd (fun s _ => norm_nonneg _))).trans hFull

theorem dysonInnerPhase_nearRay_lower {m : ℕ} {x : Fin (m+1) → ℝ}
    {a b d t r : ℝ} (ht : 0 < t) (hd : 0 < d) (hx : ∀ i, x i ∈ Ioo a b)
    (hDist : ∀ i, d ≤ b - x i) (hMass : finiteDysonReciprocalMoment x b 2 = criticalCount m / t)
    (hr : 0 < r) (hSmall : 24 * r ≤ d) (hAB : a < b - 2 * r)
    {v : ℝ → ℝ} (hv : Continuous v) (hvb : v b = 0)
    (hV : ∀ s ∈ Ioo a b,
      0 < v s ∧ dysonHeightMass x s (v s) = (t / criticalCount m)⁻¹)
    {ξ : ℝ} (hξ : ξ ∈ Ioc (0:ℝ) (r / dysonSaddleStep m)) (u σ : ℝ)
    (hSign : σ = 1 ∨ σ = -1) :
    let N := criticalCount m
    let T := t / N
    let h := dysonSaddleStep m
    let E := b + T * finiteDysonReciprocalMoment x b 1
    let B := 1 - I * ((σ * Real.sqrt 3 : ℝ) : ℂ)
    2 * (finiteDysonReciprocalMoment x b 3 / N) * ξ ^ 3 + u * ξ ≤
      (dysonCenteredPhase x T (E + T / h * u) b h (-(B * (ξ : ℂ)))).re := by
  intro N T h E B
  have hh : 0 < h := dysonSaddleStep_pos m
  let s := b - h * ξ
  have hs₀ : b-r ≤ s := by
    have hX := (le_div_iff₀ hh).mp hξ.2
    linarith only [hX,mul_comm h ξ]
  have hs : s ∈ Icc a b := ⟨by linarith,sub_le_self _ (mul_nonneg hh.le hξ.1.le)⟩
  have hStep : (b-s)/h = ξ := by
    dsimp only [s]
    rw [sub_sub_cancel, mul_comm h ξ, mul_div_cancel_right₀ _ hh.ne']
  have hMin : min (r/h) ((b-s)/h) = ξ := by rw [hStep, min_eq_right hξ.2]
  have hHeight : dysonSteepHeight b r v s = Real.sqrt 3 * (h * ξ) := by
    rw [dysonSteepHeight_eq_ray hr hs₀]
    dsimp only [s]
    rw [sub_sub_cancel]
  have hArg : (b:ℂ) + (h:ℂ) * (-(B * (ξ:ℂ))) =
      (s:ℂ) + I * ((σ * dysonSteepHeight b r v s : ℝ):ℂ) := by
    rw [hHeight]
    dsimp only [B,s]
    push_cast
    ring
  have hPhase := dysonInnerPhase_lower ht hd hx hDist hMass hr hSmall hAB hv hvb hV hs u σ hSign
  dsimp only at hPhase
  rw [hMin,hStep] at hPhase
  rw [dysonCenteredPhase,hArg]
  dsimp only [T,h]
  rw [dysonSaddleStep_time_div m t]
  exact hPhase

theorem dysonInnerPhase_farArc_lower {m : ℕ} {x : Fin (m+1) → ℝ}
    {a b d t r W A : ℝ} (ht : 0 < t) (hd : 0 < d) (hx : ∀ i, x i ∈ Ioo a b)
    (hDist : ∀ i, d ≤ b-x i) (hMass : finiteDysonReciprocalMoment x b 2 = criticalCount m/t)
    (hr : 0 < r) (hSmall : 24*r ≤ d) (hAB : a < b-2*r)
    {v : ℝ → ℝ} (hv : Continuous v) (hvb : v b = 0)
    (hV : ∀ s ∈ Ioo a b, 0 < v s ∧ dysonHeightMass x s (v s) = (t/criticalCount m)⁻¹)
    (hWidth : b-a ≤ W) (hMoment : A ≤ finiteDysonReciprocalMoment x b 3 / criticalCount m)
    {s : ℝ} (hs : s ∈ Icc a (b-r)) (u σ : ℝ) (hSign : σ = 1 ∨ σ = -1)
    {u₀ : ℝ} (hu₀ : u₀ ≤ u) (hScale : |u₀| * W * dysonSaddleStep m ^ 2 ≤ A * r ^ 3) :
    let N := criticalCount m
    let T := t/N
    let h := dysonSaddleStep m
    let E := b+T*finiteDysonReciprocalMoment x b 1
    let q := (s:ℂ) + I * ((σ * dysonSteepHeight b r v s : ℝ):ℂ)
    A * r ^ 3 * N ≤ (dysonCenteredPhase x T (E+T/h*u) b h ((q-(b:ℂ))/(h:ℂ))).re := by
  intro N T h E q
  have hh : 0 < h := dysonSaddleStep_pos m
  have hN : 0 < N := criticalCount_pos m
  have hCube : h ^ 3 = N⁻¹ := dysonSaddleStep_cube m
  have hSN : s ∈ Icc a b := ⟨hs.1,hs.2.trans (sub_le_self b hr.le)⟩
  have hMin : min (r/h) ((b-s)/h) = r/h := by
    apply min_eq_left
    exact div_le_div_of_nonneg_right (by linarith [hs.2]) hh.le
  have hPow : (r / h) ^ 3 = r ^ 3 * N := by rw [div_pow,hCube,div_inv_eq_mul]
  have hPhase := dysonInnerPhase_lower ht hd hx hDist hMass hr hSmall hAB hv hvb hV hSN u σ hSign
  dsimp only at hPhase
  change _ ≤ (finiteDysonPhase T (E+t*h^2*u) x q-finiteDysonPhase T (E+t*h^2*u) x b).re at hPhase
  rw [show dysonSaddleStep m = h from rfl,hMin,hPow] at hPhase
  have hDrift : -(A * r^3 * N) ≤ u * ((b-s)/h) := by
    have hLin : -(|u₀| * W) ≤ u*(b-s) := by
      have hn : 0 ≤ b - s := sub_nonneg.mpr hSN.2
      have hL := mul_le_mul_of_nonneg_right ((neg_abs_le u₀).trans hu₀) hn
      have hR := mul_le_mul_of_nonneg_left
        (show b-s ≤ W by linarith [hs.1]) (abs_nonneg u₀)
      exact (neg_le_neg hR).trans (by simpa only [neg_mul] using hL)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hh).mpr
    have hId : N*h*h^2 = 1 := by
      rw [show N*h*h^2 = N*h^3 by ring,hCube,mul_inv_cancel₀ hN.ne']
    have hScale' := mul_le_mul_of_nonneg_right hScale (mul_nonneg hN.le hh.le)
    have hLeft : |u₀| * W * h^2 * (N*h) = |u₀| * W := by
      calc
        _ = |u₀| * W * (N*h*h^2) := by ring
        _ = _ := by rw [hId,mul_one]
    rw [hLeft] at hScale'
    nlinarith only [hLin,hScale']
  have hLead := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMoment (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (pow_nonneg hr.le 3) hN.le)
  rw [dysonCenteredPhase_recover x T _ b hh]
  dsimp only [T,h] at *
  rw [dysonSaddleStep_time_div m t]
  linarith only [hPhase,hDrift,hLead]

end

end AggarwalHuang
