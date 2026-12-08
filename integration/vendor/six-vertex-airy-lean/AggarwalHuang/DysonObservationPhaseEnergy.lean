import AggarwalHuang.StieltjesHorizontalObservationArc
import AggarwalHuang.StieltjesVerticalObservationArc

/-!
# Exact phase energy on observation contours

The exponential of minus the normalized actual phase has the exact
derivative required by the contour energy.  The fundamental theorem
of calculus gives the endpoint formula and a source-independent
energy bound of one on each outward observation segment.
-/

namespace AggarwalHuang

open Complex Filter Set MeasureTheory
open scoped Interval Topology

noncomputable section

theorem integral_derivative_mul_exp_neg_eq_sub
    {a b : ℝ} (hab : a ≤ b) {P D : ℝ → ℝ}
    (hP : ContinuousOn P (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hDeriv : ∀ q ∈ Ioo a b, HasDerivAt P (D q) q) :
    (∫ q in a..b, D q*Real.exp (-P q)) = Real.exp (-P a)-Real.exp (-P b) := by
  have hPrimitive : ContinuousOn (fun q => -Real.exp (-P q)) (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hP.neg).neg
  have hPrimitiveDeriv (q : ℝ) (hq : q ∈ Ioo a b) :
      HasDerivAt (fun q => -Real.exp (-P q)) (D q*Real.exp (-P q)) q := by
    convert ((hDeriv q hq).neg.exp).neg using 1
    dsimp only [Pi.neg_apply]
    ring
  have hInt : IntervalIntegrable (fun q => D q*Real.exp (-P q)) volume a b :=
    (hD.mul (Real.continuous_exp.comp_continuousOn hP.neg)).intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hPrimitive hPrimitiveDeriv hInt
  convert h using 1
  ring

def dysonObservationSubordination {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (z : ℂ) : ℂ :=
  stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) z

def dysonObservationDerivative {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (z : ℂ) : ℂ :=
  (1-((t*criticalCount m:ℝ):ℂ)*stieltjesInverseSquareIntegral
    (dysonEmpiricalLaw x : Measure ℝ) (dysonObservationSubordination x ht z))⁻¹

def dysonHorizontalObservationPhase {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (σ E y : ℝ) : ℝ :=
  let W := fun q => dysonObservationSubordination x ht (stieltjesSpectralPoint q σ)
  ((finiteDysonPhase t E x (W y)).re+σ/t*(W y).im)-
    ((finiteDysonPhase t E x (W E)).re+σ/t*(W E).im)

def dysonVerticalObservationPhase {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (E η : ℝ) : ℝ :=
  (finiteDysonPhase t E x (dysonObservationSubordination x ht (E:ℂ))).re-
    (finiteDysonPhase t E x (dysonObservationSubordination x ht (stieltjesSpectralPoint E η))).re

theorem hasDerivAt_dysonHorizontalObservationPhase {m : ℕ} (x : Fin (m+1) → ℝ)
    {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) (E y : ℝ) :
    HasDerivAt (dysonHorizontalObservationPhase x ht σ E)
      ((y-E)/t*(dysonObservationDerivative x ht (stieltjesSpectralPoint y σ)).re) y :=
  (hasDerivAt_re_finiteDysonPhase_subordination x ht hσ E y).sub_const _

theorem dysonHorizontalObservationPhase_nonneg {m : ℕ} (x : Fin (m+1) → ℝ)
    {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) (E y : ℝ) :
    0 ≤ dysonHorizontalObservationPhase x ht σ E y :=
  sub_nonneg.mpr (re_finiteDysonPhase_subordination_min_at x ht hσ E y)

theorem continuous_dysonHorizontalObservationDerivative {m : ℕ} (x : Fin (m+1) → ℝ)
    {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) :
    Continuous (fun y => dysonObservationDerivative x ht (stieltjesSpectralPoint y σ)) :=
  continuous_stieltjesHorizontalObservationVelocity (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) hσ

/-- Exact energy on the rightward horizontal observation segment. -/
theorem integral_dysonHorizontalObservation_right_energy {m : ℕ} (x : Fin (m+1) → ℝ)
    {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) (E b : ℝ) (hEb : E ≤ b) :
    (∫ y in E..b, (y-E)/t*(dysonObservationDerivative x ht (stieltjesSpectralPoint y σ)).re*
      Real.exp (-dysonHorizontalObservationPhase x ht σ E y)) =
      1-Real.exp (-dysonHorizontalObservationPhase x ht σ E b) := by
  have hP : Continuous (dysonHorizontalObservationPhase x ht σ E) :=
    continuous_iff_continuousAt.mpr fun y => (hasDerivAt_dysonHorizontalObservationPhase x ht hσ E y).continuousAt
  have hD : Continuous (fun y => (y-E)/t*
      (dysonObservationDerivative x ht (stieltjesSpectralPoint y σ)).re) :=
    ((continuous_id.sub continuous_const).div_const t).mul
      (Complex.continuous_re.comp (continuous_dysonHorizontalObservationDerivative x ht hσ))
  have h := integral_derivative_mul_exp_neg_eq_sub hEb hP.continuousOn hD.continuousOn
    (fun y _ => hasDerivAt_dysonHorizontalObservationPhase x ht hσ E y)
  simpa only [dysonHorizontalObservationPhase,sub_self,neg_zero,Real.exp_zero] using h

/-- Exact positive energy on the leftward horizontal observation
segment, written as an increasing interval integral. -/
theorem integral_dysonHorizontalObservation_left_energy {m : ℕ} (x : Fin (m+1) → ℝ)
    {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) (a E : ℝ) (haE : a ≤ E) :
    (∫ y in a..E, (E-y)/t*(dysonObservationDerivative x ht (stieltjesSpectralPoint y σ)).re*
      Real.exp (-dysonHorizontalObservationPhase x ht σ E y)) =
      1-Real.exp (-dysonHorizontalObservationPhase x ht σ E a) := by
  have hP : Continuous (dysonHorizontalObservationPhase x ht σ E) :=
    continuous_iff_continuousAt.mpr fun y => (hasDerivAt_dysonHorizontalObservationPhase x ht hσ E y).continuousAt
  have hD : Continuous (fun y => (y-E)/t*
      (dysonObservationDerivative x ht (stieltjesSpectralPoint y σ)).re) :=
    ((continuous_id.sub continuous_const).div_const t).mul
      (Complex.continuous_re.comp (continuous_dysonHorizontalObservationDerivative x ht hσ))
  have h := integral_derivative_mul_exp_neg_eq_sub haE hP.continuousOn hD.continuousOn
    (fun y _ => hasDerivAt_dysonHorizontalObservationPhase x ht hσ E y)
  have hNeg (y : ℝ) : (E-y)/t*(dysonObservationDerivative x ht (stieltjesSpectralPoint y σ)).re*
      Real.exp (-dysonHorizontalObservationPhase x ht σ E y) =
      -((y-E)/t*(dysonObservationDerivative x ht (stieltjesSpectralPoint y σ)).re*
        Real.exp (-dysonHorizontalObservationPhase x ht σ E y)) := by ring
  simp_rw [hNeg]
  rw [intervalIntegral.integral_neg,h]
  simp only [dysonHorizontalObservationPhase,sub_self,neg_zero,Real.exp_zero]
  ring

theorem dysonHorizontalObservation_right_energy_mem_Icc {m : ℕ} (x : Fin (m+1) → ℝ)
    {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) (E b : ℝ) (hEb : E ≤ b) :
    (∫ y in E..b, (y-E)/t*(dysonObservationDerivative x ht (stieltjesSpectralPoint y σ)).re*
      Real.exp (-dysonHorizontalObservationPhase x ht σ E y)) ∈ Icc (0:ℝ) 1 := by
  rw [integral_dysonHorizontalObservation_right_energy x ht hσ E b hEb]
  have hExp : Real.exp (-dysonHorizontalObservationPhase x ht σ E b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (dysonHorizontalObservationPhase_nonneg x ht hσ E b))
  exact ⟨by linarith only [hExp],by linarith only [Real.exp_pos (-dysonHorizontalObservationPhase x ht σ E b)]⟩

theorem dysonHorizontalObservation_left_energy_mem_Icc {m : ℕ} (x : Fin (m+1) → ℝ)
    {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) (a E : ℝ) (haE : a ≤ E) :
    (∫ y in a..E, (E-y)/t*(dysonObservationDerivative x ht (stieltjesSpectralPoint y σ)).re*
      Real.exp (-dysonHorizontalObservationPhase x ht σ E y)) ∈ Icc (0:ℝ) 1 := by
  rw [integral_dysonHorizontalObservation_left_energy x ht hσ a E haE]
  have hExp : Real.exp (-dysonHorizontalObservationPhase x ht σ E a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (dysonHorizontalObservationPhase_nonneg x ht hσ E a))
  exact ⟨by linarith only [hExp],by linarith only [Real.exp_pos (-dysonHorizontalObservationPhase x ht σ E a)]⟩

theorem hasDerivAt_dysonVerticalObservationPhase {m : ℕ} (x : Fin (m+1) → ℝ)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) (E : ℝ) :
    HasDerivAt (dysonVerticalObservationPhase x ht E)
      (η/t*(dysonObservationDerivative x ht (stieltjesSpectralPoint E η)).re) η := by
  convert (hasDerivAt_re_finiteDysonPhase_verticalObservation x ht hη E).const_sub
    (finiteDysonPhase t E x (dysonObservationSubordination x ht (E:ℂ))).re using 1
  · rfl
  · dsimp only [dysonObservationDerivative,dysonObservationSubordination]
    ring

theorem continuous_dysonVerticalObservationPhase {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) : Continuous (dysonVerticalObservationPhase x ht E) := by
  apply continuous_const.sub
  apply continuous_iff_continuousAt.mpr
  intro q
  have hPath : ContinuousAt (fun q => dysonObservationSubordination x ht (stieltjesSpectralPoint E q)) q :=
    (continuous_stieltjesVerticalObservationPath (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) E).continuousAt
  have hPhase : ContinuousAt (fun z => (finiteDysonPhase t E x z).re)
      (dysonObservationSubordination x ht (stieltjesSpectralPoint E q)) :=
    continuousAt_re_finiteDysonPhase x t E
      (fun i => stieltjesSubordination_dyson_ne_node x ht (stieltjesSpectralPoint E q) i)
  exact ContinuousAt.comp (g := fun z : ℂ => (finiteDysonPhase t E x z).re)
    (f := fun q : ℝ => dysonObservationSubordination x ht (stieltjesSpectralPoint E q)) hPhase hPath

theorem continuousAt_dysonVerticalObservationDerivative {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ)
    (hPos : 0 < (dysonObservationSubordination x ht (E:ℂ)).im)
    {q : ℝ} (hq : 0 ≤ q) :
    ContinuousAt (fun q => dysonObservationDerivative x ht (stieltjesSpectralPoint E q)) q := by
  have hEq : (fun q => dysonObservationDerivative x ht (stieltjesSpectralPoint E q)) =
      (fun q => -I*stieltjesVerticalObservationVelocity (dysonEmpiricalLaw x : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) E q) := by
    funext q
    simp only [stieltjesVerticalObservationVelocity,stieltjesVerticalObservationPath,
      dysonObservationDerivative,dysonObservationSubordination,←mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]
  rw [hEq]
  exact (continuousAt_stieltjesVerticalObservationVelocity (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) E hPos hq).const_mul (-I)

/-- Exact energy on the vertical observation segment.  Initial
positive height gives continuous velocity at the real endpoint. -/
theorem integral_dysonVerticalObservation_energy {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ)
    (hPos : 0 < (dysonObservationSubordination x ht (E:ℂ)).im)
    {B : ℝ} (hB : 0 ≤ B) :
    (∫ η in (0:ℝ)..B, η/t*(dysonObservationDerivative x ht (stieltjesSpectralPoint E η)).re*
      Real.exp (-dysonVerticalObservationPhase x ht E η)) =
      1-Real.exp (-dysonVerticalObservationPhase x ht E B) := by
  have hD : ContinuousOn (fun η => η/t*(dysonObservationDerivative x ht
      (stieltjesSpectralPoint E η)).re) (Icc 0 B) := by
    intro q hq
    exact (continuousAt_id.div_const t).mul
      ((Complex.continuous_re.continuousAt.comp (continuousAt_dysonVerticalObservationDerivative x ht E hPos hq.1)))
      |>.continuousWithinAt
  have h := integral_derivative_mul_exp_neg_eq_sub hB
    (continuous_dysonVerticalObservationPhase x ht E).continuousOn hD
    (fun η hη => hasDerivAt_dysonVerticalObservationPhase x ht hη.1 E)
  simpa only [dysonVerticalObservationPhase,stieltjesSpectralPoint,Complex.ofReal_zero,
    zero_mul,add_zero,sub_self,neg_zero,Real.exp_zero] using h

theorem dysonVerticalObservation_energy_mem_Icc {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ)
    (hPos : 0 < (dysonObservationSubordination x ht (E:ℂ)).im)
    {B : ℝ} (hB : 0 ≤ B) :
    (∫ η in (0:ℝ)..B, η/t*(dysonObservationDerivative x ht (stieltjesSpectralPoint E η)).re*
      Real.exp (-dysonVerticalObservationPhase x ht E η)) ∈ Icc (0:ℝ) 1 := by
  rw [integral_dysonVerticalObservation_energy x ht E hPos hB]
  have hPhase : 0 ≤ dysonVerticalObservationPhase x ht E B := by
    have h := re_finiteDysonPhase_verticalObservation_quadratic_le x ht hB E
    dsimp only [dysonVerticalObservationPhase,dysonObservationSubordination,stieltjesSpectralPoint]
    simp only [stieltjesSpectralPoint,Complex.ofReal_zero,zero_mul,add_zero] at h
    have hSquare : 0 ≤ B^2/(4*t) := by positivity
    linarith only [h,hSquare]
  have hExp : Real.exp (-dysonVerticalObservationPhase x ht E B) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hPhase)
  exact ⟨by linarith only [hExp],by linarith only [Real.exp_pos (-dysonVerticalObservationPhase x ht E B)]⟩

end
end AggarwalHuang
