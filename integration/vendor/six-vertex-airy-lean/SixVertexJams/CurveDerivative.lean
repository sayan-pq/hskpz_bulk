import SixVertexJams.CurveIntegral
import SixVertexJams.BoundaryFreeEnergy

/-!
# The boundary free-energy derivative in the continuous regimes

Combines the explicit boundary growth base with the secant integral of
(3.17). No asymptotic conclusion is needed for the derivative of this
closed formula.
-/

namespace SixVertexJams.Spectral

open Set Filter
open scoped Topology

noncomputable section

/-- Real-axis version of the reference function in regimes D and C. -/
def continuousHReal (P : Parameters) (x : ℝ) : ℝ :=
  Real.sin (Reference.kappa P * x) / Reference.kappa P

theorem continuousHReal_pos (P : Parameters) {x : ℝ}
    (hx : x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus)) : 0 < continuousHReal P x := by
  have hκ := Reference.kappa_pos P
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hκ hx.1) ?_) hκ
  rw [← Reference.kappa_mul_gamma_sum P]
  exact mul_lt_mul_of_pos_left hx.2 hκ

theorem continuousHReal_hasDerivAt (P : Parameters) (x : ℝ) :
    HasDerivAt (continuousHReal P) (Real.cos (Reference.kappa P * x)) x := by
  change HasDerivAt (fun z => Real.sin (Reference.kappa P * z) / Reference.kappa P) _ _
  have h := ((((hasDerivAt_id' x).const_mul (Reference.kappa P)).sin).div_const
    (Reference.kappa P))
  simpa only [continuousHReal, one_mul, mul_one, div_eq_mul_inv, mul_inv_cancel_right₀
    (Reference.kappa_pos P).ne'] using! h

private theorem continuousHReal_log_derivative (P : Parameters) (x : ℝ) :
    Real.cos (Reference.kappa P * x) / continuousHReal P x =
      Reference.kappa P * Real.cot (Reference.kappa P * x) := by
  unfold continuousHReal
  rw [Real.cot_eq_cos_div_sin, div_div_eq_mul_div]
  ring

private theorem cotangentTransform_spectral_sum (P : Parameters) (x : ℝ) :
    cotangentTransform (P.gammaMinus + P.gammaPlus) x =
      1 / x - Reference.kappa P * Real.cot (Reference.kappa P * x) := by
  unfold cotangentTransform Reference.kappa
  rw [Reference.two_mul_gamma]
  have h : Real.pi * x / (P.gammaMinus + P.gammaPlus) =
      Real.pi / (P.gammaMinus + P.gammaPlus) * x := by ring
  rw [h]

private theorem cotangentTransform_pi (x : ℝ) :
    cotangentTransform Real.pi x = 1 / x - Real.cot x := by
  unfold cotangentTransform
  rw [div_self Real.pi_ne_zero, one_mul, mul_div_cancel_left₀ _ Real.pi_ne_zero]

private theorem secantExpectation_eq_logDerivative (P : Parameters) {x : ℝ}
    (hx : x ∈ Ioo 0 P.gammaMinus) (hr : P.regime ≠ .antiferroelectric) :
    spectralExpectation P (fun h => powerSecant (spectralBeta P) (spectralExponential P h)) x =
      (Parameters.cotangent P.regime (P.gammaPlus + x) - Parameters.cotangent P.regime x +
        (Real.cos (Reference.kappa P * x) / continuousHReal P x) -
        (Real.cos (Reference.kappa P * (P.gammaPlus + x)) /
          continuousHReal P (P.gammaPlus + x))) / P.kernel x := by
  rw [spectralExpectation_powerSecant_continuous P hx hr,
    cotangentTransform_spectral_sum, cotangentTransform_spectral_sum,
    continuousHReal_log_derivative, continuousHReal_log_derivative]
  congr 1
  cases h : P.regime with
  | antiferroelectric => exact False.elim (hr h)
  | critical =>
    simp [Parameters.cotangent, sine, cosine]
    ring
  | disordered =>
    simp [Parameters.cotangent, sine, cosine, ← Real.cot_eq_cos_div_sin,
      cotangentTransform_pi]
    ring

private theorem log_growthBase_eq_sum (P : Parameters) (H : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ioo 0 P.gammaMinus)
    (hH : ∀ y ∈ Ioo 0 (P.gammaMinus + P.gammaPlus), 0 < H y) :
    Real.log (BoundaryTransform.boundaryGrowthBase P H x) =
      Real.log (P.bAt x) - Real.log P.b + Real.log (H P.gammaPlus) +
        Real.log (H x) - Real.log (sine P.regime x) -
        Real.log (H (P.gammaPlus + x)) := by
  have hS : x ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hx.1, hx.2⟩
  have hSine := (Inhomogeneous.sine_positive_shift P hx).ne'
  have hH0 : H P.gammaPlus ≠ 0 :=
    (hH _ ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩).ne'
  have hH1 : H x ≠ 0 :=
    (hH _ ⟨hx.1, by linarith [hx.2, P.gammaPlus_pos]⟩).ne'
  have hH2 : H (P.gammaPlus + x) ≠ 0 :=
    (hH _ ⟨add_pos P.gammaPlus_pos hx.1, by linarith [hx.2]⟩).ne'
  unfold BoundaryTransform.boundaryGrowthBase
  rw [Real.log_mul (div_ne_zero (P.bAt_pos hS).ne' P.b_pos.ne')
      (div_ne_zero (mul_ne_zero hH0 hH1) (mul_ne_zero hSine hH2)),
    Real.log_div (P.bAt_pos hS).ne' P.b_pos.ne',
    Real.log_div (mul_ne_zero hH0 hH1) (mul_ne_zero hSine hH2),
    Real.log_mul hH0 hH1, Real.log_mul hSine hH2]
  ring

theorem hasDerivAt_log_growthBase (P : Parameters) (H : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ioo 0 P.gammaMinus)
    (hH : ∀ y ∈ Ioo 0 (P.gammaMinus + P.gammaPlus), 0 < H y)
    (hD : ∀ y ∈ Ioo 0 (P.gammaMinus + P.gammaPlus), DifferentiableAt ℝ H y) :
    HasDerivAt (fun z => Real.log (BoundaryTransform.boundaryGrowthBase P H z))
      (Parameters.cotangent P.regime (P.gammaPlus + x) - Parameters.cotangent P.regime x +
        deriv H x / H x - deriv H (P.gammaPlus + x) / H (P.gammaPlus + x)) x := by
  have hS : x ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hx.1, hx.2⟩
  have hz := (hasDerivAt_id' x).const_add P.gammaPlus
  have hb0 : HasDerivAt P.bAt (cosine P.regime (P.gammaPlus + x)) x := by
    change HasDerivAt (fun z => sine P.regime (P.gammaPlus + z)) _ _
    simpa only [Function.comp_def, mul_one] using (hasDerivAt_sine P.regime (P.gammaPlus + x)).comp x hz
  have hb := hb0.log (P.bAt_pos hS).ne'
  have hs := (hasDerivAt_sine P.regime x).log (Inhomogeneous.sine_positive_shift P hx).ne'
  have h1 : x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus) :=
    ⟨hx.1, by linarith [hx.2, P.gammaPlus_pos]⟩
  have h2 : P.gammaPlus + x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus) :=
    ⟨add_pos P.gammaPlus_pos hx.1, by linarith [hx.2]⟩
  have hH1 := (hD _ h1).hasDerivAt.log (hH _ h1).ne'
  have hH2' := ((hD _ h2).hasDerivAt.comp x hz).log (hH _ h2).ne'
  have hFinal := (((hb.sub_const (Real.log P.b)).add_const
    (Real.log (H P.gammaPlus))).add hH1 |>.sub hs).sub hH2'
  have heq := (isOpen_Ioo.eventually_mem hx).mono fun _ h => log_growthBase_eq_sum P H h hH
  convert hFinal.congr_of_eventuallyEq heq using 1
  simp only [Parameters.cotangent, Parameters.bAt, Function.comp_apply, mul_one]
  ring

/-- The free-energy derivative formula of Lemma 3.11 in regimes D and C. -/
theorem hasDerivAt_boundaryFreeEnergyCandidate_continuous (P : Parameters) {lam : ℝ}
    (hlam : 0 < lam) (hr : P.regime ≠ .antiferroelectric) :
    HasDerivAt (BoundaryTransform.boundaryFreeEnergyCandidate P (continuousHReal P))
      (spectralExpectation P (fun h => powerSecant (spectralBeta P) (spectralExponential P h))
        (P.inverse lam)) lam := by
  have hx := P.inverse_mem_open hlam
  rw [secantExpectation_eq_logDerivative P hx hr, div_eq_mul_inv]
  have h := hasDerivAt_log_growthBase P (continuousHReal P) hx
    (fun _ hy => continuousHReal_pos P hy) (fun y _ => (continuousHReal_hasDerivAt P y).differentiableAt)
  rw [(continuousHReal_hasDerivAt P (P.inverse lam)).deriv,
    (continuousHReal_hasDerivAt P (P.gammaPlus + P.inverse lam)).deriv] at h
  exact h.comp lam (P.hasDerivAt_inverse hlam)

end

end SixVertexJams.Spectral
