import SixVertexJams.PowerSecant
import SixVertexJams.ReferenceBounds

/-!
# The arctic-curve derivative integral in the continuous regimes

This file folds the moment integral at zero and evaluates it by the
cotangent expansion in (3.17).
-/

namespace SixVertexJams.Spectral

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The power in (3.15). -/
def spectralBeta (P : Parameters) : ℝ :=
  (P.gammaMinus + P.gammaPlus) / P.gammaPlus

theorem spectralBeta_gt_one (P : Parameters) : 1 < spectralBeta P := by
  apply (lt_div_iff₀ P.gammaPlus_pos).2
  linarith [P.gammaMinus_pos]

theorem powerSecant_spectralExponential (P : Parameters) {x : ℝ} (hx : x ≠ 0) :
    powerSecant (spectralBeta P) (spectralExponential P x) =
      (Real.exp (-P.gammaPlus * x) - 1) /
        (Real.exp (-(P.gammaMinus + P.gammaPlus) * x) - 1) := by
  have hx' : spectralExponential P x ≠ 1 := by
    rw [spectralExponential, ne_eq, Real.exp_eq_one_iff]
    exact mul_ne_zero (neg_ne_zero.mpr P.gammaPlus_pos.ne') hx
  rw [powerSecant, if_neg hx']
  unfold spectralExponential
  rw [← Real.exp_mul]
  have hB : -P.gammaPlus * x * spectralBeta P = -(P.gammaMinus + P.gammaPlus) * x := by
    unfold spectralBeta
    field_simp [P.gammaPlus_pos.ne']
  rw [hB]

def foldedDensityFactor (P : Parameters) (x : ℝ) : ℝ :=
  if P.regime = .disordered then
    Real.exp (Reference.gamma P * x) *
      (Real.sinh ((Real.pi / 2 - Reference.gamma P) * x) / Real.sinh ((Real.pi / 2) * x))
  else 1

private theorem density_positive_half (P : Parameters) {x : ℝ} (hx : 0 < x) :
    Reference.density P x = Real.exp (-P.gammaMinus * x) * foldedDensityFactor P x := by
  by_cases h : P.regime = .disordered
  · rw [Reference.density, if_pos h, if_neg hx.ne', foldedDensityFactor, if_pos h]
    unfold disorderedTiltedDensity Reference.gamma
    simp only [add_zero, ← mul_assoc, ← Real.exp_add]
    have hA : (Real.pi - P.gammaMinus - P.gammaPlus) / 2 =
        Real.pi / 2 - (P.gammaMinus + P.gammaPlus) / 2 := by ring
    rw [hA]
    congr 2
    ring
  · rw [Reference.density_eq_tiltedDensity P h, foldedDensityFactor, if_neg h, mul_one]
    simp only [tiltedDensity, zero_mul, Real.exp_zero, one_mul, abs_of_pos hx]
    congr 1
    ring

private theorem density_negative_half (P : Parameters) {x : ℝ} (hx : 0 < x) :
    Reference.density P (-x) = Real.exp (-P.gammaPlus * x) * foldedDensityFactor P x := by
  by_cases h : P.regime = .disordered
  · rw [Reference.density, if_pos h, if_neg (neg_ne_zero.mpr hx.ne'), foldedDensityFactor, if_pos h]
    unfold disorderedTiltedDensity Reference.gamma
    simp only [add_zero, mul_neg, Real.sinh_neg, neg_div_neg_eq, ← mul_assoc, ← Real.exp_add]
    have hA : (Real.pi - P.gammaMinus - P.gammaPlus) / 2 =
        Real.pi / 2 - (P.gammaMinus + P.gammaPlus) / 2 := by ring
    rw [hA]
    congr 2
    ring
  · rw [Reference.density_eq_tiltedDensity P h, foldedDensityFactor, if_neg h, mul_one]
    simp only [tiltedDensity, zero_mul, Real.exp_zero, one_mul, abs_neg, abs_of_pos hx]
    congr 1
    ring

def secantDensity (P : Parameters) (u x : ℝ) : ℝ :=
  Reference.density P x * (powerSecant (spectralBeta P) (spectralExponential P x) *
    Real.exp (u * x))

theorem folded_secantDensity (P : Parameters) (u : ℝ) {x : ℝ} (hx : 0 < x) :
    secantDensity P u x + secantDensity P u (-x) =
      (cotangentIntegrand (P.gammaMinus + P.gammaPlus) (P.gammaPlus + u) x -
        cotangentIntegrand (P.gammaMinus + P.gammaPlus) u x) * foldedDensityFactor P x := by
  let G := Real.exp (P.gammaPlus * x)
  let U := Real.exp (u * x)
  let S := P.gammaMinus + P.gammaPlus
  let B := Real.exp (S * x)
  have hBpos : 1 < B := Real.one_lt_exp_iff.mpr (mul_pos (add_pos P.gammaMinus_pos P.gammaPlus_pos) hx)
  have hB0 : B ≠ 0 := Real.exp_ne_zero _
  have hB1 : B - 1 ≠ 0 := (sub_pos.mpr hBpos).ne'
  have hB1'' : 1 - B ≠ 0 := (sub_neg.mpr hBpos).ne
  have hB1' : B⁻¹ - 1 ≠ 0 := (sub_neg.mpr ((inv_lt_one₀ (by
    exact Real.exp_pos _ : 0 < B)).mpr hBpos)).ne
  have hG0 : G ≠ 0 := Real.exp_ne_zero _
  have hU0 : U ≠ 0 := Real.exp_ne_zero _
  have hPos : Real.exp (-P.gammaMinus * x) * U = (U * G) / B := by
    unfold U G B S
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have hNeg : Real.exp (-P.gammaPlus * x) = G⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hSNeg : Real.exp (-S * x) = B⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hPlus : Real.exp ((P.gammaPlus + u) * x) = U * G := by
    unfold U G
    rw [← Real.exp_add]
    congr 1
    ring
  unfold secantDensity
  rw [density_positive_half P hx, density_negative_half P hx,
    powerSecant_spectralExponential P hx.ne',
    powerSecant_spectralExponential P (neg_ne_zero.mpr hx.ne')]
  change (Real.exp (-P.gammaMinus * x) * foldedDensityFactor P x) *
      ((Real.exp (-P.gammaPlus * x) - 1) / (Real.exp (-S * x) - 1) * U) +
    (Real.exp (-P.gammaPlus * x) * foldedDensityFactor P x) *
      ((Real.exp (-P.gammaPlus * -x) - 1) / (Real.exp (-S * -x) - 1) *
        Real.exp (u * -x)) = _
  rw [show -P.gammaPlus * -x = P.gammaPlus * x by ring,
    show -S * -x = S * x by ring, mul_neg, Real.exp_neg, hNeg, hSNeg]
  unfold cotangentIntegrand
  rw [Real.sinh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_neg, hPlus]
  change (Real.exp (-P.gammaMinus * x) * foldedDensityFactor P x) *
      ((G⁻¹ - 1) / (B⁻¹ - 1) * U) +
    (G⁻¹ * foldedDensityFactor P x) * ((G - 1) / (B - 1) * U⁻¹) =
      (2 * ((U * G - (U * G)⁻¹) / 2) / (B - 1) -
       2 * ((U - U⁻¹) / 2) / (B - 1)) * foldedDensityFactor P x
  rw [show (Real.exp (-P.gammaMinus * x) * foldedDensityFactor P x) *
      ((G⁻¹ - 1) / (B⁻¹ - 1) * U) =
      (Real.exp (-P.gammaMinus * x) * U) *
        ((G⁻¹ - 1) / (B⁻¹ - 1)) * foldedDensityFactor P x by ring, hPos]
  field_simp [hB0, hB1, hB1', hB1'', hG0, hU0]
  ring

private theorem foldedDensityFactor_disordered_div (P : Parameters) (hr : P.regime = .disordered)
    {x : ℝ} (hx : 0 < x) :
    foldedDensityFactor P x / (Real.exp ((P.gammaMinus + P.gammaPlus) * x) - 1) =
      1 / (Real.exp ((P.gammaMinus + P.gammaPlus) * x) - 1) -
        1 / (Real.exp (Real.pi * x) - 1) := by
  let a := Reference.gamma P * x
  let b := (Real.pi / 2) * x
  let A := Real.exp a
  let B := Real.exp b
  have hapos : 0 < a := mul_pos (Reference.gamma_pos P) hx
  have hbpos : 0 < b := mul_pos (by positivity) hx
  have hA2 : Real.exp ((P.gammaMinus + P.gammaPlus) * x) = A ^ 2 := by
    rw [show (P.gammaMinus + P.gammaPlus) * x = a + a by
      unfold a Reference.gamma; ring, Real.exp_add, pow_two]
  have hB2 : Real.exp (Real.pi * x) = B ^ 2 := by
    rw [show Real.pi * x = b + b by unfold b; ring, Real.exp_add, pow_two]
  have hA2' : A ^ 2 - 1 ≠ 0 := (sub_pos.mpr (hA2 ▸
    Real.one_lt_exp_iff.mpr (mul_pos (add_pos P.gammaMinus_pos P.gammaPlus_pos) hx))).ne'
  have hB2' : B ^ 2 - 1 ≠ 0 := (sub_pos.mpr (hB2 ▸
    Real.one_lt_exp_iff.mpr (mul_pos Real.pi_pos hx))).ne'
  have hDen : B - B⁻¹ ≠ 0 := by
    change Real.exp b - (Real.exp b)⁻¹ ≠ 0
    rw [← Real.exp_neg]
    exact (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))).ne'
  rw [foldedDensityFactor, if_pos hr, hA2, hB2]
  rw [show (Real.pi / 2 - Reference.gamma P) * x = b - a by unfold a b; ring]
  change (A * (Real.sinh (b - a) / Real.sinh b)) / (A ^ 2 - 1) = _
  rw [Real.sinh_eq, Real.sinh_eq, Real.exp_sub, show -(b - a) = a - b by ring,
    Real.exp_sub, Real.exp_neg]
  change (A * (((B / A - A / B) / 2) / ((B - B⁻¹) / 2))) / (A ^ 2 - 1) = _
  field_simp [hA2', hB2', hDen, (show A ≠ 0 from Real.exp_ne_zero _),
    (show B ≠ 0 from Real.exp_ne_zero _)]
  ring

private theorem folded_secantDensity_critical (P : Parameters) (hr : P.regime = .critical)
    (u : ℝ) {x : ℝ} (hx : 0 < x) :
    secantDensity P u x + secantDensity P u (-x) =
      cotangentIntegrand (P.gammaMinus + P.gammaPlus) (P.gammaPlus + u) x -
        cotangentIntegrand (P.gammaMinus + P.gammaPlus) u x := by
  rw [folded_secantDensity P u hx, foldedDensityFactor, if_neg (by simp [hr]), mul_one]

private theorem folded_secantDensity_disordered (P : Parameters) (hr : P.regime = .disordered)
    (u : ℝ) {x : ℝ} (hx : 0 < x) :
    secantDensity P u x + secantDensity P u (-x) =
      (cotangentIntegrand (P.gammaMinus + P.gammaPlus) (P.gammaPlus + u) x -
        cotangentIntegrand (P.gammaMinus + P.gammaPlus) u x) -
      (cotangentIntegrand Real.pi (P.gammaPlus + u) x - cotangentIntegrand Real.pi u x) := by
  rw [folded_secantDensity P u hx]
  unfold cotangentIntegrand
  rw [← sub_div, ← sub_div]
  calc
    _ = (2 * Real.sinh ((P.gammaPlus + u) * x) - 2 * Real.sinh (u * x)) *
        (foldedDensityFactor P x /
          (Real.exp ((P.gammaMinus + P.gammaPlus) * x) - 1)) := by ring
    _ = _ := by rw [foldedDensityFactor_disordered_div P hr hx]; ring

theorem integrable_secantDensity (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) : Integrable (secantDensity P u) (baseMeasure P) := by
  let f (x : ℝ) := powerSecant (spectralBeta P) (spectralExponential P x)
  have hMeas : Measurable f := by
    unfold f powerSecant spectralExponential
    apply Measurable.ite
    · exact measurableSet_eq_fun (by fun_prop) measurable_const
    · exact measurable_const
    · fun_prop
  have hBound (x : ℝ) : |f x| ≤ 1 * (1 + spectralExponential P x) * (1 + |x| ^ (0 : ℕ)) := by
    have hxP : 0 < spectralExponential P x := Real.exp_pos _
    have hF := powerSecant_pos_lt_one (spectralBeta_gt_one P) hxP
    change (0 < f x ∧ f x < 1) at hF
    simp only [abs_of_pos hF.1, pow_zero, one_mul]
    linarith [hF.2]
  have hInt0 : Integrable (fun x => f x * Real.exp (u * x)) (momentMeasure P) := by
    simpa only [pow_zero, one_mul] using integrable_testFunction_moment P hu hMeas hBound 0
  exact (integrable_momentMeasure_iff P _).mp hInt0

private theorem integral_secantDensity_fold (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) (h : P.regime ≠ .antiferroelectric) :
    spectralExpectation P (fun x => powerSecant (spectralBeta P) (spectralExponential P x)) u =
      (∫ x in Ioi 0, secantDensity P u x + secantDensity P u (-x)) / P.kernel u := by
  have hInt := integrable_secantDensity P hu
  rw [baseMeasure, if_neg h] at hInt
  change Integrable (secantDensity P u) at hInt
  have hStrip : u ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hu.1, hu.2⟩
  rw [integral_spectralProbability P hStrip, integral_momentMeasure, baseMeasure, if_neg h]
  change ((∫ x, secantDensity P u x) / P.kernel u) = _
  congr 1
  rw [← integral_add_compl measurableSet_Ioi hInt, compl_Ioi]
  have hBelow : (∫ x in Iic 0, secantDensity P u x) =
      ∫ x in Ioi 0, secantDensity P u (-x) := by
    simpa only [neg_zero] using (integral_comp_neg_Ioi 0 (secantDensity P u)).symm
  rw [hBelow]
  have hNeg : IntegrableOn (fun x => secantDensity P u (-x)) (Ioi 0) :=
    (hInt.comp_neg).integrableOn
  exact (integral_add hInt.integrableOn hNeg).symm

def cotangentTransform (A u : ℝ) : ℝ :=
  1 / u - (Real.pi / A) * Real.cot ((Real.pi * u) / A)

/-- Evaluation of the integral side of (3.17) in the continuous regimes. -/
theorem spectralExpectation_powerSecant_continuous (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) (hr : P.regime ≠ .antiferroelectric) :
    spectralExpectation P (fun x => powerSecant (spectralBeta P) (spectralExponential P x)) u =
      ((cotangentTransform (P.gammaMinus + P.gammaPlus) (P.gammaPlus + u) -
          cotangentTransform (P.gammaMinus + P.gammaPlus) u) -
        if P.regime = .disordered then
          cotangentTransform Real.pi (P.gammaPlus + u) - cotangentTransform Real.pi u else 0) /
        P.kernel u := by
  have hPlus : 0 < P.gammaPlus + u := add_pos P.gammaPlus_pos hu.1
  have hPlusS : P.gammaPlus + u < P.gammaMinus + P.gammaPlus := by linarith [hu.2]
  have huS : u < P.gammaMinus + P.gammaPlus := by linarith [hu.2, P.gammaPlus_pos]
  have hS1 := cotangentIntegrand_integrable_eval hPlus hPlusS
  have hS0 := cotangentIntegrand_integrable_eval hu.1 huS
  rw [integral_secantDensity_fold P hu hr]
  congr 1
  cases h : P.regime with
  | antiferroelectric => exact False.elim (hr h)
  | critical =>
    rw [if_neg (by simp), sub_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => folded_secantDensity_critical P h u hx)]
    rw [integral_sub hS1.1 hS0.1, hS1.2, hS0.2]
    rfl
  | disordered =>
    have hπ := P.gammaSum_lt_pi h
    have hP1 := cotangentIntegrand_integrable_eval hPlus (hPlusS.trans hπ)
    have hP0 := cotangentIntegrand_integrable_eval hu.1 (huS.trans hπ)
    rw [if_pos rfl]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => folded_secantDensity_disordered P h u hx)]
    calc
      _ = (∫ x in Ioi 0, cotangentIntegrand (P.gammaMinus + P.gammaPlus) (P.gammaPlus + u) x -
            cotangentIntegrand (P.gammaMinus + P.gammaPlus) u x) -
          (∫ x in Ioi 0, cotangentIntegrand Real.pi (P.gammaPlus + u) x -
            cotangentIntegrand Real.pi u x) :=
        integral_sub (hS1.1.sub hS0.1) (hP1.1.sub hP0.1)
      _ = _ := by
        rw [integral_sub hS1.1 hS0.1, integral_sub hP1.1 hP0.1,
          hS1.2, hS0.2, hP1.2, hP0.2]
        rfl

end

end SixVertexJams.Spectral
