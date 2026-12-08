import AggarwalHuang.AiryLaplace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Airy transform on the positive half-line

The Airy pairing with an exponential weight expresses the weighted squared
transform as the quadratic form of a Gaussian kernel.
-/

namespace AggarwalHuang

open MeasureTheory Set Filter SixVertexJams Airy
open scoped Topology ENNReal

noncomputable section

/-- The integral of a function against translated Airy waves of positive parameter. -/
def airyHalfTransform (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), f u * ai (y + u)

theorem measurable_airyHalfTransform {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (airyHalfTransform f) := by
  let F (z : ℝ × ℝ) := f z.2 * ai (z.1 + z.2)
  have hF : Measurable F := (hf.comp measurable_snd).mul
    (measurable_ai.comp (measurable_fst.add measurable_snd))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

private theorem integrable_exp_neg_mul_abs {d : ℝ} (hd : 0 < d) :
    Integrable (fun y => Real.exp (-d * |y|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · apply (integrableOn_exp_mul_Iic hd 0).congr
    filter_upwards [ae_restrict_mem (measurableSet_Iic (a := (0 : ℝ)))] with y hy
    simp [abs_of_nonpos (mem_Iic.mp hy)]
  · apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).congr
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
    simp [abs_of_nonneg (mem_Ioi.mp hy).le]

private theorem norm_airyHalfIntegrand_le {c A : ℝ} (hc : 0 < c)
    (hAi : ∀ x : ℝ, |ai x| ≤ A * Real.exp (-c * x))
    (f : ℝ → ℝ) (y u : ℝ) (hu : 0 ≤ u) :
    |f u * ai (y + u)| ≤ (A * Real.exp (-c * y)) * |f u| := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hAi (y + u)) (abs_nonneg _)).trans ?_
  rw [mul_comm (A * Real.exp _)]
  have hA : 0 ≤ A := by
    have h := (abs_nonneg _).trans (hAi 0)
    simpa using h
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hc.le hu])) hA)
    (abs_nonneg _)

theorem integrableOn_airyHalfTransform_integrand {f : ℝ → ℝ} (hf : Measurable f)
    (hfInt : IntegrableOn f (Ioi 0)) (y : ℝ) :
    IntegrableOn (fun u => f u * ai (y + u)) (Ioi 0) := by
  obtain ⟨A, hA, hAi⟩ := exists_ai_exp_bound zero_lt_one
  have hDom : IntegrableOn (fun u => (A * Real.exp (-1 * y)) * |f u|) (Ioi 0) :=
    hfInt.abs.const_mul _
  have hg : Measurable (fun u => f u * ai (y + u)) :=
    hf.mul (measurable_ai.comp (measurable_const.add measurable_id))
  refine hDom.mono' hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  rw [Real.norm_eq_abs]
  exact norm_airyHalfIntegrand_le zero_lt_one hAi f y u hu.le

theorem airyHalfTransform_exp_bound {f : ℝ → ℝ} (hf : Measurable f)
    (hfInt : IntegrableOn f (Ioi 0)) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |airyHalfTransform f y| ≤ C * Real.exp (-c * y) := by
  obtain ⟨A, hA, hAi⟩ := exists_ai_exp_bound hc
  let B := ∫ u in Ioi (0 : ℝ), |f u|
  have hB : 0 ≤ B := integral_nonneg fun _ => abs_nonneg _
  refine ⟨A * B, mul_nonneg hA hB, fun y => ?_⟩
  have hDom : IntegrableOn (fun u => (A * Real.exp (-c * y)) * |f u|) (Ioi 0) :=
    hfInt.abs.const_mul _
  have hg : Measurable (fun u => f u * ai (y + u)) :=
    hf.mul (measurable_ai.comp (measurable_const.add measurable_id))
  have hBound : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖f u * ai (y + u)‖ ≤ (A * Real.exp (-c * y)) * |f u| := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    rw [Real.norm_eq_abs]
    exact norm_airyHalfIntegrand_le hc hAi f y u hu.le
  unfold airyHalfTransform
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ u in Ioi (0 : ℝ), (A * Real.exp (-c * y)) * |f u| :=
      norm_integral_le_of_norm_le hDom hBound
    _ = _ := by rw [integral_const_mul]; unfold B; ring

private def weightedAiryHalfPair (f : ℝ → ℝ) (d : ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  Real.exp (d * z.1) * ((f z.2.1 * ai (z.1 + z.2.1)) * (f z.2.2 * ai (z.1 + z.2.2)))

private theorem weighted_airyHalfProduct_integrable {f : ℝ → ℝ} (hf : Measurable f)
    (hfInt : IntegrableOn f (Ioi 0)) {d : ℝ} (hd : 0 < d) :
    let ν := volume.restrict (Ioi (0 : ℝ))
    Integrable (weightedAiryHalfPair f d) (volume.prod (ν.prod ν)) := by
  dsimp
  let ν := volume.restrict (Ioi (0 : ℝ))
  let D (y : ℝ) := Real.exp (-(d / 2) * |y|)
  let a (z : ℝ × ℝ) := f z.2 * ai (z.1 + z.2)
  let G (z : ℝ × (ℝ × ℝ)) := Real.exp (d * z.1) * (a (z.1, z.2.1) * a (z.1, z.2.2))
  have ha : Measurable a := (hf.comp measurable_snd).mul
    (measurable_ai.comp (measurable_fst.add measurable_snd))
  have hG : Measurable G := (by fun_prop : Measurable (fun z : ℝ × (ℝ × ℝ) => Real.exp (d * z.1))).mul
    ((ha.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (ha.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  obtain ⟨A, hA, hAi⟩ := exists_ai_exp_bound hd
  obtain ⟨B, hB, hBi⟩ := exists_ai_exp_bound (show 0 < d / 4 by positivity)
  let C := max (A ^ 2) (B ^ 2)
  have hD : Integrable D := integrable_exp_neg_mul_abs (half_pos hd)
  have hDom : Integrable (fun z : ℝ × (ℝ × ℝ) => C * (D z.1 * (|f z.2.1| * |f z.2.2|)))
      (volume.prod (ν.prod ν)) := (hD.mul_prod (hfInt.abs.mul_prod hfInt.abs)).const_mul C
  change Integrable G (volume.prod (ν.prod ν))
  refine hDom.mono' hG.aestronglyMeasurable ?_
  have hU : ∀ᵐ u ∂ν, u ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hUV : ∀ᵐ z : ℝ × ℝ ∂ν.prod ν, z.1 ∈ Ioi (0 : ℝ) ∧ z.2 ∈ Ioi (0 : ℝ) := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).2 ?_
    filter_upwards [hU] with u hu
    filter_upwards [hU] with v hv
    exact ⟨hu, hv⟩
  have hAE : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂volume.prod (ν.prod ν), z.2.1 ∈ Ioi (0 : ℝ) ∧ z.2.2 ∈ Ioi (0 : ℝ) := by
    refine (Measure.ae_prod_iff_ae_ae ((measurableSet_Ioi.prod measurableSet_Ioi).preimage measurable_snd)).2 ?_
    exact Eventually.of_forall fun _ => hUV
  filter_upwards [hAE] with z hz
  rcases z with ⟨y, u, v⟩
  obtain ⟨hu, hv⟩ := hz
  have hMain {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R)
      (h : ∀ x : ℝ, |ai x| ≤ R * Real.exp (-c * x)) :
      ‖G (y, u, v)‖ ≤ R ^ 2 * (Real.exp ((d - 2 * c) * y) * (|f u| * |f v|)) := by
    unfold G
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (d * y) *
          (((R * Real.exp (-c * y)) * |f u|) * ((R * Real.exp (-c * y)) * |f v|)) := by
        gcongr
        · exact norm_airyHalfIntegrand_le hc h f y u hu.le
        · exact norm_airyHalfIntegrand_le hc h f y v hv.le
      _ = _ := by
        rw [show (d - 2 * c) * y = d * y + (-c * y + -c * y) by ring, Real.exp_add, Real.exp_add]
        ring
  by_cases hy : 0 ≤ y
  · refine (hMain hd hA hAi).trans ?_
    change A ^ 2 * _ ≤ C * (D y * _)
    unfold D
    rw [abs_of_nonneg hy]
    gcongr
    · exact le_max_left _ _
    · nlinarith
  · have hy' : y ≤ 0 := le_of_not_ge hy
    refine (hMain (show 0 < d / 4 by positivity) hB hBi).trans ?_
    change B ^ 2 * _ ≤ C * (D y * _)
    unfold D
    rw [abs_of_nonpos hy']
    rw [show (d - 2 * (d / 4)) * y = -(d / 2) * -y by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private def airyGaussianQuadratic (f : ℝ → ℝ) (d : ℝ) (z : ℝ × ℝ) : ℝ :=
  (f z.1 * f z.2) * ((Real.sqrt (Real.pi / d) / (2 * Real.pi)) *
    Real.exp (d ^ 3 / 12 - d * (z.1 + z.2) / 2 - (z.1 - z.2) ^ 2 / (4 * d)))

private theorem integral_weightedAiryHalfPair (f : ℝ → ℝ) {d : ℝ} (hd : 0 < d) (z : ℝ × ℝ) :
    (∫ y : ℝ, weightedAiryHalfPair f d (y, z)) = airyGaussianQuadratic f d z := by
  have he (y : ℝ) : weightedAiryHalfPair f d (y, z) =
      (f z.1 * f z.2) * (Real.exp (d * y) * ai (z.1 + y) * ai (z.2 + y)) := by
    simp only [weightedAiryHalfPair, add_comm y]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_exp_mul_ai_mul_ai hd]
  rfl

/-- For positive Laplace parameter the squared transform is the Gaussian
quadratic form with the exact Airy cubic gauge. -/
theorem integral_exp_mul_airyHalfTransform_sq {f : ℝ → ℝ} (hf : Measurable f)
    (hfInt : IntegrableOn f (Ioi 0)) {d : ℝ} (hd : 0 < d) :
    (∫ y : ℝ, Real.exp (d * y) * airyHalfTransform f y ^ 2) =
      ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), airyGaussianQuadratic f d z ∂volume.prod volume := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let a (y u : ℝ) := f u * ai (y + u)
  let G := weightedAiryHalfPair f d
  have hG : Integrable G (volume.prod (ν.prod ν)) := weighted_airyHalfProduct_integrable hf hfInt hd
  have hL (y : ℝ) :
      Real.exp (d * y) * airyHalfTransform f y ^ 2 = ∫ z, G (y, z) ∂ν.prod ν := by
    change Real.exp (d * y) * (∫ u, a y u ∂ν) ^ 2 =
      ∫ z : ℝ × ℝ, Real.exp (d * y) * (a y z.1 * a y z.2) ∂ν.prod ν
    rw [integral_const_mul, integral_prod_mul, pow_two]
  simp_rw [hL]
  rw [integral_integral_swap (f := fun y z => G (y, z)) hG, Measure.prod_restrict]
  simp_rw [G, integral_weightedAiryHalfPair f hd]

private theorem integrableOn_airyGaussianQuadratic {f : ℝ → ℝ} (hf : Measurable f)
    (hfInt : IntegrableOn f (Ioi 0)) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (airyGaussianQuadratic f d) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
  rw [IntegrableOn, ← Measure.prod_restrict]
  have h := (weighted_airyHalfProduct_integrable hf hfInt hd).integral_prod_right
  simpa only [integral_weightedAiryHalfPair f hd] using h

private def gaussianUnit (x : ℝ) : ℝ := Real.exp (-(x ^ 2)) / Real.sqrt Real.pi

private theorem integrable_gaussianUnit : Integrable gaussianUnit := by
  simpa only [gaussianUnit, neg_one_mul] using! (integrable_exp_neg_mul_sq zero_lt_one).div_const _

private theorem integral_gaussianUnit : (∫ x : ℝ, gaussianUnit x) = 1 := by
  have h : (∫ x : ℝ, Real.exp (-(x ^ 2))) = Real.sqrt Real.pi := by
    simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  change (∫ x : ℝ, Real.exp (-(x ^ 2)) / Real.sqrt Real.pi) = 1
  rw [integral_div, h, div_self (Real.sqrt_pos.2 Real.pi_pos).ne']

private def heatParameter (r : ℝ) : ℝ := (2 * r)⁻¹ ^ 2

private theorem heatParameter_pos {r : ℝ} (hr : 0 < r) : 0 < heatParameter r := by
  unfold heatParameter
  positivity

private theorem heatParameter_le_one {r : ℝ} (hr : 1 ≤ r) : heatParameter r ≤ 1 := by
  have hr' : (1 : ℝ) ≤ 2 * r := by linarith
  unfold heatParameter
  exact pow_le_one₀ (by positivity : 0 ≤ (2 * r)⁻¹) (inv_le_one_of_one_le₀ hr')

private theorem heatParameter_tendsto : Tendsto heatParameter atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).pow 2
  simpa only [heatParameter, Function.comp_def, id_eq, zero_pow (by decide : 2 ≠ 0)] using! h

private def airyDampedPositive (f : ℝ → ℝ) (d : ℝ) : ℝ → ℝ :=
  (Ioi (0 : ℝ)).indicator fun v => f v * Real.exp (-d * v / 2)

private def rescaledAiryQuadratic (f : ℝ → ℝ) (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  let d := heatParameter r
  Real.exp (d ^ 3 / 12) *
    (f z.1 * Real.exp (-d * z.1 / 2) *
      (gaussianUnit z.2 * airyDampedPositive f d (z.1 - z.2 / r)))

private theorem integral_comp_sub_mul_pos (F : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (u : ℝ) :
    (∫ v : ℝ, F (r * (u - v))) = r⁻¹ * ∫ z : ℝ, F z := by
  let H := fun v : ℝ => F (r * v)
  change (∫ v : ℝ, H (u - v)) = r⁻¹ * ∫ z : ℝ, F z
  have hNeg : (∫ v : ℝ, H (u - v)) = ∫ v : ℝ, H (u + v) := by
    simpa only [sub_eq_add_neg] using integral_neg_eq_self (μ := (volume : Measure ℝ))
      (f := fun v => H (u + v))
  rw [hNeg, integral_add_left_eq_self, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hr),
    smul_eq_mul]

private theorem integral_weighted_airyHalfTransform_rescaled {f : ℝ → ℝ} (hf : Measurable f)
    (hfInt : IntegrableOn f (Ioi 0)) {r : ℝ} (hr : 0 < r)
    (hRescale : Integrable (rescaledAiryQuadratic f r) ((volume.restrict (Ioi (0 : ℝ))).prod volume)) :
    (∫ y : ℝ, Real.exp (heatParameter r * y) * airyHalfTransform f y ^ 2) =
      ∫ z : ℝ × ℝ, rescaledAiryQuadratic f r z ∂(volume.restrict (Ioi (0 : ℝ))).prod volume := by
  let d := heatParameter r
  have hd : 0 < d := heatParameter_pos hr
  rw [integral_exp_mul_airyHalfTransform_sq hf hfInt hd,
    setIntegral_prod _ (integrableOn_airyGaussianQuadratic hf hfInt hd),
    integral_prod _ hRescale]
  have hP : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hGaussian (u v : ℝ) :
      (Real.sqrt (Real.pi / d) / (2 * Real.pi)) * Real.exp (-(u - v) ^ 2 / (4 * d)) =
        r * gaussianUnit (r * (u - v)) := by
    have hdS : Real.sqrt d = (2 * r)⁻¹ := by
      unfold d heatParameter
      rw [Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]
    rw [Real.sqrt_div Real.pi_pos.le, hdS, gaussianUnit]
    have hPhase : -(u - v) ^ 2 / (4 * d) = -(r * (u - v)) ^ 2 := by
      unfold d heatParameter
      field_simp
      norm_num
    have hC : Real.sqrt Real.pi / (2 * r)⁻¹ / (2 * Real.pi) = r / Real.sqrt Real.pi := by
      have hP2 := Real.sq_sqrt Real.pi_pos.le
      generalize Real.sqrt Real.pi = p at *
      rw [← hP2]
      field_simp
    rw [hPhase, hC]
    ring
  apply integral_congr_ae
  filter_upwards with u
  let F (w : ℝ) := gaussianUnit w * airyDampedPositive f d (u - w / r)
  let A := Real.exp (d ^ 3 / 12) * (f u * Real.exp (-d * u / 2))
  have hIntegrand (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) :
      airyGaussianQuadratic f d (u, v) = A * (r * F (r * (u - v))) := by
    have hArg : u - r * (u - v) / r = v := by field_simp; ring
    unfold airyGaussianQuadratic A F
    rw [hArg, airyDampedPositive, Set.indicator_of_mem hv,
      show d ^ 3 / 12 - d * (u + v) / 2 - (u - v) ^ 2 / (4 * d) =
        (d ^ 3 / 12 + (-d * u / 2 + -d * v / 2)) + (-(u - v) ^ 2 / (4 * d)) by ring]
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    linear_combination hGaussian u v *
      (f u * f v * Real.exp (d ^ 3 / 12) * Real.exp (-d * u / 2) * Real.exp (-d * v / 2))
  have hZero (v : ℝ) (hv : v ∉ Ioi (0 : ℝ)) : F (r * (u - v)) = 0 := by
    have hArg : u - r * (u - v) / r = v := by field_simp; ring
    simp [F, hArg, airyDampedPositive, hv]
  calc
    _ = ∫ v in Ioi (0 : ℝ), A * (r * F (r * (u - v))) :=
      setIntegral_congr_fun measurableSet_Ioi hIntegrand
    _ = A * (r * ∫ v : ℝ, F (r * (u - v))) := by
      rw [integral_const_mul, integral_const_mul]
      congr 2
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : v ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv, hZero v hv]
    _ = ∫ w : ℝ, rescaledAiryQuadratic f r (u, w) := by
      rw [integral_comp_sub_mul_pos F hr u, ← mul_assoc r, mul_inv_cancel₀ hr.ne', one_mul]
      have hEq (w : ℝ) : rescaledAiryQuadratic f r (u, w) = A * F w := by
        unfold rescaledAiryQuadratic A F d
        ring
      simp_rw [hEq, integral_const_mul]

private theorem rescaledAiryQuadratic_measurable {f : ℝ → ℝ} (hf : Measurable f) (r : ℝ) :
    Measurable (rescaledAiryQuadratic f r) := by
  have hW : Measurable (airyDampedPositive f (heatParameter r)) :=
    (hf.mul (by fun_prop)).indicator measurableSet_Ioi
  have hN : Measurable gaussianUnit := by unfold gaussianUnit; fun_prop
  unfold rescaledAiryQuadratic
  exact measurable_const.mul (((hf.comp measurable_fst).mul (by fun_prop)).mul
    ((hN.comp measurable_snd).mul (hW.comp (by fun_prop))))

private theorem of_airy_rescale_eventually_left {p : ℝ → Prop}
    (hp : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), p u) :
    ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod volume, p z.1 :=
  Measure.quasiMeasurePreserving_fst.ae hp

private def rescaledAiryDom (B b : ℝ) (z : ℝ × ℝ) : ℝ :=
  (Real.exp (1 / 12) * B ^ 2) * (Real.exp (-b * z.1) * gaussianUnit z.2)

private theorem integrable_rescaledAiryDom {B b : ℝ} (hb : 0 < b) :
    Integrable (rescaledAiryDom B b) ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).mul_prod integrable_gaussianUnit).const_mul _

private theorem norm_rescaledAiryQuadratic_le {f : ℝ → ℝ} {B b : ℝ} (hB : 0 ≤ B) (hb : 0 < b)
    (hExp : ∀ u > 0, |f u| ≤ B * Real.exp (-b * u)) {r : ℝ} (hr : 1 ≤ r) :
    ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod volume,
      ‖rescaledAiryQuadratic f r z‖ ≤ rescaledAiryDom B b z := by
  let d := heatParameter r
  have hd : 0 < d := heatParameter_pos (zero_lt_one.trans_le hr)
  have hd₁ : d ≤ 1 := heatParameter_le_one hr
  have hD (v : ℝ) (hv : 0 < v) : Real.exp (-d * v / 2) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) hv.le) (by norm_num))
  have hW (v : ℝ) : |airyDampedPositive f d v| ≤ B := by
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · have hpos : 0 < v := mem_Ioi.mp hv
      rw [airyDampedPositive, Set.indicator_of_mem hv, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ (B * Real.exp (-b * v)) * 1 :=
          mul_le_mul (hExp v hpos) (hD v hpos) (Real.exp_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [mul_one]
          exact mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hpos.le))
    · simpa [airyDampedPositive, Set.indicator_of_notMem hv] using hB
  filter_upwards [of_airy_rescale_eventually_left (ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ))))] with z hz
  have hu : 0 < z.1 := mem_Ioi.mp hz
  have hOut : |f z.1| * Real.exp (-d * z.1 / 2) ≤ B * Real.exp (-b * z.1) := by
    simpa only [mul_one] using
      mul_le_mul (hExp z.1 hu) (hD z.1 hu) (Real.exp_nonneg _) (by positivity)
  have hGauge : Real.exp (d ^ 3 / 12) ≤ Real.exp (1 / 12) :=
    Real.exp_le_exp.mpr (by
      have h := pow_le_one₀ hd.le hd₁ (n := 3)
      linarith)
  have hGauss : 0 ≤ gaussianUnit z.2 := by unfold gaussianUnit; positivity
  change ‖Real.exp (d ^ 3 / 12) *
    (f z.1 * Real.exp (-d * z.1 / 2) * (gaussianUnit z.2 * airyDampedPositive f d (z.1 - z.2 / r)))‖ ≤ _
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hGauss]
  calc
    _ ≤ Real.exp (1 / 12) * ((B * Real.exp (-b * z.1)) * (gaussianUnit z.2 * B)) := by
      gcongr
      exact hW _
    _ = _ := by unfold rescaledAiryDom; ring

private theorem integral_exp_mul_airyHalfTransform_sq_tendsto {f : ℝ → ℝ}
    (hf : Measurable f) (hCont : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ContinuousAt f u)
    (hfInt : IntegrableOn f (Ioi 0)) {B b : ℝ} (hB : 0 ≤ B) (hb : 0 < b)
    (hExp : ∀ u > 0, |f u| ≤ B * Real.exp (-b * u)) :
    Tendsto (fun r : ℝ => ∫ y : ℝ, Real.exp (heatParameter r * y) * airyHalfTransform f y ^ 2)
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), f u ^ 2)) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let μ := ν.prod (volume : Measure ℝ)
  have hD := integrable_rescaledAiryDom (B := B) hb
  have hDC : Tendsto (fun r : ℝ => ∫ z, rescaledAiryQuadratic f r z ∂μ) atTop
      (𝓝 (∫ z : ℝ × ℝ, f z.1 ^ 2 * gaussianUnit z.2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (rescaledAiryDom B b)
      (Eventually.of_forall fun r => (rescaledAiryQuadratic_measurable hf r).aestronglyMeasurable)
      ((eventually_ge_atTop (1 : ℝ)).mono fun r hr => norm_rescaledAiryQuadratic_le hB hb hExp hr)
      hD ?_
    filter_upwards [of_airy_rescale_eventually_left
      (ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))), of_airy_rescale_eventually_left hCont] with z hz hcz
    have hu : 0 < z.1 := mem_Ioi.mp hz
    have hDiv : Tendsto (fun r : ℝ => z.2 / r) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul z.2
    have hArg : Tendsto (fun r : ℝ => z.1 - z.2 / r) atTop (𝓝 z.1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hDiv (a := z.1)
    have hMem : ∀ᶠ r : ℝ in atTop, z.1 - z.2 / r ∈ Ioi (0 : ℝ) :=
      hArg.eventually (Ioi_mem_nhds hu)
    have hF : Tendsto (fun r : ℝ => f (z.1 - z.2 / r)) atTop (𝓝 (f z.1)) := hcz.tendsto.comp hArg
    have hDamp : Tendsto (fun r : ℝ => Real.exp (-heatParameter r * (z.1 - z.2 / r) / 2))
        atTop (𝓝 1) := by
      have hE : Tendsto (fun r : ℝ => Real.exp (-heatParameter r * (z.1 - z.2 / r) / 2))
          atTop (𝓝 (Real.exp (-0 * z.1 / 2))) :=
        Real.continuous_exp.continuousAt.tendsto.comp ((heatParameter_tendsto.neg.mul hArg).div_const 2)
      simpa only [neg_zero, zero_mul, zero_div, Real.exp_zero] using
        hE
    have hW : Tendsto (fun r : ℝ => airyDampedPositive f (heatParameter r) (z.1 - z.2 / r))
        atTop (𝓝 (f z.1)) := by
      have hMul := hF.mul hDamp
      rw [mul_one] at hMul
      apply hMul.congr'
      filter_upwards [hMem] with r hr
      rw [airyDampedPositive, Set.indicator_of_mem hr]
    have hOuter : Tendsto (fun r : ℝ => f z.1 * Real.exp (-heatParameter r * z.1 / 2))
        atTop (𝓝 (f z.1)) := by
      have hE : Tendsto (fun r : ℝ => Real.exp (-heatParameter r * z.1 / 2))
          atTop (𝓝 (Real.exp (-0 * z.1 / 2))) :=
        Real.continuous_exp.continuousAt.tendsto.comp ((heatParameter_tendsto.neg.mul_const z.1).div_const 2)
      simpa only [neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one] using
        hE.const_mul (f z.1)
    have hGauge : Tendsto (fun r : ℝ => Real.exp (heatParameter r ^ 3 / 12)) atTop (𝓝 1) := by
      have hE : Tendsto (fun r : ℝ => Real.exp (heatParameter r ^ 3 / 12))
          atTop (𝓝 (Real.exp (0 ^ 3 / 12))) :=
        Real.continuous_exp.continuousAt.tendsto.comp ((heatParameter_tendsto.pow 3).div_const 12)
      simpa only [zero_pow (by decide : 3 ≠ 0), zero_div, Real.exp_zero] using
        hE
    have hProduct := hGauge.mul (hOuter.mul (hW.const_mul (gaussianUnit z.2)))
    rwa [show 1 * (f z.1 * (gaussianUnit z.2 * f z.1)) = f z.1 ^ 2 * gaussianUnit z.2 by ring] at hProduct
  have hTarget : (∫ z : ℝ × ℝ, f z.1 ^ 2 * gaussianUnit z.2 ∂μ) = ∫ u, f u ^ 2 ∂ν := by
    exact (integral_prod_mul (fun u => f u ^ 2) gaussianUnit).trans
      (by rw [integral_gaussianUnit, mul_one])
  rw [hTarget] at hDC
  apply hDC.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hInt : Integrable (rescaledAiryQuadratic f r) μ :=
    hD.mono' (rescaledAiryQuadratic_measurable hf r).aestronglyMeasurable
      (norm_rescaledAiryQuadratic_le hB hb hExp hr)
  exact (integral_weighted_airyHalfTransform_rescaled hf hfInt (zero_lt_one.trans_le hr) hInt).symm

private theorem integrable_weighted_airyHalfTransform_sq {f : ℝ → ℝ} (hf : Measurable f)
    (hfInt : IntegrableOn f (Ioi 0)) {d : ℝ} (hd : 0 < d) :
    Integrable (fun y => Real.exp (d * y) * airyHalfTransform f y ^ 2) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  have h := (weighted_airyHalfProduct_integrable hf hfInt hd).integral_prod_left
  have hEq (y : ℝ) :
      (∫ z, weightedAiryHalfPair f d (y, z) ∂ν.prod ν) =
        Real.exp (d * y) * airyHalfTransform f y ^ 2 := by
    change (∫ z : ℝ × ℝ, Real.exp (d * y) * ((f z.1 * ai (y + z.1)) *
      (f z.2 * ai (y + z.2))) ∂ν.prod ν) = _
    exact (integral_const_mul _ _).trans (congrArg (Real.exp (d * y) * ·)
      ((integral_prod_mul (fun u => f u * ai (y + u)) (fun u => f u * ai (y + u))).trans
        (pow_two _).symm))
  exact h.congr (Eventually.of_forall hEq)

/-- The Airy transform preserves the squared norm for measurable functions on the
positive half-line that are almost everywhere continuous and decay exponentially. -/
theorem integral_airyHalfTransform_sq {f : ℝ → ℝ} (hf : Measurable f)
    (hCont : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ContinuousAt f u)
    (hfInt : IntegrableOn f (Ioi 0)) {B b : ℝ} (hB : 0 ≤ B) (hb : 0 < b)
    (hExp : ∀ u > 0, |f u| ≤ B * Real.exp (-b * u)) :
    Integrable (fun y => airyHalfTransform f y ^ 2) ∧
      (∫ y : ℝ, airyHalfTransform f y ^ 2) = ∫ u in Ioi (0 : ℝ), f u ^ 2 := by
  let T (y : ℝ) := airyHalfTransform f y ^ 2
  let mean := ∫ u in Ioi (0 : ℝ), f u ^ 2
  let r (n : ℕ) : ℝ := (n : ℝ) + 1
  let d (n : ℕ) := heatParameter (r n)
  let W (n : ℕ) (y : ℝ) := Real.exp (d n * y) * T y
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hd : Tendsto d atTop (𝓝 0) := heatParameter_tendsto.comp hr
  have hdPos (n : ℕ) : 0 < d n := heatParameter_pos (by unfold r; positivity)
  have hdLe (n : ℕ) : d n ≤ 1 := heatParameter_le_one (by
    change 1 ≤ (n : ℝ) + 1
    linarith [Nat.cast_nonneg (α := ℝ) n])
  have hT : Tendsto (fun n => ∫ y : ℝ, W n y) atTop (𝓝 mean) :=
    (integral_exp_mul_airyHalfTransform_sq_tendsto hf hCont hfInt hB hb hExp).comp hr
  have hWP (y : ℝ) : Tendsto (fun n => W n y) atTop (𝓝 (T y)) := by
    have hExpT : Tendsto (fun n => Real.exp (d n * y)) atTop (𝓝 (Real.exp (0 * y))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hd.mul_const y)
    simpa only [W, zero_mul, Real.exp_zero, one_mul] using hExpT.mul_const (T y)
  have hWM (n : ℕ) : Measurable (W n) :=
    (by fun_prop : Measurable (fun y : ℝ => Real.exp (d n * y))).mul
      ((measurable_airyHalfTransform hf).pow_const 2)
  have hN (n : ℕ) (y : ℝ) : 0 ≤ W n y := by unfold W T; positivity
  have hLin (n : ℕ) :
      (∫⁻ y : ℝ, ENNReal.ofReal (W n y)) = ENNReal.ofReal (∫ y : ℝ, W n y) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_weighted_airyHalfTransform_sq hf hfInt (hdPos n))
      (ae_of_all _ (hN n))).symm
  have hLinT : Tendsto (fun n => ∫⁻ y : ℝ, ENNReal.ofReal (W n y)) atTop (𝓝 (ENNReal.ofReal mean)) := by
    simp_rw [hLin]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT
  have hFatou : (∫⁻ y : ℝ, ENNReal.ofReal (T y)) ≤ ENNReal.ofReal mean := by
    calc
      _ = ∫⁻ y : ℝ, liminf (fun n => ENNReal.ofReal (W n y)) atTop := by
        apply lintegral_congr
        intro y
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hWP y)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ y : ℝ, ENNReal.ofReal (W n y)) atTop :=
        lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp (hWM n)
      _ = _ := hLinT.liminf_eq
  have hIntT : Integrable T := by
    have hm : Measurable T := (measurable_airyHalfTransform hf).pow_const 2
    have h := integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp hm).aemeasurable (hFatou.trans_lt ENNReal.ofReal_lt_top).ne
    have he (y : ℝ) : (ENNReal.ofReal (T y)).toReal = T y := ENNReal.toReal_ofReal (sq_nonneg _)
    exact h.congr (Eventually.of_forall he)
  obtain ⟨C, hC, hDec⟩ := airyHalfTransform_exp_bound hf hfInt zero_lt_one
  let R := (Ioi (0 : ℝ)).indicator (fun y => C ^ 2 * Real.exp (-y))
  have hIntR : Integrable R := by
    change Integrable ((Ioi (0 : ℝ)).indicator (fun y => C ^ 2 * Real.exp (-y)))
    rw [integrable_indicator_iff measurableSet_Ioi]
    simpa only [neg_one_mul] using!
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (C ^ 2)
  have hDom (n : ℕ) (y : ℝ) : ‖W n y‖ ≤ T y + R y := by
    rw [Real.norm_of_nonneg (hN n y)]
    change W n y ≤ T y + (Ioi (0 : ℝ)).indicator (fun y => C ^ 2 * Real.exp (-y)) y
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · have hy' : 0 < y := mem_Ioi.mp hy
      rw [Set.indicator_of_mem hy]
      have hSq : T y ≤ C ^ 2 * Real.exp (-2 * y) := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hDec y) 2
        rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at h
        norm_num at h
        simpa only [neg_mul] using h
      calc
        W n y ≤ Real.exp (d n * y) * (C ^ 2 * Real.exp (-2 * y)) :=
          mul_le_mul_of_nonneg_left hSq (Real.exp_nonneg _)
        _ = C ^ 2 * Real.exp ((d n - 2) * y) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
        _ ≤ C ^ 2 * Real.exp (-y) := by
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr (hdLe n)) hy'.le]))
            (sq_nonneg _)
        _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
    · have hy' : y ≤ 0 := le_of_not_gt (fun h => hy h)
      rw [Set.indicator_of_notMem hy, add_zero]
      change Real.exp (d n * y) * T y ≤ T y
      exact mul_le_of_le_one_left (sq_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hdPos n).le hy'))
  have hLimit : Tendsto (fun n => ∫ y : ℝ, W n y) atTop (𝓝 (∫ y : ℝ, T y)) := by
    exact tendsto_integral_filter_of_dominated_convergence (fun y => T y + R y)
      (Eventually.of_forall fun n => (hWM n).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ (hDom n)) (hIntT.add hIntR)
      (ae_of_all _ hWP)
  exact ⟨hIntT, tendsto_nhds_unique hLimit hT⟩

/-- The Airy kernel satisfies the diagonal projection identity on the full line. -/
theorem integral_airyKernel_sq_eq_diag (x : ℝ) :
    Integrable (fun y => airyKernel x y ^ 2) ∧
      (∫ y : ℝ, airyKernel x y ^ 2) = airyKernel x x := by
  let f (u : ℝ) := ai (x + u)
  have hC : Continuous ai :=
    (show Differentiable ℝ ai from fun x => (hasDerivAt_ai x).differentiableAt).continuous
  have hf : Continuous f := hC.comp (continuous_const.add continuous_id)
  obtain ⟨C, hC₀, hB⟩ := exists_ai_exp_bound zero_lt_one
  have hExp (u : ℝ) : |f u| ≤ (C * Real.exp (-x)) * Real.exp (-1 * u) := by
    refine (hB (x + u)).trans_eq ?_
    simp only [neg_one_mul, neg_add, Real.exp_add, mul_assoc]
  have hInt : IntegrableOn f (Ioi 0) := by
    exact ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul
      (C * Real.exp (-x))).mono' hf.aestronglyMeasurable (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs]
        exact hExp u)
  have h := integral_airyHalfTransform_sq hf.measurable
    (ae_of_all _ fun _ => hf.continuousAt) hInt (mul_nonneg hC₀ (Real.exp_nonneg _)) zero_lt_one
    (fun u _ => hExp u)
  simpa only [airyHalfTransform, airyKernel, f, pow_two] using h

end

end AggarwalHuang
