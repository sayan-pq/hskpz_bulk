module

public import HalfSpaceKPZ.Probability.GaussianConvexPotentialConcentration
public import HalfSpaceKPZ.Probability.GaussianStein
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-! # Mean displacement and fluctuations of a scalar convex Gaussian tilt -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace HalfSpaceKPZ

/-- Integration by parts for the scalar conditional force. A bound by the
potential itself suffices for all needed Gaussian integrability. -/
theorem integral_gaussianPotentialWeight_mul_coordinate (v : ℝ≥0) {φ ψ : ℝ → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hD : ∀ x, HasDerivAt φ (ψ x) x) (mψ : Measurable ψ)
    {C : ℝ} (hP : ∀ x, |ψ x| ≤ C*φ x) :
    Integrable (fun x ↦ ψ x*exp (-φ x)) (gaussianReal 0 v) ∧
    (∫ x, x*exp (-φ x) ∂gaussianReal 0 v) =
      -(v:ℝ)*(∫ x, ψ x*exp (-φ x) ∂gaussianReal 0 v) := by
  let γ := gaussianReal 0 v
  let w (x : ℝ) := exp (-φ x)
  have hf : Differentiable ℝ φ := fun x ↦ (hD x).differentiableAt
  have mw : Measurable w := hf.continuous.measurable.neg.exp
  have hW (x) : w x ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (hφ x))
  have iw : Integrable w γ := Integrable.of_bound mw.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (exp_nonneg _)]; exact hW x)
  have ix : Integrable (fun x ↦ x*w x) γ := by
    apply ((integrable_pow_centeredGaussianReal v 1).norm).mono'
      (measurable_id.mul mw).aestronglyMeasurable
    exact ae_of_all _ fun x ↦ by
      rw [Pi.mul_apply,id_eq,norm_mul,pow_one,Real.norm_of_nonneg (exp_nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hW x)
  let B := max 0 C
  have hB : 0 ≤ B := le_max_left _ _
  have iψ : Integrable (fun x ↦ ψ x*w x) γ := by
    apply Integrable.of_bound (mψ.mul mw).aestronglyMeasurable B
    refine ae_of_all _ fun x ↦ ?_
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (ψ x),Real.norm_of_nonneg (exp_nonneg _)]
    calc
      _ ≤ (B*φ x)*w x := mul_le_mul_of_nonneg_right
        ((hP x).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (hφ x))) (exp_nonneg _)
      _ = B*(φ x*exp (-φ x)) := by unfold w; ring
      _ ≤ B*1 := mul_le_mul_of_nonneg_left (by
        calc
          φ x*exp (-φ x) ≤ exp (φ x)*exp (-φ x) :=
            mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
              (exp_nonneg _)
          _ = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]) hB
      _ = B := mul_one _
  have hDw (x) : HasDerivAt w (-(ψ x*w x)) x := by
    simpa only [w,Pi.neg_apply,mul_neg,neg_mul,mul_comm] using (hD x).neg.exp
  have h := integral_mul_gaussianReal_eq_variance_mul_integral_deriv hDw iw iψ.neg ix
  rw [integral_neg] at h
  exact ⟨iψ,by linarith only [h]⟩

/-- The mean displacement is at most the Gaussian variance times the
posterior mean absolute force. -/
theorem gaussianPotentialWeight_abs_mean_le_force (v : ℝ≥0) {φ ψ : ℝ → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hD : ∀ x, HasDerivAt φ (ψ x) x) (mψ : Measurable ψ)
    {C : ℝ} (hP : ∀ x, |ψ x| ≤ C*φ x) :
    let γ := gaussianReal 0 v
    let w (x : ℝ) := exp (-φ x)
    let Z := ∫ x, w x ∂γ
    |(∫ x, x*w x ∂γ)/Z| ≤ (v:ℝ)*((∫ x, |ψ x| * w x ∂γ)/Z) := by
  intro γ w Z
  obtain ⟨_,h⟩ := integral_gaussianPotentialWeight_mul_coordinate v hφ hD mψ hP
  have hZ : 0 ≤ Z := integral_nonneg fun _ ↦ exp_nonneg _
  have hNorm := norm_integral_le_integral_norm (μ := γ) (fun x ↦ ψ x*w x)
  have hW (x : ℝ) : 0 ≤ w x := exp_nonneg _
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hW _)] at hNorm
  change |(∫ x, x*exp (-φ x) ∂gaussianReal 0 v)/Z| ≤ _
  rw [h,abs_div,abs_of_nonneg hZ,abs_mul,abs_neg,abs_of_nonneg (NNReal.coe_nonneg v),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNorm hZ) v.coe_nonneg

/-- The first absolute moment about the stationary mode is bounded at the
Gaussian scale, uniformly in the potential and its normalizer. -/
theorem gaussianPotentialProbability_integral_abs_sub_mode_le {a m : ℝ} {v : ℝ≥0} (hv : 0 < v)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (mφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x)
    (hMode : HasDerivAt φ ((a-m)/(v:ℝ)) m) :
    let ν := gaussianPotentialMeasure a v φ
    let P := (ν univ)⁻¹ • ν
    Integrable (fun x ↦ |x-m|) P ∧ (∫ x, |x-m| ∂P) ≤ 2*exp (1/2)*√(v:ℝ) := by
  intro ν P
  let A := 2*exp (1/2)
  let s := √(v:ℝ)
  have hs : 0 < s := sqrt_pos.mpr hv
  have hSS : s^2 = (v:ℝ) := sq_sqrt v.coe_nonneg
  let G (t : ℝ) := A*exp (-1/s*t)
  have hInt : IntegrableOn G (Ioi 0) volume := by
    apply (integrableOn_exp_mul_Ioi (a := -1/s) _ 0).const_mul
    exact div_neg_of_neg_of_pos (by norm_num) hs
  have hG : ∀ t, 0 ≤ G t := fun t ↦ mul_nonneg (by unfold A; positivity) (exp_nonneg _)
  have hCalc : (∫ t in Ioi 0, G t) = A*s := by
    unfold G
    rw [integral_const_mul,integral_exp_mul_Ioi (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hs)]
    simp
  have mf : Measurable (fun x : ℝ ↦ |x-m|) := (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  have hL : (∫⁻ x, ENNReal.ofReal (|x-m|) ∂P) ≤ ENNReal.ofReal (A*s) := by
    rw [lintegral_eq_lintegral_meas_le P (ae_of_all _ fun _ ↦ abs_nonneg _) mf.aemeasurable,
      ← hCalc,ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hG)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    refine (gaussianPotentialProbability_abs_sub_mode_le hv hφ mφ hφ₀ hMode ht.le).trans ?_
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    unfold G A
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    rw [← hSS]
    have h := sq_nonneg (t/s-1)
    have h' : -t^2/(2*s^2) = -(t/s)^2/2 := by ring
    rw [h',show (-1:ℝ)/s*t = -(t/s) by ring]
    nlinarith only [h]
  have iF : Integrable (fun x ↦ |x-m|) P := by
    refine ⟨mf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ abs_nonneg (x-m))]
    exact hL.trans_lt ENNReal.ofReal_lt_top
  refine ⟨iF,?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A*s),
    ofReal_integral_eq_lintegral_ofReal iF (ae_of_all _ fun x ↦ abs_nonneg (x-m))]
  exact hL

private theorem gaussianPotentialMeasure_univ (a : ℝ) (v : ℝ≥0) {φ : ℝ → ℝ}
    (mφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x) :
    gaussianPotentialMeasure a v φ univ = ENNReal.ofReal (∫ x, exp (-φ x) ∂gaussianReal a v) := by
  have i : Integrable (fun x ↦ exp (-φ x)) (gaussianReal a v) :=
    Integrable.of_bound mφ.neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      change ‖exp (-φ x)‖ ≤ 1
      rw [Real.norm_of_nonneg (exp_nonneg _)]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (hφ₀ x)))
  rw [gaussianPotentialMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ ↦ exp_nonneg _)]

private theorem normalizedGaussianPotential_isProbabilityMeasure (a : ℝ) (v : ℝ≥0) {φ : ℝ → ℝ}
    (mφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x) :
    let ν := gaussianPotentialMeasure a v φ
    IsProbabilityMeasure ((ν univ)⁻¹ • ν) := by
  intro ν
  refine ⟨?_⟩
  rw [smul_apply,smul_eq_mul,show ν univ = ENNReal.ofReal (∫ x, exp (-φ x) ∂gaussianReal a v)
    from gaussianPotentialMeasure_univ a v mφ hφ₀]
  apply ENNReal.inv_mul_cancel _ ENNReal.ofReal_ne_top
  apply (ENNReal.ofReal_pos.mpr ?_).ne'
  have i : Integrable (fun x ↦ exp (-φ x)) (gaussianReal a v) :=
    Integrable.of_bound mφ.neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      change ‖exp (-φ x)‖ ≤ 1
      rw [Real.norm_of_nonneg (exp_nonneg _)]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (hφ₀ x)))
  exact integral_exp_pos i

/-- Integrals under the normalized posterior are the weighted Gaussian
integrals divided by their total weight. -/
theorem integral_normalizedGaussianPotential_eq (a : ℝ) (v : ℝ≥0) {φ : ℝ → ℝ}
    (mφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x) (g : ℝ → ℝ) :
    let ν := gaussianPotentialMeasure a v φ
    (∫ x, g x ∂((ν univ)⁻¹ • ν)) =
      (∫ x, g x*exp (-φ x) ∂gaussianReal a v)/(∫ x, exp (-φ x) ∂gaussianReal a v) := by
  intro ν
  rw [integral_smul_measure,ENNReal.toReal_inv,show ν univ = ENNReal.ofReal (∫ x, exp (-φ x) ∂gaussianReal a v)
    from gaussianPotentialMeasure_univ a v mφ hφ₀,ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ exp_nonneg _)]
  unfold ν gaussianPotentialMeasure
  have mw : Measurable (fun x : ℝ ↦ ENNReal.ofReal (exp (-φ x))) := mφ.neg.exp.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul mw
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_nonneg _),smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- The conditional mean is bounded by the posterior absolute force times
the variance of its unweighted Gaussian. -/
theorem normalizedGaussianPotential_abs_mean_le_force (v : ℝ≥0) {φ ψ : ℝ → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hD : ∀ x, HasDerivAt φ (ψ x) x) (mψ : Measurable ψ)
    {C : ℝ} (hP : ∀ x, |ψ x| ≤ C*φ x) :
    let ν := gaussianPotentialMeasure 0 v φ
    let P := (ν univ)⁻¹ • ν
    |∫ x, x ∂P| ≤ (v:ℝ)*(∫ x, |ψ x| ∂P) := by
  intro ν P
  have mφ : Measurable φ := (show Differentiable ℝ φ from fun x ↦ (hD x).differentiableAt).continuous.measurable
  rw [integral_normalizedGaussianPotential_eq 0 v mφ hφ (fun x ↦ x),
    integral_normalizedGaussianPotential_eq 0 v mφ hφ (fun x ↦ |ψ x|)]
  exact gaussianPotentialWeight_abs_mean_le_force v hφ hD mψ hP

/-- The posterior mean can replace the mode in the tail comparison at the
cost of an explicit Gaussian-scale shift. -/
theorem normalizedGaussianPotential_abs_sub_mean_le {a : ℝ} {v : ℝ≥0} (hv : 0 < v)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (hD : Differentiable ℝ φ) (hφ₀ : ∀ x, 0 ≤ φ x)
    {d : ℝ} (hd : 0 ≤ d) :
    let ν := gaussianPotentialMeasure a v φ
    let P := (ν univ)⁻¹ • ν
    P {x | d+2*exp (1/2)*√(v:ℝ) ≤ |x-(∫ y, y ∂P)|} ≤
      2*ENNReal.ofReal (exp (-d^2/(2*(v:ℝ)))) := by
  intro ν P
  have mφ := hD.continuous.measurable
  let _ : IsProbabilityMeasure P := normalizedGaussianPotential_isProbabilityMeasure a v mφ hφ₀
  obtain ⟨m,hm⟩ := exists_gaussianPotentialMode a hv hD hφ₀
  obtain ⟨iF,hF⟩ := gaussianPotentialProbability_integral_abs_sub_mode_le hv hφ mφ hφ₀ hm
  have iD : Integrable (fun x : ℝ ↦ x-m) P :=
    (integrable_norm_iff ((continuous_id.sub continuous_const).measurable.aestronglyMeasurable)).mp iF
  have iX : Integrable (fun x : ℝ ↦ x) P := by
    exact (iD.add (integrable_const (μ := P) m)).congr
      (ae_of_all _ fun x ↦ show x-m+m = x from sub_add_cancel x m)
  have hMean : |(∫ x, x ∂P)-m| ≤ 2*exp (1/2)*√(v:ℝ) := by
    have h := norm_integral_le_integral_norm (μ := P) (fun x : ℝ ↦ x-m)
    rw [integral_sub iX (integrable_const _),integral_const,probReal_univ,one_smul] at h
    exact h.trans hF
  refine (measure_mono (t := {x | d ≤ |x-m|}) ?_).trans
    (gaussianPotentialProbability_abs_sub_mode_le hv hφ mφ hφ₀ hm hd)
  intro x hx
  change d+2*exp (1/2)*√(v:ℝ) ≤ |x-(∫ y, y ∂P)| at hx
  have h := abs_sub_le x m (∫ y, y ∂P)
  rw [abs_sub_comm m] at h
  change d ≤ |x-m|
  linarith only [hx,h,hMean]

end HalfSpaceKPZ
