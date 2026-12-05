module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Continuous densities for the free log-gamma transitions -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A continuous bounded density convolved with a probability measure. -/
@[expose] def convolutionRealDensity (ν : Measure ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y, f (z-y) ∂ν

private theorem integrable_convolutionRealDensity_section (ν : Measure ℝ) [IsFiniteMeasure ν]
    {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (z : ℝ) :
    Integrable (fun y => f (z-y)) ν :=
  (integrable_const C).mono' (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => hC (z-y))

theorem convolutionRealDensity_pos (ν : Measure ℝ) [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 < f x) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (z : ℝ) :
    0 < convolutionRealDensity ν f z := by
  apply (integral_pos_iff_support_of_nonneg (fun y => (hp (z-y)).le)
    (integrable_convolutionRealDensity_section ν hf hC z)).2
  rw [show Function.support (fun y => f (z-y)) = univ from eq_univ_of_forall fun y => (hp (z-y)).ne',
    measure_univ]
  exact zero_lt_one

/-- Boundedness of the input density permits pointwise continuity of the
convolution without regularity of the other summand. -/
theorem continuous_convolutionRealDensity (ν : Measure ℝ) [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Continuous (convolutionRealDensity ν f) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun x => (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hC _
  · exact integrable_const _
  · exact Eventually.of_forall fun y => (hf.comp (continuous_id.sub continuous_const)).continuousAt.tendsto

/-- A bounded nonnegative continuous density gives the exact convolution
law after averaging its translate against the other summand. -/
theorem convolution_eq_withDensity_convolutionRealDensity (ν : Measure ℝ) [IsFiniteMeasure ν]
    {f : ℝ → ℝ} (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    [SFinite (volume.withDensity (fun x => ENNReal.ofReal (f x)))] :
    ν ∗ (volume.withDensity (fun x => ENNReal.ofReal (f x))) =
      volume.withDensity (fun z => ENNReal.ofReal (convolutionRealDensity ν f z)) := by
  let F (x : ℝ) := ENNReal.ofReal (f x)
  have mF : Measurable F := hf.measurable.ennreal_ofReal
  let Q := convolutionRealDensity ν f
  have hQ (z : ℝ) : ENNReal.ofReal (Q z) = ∫⁻ y, F (z-y) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (integrable_convolutionRealDensity_section ν hf hC z)
      (Eventually.of_forall fun y => h₀ (z-y))
  ext s hs
  let I (z : ℝ) := s.indicator (fun _ => (1:ℝ≥0∞)) z
  have mI : Measurable I := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs]
  change (∫⁻ z, I z ∂(ν ∗ volume.withDensity F)) = (volume.withDensity (fun z => ENNReal.ofReal (Q z))) s
  rw [Measure.lintegral_conv mI,withDensity_apply _ hs,← lintegral_indicator hs]
  change (∫⁻ y, ∫⁻ x, I (y+x) ∂(volume.withDensity F) ∂ν) =
    ∫⁻ z, s.indicator (fun z => ENNReal.ofReal (Q z)) z
  have hinner (y : ℝ) : (∫⁻ x, I (y+x) ∂(volume.withDensity F)) = ∫⁻ z, I z*F (z-y) := by
    have hm : Measurable (fun x : ℝ => I (y+x)) :=
      mI.comp (measurable_const.add measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul _ mF hm]
    have hMeas : Measurable (fun z => I z*F (z-y)) := mI.mul (mF.comp (measurable_id.sub measurable_const))
    have hmp := (measurePreserving_add_left (volume : Measure ℝ) y).lintegral_comp hMeas
    rw [← hmp]
    apply lintegral_congr
    intro x
    rw [show y+x-y=x by ring]
    exact mul_comm _ _
  simp_rw [hinner]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro z
    have hm : Measurable (fun y : ℝ => F (z-y)) :=
      mF.comp (measurable_const.sub measurable_id)
    rw [lintegral_const_mul (I z) hm,← hQ]
    by_cases hz : z ∈ s <;> simp [I,hz]
  · exact ((mI.comp measurable_snd).mul (mF.comp (measurable_snd.sub measurable_fst))).aemeasurable

/-- The explicit one-increment density in logarithmic coordinates. -/
@[expose] def freeLogGammaStepDensity (a x : ℝ) : ℝ :=
  Real.exp (-a*x-Real.exp (-x))/Real.Gamma a

theorem freeLogGammaStep_eq_density (a : ℝ) :
    freeLogGammaStep a = volume.withDensity (fun x => ENNReal.ofReal (freeLogGammaStepDensity a x)) := by
  rw [show freeLogGammaStep a = volume.withDensity (logInverseGammaDensity a 1) by
    simpa [freeLogGammaStep] using map_log_scale_inverseGammaMeasure (a := a) (c := 1) one_pos]
  congr 1
  funext x
  simp [logInverseGammaDensity,freeLogGammaStepDensity,div_eq_mul_inv,mul_comm]

theorem continuous_freeLogGammaStepDensity (a : ℝ) : Continuous (freeLogGammaStepDensity a) := by
  unfold freeLogGammaStepDensity
  fun_prop

theorem freeLogGammaStepDensity_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ freeLogGammaStepDensity a x :=
  div_nonneg (Real.exp_nonneg _) (Real.Gamma_pos_of_pos ha).le

theorem freeLogGammaStepDensity_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ‖freeLogGammaStepDensity a x‖ ≤ Real.exp (a*Real.log a-a)/Real.Gamma a := by
  rw [Real.norm_of_nonneg (freeLogGammaStepDensity_nonneg ha x),freeLogGammaStepDensity]
  apply div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.Gamma_pos_of_pos ha).le
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (Real.exp_pos (-x)) ha)) ha.le
  rw [Real.log_div (Real.exp_ne_zero _) ha.ne',Real.log_exp] at hh
  rw [show a*(Real.exp (-x)/a-1) = Real.exp (-x)-a by field_simp [ha.ne']] at hh
  linarith

/-- The sum of `m` independent free pairs. -/
@[expose] def freeLogGammaPairs (a : ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | m+1 => freeLogGammaPair a ∗ freeLogGammaPairs a m

private theorem freeLogGammaNegative_isProbabilityMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure ((freeLogGammaStep a).map Neg.neg) := by
  let _ := freeLogGammaStep_isProbabilityMeasure ha
  exact (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance

theorem freeLogGammaPair_isProbabilityMeasure {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (freeLogGammaPair a) := by
  let _ := freeLogGammaStep_isProbabilityMeasure ha
  let _ := freeLogGammaNegative_isProbabilityMeasure ha
  unfold freeLogGammaPair
  infer_instance

theorem freeLogGammaPairs_isProbabilityMeasure {a : ℝ} (ha : 0 < a) (m : ℕ) :
    IsProbabilityMeasure (freeLogGammaPairs a m) := by
  induction m with
  | zero => simp only [freeLogGammaPairs]; infer_instance
  | succ m ih =>
    let _ := freeLogGammaPair_isProbabilityMeasure ha
    let _ := ih
    simp only [freeLogGammaPairs]
    infer_instance

theorem charFun_freeLogGammaPairs {a : ℝ} (ha : 0 < a) (m : ℕ) (u : ℝ) :
    charFun (freeLogGammaPairs a m) u = (freeLogGammaPairCF a u ^ m : ℝ) := by
  induction m with
  | zero => simp [freeLogGammaPairs]
  | succ m ih =>
    let _ := freeLogGammaPair_isProbabilityMeasure ha
    let _ := freeLogGammaPairs_isProbabilityMeasure ha m
    rw [freeLogGammaPairs,charFun_conv,charFun_freeLogGammaPair ha,ih,pow_succ,Complex.ofReal_mul,mul_comm]

/-- The density for a positive number of paired transitions. It is
written with one explicit one-increment density averaged over the others. -/
@[expose] def freeLogGammaPairsDensity (a : ℝ) (m : ℕ) : ℝ → ℝ :=
  convolutionRealDensity ((freeLogGammaStep a).map Neg.neg ∗ freeLogGammaPairs a (m-1))
    (freeLogGammaStepDensity a)

theorem continuous_freeLogGammaPairsDensity {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Continuous (freeLogGammaPairsDensity a m) := by
  let _ := freeLogGammaNegative_isProbabilityMeasure ha
  let _ := freeLogGammaPairs_isProbabilityMeasure ha (m-1)
  exact continuous_convolutionRealDensity _ (continuous_freeLogGammaStepDensity a) (freeLogGammaStepDensity_le ha)

theorem freeLogGammaPairsDensity_nonneg {a : ℝ} (ha : 0 < a) (m : ℕ) (x : ℝ) :
    0 ≤ freeLogGammaPairsDensity a m x :=
  integral_nonneg (fun _ => freeLogGammaStepDensity_nonneg ha _)

theorem freeLogGammaPairsDensity_pos {a : ℝ} (ha : 0 < a) (m : ℕ) (x : ℝ) :
    0 < freeLogGammaPairsDensity a m x := by
  let _ := freeLogGammaNegative_isProbabilityMeasure ha
  let _ := freeLogGammaPairs_isProbabilityMeasure ha (m-1)
  exact convolutionRealDensity_pos _ (continuous_freeLogGammaStepDensity a)
    (fun _ => div_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos ha)) (freeLogGammaStepDensity_le ha) x

theorem freeLogGammaPairsDensity_norm_le {a : ℝ} (ha : 0 < a) (m : ℕ) (x : ℝ) :
    ‖freeLogGammaPairsDensity a m x‖ ≤ Real.exp (a*Real.log a-a)/Real.Gamma a := by
  let _ := freeLogGammaNegative_isProbabilityMeasure ha
  let _ := freeLogGammaPairs_isProbabilityMeasure ha (m-1)
  let ν := (freeLogGammaStep a).map Neg.neg ∗ freeLogGammaPairs a (m-1)
  let _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  change ‖∫ y, freeLogGammaStepDensity a (x-y) ∂ν‖ ≤ _
  simpa using (norm_integral_le_of_norm_le_const (μ := ν)
    (Eventually.of_forall fun y => freeLogGammaStepDensity_le ha (x-y)))

theorem freeLogGammaPairs_eq_withDensity {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    freeLogGammaPairs a m = volume.withDensity (fun x => ENNReal.ofReal (freeLogGammaPairsDensity a m x)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let s := freeLogGammaStep a
  let r := s.map Neg.neg
  let ν := freeLogGammaPairs a m
  let _ := freeLogGammaStep_isProbabilityMeasure ha
  let _ := freeLogGammaNegative_isProbabilityMeasure ha
  let _ := freeLogGammaPairs_isProbabilityMeasure ha m
  let _ : IsProbabilityMeasure s := freeLogGammaStep_isProbabilityMeasure ha
  let _ : IsProbabilityMeasure r := freeLogGammaNegative_isProbabilityMeasure ha
  let _ : IsProbabilityMeasure ν := freeLogGammaPairs_isProbabilityMeasure ha m
  have hs : s = volume.withDensity (fun x => ENNReal.ofReal (freeLogGammaStepDensity a x)) :=
    freeLogGammaStep_eq_density a
  have : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (freeLogGammaStepDensity a x))) :=
    hs ▸ inferInstanceAs (IsProbabilityMeasure s)
  change (s ∗ r) ∗ ν = _
  calc
    _ = (r ∗ ν) ∗ s := by rw [Measure.conv_assoc,Measure.conv_comm s]
    _ = _ := by
      change (r ∗ ν) ∗ s = volume.withDensity
        (fun x => ENNReal.ofReal (convolutionRealDensity (r ∗ ν) (freeLogGammaStepDensity a) x))
      rw [hs]
      exact convolution_eq_withDensity_convolutionRealDensity _
        (continuous_freeLogGammaStepDensity a) (freeLogGammaStepDensity_nonneg ha) (freeLogGammaStepDensity_le ha)

theorem integrable_freeLogGammaPairsDensity {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    Integrable (freeLogGammaPairsDensity a m) := by
  have hm₀ := freeLogGammaPairs_isProbabilityMeasure ha m
  have hi : (∫⁻ x, ENNReal.ofReal (freeLogGammaPairsDensity a m x)) ≠ ∞ := by
    have he : freeLogGammaPairs a m univ =
        ∫⁻ x, ENNReal.ofReal (freeLogGammaPairsDensity a m x) := by
      rw [freeLogGammaPairs_eq_withDensity ha hm,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [← he]
    exact (measure_lt_top _ _).ne
  have h := integrable_toReal_of_lintegral_ne_top
    (continuous_freeLogGammaPairsDensity ha m).measurable.ennreal_ofReal.aemeasurable hi
  exact h.congr (Eventually.of_forall fun x => ENNReal.toReal_ofReal (freeLogGammaPairsDensity_nonneg ha m x))

end HalfSpaceKPZ.Polymer
