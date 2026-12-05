module

public import HalfSpaceKPZ.Probability.BridgeBarrier
public import HalfSpaceKPZ.Probability.PathLaws
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Positive compact tubes for centered Brownian paths and bridges -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace HalfSpaceKPZ

private theorem isPreBrownianReal_normalized_independent_difference :
    IsPreBrownianReal (fun t (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) ↦ (√2)⁻¹*(p.1 t-p.2 t))
      (brownianPathLaw.prod brownianPathLaw) := by
  let μ := brownianPathLaw
  let ν := μ.prod μ
  let X (t : ℝ≥0) (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) := p.1 t
  let Y (t : ℝ≥0) (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) := p.2 t
  have hX : IsPreBrownianReal X ν := ⟨fun I ↦
    (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw I).comp measurePreserving_fst.hasLaw⟩
  have hY : IsPreBrownianReal Y ν := ⟨fun I ↦
    (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw I).comp measurePreserving_snd.hasLaw⟩
  have hc : (√(2:ℝ))⁻¹*(√(2:ℝ))⁻¹ = 1/2 := by
    rw [← mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  apply IsGaussianProcess.isPreBrownianReal_of_covariance
  · refine ⟨fun I ↦ ?_⟩
    have hi : IndepFun (fun p ↦ I.restrict (X · p)) (fun p ↦ I.restrict (Y · p)) ν :=
      indepFun_prod (Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _)
        (Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _)
    exact (iIndepFun.hasGaussianLaw_fun_sub (hX.hasLaw I).hasGaussianLaw (hY.hasLaw I).hasGaussianLaw hi).fun_smul _
  · intro t
    change (∫ p, (√2)⁻¹*(X t p-Y t p) ∂ν) = 0
    rw [integral_const_mul,integral_sub (hX.integrable_eval _) (hY.integrable_eval _),
      hX.integral_eval,hY.integral_eval,sub_self,mul_zero]
  · intro s t hst
    change cov[fun p ↦ (√2)⁻¹*(X s p-Y s p), fun p ↦ (√2)⁻¹*(X t p-Y t p);ν] = s
    have hXY : cov[X s,Y t;ν] = 0 := covariance_fst_snd_prod
      (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    have hYX : cov[Y s,X t;ν] = 0 := by
      rw [covariance_comm]
      exact covariance_fst_snd_prod
        (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
        (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    rw [covariance_const_mul_left,covariance_const_mul_right,covariance_fun_sub_fun_sub
      (hX.isGaussianProcess.hasGaussianLaw_eval s).memLp_two (hY.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two (hY.isGaussianProcess.hasGaussianLaw_eval t).memLp_two,
      hXY,hYX,hX.covariance_eval,hY.covariance_eval,min_eq_left hst,← mul_assoc,hc]
    ring

/-- The normalized difference of two independent Brownian paths again has
the canonical Brownian path law. -/
theorem map_brownianPathLaw_prod_normalized_difference :
    (brownianPathLaw.prod brownianPathLaw).map (fun p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) ↦ (√2)⁻¹ • (p.1-p.2)) =
      brownianPathLaw := by
  let f (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) := (√2)⁻¹ • (p.1-p.2)
  have mf : Measurable f := ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (((ContinuousMap.measurable_eval t).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval t).comp measurable_snd)).const_mul _
  apply measure_eq_of_map_finset_eval_eq
  intro I
  let g (p : C(ℝ≥0,ℝ)) := I.restrict (⇑p)
  have mg : Measurable g := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  change ((brownianPathLaw.prod brownianPathLaw).map f).map g = _
  rw [Measure.map_map mg mf]
  exact (isPreBrownianReal_normalized_independent_difference.hasLaw I).map_eq.trans
    (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw I).map_eq.symm

private theorem exists_measure_ball_pos {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [Nonempty X] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    ∃ x, 0 < μ (Metric.ball x r) := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq X
  have hCover : (⋃ n, Metric.ball (d n) r) = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hd x r hr
    exact mem_iUnion.mpr ⟨n,hn⟩
  have h : μ (⋃ n, Metric.ball (d n) r) ≠ 0 := by rw [hCover,measure_univ]; simp
  obtain ⟨n,hn⟩ := exists_measure_pos_of_not_measure_iUnion_null h
  exact ⟨d n,hn⟩

/-- Brownian motion assigns positive mass to every centered uniform tube
over a compact time interval. -/
theorem brownianPathLaw_compact_zero_tube_pos (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    0 < brownianPathLaw {p | ∀ t ≤ T, |p t| < ε} := by
  let _ : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (by
    simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T)))
  let R (p : C(ℝ≥0,ℝ)) : C(Iic T,ℝ) := p.comp ⟨Subtype.val,continuous_subtypeVal⟩
  have mR : Measurable R := ContinuousMap.measurable_iff_eval.mpr fun _ ↦ ContinuousMap.measurable_eval _
  let ν := brownianPathLaw.map R
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mR.aemeasurable).mpr inferInstance
  obtain ⟨c,hc⟩ := exists_measure_ball_pos ν (show 0 < ε/3 by positivity)
  let A := R ⁻¹' Metric.ball c (ε/3)
  have mA : MeasurableSet A := mR Metric.isOpen_ball.measurableSet
  have hA : 0 < brownianPathLaw A := by rwa [show ν _ = _ from Measure.map_apply mR Metric.isOpen_ball.measurableSet] at hc
  let f (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) := (√2)⁻¹ • (p.1-p.2)
  have mf : Measurable f := ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (((ContinuousMap.measurable_eval t).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval t).comp measurable_snd)).const_mul _
  let Z : Set C(ℝ≥0,ℝ) := {p | ∀ t ≤ T, |p t| < ε}
  have hZ : Z = R ⁻¹' Metric.ball 0 ε := by
    ext p
    change (∀ t ≤ T, |p t| < ε) ↔ dist (R p) 0 < ε
    rw [dist_zero_right,ContinuousMap.norm_lt_iff (R p) hε]
    exact ⟨fun hp t ↦ hp t t.property,fun hp t ht ↦ hp ⟨t,ht⟩⟩
  have mZ : MeasurableSet Z := by rw [hZ]; exact mR Metric.isOpen_ball.measurableSet
  have hSub : A ×ˢ A ⊆ f ⁻¹' Z := by
    intro p hp t ht
    have h₁ : ‖R p.1-c‖ < ε/3 := by rw [← dist_eq_norm]; exact hp.1
    have h₂ : ‖R p.2-c‖ < ε/3 := by rw [← dist_eq_norm]; exact hp.2
    have ht₁ := (ContinuousMap.norm_coe_le_norm (R p.1-c) ⟨t,ht⟩).trans_lt h₁
    have ht₂ := (ContinuousMap.norm_coe_le_norm (R p.2-c) ⟨t,ht⟩).trans_lt h₂
    change |p.1 t-c ⟨t,ht⟩| < ε/3 at ht₁
    change |p.2 t-c ⟨t,ht⟩| < ε/3 at ht₂
    have hD : |p.1 t-p.2 t| < ε := by
      rw [show p.1 t-p.2 t = (p.1 t-c ⟨t,ht⟩)-(p.2 t-c ⟨t,ht⟩) by ring]
      have h := norm_sub_le (p.1 t-c ⟨t,ht⟩) (p.2 t-c ⟨t,ht⟩)
      simp only [Real.norm_eq_abs] at h
      exact h.trans_lt (by linarith)
    change |(√2)⁻¹*(p.1 t-p.2 t)| < ε
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
    have hC : (√(2:ℝ))⁻¹ ≤ 1 := (inv_le_one₀ (sqrt_pos.mpr (by norm_num))).mpr
      ((le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
    exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans_lt hD
  change 0 < brownianPathLaw Z
  rw [← map_brownianPathLaw_prod_normalized_difference,Measure.map_apply mf mZ]
  exact (by simpa [Measure.prod_prod] using ENNReal.mul_pos hA.ne' hA.ne' :
    0 < (brownianPathLaw.prod brownianPathLaw) (A ×ˢ A)).trans_le (measure_mono hSub)

/-- A centered Brownian bridge has positive mass in every uniform tube
around its zero path on the bridge interval. -/
theorem brownianBridge_compact_zero_tube_pos {T : ℝ≥0} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    0 < brownianPathLaw {p | ∀ t ≤ T, |brownianBridgePath T 0 0 p t| < ε} := by
  refine (brownianPathLaw_compact_zero_tube_pos T (show 0 < ε/3 by positivity)).trans_le (measure_mono ?_)
  intro p hp t ht
  have hT' : 0 < (T:ℝ) := hT
  have hRatio : ((t:ℝ)/(T:ℝ)) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (NNReal.coe_nonneg _) hT'.le,(div_le_iff₀ hT').mpr (by simpa using ht)⟩
  change |p t - ((t:ℝ)/(T:ℝ))*p T + (0+((t:ℝ)/(T:ℝ))*(0-0))| < ε
  simp only [sub_self,mul_zero,add_zero]
  have hP := hp T le_rfl
  have ht' := hp t ht
  have hQ : |((t:ℝ)/(T:ℝ))*p T| ≤ |p T| := by
    rw [abs_mul,abs_of_nonneg hRatio.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hRatio.2
  have h := norm_sub_le (p t) (((t:ℝ)/(T:ℝ))*p T)
  simp_rw [Real.norm_eq_abs] at h
  exact h.trans_lt (by linarith)

end HalfSpaceKPZ
