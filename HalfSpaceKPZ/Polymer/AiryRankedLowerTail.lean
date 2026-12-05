module

public import HalfSpaceKPZ.Polymer.AiryOrderedOrthantLimit
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Lower-tail tightness of each fixed ordered line -/

noncomputable section
public section

open Filter Finset MeasureTheory Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

private theorem airyConstantWeightFredholm_le_exp_neg_trace (b : ℝ) {d : ℝ}
    (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    0 ≤ gramFredholmDet (ENNReal.ofReal d • volume.restrict (Ioi b)) airyKernel ∧
    gramFredholmDet (ENNReal.ofReal d • volume.restrict (Ioi b)) airyKernel ≤
      exp (-d*(∫ x in Ioi b, airyKernel x x)) := by
  let μ := (volume : Measure ℝ).restrict (Ioi b)
  let ν := ENNReal.ofReal d • μ
  have hν : ν ≤ μ := by
    intro s
    rw [smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left' (by simpa using ENNReal.ofReal_le_ofReal hd₁)
  have hK : airyKernel = fun x y ↦ ⟪airyFeature x,airyFeature y⟫_ℝ :=
    funext fun x ↦ funext (airyKernel_eq_inner x)
  have hdiag (x : ℝ) : ‖airyFeature x‖^2 = airyKernel x x := by
    rw [airyKernel_eq_inner,real_inner_self_eq_norm_sq]
  have hi : Integrable (fun x ↦ ‖airyFeature x‖^2) μ := by
    simp_rw [hdiag]
    exact integrableOn_airyKernel_diagonal b
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : MeasurableSpace (Lp ℝ 2 (volume.restrict (Ioi (0:ℝ)))) := borel _
  let : BorelSpace (Lp ℝ 2 (volume.restrict (Ioi (0:ℝ)))) := ⟨rfl⟩
  let _ : SigmaFinite ν := SMul.sigmaFinite d.toNNReal
  have hc (v : Lp ℝ 2 (volume.restrict (Ioi (0:ℝ)))) :
      (∫ x, ⟪airyFeature x,v⟫_ℝ^2 ∂ν) ≤ ‖v‖^2 := by
    rw [integral_smul_measure,ENNReal.toReal_ofReal hd₀.le,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (integral_sq_airyFeature_le_norm_sq b v) hd₀.le).trans
      (mul_le_of_le_one_left (sq_nonneg _) hd₁)
  have h := gramFredholmDet_bounds_of_contraction (le_refl ν) airyFeature
    continuous_airyFeature.measurable (hi.mono_measure hν) hc
  simp_rw [hdiag,← hK] at h
  simpa only [ν,μ,integral_smul_measure,ENNReal.toReal_ofReal hd₀.le,smul_eq_mul,neg_mul] using And.intro h.1 h.2.2

/-- A deletion weight at a single time gives the ordinary Airy Fredholm
series with its observation measure multiplied by the deletion rate. -/
theorem extendedAiryCountFredholm_single_label {k : ℕ} (t b : Fin k → ℝ)
    (j : Fin k) (d : ℝ) :
    extendedAiryCountFredholm t b (fun p ↦ if p.1=j then d else 0) =
      gramFredholmDet (ENNReal.ofReal d • volume.restrict (Ioi (b j))) airyKernel := by
  let μ := (volume : Measure ℝ).restrict (Ioi (b j))
  let q (x : ℝ) : Fin k × ℝ := (j,x)
  let ν := ENNReal.ofReal d • μ
  have mq : Measurable q := measurable_const.prodMk measurable_id
  have hmap : μ.map q = (extendedAiryGapRegion b).restrict (Prod.fst ⁻¹' {j}) := by
    unfold μ extendedAiryGapRegion
    rw [Measure.restrict_restrict (measurable_fst (measurableSet_singleton j))]
    have hS : Prod.fst ⁻¹' {j} ∩ {p : Fin k × ℝ | b p.1 < p.2} = {j} ×ˢ Ioi (b j) := by
      ext p
      simp only [mem_inter_iff,Set.mem_preimage,mem_singleton_iff,mem_ofPred_eq,mem_prod,Set.mem_Ioi]
      exact ⟨fun ⟨h,h'⟩ ↦ ⟨h,h ▸ h'⟩,fun ⟨h,h'⟩ ↦ ⟨h,h.symm ▸ h'⟩⟩
    rw [hS,← Measure.prod_restrict,Measure.restrict_singleton,Measure.count_singleton,one_smul,
      Measure.dirac_prod]
  have hμ : (extendedAiryGapRegion b).withDensity
      (fun p ↦ ENNReal.ofReal (if p.1=j then d else 0)) = ν.map q := by
    have hD : (fun p : Fin k × ℝ ↦ ENNReal.ofReal (if p.1=j then d else 0)) =
        (Prod.fst ⁻¹' {j}).indicator (fun _ : Fin k × ℝ ↦ ENNReal.ofReal d) := by
      funext p
      by_cases hp : p.1=j <;> simp [hp,Set.indicator]
    rw [hD,withDensity_indicator (measurable_fst (measurableSet_singleton j)),withDensity_const,← hmap]
    exact (Measure.map_smul _ mq.aemeasurable).symm
  unfold extendedAiryCountFredholm
  rw [hμ]
  let _ : SigmaFinite ν := SMul.sigmaFinite d.toNNReal
  let _ : SigmaFinite (ν.map q) := (measurableEmbedding_prodMk_left j).sigmaFinite_map
  have h := gramFredholmDet_eq_of_measurePreserving (μ := ν) (ν := ν.map q) ⟨mq,rfl⟩
    (fun p p' ↦ extendedAiryKernel (t p.1) p.2 (t p'.1) p'.2)
    (measurable_extendedAiryKernel_at_labels t)
  simpa only [q,extendedAiryKernel_eq_airyKernel] using h.symm

/-- At fixed positive deletion rate the single-time Airy generator
vanishes as the threshold tends to negative infinity. -/
theorem tendsto_extendedAiryCountFredholm_single_label_atBot {k : ℕ} (t : Fin k → ℝ)
    (j : Fin k) {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    Tendsto (fun L : ℝ ↦ extendedAiryCountFredholm t (fun _ ↦ L)
      (fun p ↦ if p.1=j then d else 0)) atBot (𝓝 0) := by
  simp_rw [extendedAiryCountFredholm_single_label t _ j d]
  refine squeeze_zero (fun L ↦ (airyConstantWeightFredholm_le_exp_neg_trace L hd₀ hd₁).1)
    (fun L ↦ (airyConstantWeightFredholm_le_exp_neg_trace L hd₀ hd₁).2) ?_
  apply Real.tendsto_exp_atBot.comp
  simp_rw [neg_mul]
  exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hd₀ tendsto_integral_airyKernel_diagonal_atBot)

private theorem hermiteSoftEdgeCountWeight_single_label {k : ℕ} (n : ℕ) (j : Fin k)
    (L z : ℝ) (ω : ℕ → Fin (n+1) → ℝ) :
    hermiteSoftEdgeCountWeight n (fun _ ↦ L) (fun p ↦ if p.1=j then 1-z else 0) ω =
      z^(configurationAboveCount (hermiteSoftEdgeConfiguration n ω j) L) := by
  unfold hermiteSoftEdgeCountWeight
  rw [Fintype.prod_prod_type,Finset.prod_eq_single j]
  · simp only [ite_true,sub_sub_cancel,configurationAboveCount,← prod_filter,prod_const]
  · intro j' _ hj'
    apply Finset.prod_eq_one
    intro p _
    simp [hj']
  · simp

/-- Every fixed line rank stays above a sufficiently low threshold with
arbitrarily high probability, uniformly for large Hermite ensembles. -/
theorem eventually_hermiteSoftEdge_ranked_lower_tail {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (hE : HermiteSoftEdgeConvergence t) (j : Fin (k+1)) (i : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ᶠ n in atTop, (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).real
      {ω | configurationAboveCount (hermiteSoftEdgeConfiguration n ω j) L ≤ i} < ε := by
  let d (p : Fin (k+1) × ℝ) := if p.1=j then (1/2:ℝ) else 0
  let z : ℝ := 1/2
  have hz₀ : 0 < z := by norm_num [z]
  have hz₁ : z ≤ 1 := by norm_num [z]
  have hpos := mul_pos (pow_pos hz₀ i) hε
  have hG := tendsto_extendedAiryCountFredholm_single_label_atBot t j
    (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)≤1 by norm_num)
  obtain ⟨L,hL⟩ := (hG.eventually_lt_const hpos).exists
  have md : Measurable d := Measurable.ite (measurable_fst (measurableSet_singleton j)) measurable_const measurable_const
  have h := tendsto_hermiteSoftEdgeCountWeight_of_generatingIdentity t (fun _ ↦ L) ht
    (hermiteMultitimeCountGeneratingIdentity_proved t ht) hE d md
    (fun p ↦ by by_cases hp : p.1=j <;> norm_num [d,hp])
    (fun p ↦ by by_cases hp : p.1=j <;> norm_num [d,hp])
  refine ⟨L,(h.eventually_lt_const (show extendedAiryCountFredholm t (fun _ ↦ L) d < z^i*ε from hL)).mono ?_⟩
  intro n hn
  let μ := noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)
  let a (ω : ℕ → Fin (n+1) → ℝ) := configurationAboveCount (hermiteSoftEdgeConfiguration n ω j) L
  let A := {ω | a ω ≤ i}
  have ma : Measurable a := (measurable_configurationAboveCount L).comp <| by
    apply Measurable.of_eval
    intro p
    have mj : Measurable (fun ω : ℕ → Fin (n+1) → ℝ ↦ ω j.val) := measurable_pi_apply _
    exact (((measurable_pi_apply p).comp mj).sub_const _).const_mul _
  have mA : MeasurableSet A := ma measurableSet_Iic
  have mh : ∀ ω, A.indicator (fun _ ↦ z^i) ω ≤ z^(a ω) := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have hh : a ω ≤ i := hω
      rw [show i = a ω + (i-a ω) by omega,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hz₀.le _) (pow_le_one₀ hz₀.le hz₁)
    · rw [indicator_of_notMem hω]
      positivity
  have hI : Integrable (fun ω ↦ z^(a ω)) μ := (integrable_const (1:ℝ)).mono'
    ((measurable_of_countable (fun m : ℕ ↦ z^m)).comp ma).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg hz₀.le _)]
      exact pow_le_one₀ hz₀.le hz₁)
  have hM := integral_mono ((integrable_const (z^i)).indicator mA) hI mh
  rw [integral_indicator mA,integral_const] at hM
  change (μ.restrict A).real univ * z^i ≤ ∫ ω, z^(a ω) ∂μ at hM
  rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,mul_comm] at hM
  have hW (ω : ℕ → Fin (n+1) → ℝ) : hermiteSoftEdgeCountWeight n (fun _ ↦ L) d ω = z^(a ω) := by
    have hd : d = fun p ↦ if p.1=j then 1-z else 0 := by
      funext p
      by_cases hp : p.1=j <;> norm_num [d,z,hp]
    rw [hd,hermiteSoftEdgeCountWeight_single_label]
  simp_rw [hW] at hn
  exact lt_of_mul_lt_mul_left (hM.trans_lt hn) (pow_nonneg hz₀.le _)

end HalfSpaceKPZ.Polymer
