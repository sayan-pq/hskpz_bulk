module

public import HalfSpaceKPZ.Polymer.StationarySourceKernel
import HalfSpaceKPZ.Polymer.PolymerWindowMean
import HalfSpaceKPZ.Polymer.PolymerOrder
import Mathlib.Probability.Independence.Integration

/-! # Moment bounds after omitting the source vertex -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem sourceFactor_eq_robinMeanOne {N α : ℝ}
    (hden : 0 < sqrt N+(α-1/2)) {p : EvenSite} (hp : 0 ≤ position p) :
    ∀ ω, (2*sqrt N) * halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω) p =
      (if position p = 0 then 2 * (sqrt N/(sqrt N+(α-1/2))) else 1) * robinMeanOneWeight N α p ω := by
  intro ω
  have hw := robinLogGammaWalkWeight_eq_mean_mul hden p ω
  by_cases hp₀ : position p = 0
  · have hd : p.val.1 = p.val.2 := by unfold position at hp₀; omega
    simp only [robinLogGammaWalkWeight,robinRawWeight,ite_eq_left hp₀] at hw
    simp only [halfWeights,hd,lt_irrefl,ite_false,ite_true,ite_eq_left hp₀]
    rw [hd] at hw
    rw [mul_assoc,hw,mul_assoc]
  · have hd : p.val.2 < p.val.1 := by unfold position at hp hp₀; omega
    simp only [robinLogGammaWalkWeight,robinRawWeight,ite_eq_right hp₀,one_mul] at hw
    simp only [halfWeights,ite_eq_left hd,ite_eq_right hp₀,one_mul]
    exact hw

/-- The source factor has mean and second moment at least one in the large
rows. At strictly positive starts, its squared discrepancy from one is exact. -/
theorem eventually_robinPartitionSourceFactor_moments (α : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ p : EvenSite, 0 ≤ position p →
      let μ := environmentLaw (latticeTheta N)
      let R := robinPartitionSourceFactor N α p
      (∀ᵐ ω ∂μ, 0 < R ω) ∧ Integrable R μ ∧ Integrable (fun ω ↦ R ω^2) μ ∧
      1 ≤ (∫ ω, R ω ∂μ) ∧ 1 ≤ (∫ ω, R ω^2 ∂μ) ∧
      (0 < position p → (∫ ω, (R ω-1)^2 ∂μ) = 1/(2*sqrt (N : ℝ)-1)) := by
  have hs := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_ge_atTop (2*(|α-1/2|+1)),eventually_gt_atTop (0:ℕ)] with N hlarge hN
  intro p hp μ R
  change 2*(|α-1/2|+1) ≤ sqrt (N : ℝ) at hlarge
  have hs₀ : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by exact_mod_cast hN)
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hα : 0 < latticeTheta N+α := by unfold latticeTheta; linarith [neg_abs_le (α-1/2)]
  have hden : 0 < sqrt (N : ℝ)+(α-1/2) := by linarith [neg_abs_le (α-1/2)]
  let c := if position p = 0 then 2 * (sqrt (N : ℝ)/(sqrt (N : ℝ)+(α-1/2))) else 1
  have hc : 1 ≤ c := by
    unfold c
    split_ifs
    · rw [← mul_div_assoc]
      exact (le_div_iff₀ hden).mpr (by linarith [le_abs_self (α-1/2)])
    · exact le_rfl
  have hz : 2 < robinSiteShape N α p := by
    linarith [robinSiteShape_sub_two_lower hlarge p]
  let W := robinMeanOneWeight N α p
  have he (ω : Environment) : R ω = c * W ω := sourceFactor_eq_robinMeanOne hden hp ω
  obtain ⟨h₁,h₂,hE₁,hE₂⟩ := robinMeanOneWeight_moments hθ hα p hz
  have hpos : ∀ᵐ ω ∂μ, 0 < R ω := by
    filter_upwards [ae_bulkWeight_pos hθ] with ω h
    unfold R robinPartitionSourceFactor halfWeights
    split_ifs with hp₁ hp₂
    · exact mul_pos (by positivity) (h _)
    · exact mul_pos (by positivity) (boundaryWeight_pos hα ω _)
    · exfalso
      change 0 ≤ position p at hp
      unfold position at hp
      omega
  refine ⟨hpos,?_,?_,?_,?_,?_⟩
  · have hRW : R = fun ω ↦ c * W ω := funext he
    rw [hRW]
    exact h₁.const_mul _
  · simp_rw [he,mul_pow]
    exact h₂.const_mul _
  · change ∫ ω, W ω ∂μ = 1 at hE₁
    simp_rw [he,integral_const_mul,hE₁,mul_one]
    exact hc
  · change ∫ ω, W ω^2 ∂μ = _ at hE₂
    simp_rw [he,mul_pow,integral_const_mul,hE₂]
    have hc₀ : 0 ≤ c := zero_le_one.trans hc
    have hd₀ : 0 ≤ 1/(robinSiteShape N α p-2) := by positivity
    nlinarith [mul_nonneg (sq_nonneg c) hd₀]
  · intro hpos'
    have hc' : c = 1 := by simp [c,ne_of_gt hpos']
    have he' (ω : Environment) : R ω = W ω := by rw [he,hc',one_mul]
    have h := integral_scaled_meanOne_sub_one_sq h₁ h₂ hE₁ hE₂ 1
    have hd : robinSiteShape N α p-2 = 2*sqrt (N : ℝ)-1 := by
      rw [robinSiteShape,ite_eq_right (ne_of_gt hpos')]
      unfold latticeTheta
      ring
    simpa only [he',W,μ,one_mul,one_pow,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,hd] using h

private theorem integrable_sq_of_indep_factor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P R K : Ω → ℝ} (hP : ∀ ω, P ω = R ω * K ω)
    (hi : R ⟂ᵢ[μ] K) (hR : Measurable R) (hK : Measurable K)
    (hRpos : ∀ᵐ ω ∂μ, 0 < R ω) (hR₂ : 1 ≤ ∫ ω, R ω^2 ∂μ)
    (hP₂ : Integrable (fun ω ↦ P ω^2) μ) :
    Integrable (fun ω ↦ K ω^2) μ ∧ (∫ ω, K ω^2 ∂μ) ≤ ∫ ω, P ω^2 ∂μ := by
  let A (ω : Ω) := R ω^2
  let B (ω : Ω) := K ω^2
  have hA : Measurable A := hR.pow_const 2
  have hB : Measurable B := hK.pow_const 2
  have hInd : A ⟂ᵢ[μ] B := hi.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hAB : Integrable (fun ω ↦ A ω * B ω) μ := by
    simpa only [A,B,← mul_pow,← hP] using hP₂
  have hne : ¬A =ᵐ[μ] 0 := by
    intro h
    obtain ⟨ω, h₁, h₂⟩ := (h.and hRpos).exists
    exact (sq_pos_of_pos h₂).ne' h₁
  have hBi : Integrable B μ :=
    hInd.integrable_right_of_integrable_op (fun x y : ℝ ↦ x*y) 1 one_ne_zero
      (fun x y ↦ by simp) hAB hA.aestronglyMeasurable hB.aestronglyMeasurable hne
  refine ⟨hBi,?_⟩
  have hMul := hInd.integral_mul_eq_mul_integral hA.aestronglyMeasurable hB.aestronglyMeasurable
  simp only [Pi.mul_apply,A,B,← mul_pow,← hP] at hMul
  rw [hMul]
  exact le_mul_of_one_le_left (integral_nonneg fun _ ↦ sq_nonneg _) hR₂

/-- Omitting the source keeps the uniform second moment. At every positive
start the squared error from that omission vanishes at the bulk weight rate. -/
theorem eventually_robinPartition_afterStart_moments (α : ℝ) {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ p q : EvenSite, time p ≤ time q →
      τ*N ≤ (stepCount p q : ℝ) → (stepCount p q : ℝ) ≤ T*N →
      0 ≤ position p → 0 ≤ position q →
      let μ := environmentLaw (latticeTheta N)
      let K := normalizedRobinPartitionAfterStart N α p q
      let P := normalizedLogGammaPartition N .reflected α p q
      Integrable (fun ω ↦ K ω^2) μ ∧ (∫ ω, K ω^2 ∂μ) ≤ C ∧
      (0 < position p → (∫ ω, (P ω-K ω)^2 ∂μ) ≤ C/(2*sqrt (N : ℝ)-1)) := by
  obtain ⟨C,hC,hfull⟩ := normalizedLogGammaPartition_moments_uniform α hτ hT
  refine ⟨C,hC,?_⟩
  filter_upwards [hfull,eventually_robinPartitionSourceFactor_moments α, eventually_gt_atTop (0:ℕ),
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with N hfn hsn hN hsq
  intro p q ht hl hu hp hq μ K P
  let R := robinPartitionSourceFactor N α p
  obtain ⟨hRpos,_,_,_,hR₂,hRerror⟩ := hsn p hp
  obtain ⟨hP₂,hPC⟩ := hfn .reflected p q ht hl hu (fun _ ↦ ⟨hp,hq⟩)
  simp only [Real.norm_eq_abs,sq_abs] at hP₂ hPC
  have he (ω : Environment) : P ω = R ω * K ω := normalized_robin_partition_eq_source_mul N hN α p q ω
  have hR := measurable_robinPartitionSourceFactor N α p
  have hK := measurable_normalizedRobinPartitionAfterStart N α p q
  have hi := indepFun_robinPartitionSourceFactor_afterStart N α p q
  obtain ⟨hki,hkm⟩ := integrable_sq_of_indep_factor (P := P) he hi hR hK hRpos hR₂ hP₂
  refine ⟨hki,hkm.trans hPC,?_⟩
  intro hp'
  have hInd : (fun ω ↦ (R ω-1)^2) ⟂ᵢ[μ] (fun ω ↦ K ω^2) :=
    hi.comp ((measurable_id.sub_const _).pow_const 2) (measurable_id.pow_const 2)
  have hEq (ω : Environment) : (P ω-K ω)^2 = (R ω-1)^2 * K ω^2 := by
    rw [he]
    ring
  simp_rw [hEq]
  have h := hInd.integral_mul_eq_mul_integral ((hR.sub_const _).pow_const 2).aestronglyMeasurable
    (hK.pow_const 2).aestronglyMeasurable
  simp only [Pi.mul_apply] at h
  rw [h,hRerror hp',one_div,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hkm.trans hPC) (by
    change 1 ≤ sqrt (N : ℝ) at hsq
    linarith)

/-- The omitted-source kernel is nonnegative and its first moment is
bounded by the inclusive first moment, including at wall sources. -/
theorem eventually_robinPartition_afterStart_mean_le (α : ℝ) {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∀ᶠ N : ℕ in atTop, ∀ p q : EvenSite, time p ≤ time q →
      τ*N ≤ (stepCount p q : ℝ) → (stepCount p q : ℝ) ≤ T*N →
      0 ≤ position p → 0 ≤ position q →
      let μ := environmentLaw (latticeTheta N)
      let K := normalizedRobinPartitionAfterStart N α p q
      (∀ᵐ ω ∂μ, 0 ≤ K ω) ∧ Integrable K μ ∧
      (∫ ω, K ω ∂μ) ≤ ∫ ω, normalizedLogGammaPartition N .reflected α p q ω ∂μ := by
  obtain ⟨_,_,h⟩ := eventually_robinPartition_afterStart_moments α hτ hT
  have hα : ∀ᶠ N : ℕ in atTop, 0 < latticeTheta N + α := by
    filter_upwards [(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (-α)]
      with N hN
    change -α < sqrt (N : ℝ) at hN
    unfold latticeTheta
    linarith
  filter_upwards [h,eventually_robinPartitionSourceFactor_moments α,eventually_gt_atTop (0:ℕ),hα]
    with N hm hs hN hαN
  intro p q ht hl hu hp hq μ K
  let R := robinPartitionSourceFactor N α p
  obtain ⟨hpos,_,_,hmR,_,_⟩ := hs p hp
  have hKi : Integrable K μ := ((memLp_two_iff_integrable_sq
    (measurable_normalizedRobinPartitionAfterStart N α p q).aestronglyMeasurable).mpr
      (hm p q ht hl hu hp hq).1).integrable (by norm_num)
  have hKpos : ∀ᵐ ω ∂μ, 0 ≤ K ω := by
    filter_upwards [hpos,normalizedLogGammaPartition_order hαN le_rfl p q] with ω hr hP
    have hh := hP.1.trans hP.2.2.1
    rw [normalized_robin_partition_eq_source_mul N hN α p q] at hh
    exact nonneg_of_mul_nonneg_right hh hr
  have hEq := (indepFun_robinPartitionSourceFactor_afterStart N α p q).integral_mul_eq_mul_integral
    (measurable_robinPartitionSourceFactor N α p).aestronglyMeasurable
    (measurable_normalizedRobinPartitionAfterStart N α p q).aestronglyMeasurable
  simp only [Pi.mul_apply,← normalized_robin_partition_eq_source_mul N hN α p q] at hEq
  refine ⟨hKpos,hKi,?_⟩
  rw [hEq]
  exact le_mul_of_one_le_left (integral_nonneg_of_ae hKpos) hmR

end HalfSpaceKPZ.Polymer
