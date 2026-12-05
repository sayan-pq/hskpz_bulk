module

public import HalfSpaceKPZ.Probability.BrownianSoftBlockMidpointReference
public import HalfSpaceKPZ.Probability.BrownianSoftMidpointGap

/-! # Uniform small-gap control in a finite soft Gibbs block -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Translating the common midpoint upward leaves the internal interaction
unchanged and increases the nearest-lower-wall weight. -/
theorem monotone_brownianBlockCommonMidpointWeight (m : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hMon : Monotone H)
    (p : BrownianCompactOneLowerParameters m T) (r : BrownianBlockMidpointResidual m) :
    Monotone (fun x ↦ brownianBlockCommonMidpointWeight m σ T H p (r,x)) := by
  intro x y hxy
  have hy : x+(y-x) = y := by ring
  rw [← hy]
  unfold brownianBlockCommonMidpointWeight brownianSoftBridgeTopBlockWeight
  dsimp only
  rw [commonMidpointChainWeight_shift,blockMidpointPaths_shift_tent]
  apply mul_le_mul' le_rfl
  apply antitone_bridge_interaction_of_pointwise H hMon
  intro s _
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hσ (sub_nonneg.mpr hxy)) (brownianBridgeMidpointTent_nonneg hT s))

/-- After capping the mean of the resampled block at its endpoint and
midpoint pins, the probability of a gap of size at most `ε` to the next
curve is bounded by a constant times `ε`, uniformly in the wall and its
soft interaction strength. -/
theorem brownianSoftNearestLowerCompactKernel_block_midpointGap_le (m : ℕ)
    {σ M ε : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (hMon : Monotone H)
    (p : BrownianCompactOneLowerParameters m T)
    (hA : |gaussianVectorMean m p.1.1| ≤ M) (hB : |gaussianVectorMean m p.1.2| ≤ M) :
    let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
    let v := (T/4)/((m:ℝ≥0)+1)
    brownianSoftNearestLowerCompactKernel m σ hT H p
      {f | |gaussianVectorMean m (fun i ↦ f i s)| ≤ M ∧ |f (Fin.last m) s-p.2 s| ≤ ε} ≤
      (gaussianReal 0 v (Icc (2*M/σ+1) (2*M/σ+2)))⁻¹ *
        ENNReal.ofReal ((√(2*π*(v:ℝ)))⁻¹*(2*ε/σ)) := by
  intro s v
  let C : Set (Fin (m+1) → C(Iic T,ℝ)) :=
    {f | |gaussianVectorMean m (fun i ↦ f i s)| ≤ M ∧ |f (Fin.last m) s-p.2 s| ≤ ε}
  let ρ := brownianBlockMidpointResidualMeasure m σ T p
  let ν := gaussianReal 0 v
  let F := brownianBridgeWindowRestrict T ∘ brownianBlockMidpointPaths m σ T
  let W := brownianBlockCommonMidpointWeight m σ T H p
  let J := Icc (2*M/σ+1) (2*M/σ+2)
  let L := ENNReal.ofReal ((√(2*π*(v:ℝ)))⁻¹*(2*ε/σ))
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_brownianBlockMidpointResidualMeasure m σ T p
  have hN : (0:ℝ≥0) < (m:ℝ≥0)+1 := by positivity
  have hv : 0 < v := div_pos (div_pos hT (by norm_num)) hN
  have mC : MeasurableSet C := by
    have cE : Continuous (fun f : Fin (m+1) → C(Iic T,ℝ) ↦ fun i ↦ f i s) :=
      continuous_pi fun i ↦ (continuous_eval_const s).comp (continuous_apply i)
    exact (measurableSet_le ((continuous_gaussianVectorMean m).comp cE).abs.measurable measurable_const).inter
      (measurableSet_le (((continuous_apply (Fin.last m)).comp cE).sub continuous_const).abs.measurable measurable_const)
  have mF : Measurable F := (measurable_brownianBridgeWindowRestrict T).comp
    (measurable_brownianBlockMidpointPaths _ _ _)
  have mW : Measurable W := measurable_brownianBlockCommonMidpointWeight _ _ _ _ _
  have hBin : ∀ᵐ r ∂ρ, ν (Prod.mk r ⁻¹' (F ⁻¹' C)) ≤ L ∧
      ∀ x, (r,x) ∈ F ⁻¹' C → ∀ y ∈ J, (1:ℝ≥0∞)*W (r,x) ≤ W (r,y) := by
    filter_upwards [ae_brownianBlockMidpointPaths_midpointMean m σ hσ.ne' hT p] with r hr
    constructor
    · let b := (F (r,0) (Fin.last m) s)
      let d := (p.2 s-b)/σ
      have hEval (x : ℝ) : F (r,x) (Fin.last m) s = b+σ*x := by
        change brownianBlockMidpointPaths m σ T (r,x) (Fin.last m) (T/2) = _
        rw [← zero_add x,blockMidpointPaths_shift_tent,add_apply,smul_apply,
          brownianBridgeMidpointTent_at_midpoint hT,smul_eq_mul,mul_one,zero_add]
        rfl
      have hSub : Prod.mk r ⁻¹' (F ⁻¹' C) ⊆ Icc (d-ε/σ) (d+ε/σ) := by
        intro x hx
        have h : |F (r,x) (Fin.last m) s-p.2 s| ≤ ε := hx.2
        rw [hEval] at h
        have h₀ : d-ε/σ = (p.2 s-b-ε)/σ := by unfold d; ring
        have h₁ : d+ε/σ = (p.2 s-b+ε)/σ := by unfold d; ring
        rw [h₀,h₁]
        exact ⟨(div_le_iff₀ hσ).2 (by linarith only [(abs_le.mp h).1]),
          (le_div_iff₀ hσ).2 (by linarith only [(abs_le.mp h).2])⟩
      refine (measure_mono hSub).trans ?_
      have h := gaussianReal_Icc_le_length (0:ℝ) hv (d-ε/σ) (d+ε/σ)
      have hWidth : (d+ε/σ)-(d-ε/σ) = 2*ε/σ := by ring
      simpa only [hWidth] using h
    · intro x hx y hy
      have h : |gaussianVectorMean m (fun i ↦ brownianBlockMidpointPaths m σ T (r,x) i (T/2))| ≤ M := hx.1
      rw [hr x] at h
      have hx' : x ≤ 2*M/σ := by
        apply (le_div_iff₀ hσ).2
        linarith only [(abs_le.mp h).2,(abs_le.mp hA).1,(abs_le.mp hB).1]
      have hxy : x ≤ y := by linarith only [hx',hy.1]
      rw [one_mul]
      exact monotone_brownianBlockCommonMidpointWeight m hσ.le hT H hMon p r hxy
  have hMass := lintegral_indicator_weight_le_of_favorable_bin_smallSection ρ ν (mF mC)
    measurableSet_Icc mW hBin
  let Z := ∫⁻ z, W z ∂ρ.prod ν
  have hJ : ν J ≠ 0 := by
    have hEq : (T/((m:ℝ≥0)+1))/4 = v := div_right_comm _ _ _
    simpa only [hEq] using (gaussianReal_midpoint_bin_pos (div_pos hT hN) (2*M/σ)).ne'
  have hJF : ν J ≠ ∞ := measure_ne_top _ _
  have hMass' : ν J*(∫⁻ z in F ⁻¹' C, W z ∂ρ.prod ν) ≤ L*Z := by
    simpa only [one_mul] using hMass
  change brownianSoftNearestLowerCompactKernel m σ hT H p C ≤ (ν J)⁻¹ * L
  rw [brownianSoftNearestLowerCompactKernel_apply_commonMidpoint m σ hT H hH p mC]
  change Z⁻¹*(∫⁻ z in F ⁻¹' C, W z ∂ρ.prod ν) ≤ (ν J)⁻¹*L
  calc
    _ = (ν J)⁻¹*(ν J*(∫⁻ z in F ⁻¹' C, W z ∂ρ.prod ν))*Z⁻¹ := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel hJ hJF,one_mul,mul_comm]
    _ ≤ (ν J)⁻¹*(L*Z)*Z⁻¹ := mul_le_mul' (mul_le_mul' le_rfl hMass') le_rfl
    _ ≤ (ν J)⁻¹*L := by
      rw [← mul_assoc, mul_assoc ((ν J)⁻¹ * L)]
      exact mul_le_of_le_one_right' (by simp)

end HalfSpaceKPZ
