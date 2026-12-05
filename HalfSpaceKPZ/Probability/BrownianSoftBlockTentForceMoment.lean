module

public import HalfSpaceKPZ.Probability.BrownianSoftBlockMidpointReference
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeTentEnergy
public import HalfSpaceKPZ.Probability.GaussianCappedForceMoment

/-! # The full tent-weighted force first moment under a finite soft Gibbs block -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology BigOperators

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Capping the average of the block at both endpoints and at the midpoint
controls the first moment of the tent-weighted force on its last curve. -/
theorem brownianSoftNearestLowerCompactKernel_block_tentForce_moment_le (m : ℕ) {σ κ M : ℝ}
    (hσ : 0 < σ) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (hc : 1 ≤ c)
    (p : BrownianCompactOneLowerParameters m T)
    (hA : |gaussianVectorMean m p.1.1| ≤ M) (hB : |gaussianVectorMean m p.1.2| ≤ M) :
    let H := scaledPrefactorExponentialBridgeHamiltonian κ c
    let g := brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0
    let ν := gaussianReal 0 ((T/4)/((m:ℝ≥0)+1))
    let A := 2*M/σ
    let K := (A+1)/((((T/4)/((m:ℝ≥0)+1)):ℝ≥0):ℝ)
    let C := (√(2*π*((((T/4)/((m:ℝ≥0)+1)):ℝ≥0):ℝ)))⁻¹ / ν.real (Icc (A+1) (A+2))
    let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
    let E (f : Fin (m+1) → C(Iic T,ℝ)) := (1-exp (-σ))*((c:ℝ)*
      bridgeTentEnergy T H (brownianBridgeWindowExtend T f (Fin.last m)) g)
    (∫⁻ f in {f | |gaussianVectorMean m (fun i ↦ f i s)| ≤ M}, ENNReal.ofReal (E f)
      ∂brownianSoftNearestLowerCompactKernel m σ hT H p) ≤ ENNReal.ofReal (exp K-1+exp K*C) := by
  intro H g ν A K C s E
  let ρ := brownianBlockMidpointResidualMeasure m σ T p
  let F := brownianBridgeWindowRestrict T ∘ brownianBlockMidpointPaths m σ T
  let W := brownianBlockCommonMidpointWeight m σ T H p
  let S : Set (Fin (m+1) → C(Iic T,ℝ)) := {f | |gaussianVectorMean m (fun i ↦ f i s)| ≤ M}
  let δ := (c:ℝ)⁻¹
  let Q := 1-exp (-σ)
  let U (z : BrownianBlockMidpointResidual m × ℝ) :=
    Q*((c:ℝ)*bridgeTentEnergy T H (brownianBlockMidpointPaths m σ T z (Fin.last m)) g)
  have hcR : (1:ℝ) ≤ c := hc
  have hc₀ : (0:ℝ) < c := zero_lt_one.trans_le hcR
  have hδ : 0 < δ := inv_pos.mpr hc₀
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ hcR
  have hQ : 0 < Q := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hσ))
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hH (x : ℝ) : 0 ≤ H x := scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _
  have hW (z : BrownianBlockMidpointResidual m × ℝ) : W z ≤ 1 :=
    brownianSoftBridgeTopBlockWeight_le_one _ _ hH _
  have mRealW : Measurable (fun z ↦ (W z).toReal) :=
    (measurable_brownianBlockCommonMidpointWeight _ _ _ _ _).ennreal_toReal
  have mS : MeasurableSet S := by
    have he : Continuous (fun f : Fin (m+1) → C(Iic T,ℝ) ↦ fun i ↦ f i s) :=
      continuous_pi fun i ↦ (continuous_eval_const s).comp (continuous_apply i)
    exact measurableSet_le ((continuous_gaussianVectorMean m).comp he).abs.measurable measurable_const
  have mF : Measurable F := (measurable_brownianBridgeWindowRestrict T).comp (measurable_brownianBlockMidpointPaths _ _ _)
  have mU : Measurable U := by
    have mP : Measurable (fun z : BrownianBlockMidpointResidual m × ℝ ↦ brownianBlockMidpointPaths m σ T z (Fin.last m)) :=
      (measurable_pi_apply (Fin.last m)).comp (measurable_brownianBlockMidpointPaths _ _ _)
    exact (((measurable_bridgeTentEnergy T H).comp (mP.prodMk measurable_const)).const_mul _).const_mul _
  have uNon (z : BrownianBlockMidpointResidual m × ℝ) : 0 ≤ U z :=
    mul_nonneg hQ.le (mul_nonneg (zero_le_one.trans hcR) (bridgeTentEnergy_nonneg hT H hH _ _))
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_brownianBlockMidpointResidualMeasure m σ T p
  have hBin : ∀ᵐ r ∂ρ, ∀ x, F (r,x) ∈ S → x ≤ A ∧
      (W (r,x)).toReal+δ*((W (r,x)).toReal*U (r,x)) ≤ (W (r,x+δ)).toReal := by
    filter_upwards [ae_brownianBlockMidpointPaths_midpointMean m σ hσ.ne' hT p] with r hr
    intro x hx
    have hMid : |gaussianVectorMean m (fun i ↦ brownianBlockMidpointPaths m σ T (r,x) i (T/2))| ≤ M := hx
    have he := hr x
    rw [he] at hMid
    have hx' : x ≤ A := by
      apply (le_div_iff₀ hσ).2
      linarith only [(abs_le.mp hMid).2,(abs_le.mp hA).1,(abs_le.mp hB).1]
    refine ⟨hx',?_⟩
    let f := brownianBlockMidpointPaths m σ T (r,x) (Fin.last m)
    let u := (σ*δ) • brownianBridgeMidpointTent T
    let B := exp (Q*bridgeTentEnergy T H f g)
    have hU : (σ/(c:ℝ)) • brownianBridgeMidpointTent T = u := by rw [div_eq_mul_inv]
    have hGain₀ : ENNReal.ofReal B * brownianSoftBridgeInteraction T H f g ≤
        brownianSoftBridgeInteraction T H (f+u) g := by
      have h := bridgeSoftInteraction_upwardGain_tentEnergy hT hκ hσ.le c hc₀ f g
      change ENNReal.ofReal B * brownianSoftBridgeInteraction T H f g ≤
        brownianSoftBridgeInteraction T H (f+(σ/(c:ℝ)) • brownianBridgeMidpointTent T) g at h
      rwa [hU] at h
    have hGain : ENNReal.ofReal B * W (r,x) ≤ W (r,x+δ) := by
      unfold W brownianBlockCommonMidpointWeight brownianSoftBridgeTopBlockWeight
      dsimp only
      rw [commonMidpointChainWeight_shift,blockMidpointPaths_shift_tent,mul_left_comm]
      exact mul_le_mul' le_rfl hGain₀
    have he := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hW _)) hGain
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_nonneg _)] at he
    have hB : 1+δ*U (r,x) ≤ B := by
      have e : δ*U (r,x) = Q*bridgeTentEnergy T H f g := by
        unfold U δ f
        field_simp [hc₀.ne']
      rw [e,add_comm]
      exact add_one_le_exp _
    exact (by
      calc
        _ = (1+δ*U (r,x))*(W (r,x)).toReal := by ring
        _ ≤ B*(W (r,x)).toReal := mul_le_mul_of_nonneg_right hB ENNReal.toReal_nonneg
        _ ≤ _ := he)
  have hN : (0:ℝ≥0) < (m:ℝ≥0)+1 := by positivity
  have hv : 0 < (T/4)/((m:ℝ≥0)+1) := div_pos (div_pos hT (by norm_num)) hN
  have hνJ : 0 < ν.real (Icc (A+1) (A+2)) := by
    have hE : (T/((m:ℝ≥0)+1))/4 = (T/4)/((m:ℝ≥0)+1) := div_right_comm _ _ _
    have h := gaussianReal_midpoint_bin_pos (div_pos hT hN) A
    rw [hE] at h
    exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  have hMono (r : BrownianBlockMidpointResidual m) : Monotone (fun x ↦ (W (r,x)).toReal) := by
    intro x y hxy
    have hEq : x+(y-x) = y := by ring
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hW _))
    rw [← hEq]
    unfold W brownianBlockCommonMidpointWeight brownianSoftBridgeTopBlockWeight
    dsimp only
    rw [commonMidpointChainWeight_shift,blockMidpointPaths_shift_tent]
    apply mul_le_mul' le_rfl
    let u := (σ*(y-x)) • brownianBridgeMidpointTent T
    have hU (t : ℝ≥0) (_ : t ≤ T) : 0 ≤ u t :=
      mul_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hxy)) (brownianBridgeMidpointTent_nonneg hT _)
    have hUS (t : ℝ) (_ : t ∈ Icc ((T:ℝ)/4) (3*(T:ℝ)/4)) : 0 ≤ u t.toNNReal :=
      mul_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hxy)) (brownianBridgeMidpointTent_nonneg hT _)
    have h := bridgeSoftInteraction_upwardGain_centralEnergy hκ (α := 0) le_rfl c
      (brownianBlockMidpointPaths m σ T (r,x) (Fin.last m)) g u hU hUS
    simpa only [mul_zero,exp_zero,sub_self,zero_mul,ENNReal.ofReal_one,one_mul] using h

  have hU₁ (z : BrownianBlockMidpointResidual m × ℝ) : (W z).toReal ∈ Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg,by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hW z)⟩
  have hMass := integrableOn_and_integral_weight_mul_force_le_of_smallTranslation_prod ρ hv hA₀ hδ hδ₁
    _ U mRealW mU hU₁ uNon hMono hνJ (mF mS) hBin
  let N := exp K-1+exp K*C
  have nN : 0 ≤ N := add_nonneg
    (sub_nonneg.mpr (one_le_exp_iff.mpr (div_nonneg (by linarith only [hA₀]) (NNReal.coe_nonneg _))))
    (mul_nonneg (exp_nonneg _) (div_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) hνJ.le))
  have iW : Integrable (fun z ↦ (W z).toReal) (ρ.prod ν) :=
    Integrable.of_bound mRealW.aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hU₁ z).1]; exact (hU₁ z).2)
  have hFin (z : BrownianBlockMidpointResidual m × ℝ) : ENNReal.ofReal (W z).toReal = W z :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hW z))
  have hENN : (∫⁻ z in F ⁻¹' S, W z*ENNReal.ofReal (U z) ∂ρ.prod ν) ≤ ENNReal.ofReal N*(∫⁻ z, W z ∂ρ.prod ν) := by
    have h₁ := ofReal_integral_eq_lintegral_ofReal hMass.1
      (ae_of_all _ fun z ↦ mul_nonneg (hU₁ z).1 (uNon z))
    have h₂ := ofReal_integral_eq_lintegral_ofReal iW (ae_of_all _ fun z ↦ (hU₁ z).1)
    simp_rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,hFin] at h₁
    simp_rw [hFin] at h₂
    rw [← h₁,← h₂,← ENNReal.ofReal_mul nN]
    exact ENNReal.ofReal_le_ofReal hMass.2
  let Z := ∫⁻ z, W z ∂ρ.prod ν
  let K₀ := brownianSoftNearestLowerCompactKernel m σ hT H p
  have hLaw : K₀ = (Z⁻¹ • ((ρ.prod ν).withDensity W)).map F := by
    ext A mA
    rw [Measure.map_smul _ mF.aemeasurable,smul_apply,smul_eq_mul,
      Measure.map_apply mF mA,withDensity_apply _ (mF mA)]
    exact brownianSoftNearestLowerCompactKernel_apply_commonMidpoint m σ hT H hH p mA
  have hLink (z : BrownianBlockMidpointResidual m × ℝ) : E (F z) = U z := by
    unfold E U
    congr 2
    exact bridgeTentEnergy_eq_of_eqOn H
      (fun _ ht ↦ (brownianBridgeWindowExtend_restrict_eqOn T (brownianBlockMidpointPaths m σ T z) (Fin.last m) ht).symm)
      (fun _ _ ↦ rfl)
  have mE : Measurable E := by
    have mF' : Measurable (fun f : Fin (m+1) → C(Iic T,ℝ) ↦ brownianBridgeWindowExtend T f (Fin.last m)) :=
      (measurable_pi_apply (Fin.last m)).comp (measurable_brownianBridgeWindowExtend _)
    exact (((measurable_bridgeTentEnergy T H).comp (mF'.prodMk measurable_const)).const_mul _).const_mul _
  change (∫⁻ y in S, ENNReal.ofReal (E y) ∂K₀) ≤ ENNReal.ofReal N
  rw [hLaw,Measure.restrict_map mF mS,lintegral_map mE.ennreal_ofReal mF,Measure.restrict_smul,
    lintegral_smul_measure,restrict_withDensity (mF mS)]
  have hDensity := lintegral_withDensity_eq_lintegral_mul ((ρ.prod ν).restrict (F ⁻¹' S))
    (show Measurable W from measurable_brownianBlockCommonMidpointWeight _ _ _ _ _)
    (mE.ennreal_ofReal.comp mF)
  change (∫⁻ z, ENNReal.ofReal (E (F z)) ∂((ρ.prod ν).restrict (F ⁻¹' S)).withDensity W) = _ at hDensity
  rw [hDensity]
  change Z⁻¹*(∫⁻ z in F ⁻¹' S, W z*ENNReal.ofReal (E (F z)) ∂ρ.prod ν) ≤ ENNReal.ofReal N
  simp_rw [hLink]
  refine (mul_le_mul' le_rfl hENN).trans ?_
  change Z⁻¹*(ENNReal.ofReal N*Z) ≤ ENNReal.ofReal N
  rw [show Z⁻¹*(ENNReal.ofReal N*Z) = ENNReal.ofReal N*(Z*Z⁻¹) by ac_rfl]
  exact mul_le_of_le_one_right' (ENNReal.mul_inv_le_one Z)

end HalfSpaceKPZ
