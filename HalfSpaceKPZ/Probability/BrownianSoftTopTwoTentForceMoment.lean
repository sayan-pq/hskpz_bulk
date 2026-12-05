module

public import HalfSpaceKPZ.Probability.BrownianSoftTopTwoCentralForce
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeTentEnergy
public import HalfSpaceKPZ.Probability.GaussianCappedForceMoment

/-! # The full tent-weighted force first moment under the two-line soft redraw -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private theorem commonShiftTent_interaction_eq {T : ℝ≥0} (H : C(ℝ,ℝ))
    (f g u : C(ℝ≥0,ℝ)) :
    brownianSoftBridgeInteraction T H (f+u) (g+u) = brownianSoftBridgeInteraction T H f g := by
  unfold brownianSoftBridgeInteraction bridgeSoftWeight
  have e (t : ℝ) : (g+u) t.toNNReal-(f+u) t.toNNReal = g t.toNNReal-f t.toNNReal := by
    rw [add_apply,add_apply]
    ring
  simp_rw [e]

private theorem topTwoMidpointPath_shift_tent (σ : ℝ) (T : ℝ≥0)
    (r : TopTwoMidpointResidual) (x δ : ℝ) (i : Fin 2) :
    topTwoMidpointPath σ T (r,x+δ) i = topTwoMidpointPath σ T (r,x) i +
      (σ*δ) • brownianBridgeMidpointTent T := by
  fin_cases i
  · ext t
    change σ*(r.1.1 t+(x+δ+r.2)*brownianBridgeMidpointTent T t) =
      σ*(r.1.1 t+(x+r.2)*brownianBridgeMidpointTent T t)+σ*δ*brownianBridgeMidpointTent T t
    ring
  · ext t
    change σ*(r.1.2 t+(x+δ-r.2)*brownianBridgeMidpointTent T t) =
      σ*(r.1.2 t+(x-r.2)*brownianBridgeMidpointTent T t)+σ*δ*brownianBridgeMidpointTent T t
    ring

/-- The exact top-two compact Gibbs law controls the capped first moment
of the full tent-weighted force of the third curve on the second. -/
theorem brownianSoftNearestLowerCompactKernel_topTwo_tentForce_moment_le {σ κ M : ℝ}
    (hσ : 0 < σ) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (hc : 1 ≤ c)
    (p : BrownianCompactOneLowerParameters 1 T)
    (hA : |(p.1.1 0+p.1.1 1)/2| ≤ M) (hB : |(p.1.2 0+p.1.2 1)/2| ≤ M) :
    let H := scaledPrefactorExponentialBridgeHamiltonian κ c
    let g := brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0
    let ν := gaussianReal 0 ((T/4)/2)
    let A := 2*M/σ
    let K := (A+1)/((((T/4)/2):ℝ≥0):ℝ)
    let C := (√(2*π*((((T/4)/2):ℝ≥0):ℝ)))⁻¹ / ν.real (Icc (A+1) (A+2))
    let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
    let E (f : Fin 2 → C(Iic T,ℝ)) := (1-exp (-σ))*((c:ℝ)*
      bridgeTentEnergy T H (brownianBridgeWindowExtend T f 1) g)
    (∫⁻ f in {f | |(f 0 s+f 1 s)/2| ≤ M}, ENNReal.ofReal (E f)
      ∂brownianSoftNearestLowerCompactKernel 1 σ hT H p) ≤ ENNReal.ofReal (exp K-1+exp K*C) := by
  intro H g ν A K C s E
  let ρ := topTwoMidpointResidualMeasure σ T p
  let F := brownianBridgeWindowRestrict T ∘ topTwoMidpointPath σ T
  let W := topTwoCommonMidpointWeight σ T H p
  let S : Set (Fin 2 → C(Iic T,ℝ)) := {f | |(f 0 s+f 1 s)/2| ≤ M}
  let δ := (c:ℝ)⁻¹
  let Q := 1-exp (-σ)
  let U (z : TopTwoMidpointResidual × ℝ) :=
    Q*((c:ℝ)*bridgeTentEnergy T H (topTwoMidpointPath σ T z 1) g)
  have hcR : (1:ℝ) ≤ c := hc
  have hc₀ : (0:ℝ) < c := zero_lt_one.trans_le hcR
  have hδ : 0 < δ := inv_pos.mpr hc₀
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ hcR
  have hQ : 0 < Q := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hσ))
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hH (x : ℝ) : 0 ≤ H x := scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _
  have hW (z : TopTwoMidpointResidual × ℝ) : W z ≤ 1 := mul_le_one'
    (brownianSoftBridgeInteraction_le_one _ _ hH _ _) (brownianSoftBridgeInteraction_le_one _ _ hH _ _)
  have mRealW : Measurable (fun z ↦ (W z).toReal) := (measurable_topTwoCommonMidpointWeight _ _ _ _).ennreal_toReal
  have mS : MeasurableSet S := by
    have mE (i : Fin 2) : Measurable (fun f : Fin 2 → C(Iic T,ℝ) ↦ f i s) :=
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
    exact measurableSet_le (continuous_abs.measurable.comp (((mE 0).add (mE 1)).div_const (2:ℝ))) measurable_const
  have mF : Measurable F := (measurable_brownianBridgeWindowRestrict T).comp (measurable_topTwoMidpointPath _ _)
  have mU : Measurable U := by
    have mP : Measurable (fun z : TopTwoMidpointResidual × ℝ ↦ topTwoMidpointPath σ T z 1) :=
      (measurable_pi_apply 1).comp (measurable_topTwoMidpointPath _ _)
    exact (((measurable_bridgeTentEnergy T H).comp (mP.prodMk measurable_const)).const_mul _).const_mul _
  have uNon (z : TopTwoMidpointResidual × ℝ) : 0 ≤ U z :=
    mul_nonneg hQ.le (mul_nonneg (zero_le_one.trans hcR) (bridgeTentEnergy_nonneg hT H hH _ _))
  let R (i : Fin 2) := brownianPathLaw.map (brownianBridgeMidpointResidual T (p.1.1 i/σ) (p.1.2 i/σ))
  have mR (i : Fin 2) : Measurable (fun f : C(ℝ≥0,ℝ) ↦ f (T/2)) := ContinuousMap.measurable_eval _
  have hR (i : Fin 2) : ∀ᵐ r ∂R i, r (T/2) = (p.1.1 i/σ+p.1.2 i/σ)/2 := by
    rw [ae_map_iff (measurable_brownianBridgeMidpointResidual T _ _).aemeasurable
      (measurableSet_eq_fun (mR i) measurable_const)]
    exact ae_of_all _ (brownianBridgeMidpointResidual_at_midpoint hT _ _)
  have hRes : ∀ᵐ r ∂ρ,
      r.1.1 (T/2) = (p.1.1 0/σ+p.1.2 0/σ)/2 ∧ r.1.2 (T/2) = (p.1.1 1/σ+p.1.2 1/σ)/2 := by
    change ∀ᵐ r ∂((R 0).prod (R 1)).prod ν, _
    have h₀ : ∀ᵐ r ∂(R 0).prod (R 1), r.1 (T/2) = (p.1.1 0/σ+p.1.2 0/σ)/2 :=
      measurePreserving_fst.quasiMeasurePreserving.ae (hR 0)
    have h₁ : ∀ᵐ r ∂(R 0).prod (R 1), r.2 (T/2) = (p.1.1 1/σ+p.1.2 1/σ)/2 :=
      measurePreserving_snd.quasiMeasurePreserving.ae (hR 1)
    exact measurePreserving_fst.quasiMeasurePreserving.ae (h₀.and h₁)
  have hBin : ∀ᵐ r ∂ρ, ∀ x, F (r,x) ∈ S → x ≤ A ∧
      (W (r,x)).toReal+δ*((W (r,x)).toReal*U (r,x)) ≤ (W (r,x+δ)).toReal := by
    filter_upwards [hRes] with r hr
    intro x hx
    have hMid : |(F (r,x) 0 s+F (r,x) 1 s)/2| ≤ M := hx
    change |(σ*(r.1.1 (T/2)+(x+r.2)*brownianBridgeMidpointTent T (T/2))+
        σ*(r.1.2 (T/2)+(x-r.2)*brownianBridgeMidpointTent T (T/2)))/2| ≤ M at hMid
    rw [hr.1,hr.2,brownianBridgeMidpointTent_at_midpoint hT,mul_one,mul_one] at hMid
    have he : (σ*((p.1.1 0/σ+p.1.2 0/σ)/2+(x+r.2))+
        σ*((p.1.1 1/σ+p.1.2 1/σ)/2+(x-r.2)))/2 =
      ((p.1.1 0+p.1.1 1)/2+(p.1.2 0+p.1.2 1)/2)/2+σ*x := by
      field_simp [hσ.ne']
      ring
    rw [he] at hMid
    have hx' : x ≤ A := by
      apply (le_div_iff₀ hσ).2
      linarith only [(abs_le.mp hMid).2,(abs_le.mp hA).1,(abs_le.mp hB).1]
    refine ⟨hx',?_⟩
    let f := topTwoMidpointPath σ T (r,x) 1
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
      unfold W topTwoCommonMidpointWeight
      rw [topTwoMidpointPath_shift_tent,topTwoMidpointPath_shift_tent,commonShiftTent_interaction_eq H,
        mul_left_comm]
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
  have hv : 0 < (T/4)/2 := div_pos (div_pos hT (by norm_num)) (by norm_num)
  have hνJ : 0 < ν.real (Icc (A+1) (A+2)) := by
    have hE : ((T/2)/4) = (T/4)/2 := by ring
    have h := gaussianReal_midpoint_bin_pos (div_pos hT (show (0:ℝ≥0) < 2 by norm_num)) A
    rw [hE] at h
    exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  have hMono (r : TopTwoMidpointResidual) : Monotone (fun x ↦ (W (r,x)).toReal) := by
    intro x y hxy
    have hEq : x+(y-x) = y := by ring
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hW _))
    rw [← hEq]
    unfold W topTwoCommonMidpointWeight
    rw [topTwoMidpointPath_shift_tent,topTwoMidpointPath_shift_tent,commonShiftTent_interaction_eq H]
    apply mul_le_mul' le_rfl
    let u := (σ*(y-x)) • brownianBridgeMidpointTent T
    have hU (t : ℝ≥0) (_ : t ≤ T) : 0 ≤ u t :=
      mul_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hxy)) (brownianBridgeMidpointTent_nonneg hT _)
    have hUS (t : ℝ) (_ : t ∈ Icc ((T:ℝ)/4) (3*(T:ℝ)/4)) : 0 ≤ u t.toNNReal :=
      mul_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hxy)) (brownianBridgeMidpointTent_nonneg hT _)
    have h := bridgeSoftInteraction_upwardGain_centralEnergy hκ (α := 0) le_rfl c
      (topTwoMidpointPath σ T (r,x) 1) g u hU hUS
    simpa only [mul_zero,exp_zero,sub_self,zero_mul,ENNReal.ofReal_one,one_mul] using h

  have hU₁ (z : TopTwoMidpointResidual × ℝ) : (W z).toReal ∈ Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg,by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hW z)⟩
  let _ : IsFiniteMeasure ρ := by unfold ρ topTwoMidpointResidualMeasure; infer_instance
  have hMass := integrableOn_and_integral_weight_mul_force_le_of_smallTranslation_prod ρ hv hA₀ hδ hδ₁
    _ U mRealW mU hU₁ uNon hMono hνJ (mF mS) hBin
  let N := exp K-1+exp K*C
  have nN : 0 ≤ N := add_nonneg
    (sub_nonneg.mpr (one_le_exp_iff.mpr (div_nonneg (by linarith only [hA₀]) (NNReal.coe_nonneg _))))
    (mul_nonneg (exp_nonneg _) (div_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) hνJ.le))
  have iW : Integrable (fun z ↦ (W z).toReal) (ρ.prod ν) :=
    Integrable.of_bound mRealW.aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hU₁ z).1]; exact (hU₁ z).2)
  have hFin (z : TopTwoMidpointResidual × ℝ) : ENNReal.ofReal (W z).toReal = W z :=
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
  let K₀ := brownianSoftNearestLowerCompactKernel 1 σ hT H p
  have hLaw : K₀ = (Z⁻¹ • ((ρ.prod ν).withDensity W)).map F := by
    ext A mA
    rw [Measure.map_smul _ mF.aemeasurable,smul_apply,smul_eq_mul,
      Measure.map_apply mF mA,withDensity_apply _ (mF mA)]
    exact brownianSoftNearestLowerCompactKernel_topTwo_apply_commonMidpoint σ hT H hH p mA
  have hLink (z : TopTwoMidpointResidual × ℝ) : E (F z) = U z := by
    unfold E U
    congr 2
    exact bridgeTentEnergy_eq_of_eqOn H
      (fun _ ht ↦ (brownianBridgeWindowExtend_restrict_eqOn T (topTwoMidpointPath σ T z) 1 ht).symm)
      (fun _ _ ↦ rfl)
  have mE : Measurable E := by
    have mF' : Measurable (fun f : Fin 2 → C(Iic T,ℝ) ↦ brownianBridgeWindowExtend T f 1) :=
      (measurable_pi_apply 1).comp (measurable_brownianBridgeWindowExtend _)
    exact (((measurable_bridgeTentEnergy T H).comp (mF'.prodMk measurable_const)).const_mul _).const_mul _
  change (∫⁻ y in S, ENNReal.ofReal (E y) ∂K₀) ≤ ENNReal.ofReal N
  rw [hLaw,Measure.restrict_map mF mS,lintegral_map mE.ennreal_ofReal mF,Measure.restrict_smul,
    lintegral_smul_measure,restrict_withDensity (mF mS)]
  have hDensity := lintegral_withDensity_eq_lintegral_mul ((ρ.prod ν).restrict (F ⁻¹' S))
    (show Measurable W from measurable_topTwoCommonMidpointWeight _ _ _ _)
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
