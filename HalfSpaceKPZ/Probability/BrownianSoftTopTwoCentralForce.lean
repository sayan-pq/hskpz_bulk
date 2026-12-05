module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeCentralForce
public import HalfSpaceKPZ.Probability.BrownianSoftTopTwoMidpointReference

/-! # The common-mode force bound for resampling the first two curves -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private theorem commonShift_interaction_eq {T : ℝ≥0} (H : C(ℝ,ℝ))
    (f g u : C(ℝ≥0,ℝ)) :
    brownianSoftBridgeInteraction T H (f+u) (g+u) = brownianSoftBridgeInteraction T H f g := by
  unfold brownianSoftBridgeInteraction bridgeSoftWeight
  have e (t : ℝ) : (g+u) t.toNNReal-(f+u) t.toNNReal = g t.toNNReal-f t.toNNReal := by
    rw [add_apply,add_apply]
    ring
  simp_rw [e]

private theorem topTwoMidpointPath_shift (σ : ℝ) (T : ℝ≥0)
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

/-- Capping the common midpoint and endpoints of the two-line redraw
bounds the force from rank three into rank two, uniformly over rank
three and the exponent scale. -/
theorem brownianSoftNearestLowerCompactKernel_topTwo_centralForce_le {σ κ M d : ℝ}
    (hσ : 0 < σ) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hd : 0 < d)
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
    brownianSoftNearestLowerCompactKernel 1 σ hT H p
      {f | |(f 0 s+f 1 s)/2| ≤ M ∧
        d ≤ (c:ℝ)*bridgeCentralEnergy T H (brownianBridgeWindowExtend T f 1) g} ≤
      ENNReal.ofReal ((exp K-1+exp K*C)/((1-exp (-(σ/2)))*d)) := by
  intro H g ν A K C s
  let ρ := topTwoMidpointResidualMeasure σ T p
  let F := brownianBridgeWindowRestrict T ∘ topTwoMidpointPath σ T
  let W := topTwoCommonMidpointWeight σ T H p
  let S : Set (Fin 2 → C(Iic T,ℝ)) := {f | |(f 0 s+f 1 s)/2| ≤ M ∧
    d ≤ (c:ℝ)*bridgeCentralEnergy T H (brownianBridgeWindowExtend T f 1) g}
  let δ := (c:ℝ)⁻¹
  let Q := 1-exp (-(σ/2))
  let B := exp (Q*d*δ)
  have hcR : (1:ℝ) ≤ c := hc
  have hc₀ : (0:ℝ) < c := zero_lt_one.trans_le hcR
  have hδ : 0 < δ := inv_pos.mpr hc₀
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ hcR
  have hQ : 0 < Q := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hσ)))
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hB₀ : 1 < B := one_lt_exp_iff.mpr (mul_pos (mul_pos hQ hd) hδ)
  have hH (x : ℝ) : 0 ≤ H x := scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _
  have hW (z : TopTwoMidpointResidual × ℝ) : W z ≤ 1 := mul_le_one'
    (brownianSoftBridgeInteraction_le_one _ _ hH _ _) (brownianSoftBridgeInteraction_le_one _ _ hH _ _)
  have mRealW : Measurable (fun z ↦ (W z).toReal) := (measurable_topTwoCommonMidpointWeight _ _ _ _).ennreal_toReal
  have mS : MeasurableSet S := by
    have mE (i : Fin 2) : Measurable (fun f : Fin 2 → C(Iic T,ℝ) ↦ f i s) :=
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
    exact (measurableSet_le (continuous_abs.measurable.comp (((mE 0).add (mE 1)).div_const (2:ℝ))) measurable_const).inter
      (measurableSet_le measurable_const (((measurable_bridgeCentralEnergy T H).comp
        (((measurable_pi_apply 1).comp (measurable_brownianBridgeWindowExtend T)).prodMk
          (measurable_const (a := g)))).const_mul (c:ℝ)))
  have mF : Measurable F := (measurable_brownianBridgeWindowRestrict T).comp (measurable_topTwoMidpointPath _ _)
  have mW : Measurable W := measurable_topTwoCommonMidpointWeight _ _ _ _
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
      B*(W (r,x)).toReal ≤ (W (r,x+δ)).toReal := by
    filter_upwards [hRes] with r hr
    intro x hx
    have hMid := hx.1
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
    have hU (t : ℝ≥0) (_ : t ≤ T) : 0 ≤ u t :=
      mul_nonneg (mul_nonneg hσ.le hδ.le) (brownianBridgeMidpointTent_nonneg hT _)
    have hUS (t : ℝ) (ht : t ∈ Icc ((T:ℝ)/4) (3*(T:ℝ)/4)) : (σ/2)*δ ≤ u t.toNNReal := by
      have ht₀ : 0 ≤ t := (div_nonneg (NNReal.coe_nonneg T) (by norm_num)).trans ht.1
      have hTent := brownianBridgeMidpointTent_ge_half hT (t := t.toNNReal)
        (by rw [Real.coe_toNNReal _ ht₀]; exact ht.1)
        (by rw [Real.coe_toNNReal _ ht₀]; exact ht.2)
      change (σ/2)*δ ≤ σ*δ*brownianBridgeMidpointTent T t.toNNReal
      calc
        _ = (σ*δ)*(1/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hTent (mul_nonneg hσ.le hδ.le)
    have hE : d*δ ≤ bridgeCentralEnergy T H f g := by
      have h : d ≤ (c:ℝ)*bridgeCentralEnergy T H (brownianBridgeWindowExtend T (F (r,x)) 1) g := hx.2
      have hEq' : bridgeCentralEnergy T H (brownianBridgeWindowExtend T (F (r,x)) 1) g =
          bridgeCentralEnergy T H f g :=
        bridgeCentralEnergy_eq_of_eqOn H
          (fun _ ht ↦ (brownianBridgeWindowExtend_restrict_eqOn T (topTwoMidpointPath σ T (r,x)) 1 ht).symm)
          (fun _ _ ↦ rfl)
      rw [hEq'] at h
      have h' := mul_le_mul_of_nonneg_right h hδ.le
      have e : (c:ℝ)*bridgeCentralEnergy T H f g*δ = bridgeCentralEnergy T H f g := by
        dsimp [δ]
        field_simp [hc₀.ne']
      rwa [e] at h'
    have hEq₀ : -(c:ℝ)*((σ/2)*δ) = -(σ/2) := by
      dsimp [δ]
      field_simp [hc₀.ne']
    have hGain₀ : ENNReal.ofReal B * brownianSoftBridgeInteraction T H f g ≤
        brownianSoftBridgeInteraction T H (f+u) g := by
      have h := bridgeSoftInteraction_upwardGain_centralEnergy hκ
        (mul_nonneg (half_pos hσ).le hδ.le) c f g u hU hUS
      change ENNReal.ofReal (exp ((1-exp (-(c:ℝ)*((σ/2)*δ)))*bridgeCentralEnergy T H f g)) *
        _ ≤ _ at h
      rw [hEq₀] at h
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (exp_le_exp.mpr (by
          change Q*d*δ ≤ Q*bridgeCentralEnergy T H f g
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hE hQ.le))) le_rfl).trans h
    have hGain : ENNReal.ofReal B * W (r,x) ≤ W (r,x+δ) := by
      unfold W topTwoCommonMidpointWeight
      rw [topTwoMidpointPath_shift,topTwoMidpointPath_shift,commonShift_interaction_eq H,
        mul_left_comm]
      exact mul_le_mul' le_rfl hGain₀
    have he := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hW _)) hGain
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (le_trans zero_le_one hB₀.le)] using he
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
    rw [topTwoMidpointPath_shift,topTwoMidpointPath_shift,commonShift_interaction_eq H]
    apply mul_le_mul' le_rfl
    let u := (σ*(y-x)) • brownianBridgeMidpointTent T
    have hU (t : ℝ≥0) (_ : t ≤ T) : 0 ≤ u t :=
      mul_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hxy)) (brownianBridgeMidpointTent_nonneg hT _)
    have hUS (t : ℝ) (_ : t ∈ Icc ((T:ℝ)/4) (3*(T:ℝ)/4)) : 0 ≤ u t.toNNReal :=
      mul_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hxy)) (brownianBridgeMidpointTent_nonneg hT _)
    have h := bridgeSoftInteraction_upwardGain_centralEnergy hκ (α := 0) le_rfl c
      (topTwoMidpointPath σ T (r,x) 1) g u hU hUS
    simpa only [mul_zero,exp_zero,sub_self,zero_mul,ENNReal.ofReal_one,one_mul] using h
  have hS₀ : ∀ᵐ r ∂ρ, ∀ x, (r,x) ∈ F ⁻¹' S → x ≤ A ∧
      B*(W (r,x)).toReal ≤ (W (r,x+δ)).toReal := hBin
  have hU (z : TopTwoMidpointResidual × ℝ) : (W z).toReal ∈ Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg,by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hW z)⟩
  let _ : IsFiniteMeasure ρ := by unfold ρ topTwoMidpointResidualMeasure; infer_instance
  have hMass := setIntegral_weight_le_of_smallTranslation_gain_prod ρ hv hA₀ hδ.le hδ₁ hB₀
    _ mRealW hU hMono hνJ (mF mS) hS₀
  let D := (exp K-1+exp K*C)/(Q*d)
  have hDen : 0 < Q*d := mul_pos hQ hd
  have hK : 0 ≤ K := div_nonneg (by linarith only [hA₀]) (NNReal.coe_nonneg _)
  have hC : 0 ≤ C := div_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) hνJ.le
  have hN : 0 ≤ exp K-1+exp K*C := add_nonneg
    (sub_nonneg.mpr (one_le_exp_iff.mpr hK)) (mul_nonneg (exp_nonneg _) hC)
  have hFrac : δ*(exp K-1+exp K*C)/(B-1) ≤ D := by
    change δ*(exp K-1+exp K*C)/(B-1) ≤ (exp K-1+exp K*C)/(Q*d)
    have e : (exp K-1+exp K*C)/(Q*d) = (δ*(exp K-1+exp K*C))/(Q*d*δ) := by
      rw [mul_comm δ,mul_div_mul_right _ _ hδ.ne']
    rw [e]
    apply div_le_div_of_nonneg_left (mul_nonneg hδ.le hN) (mul_pos hDen hδ)
    have h := add_one_le_exp (Q*d*δ)
    change Q*d*δ ≤ exp (Q*d*δ)-1
    linarith only [h]
  have iW : Integrable (fun z ↦ (W z).toReal) (ρ.prod ν) :=
    Integrable.of_bound mRealW.aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hU z).1]; exact (hU z).2)
  have hI : (∫ z in F ⁻¹' S, (W z).toReal ∂ρ.prod ν) ≤ D * (∫ z, (W z).toReal ∂ρ.prod ν) :=
    hMass.trans (mul_le_mul_of_nonneg_right hFrac (integral_nonneg fun z ↦ (hU z).1))
  have hFin (z : TopTwoMidpointResidual × ℝ) : ENNReal.ofReal (W z).toReal = W z :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hW z))
  have hENN : (∫⁻ z in F ⁻¹' S, W z ∂ρ.prod ν) ≤ ENNReal.ofReal D*(∫⁻ z, W z ∂ρ.prod ν) := by
    have h₁ := ofReal_integral_eq_lintegral_ofReal (iW.integrableOn (s := F ⁻¹' S))
      (ae_of_all _ fun z ↦ (hU z).1)
    have h₂ := ofReal_integral_eq_lintegral_ofReal iW (ae_of_all _ fun z ↦ (hU z).1)
    simp_rw [hFin] at h₁ h₂
    rw [← h₁,← h₂,← ENNReal.ofReal_mul (div_nonneg hN hDen.le)]
    exact ENNReal.ofReal_le_ofReal hI
  change brownianSoftNearestLowerCompactKernel 1 σ hT H p S ≤ ENNReal.ofReal D
  rw [brownianSoftNearestLowerCompactKernel_topTwo_apply_commonMidpoint σ hT H hH p mS]
  let Z := ∫⁻ z, W z ∂ρ.prod ν
  change Z⁻¹*(∫⁻ z in F ⁻¹' S, W z ∂ρ.prod ν) ≤ _
  refine (mul_le_mul' le_rfl hENN).trans ?_
  change Z⁻¹*(ENNReal.ofReal D*Z) ≤ ENNReal.ofReal D
  rw [show Z⁻¹*(ENNReal.ofReal D*Z) = ENNReal.ofReal D*(Z*Z⁻¹) by ac_rfl]
  exact mul_le_of_le_one_right' (ENNReal.mul_inv_le_one Z)

end HalfSpaceKPZ
