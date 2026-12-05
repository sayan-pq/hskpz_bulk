module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeCentralEnergy
public import HalfSpaceKPZ.Probability.GaussianCappedTranslation

/-! # A scalar soft-bridge bound at the derivative scale -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- A capped scalar top redraw has tight central interaction force, the
interaction energy multiplied by the soft exponent scale. -/
theorem brownianSoftNearestLowerCompactKernel_cap_centralForce_le {σ κ M d : ℝ}
    (hσ : 0 < σ) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hd : 0 < d) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (hc : 1 ≤ c)
    (p : BrownianCompactOneLowerParameters 0 T) (hA : |p.1.1 0| ≤ M) (hB : |p.1.2 0| ≤ M) :
    let H := scaledPrefactorExponentialBridgeHamiltonian κ c
    let g := brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0
    let ν := gaussianReal 0 (T/4)
    let A := 2*M/σ
    let K := (A+1)/((T/4:ℝ≥0):ℝ)
    let C := (√(2*π*((T/4:ℝ≥0):ℝ)))⁻¹ / ν.real (Icc (A+1) (A+2))
    brownianSoftNearestLowerCompactKernel 0 σ hT H p
      (brownianCompactTopBridgeCap T M ∩
        {f | d ≤ (c:ℝ)*bridgeCentralEnergy T H (brownianBridgeWindowExtend T f 0) g}) ≤
      ENNReal.ofReal ((exp K-1+exp K*C)/((1-exp (-(σ/2)))*d)) := by
  intro H g ν A K C
  let a := p.1.1 0
  let b := p.1.2 0
  let ρ := brownianPathLaw.map (brownianBridgeMidpointResidual T (a/σ) (b/σ))
  let F := scalarSoftBridgeMidpointPath σ T
  let W := scalarSoftBridgeMidpointWeight σ T H p
  let S := brownianCompactTopBridgeCap T M ∩
    {f | d ≤ (c:ℝ)*bridgeCentralEnergy T H (brownianBridgeWindowExtend T f 0) g}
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
  have hW (z : C(ℝ≥0,ℝ) × ℝ) : W z ≤ 1 := brownianSoftBridgeInteraction_le_one _ _ hH _ _
  have mRealW : Measurable (fun z ↦ (W z).toReal) := (measurable_scalarSoftBridgeMidpointWeight _ _ _ _).ennreal_toReal
  have mS : MeasurableSet S := (measurableSet_brownianCompactTopBridgeCap _ _).inter
    (measurableSet_le measurable_const (((measurable_bridgeCentralEnergy T H).comp
      (((measurable_pi_apply 0).comp (measurable_brownianBridgeWindowExtend T)).prodMk
        (measurable_const (a := g)))).const_mul (c:ℝ)))
  have mF : Measurable F := measurable_scalarSoftBridgeMidpointPath _ _
  have mW : Measurable W := measurable_scalarSoftBridgeMidpointWeight _ _ _ _
  have hRes : ∀ᵐ r ∂ρ, r (T/2) = (a/σ+b/σ)/2 := by
    rw [ae_map_iff (measurable_brownianBridgeMidpointResidual T (a/σ) (b/σ)).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)]
    exact ae_of_all _ (brownianBridgeMidpointResidual_at_midpoint hT (a/σ) (b/σ))
  have hBin : ∀ᵐ r ∂ρ, ∀ x, F (r,x) ∈ S → x ≤ A ∧
      B*(W (r,x)).toReal ≤ (W (r,x+δ)).toReal := by
    filter_upwards [hRes] with r hr
    intro x hx
    have hTmid : T/2 ≤ T := (div_lt_self hT (by norm_num)).le
    have hMid := hx.1 ⟨T/2,hTmid⟩
    change |σ*(r (T/2)+x*brownianBridgeMidpointTent T (T/2))| ≤ M at hMid
    rw [hr,brownianBridgeMidpointTent_at_midpoint hT,mul_one] at hMid
    have hMidEq : σ*((a/σ+b/σ)/2+x) = (a+b)/2+σ*x := by field_simp [hσ.ne']
    rw [hMidEq] at hMid
    have hx' : x ≤ 2*M/σ := by
      apply (le_div_iff₀ hσ).2
      linarith only [(abs_le.mp hMid).2,(abs_le.mp hA).1,(abs_le.mp hB).1]
    refine ⟨hx',?_⟩
    let f := brownianBridgeFromMidpoint σ T (r,x)
    let u := (σ*δ) • brownianBridgeMidpointTent T
    have hEq : brownianBridgeFromMidpoint σ T (r,x+δ) = f+u := by
      ext t
      change σ*(r t+(x+δ)*brownianBridgeMidpointTent T t) =
        σ*(r t+x*brownianBridgeMidpointTent T t)+σ*δ*brownianBridgeMidpointTent T t
      ring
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
      have h : d ≤ (c:ℝ)*bridgeCentralEnergy T H (brownianBridgeWindowExtend T (F (r,x)) 0) g := hx.2
      let q : BrownianBridgeFamily 1 := fun _ ↦ f
      have hEq' : bridgeCentralEnergy T H (brownianBridgeWindowExtend T (F (r,x)) 0) g =
          bridgeCentralEnergy T H f g :=
        bridgeCentralEnergy_eq_of_eqOn H (fun _ ht ↦ (brownianBridgeWindowExtend_restrict_eqOn T q 0 ht).symm)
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
    have hGain : ENNReal.ofReal B * W (r,x) ≤ W (r,x+δ) := by
      change ENNReal.ofReal B * brownianSoftBridgeInteraction T H f g ≤
        brownianSoftBridgeInteraction T H (brownianBridgeFromMidpoint σ T (r,x+δ)) g
      rw [hEq]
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
    have he := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hW _)) hGain
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (le_trans zero_le_one hB₀.le)] using he

  have hv : 0 < T/4 := div_pos hT (by norm_num)
  have hνJ : 0 < ν.real (Icc (A+1) (A+2)) := ENNReal.toReal_pos
    (gaussianReal_midpoint_bin_pos hT _).ne' (measure_ne_top _ _)
  have hMono (r : C(ℝ≥0,ℝ)) : Monotone (fun x ↦ (W (r,x)).toReal) := by
    intro x y hxy
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hW _))
    change brownianSoftBridgeInteraction T H (brownianBridgeFromMidpoint σ T (r,x)) g ≤
      brownianSoftBridgeInteraction T H (brownianBridgeFromMidpoint σ T (r,y)) g
    let u := (σ*(y-x)) • brownianBridgeMidpointTent T
    have hEq : brownianBridgeFromMidpoint σ T (r,y) = brownianBridgeFromMidpoint σ T (r,x)+u := by
      ext t
      change σ*(r t+y*brownianBridgeMidpointTent T t) =
        σ*(r t+x*brownianBridgeMidpointTent T t)+σ*(y-x)*brownianBridgeMidpointTent T t
      ring
    have hU (t : ℝ≥0) (_ : t ≤ T) : 0 ≤ u t :=
      mul_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hxy)) (brownianBridgeMidpointTent_nonneg hT _)
    have hUS (t : ℝ) (_ : t ∈ Icc ((T:ℝ)/4) (3*(T:ℝ)/4)) : 0 ≤ u t.toNNReal :=
      mul_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hxy)) (brownianBridgeMidpointTent_nonneg hT _)
    have hE := bridgeSoftInteraction_upwardGain_centralEnergy hκ (α := 0) le_rfl c (brownianBridgeFromMidpoint σ T (r,x)) g u hU hUS
    simpa only [mul_zero,exp_zero,sub_self,zero_mul,ENNReal.ofReal_one,one_mul,← hEq] using hE
  have hS₀ : ∀ᵐ r ∂ρ, ∀ x, (r,x) ∈ F ⁻¹' S → x ≤ A ∧
      B*(W (r,x)).toReal ≤ (W (r,x+δ)).toReal := hBin
  have hU (z : C(ℝ≥0,ℝ) × ℝ) : (W z).toReal ∈ Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg,by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hW z)⟩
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
  have hFin (z : C(ℝ≥0,ℝ) × ℝ) : ENNReal.ofReal (W z).toReal = W z :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hW z))
  have hENN : (∫⁻ z in F ⁻¹' S, W z ∂ρ.prod ν) ≤ ENNReal.ofReal D*(∫⁻ z, W z ∂ρ.prod ν) := by
    have h₁ := ofReal_integral_eq_lintegral_ofReal (iW.integrableOn (s := F ⁻¹' S))
      (ae_of_all _ fun z ↦ (hU z).1)
    have h₂ := ofReal_integral_eq_lintegral_ofReal iW (ae_of_all _ fun z ↦ (hU z).1)
    simp_rw [hFin] at h₁ h₂
    rw [← h₁,← h₂,← ENNReal.ofReal_mul (div_nonneg hN hDen.le)]
    exact ENNReal.ofReal_le_ofReal hI
  change brownianSoftNearestLowerCompactKernel 0 σ hT H p S ≤ ENNReal.ofReal D
  rw [brownianSoftNearestLowerCompactKernel_apply_midpoint σ hT H hH p mS]
  let Z := ∫⁻ z, W z ∂ρ.prod ν
  change Z⁻¹*(∫⁻ z in F ⁻¹' S, W z ∂ρ.prod ν) ≤ _
  refine (mul_le_mul' le_rfl hENN).trans ?_
  change Z⁻¹*(ENNReal.ofReal D*Z) ≤ ENNReal.ofReal D
  rw [show Z⁻¹*(ENNReal.ofReal D*Z) = ENNReal.ofReal D*(Z*Z⁻¹) by ac_rfl]
  exact mul_le_of_le_one_right' (ENNReal.mul_inv_le_one Z)

end HalfSpaceKPZ
