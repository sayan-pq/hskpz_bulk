module

public import HalfSpaceKPZ.Probability.BrownianSoftMidpointFiber

/-! # A uniform gap bound for the scalar soft top redraw -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

theorem antitone_bridge_interaction_of_pointwise {T : ℝ≥0} (H : C(ℝ,ℝ)) (hMon : Monotone H)
    {f F g : C(ℝ≥0,ℝ)} (h : ∀ s ≤ T, f s ≤ F s) :
    brownianSoftBridgeInteraction T H f g ≤ brownianSoftBridgeInteraction T H F g := by
  unfold brownianSoftBridgeInteraction bridgeSoftWeight
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  apply neg_le_neg
  let A (t : ℝ) := H (g t.toNNReal-f t.toNNReal)
  let B (t : ℝ) := H (g t.toNNReal-F t.toNNReal)
  have cA : Continuous A := by unfold A; fun_prop
  have cB : Continuous B := by unfold B; fun_prop
  exact setIntegral_mono_on cB.integrableOn_Icc cA.integrableOn_Icc measurableSet_Icc
    (fun t ht ↦ hMon (sub_le_sub_left (h _ ((Real.toNNReal_le_iff_le_coe).2 ht.2)) _))

/-- A bounded scalar bridge midpoint has a probability of falling in a
small interval around the lower wall bounded by a constant times its
width. The constant is independent of the wall and its soft strength. -/
theorem brownianSoftNearestLowerCompactKernel_midpointGap_le
    {σ M ε : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (hMon : Monotone H)
    (p : BrownianCompactOneLowerParameters 0 T) (hA : |p.1.1 0| ≤ M) (hB : |p.1.2 0| ≤ M) :
    let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
    brownianSoftNearestLowerCompactKernel 0 σ hT H p
      {f | |f 0 s| ≤ M ∧ |f 0 s-p.2 s| ≤ ε} ≤
      (gaussianReal 0 (T/4) (Icc (2*M/σ+1) (2*M/σ+2)))⁻¹ *
        ENNReal.ofReal ((√(2*π*((T/4:ℝ≥0):ℝ)))⁻¹*(2*ε/σ)) := by
  intro s
  let a := p.1.1 0
  let b := p.1.2 0
  let g := brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0
  let P := brownianCompactOneLowerBandParameters 0 T p
  let R := brownianCompactOneLowerReference 0 σ hT p
  let D := brownianBridgeWindowRestrict (ι := Fin 1) T
  let W (f : BrownianBridgeFamily 1) := brownianSoftBridgeTopBlockWeight T H (P.2.2.1,f)
  let U (f : Fin 1 → C(Iic T,ℝ)) := brownianSoftBridgeInteraction T H (brownianBridgeWindowExtend T f 0) g
  let C : Set (Fin 1 → C(Iic T,ℝ)) := {f | |f 0 s| ≤ M ∧ |f 0 s-p.2 s| ≤ ε}
  let ρ := brownianPathLaw.map (brownianBridgeMidpointResidual T (a/σ) (b/σ))
  let ν := gaussianReal 0 (T/4)
  let F (z : C(ℝ≥0,ℝ) × ℝ) : Fin 1 → C(Iic T,ℝ) := fun _ ↦ (brownianBridgeFromMidpoint σ T z).restrict (Iic T)
  let Z (z : C(ℝ≥0,ℝ) × ℝ) := U (F z)
  let J := Icc (2*M/σ+1) (2*M/σ+2)
  let L := ENNReal.ofReal ((√(2*π*((T/4:ℝ≥0):ℝ)))⁻¹*(2*ε/σ))
  have cE : Continuous (fun f : Fin 1 → C(Iic T,ℝ) ↦ f 0 s) :=
    (continuous_eval_const _).comp (continuous_apply 0)
  have mC : MeasurableSet C := (measurableSet_le cE.abs.measurable measurable_const).inter
    (measurableSet_le (cE.sub continuous_const).abs.measurable measurable_const)
  have mD : Measurable D := measurable_brownianBridgeWindowRestrict T
  have mF : Measurable F := Measurable.of_eval fun _ ↦
    (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable.comp
      (measurable_brownianBridgeFromMidpoint σ T)
  have mU : Measurable U := (measurable_brownianSoftBridgeInteraction _ _).comp ((
    (measurable_pi_apply 0).comp (measurable_brownianBridgeWindowExtend T)).prodMk measurable_const)
  have mZ : Measurable Z := mU.comp mF
  have hWeight (f : BrownianBridgeFamily 1) : W f = U (D f) := by
    unfold W U
    rw [brownianSoftBridgeTopBlockWeight_singleton_eq]
    exact brownianSoftBridgeInteraction_eq_of_paths_eqOn H (brownianBridgeWindowExtend_restrict_eqOn T f 0) (fun _ _ ↦ rfl)
  have hWeightF (z : C(ℝ≥0,ℝ) × ℝ) : Z z = brownianSoftBridgeInteraction T H (brownianBridgeFromMidpoint σ T z) g := by
    let f : BrownianBridgeFamily 1 := fun _ ↦ brownianBridgeFromMidpoint σ T z
    exact brownianSoftBridgeInteraction_eq_of_paths_eqOn H
      (fun _ hs ↦ (brownianBridgeWindowExtend_restrict_eqOn T f 0 hs).symm) (fun _ _ ↦ rfl)
  have hRef : R.map D = (ρ.prod ν).map F := by
    let E (f : BrownianBridgeFamily 1) := f 0
    let r (f : C(ℝ≥0,ℝ)) := f.restrict (Iic T)
    let Dup (f : C(Iic T,ℝ)) : Fin 1 → C(Iic T,ℝ) := fun _ ↦ f
    have mE : Measurable E := measurable_pi_apply 0
    have mr : Measurable r := (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable
    have mDup : Measurable Dup := Measurable.of_eval fun _ ↦ measurable_id
    have hE : R.map E = scaledBrownianBridgeReferenceMeasure σ T a b := by
      unfold R E
      rw [brownianCompactOneLowerReference_apply,brownianBridgeFamilyReferenceKernel_apply_pi,Measure.pi_map_eval]
      have hEmpty : (Finset.univ.erase (0:Fin 1)) = ∅ := by
        ext j
        obtain rfl : j = 0 := Subsingleton.elim j 0
        simp
      rw [hEmpty,Finset.prod_empty,one_smul]
      rfl
    have hD : D = Dup ∘ r ∘ E := by
      funext f i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rfl
    rw [hD,← Measure.map_map mDup (mr.comp mE),← Measure.map_map mr mE,hE]
    rw [show r = (fun f : C(ℝ≥0,ℝ) ↦ f.restrict (Iic T)) from rfl,
      map_scaledBrownianBridgeReferenceMeasure_restrict_midpoint hT σ a b]
    exact Measure.map_map mDup (mr.comp (measurable_brownianBridgeFromMidpoint σ T))
  have hD : (R.withDensity W).map D = ((ρ.prod ν).withDensity Z).map F := by
    rw [map_withDensity_comp_eq mD hRef mU (fun f ↦ (hWeight f).symm),
      map_withDensity_comp_eq mF rfl mU (fun _ ↦ rfl)]
  have hInt : (∫⁻ f, W f ∂R) = ∫⁻ z, Z z ∂ρ.prod ν := by
    have h := congrArg (fun μ : Measure (Fin 1 → C(Iic T,ℝ)) ↦ μ univ) hD
    simpa only [Measure.map_apply mD MeasurableSet.univ,Measure.map_apply mF MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using h
  have hRes : ∀ᵐ r ∂ρ, r (T/2) = (a/σ+b/σ)/2 := by
    rw [ae_map_iff (measurable_brownianBridgeMidpointResidual T (a/σ) (b/σ)).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)]
    exact ae_of_all _ (brownianBridgeMidpointResidual_at_midpoint hT (a/σ) (b/σ))
  have hMidEq : σ*((a/σ+b/σ)/2) = (a+b)/2 := by field_simp [hσ.ne']
  have hEval (r : C(ℝ≥0,ℝ)) (hr : r (T/2) = (a/σ+b/σ)/2) (x : ℝ) :
      F (r,x) 0 s = (a+b)/2+σ*x := by
    change σ*(r (T/2)+x*brownianBridgeMidpointTent T (T/2)) = _
    rw [hr,brownianBridgeMidpointTent_at_midpoint hT,mul_one,mul_add,hMidEq]
  let m := ((p.2 s)-(a+b)/2)/σ
  have hBin : ∀ᵐ r ∂ρ, ν (Prod.mk r ⁻¹' (F ⁻¹' C)) ≤ L ∧
      ∀ x, (r,x) ∈ F ⁻¹' C → ∀ y ∈ J, (1:ℝ≥0∞)*Z (r,x) ≤ Z (r,y) := by
    filter_upwards [hRes] with r hr
    constructor
    · have hSub : Prod.mk r ⁻¹' (F ⁻¹' C) ⊆ Icc (m-ε/σ) (m+ε/σ) := by
        intro x hx
        have h : |F (r,x) 0 s-p.2 s| ≤ ε := hx.2
        rw [hEval r hr] at h
        have h₀ : m-ε/σ = (p.2 s-(a+b)/2-ε)/σ := by unfold m; ring
        have h₁ : m+ε/σ = (p.2 s-(a+b)/2+ε)/σ := by unfold m; ring
        rw [h₀,h₁]
        exact ⟨(div_le_iff₀ hσ).2 (by linarith only [(abs_le.mp h).1]),
          (le_div_iff₀ hσ).2 (by linarith only [(abs_le.mp h).2])⟩
      refine (measure_mono hSub).trans ?_
      have hV : 0 < T/4 := div_pos hT (by norm_num)
      have h := gaussianReal_Icc_le_length (0:ℝ) hV (m-ε/σ) (m+ε/σ)
      have hWidth : (m+ε/σ)-(m-ε/σ) = 2*ε/σ := by ring
      simpa only [hWidth] using h
    · intro x hx y hy
      have h : |F (r,x) 0 s| ≤ M := hx.1
      rw [hEval r hr] at h
      have hx' : x ≤ 2*M/σ := by
        apply (le_div_iff₀ hσ).2
        linarith only [(abs_le.mp h).2,(abs_le.mp hA).1,(abs_le.mp hB).1]
      have hxy : x ≤ y := by linarith only [hx',hy.1]
      rw [one_mul,hWeightF,hWeightF]
      apply antitone_bridge_interaction_of_pointwise H hMon
      intro t _
      change σ*(r t+x*brownianBridgeMidpointTent T t) ≤ σ*(r t+y*brownianBridgeMidpointTent T t)
      exact mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_right hxy (brownianBridgeMidpointTent_nonneg hT t)) _) hσ.le
  have hMass := lintegral_indicator_weight_le_of_favorable_bin_smallSection ρ ν (mF mC)
    measurableSet_Icc mZ hBin
  let Z₀ := ∫⁻ z, Z z ∂ρ.prod ν
  have hNum : brownianSoftNearestLowerCompactKernel 0 σ hT H p C = Z₀⁻¹*(∫⁻ z in F ⁻¹' C, Z z ∂ρ.prod ν) := by
    rw [brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map 0 σ hT H hH,
      brownianSoftBridgeBandTopProbability_toMeasure 0 σ hT H hH]
    change ((∫⁻ f, W f ∂brownianBridgeFamilyReferenceKernel σ hT P)⁻¹ •
      (brownianBridgeFamilyReferenceKernel σ hT P).withDensity W).map D C = _
    rw [← brownianCompactOneLowerReference_apply,Measure.map_smul _ mD.aemeasurable,hD,
      smul_apply,smul_eq_mul,hInt,Measure.map_apply mF mC,withDensity_apply _ (mF mC)]
  have hJ : ν J ≠ 0 := (gaussianReal_midpoint_bin_pos hT _).ne'
  have hJF : ν J ≠ ∞ := measure_ne_top _ _
  have hMass' : ν J*(∫⁻ z in F ⁻¹' C, Z z ∂ρ.prod ν) ≤ L*Z₀ := by
    simpa only [one_mul] using hMass
  change brownianSoftNearestLowerCompactKernel 0 σ hT H p C ≤ (ν J)⁻¹ * L
  rw [hNum]
  calc
    _ = (ν J)⁻¹*(ν J*(∫⁻ z in F ⁻¹' C, Z z ∂ρ.prod ν))*Z₀⁻¹ := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel hJ hJF,one_mul,mul_comm]
    _ ≤ (ν J)⁻¹*(L*Z₀)*Z₀⁻¹ := mul_le_mul' (mul_le_mul' le_rfl hMass') le_rfl
    _ ≤ (ν J)⁻¹*L := by
      rw [← mul_assoc, mul_assoc ((ν J)⁻¹ * L)]
      exact mul_le_of_le_one_right' (by simp)

end HalfSpaceKPZ
