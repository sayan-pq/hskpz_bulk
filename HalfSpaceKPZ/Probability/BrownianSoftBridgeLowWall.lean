module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeAcceptanceEnvelope
public import HalfSpaceKPZ.Probability.BrownianBridgeWindowDeviations

/-! # Uniform free-bridge comparison when the lower wall is sufficiently low -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private theorem scaled_bridge_centered {σ : ℝ} (hσ : σ ≠ 0)
    (T : ℝ≥0) (a b : ℝ) (z : C(ℝ≥0,ℝ)) (s : ℝ≥0) :
    scaledBrownianBridgePath σ T a b z s = brownianBridgeAffineCenter T a b s +
      scaledBrownianBridgePath σ T 0 0 z s := by
  simp only [scaledBrownianBridgePath,smul_apply,smul_eq_mul,brownianBridgePath,ContinuousMap.coe_mk,
    bridge,sub_self,mul_zero,add_zero,brownianBridgeAffineCenter]
  field_simp
  ring

/-- A unit clearance makes the scaled exponential interaction weight
at least `exp (-1)` once the scale is sufficiently large. -/
theorem eventually_interaction_ge_exp_neg_one {T : ℝ≥0} {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᶠ c : ℝ≥0 in atTop, ∀ (f g : C(ℝ≥0,ℝ)), (∀ s ≤ T, g s+1 ≤ f s) →
      ENNReal.ofReal (exp (-1)) ≤ brownianSoftBridgeInteraction T (scaledPrefactorExponentialBridgeHamiltonian κ c) f g := by
  have hc : Tendsto (fun c : ℝ≥0 ↦ (c:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hDecay := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hc
  have hF : Tendsto (fun c : ℝ≥0 ↦ (T:ℝ)*(κ*((c:ℝ)^2*exp (-(c:ℝ))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (hDecay.const_mul κ).const_mul (T:ℝ)
  filter_upwards [hF.eventually_le_const zero_lt_one] with c hSmall
  intro f g hGap
  unfold brownianSoftBridgeInteraction bridgeSoftWeight
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  apply neg_le_neg
  let H (s : ℝ) := scaledPrefactorExponentialBridgeHamiltonian κ c (g s.toNNReal-f s.toNNReal)
  let M := κ*((c:ℝ)^2*exp (-(c:ℝ)))
  have hH : Continuous H := by unfold H; fun_prop
  calc
    (∫ s in Icc (0:ℝ) (T:ℝ), H s) ≤ ∫ s in Icc (0:ℝ) (T:ℝ), M := by
      apply setIntegral_mono_on hH.integrableOn_Icc (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro s hs
      have hg := hGap s.toNNReal ((Real.toNNReal_le_iff_le_coe).2 hs.2)
      change κ*((c:ℝ)^2*exp ((c:ℝ)*(g s.toNNReal-f s.toNNReal))) ≤ M
      apply mul_le_mul_of_nonneg_left _ hκ
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply exp_le_exp.mpr
      rw [← mul_neg_one]
      exact mul_le_mul_of_nonneg_left (by linarith only [hg]) c.property
    _ = (T:ℝ)*M := by
      have hVol : (volume : Measure ℝ).real (Icc (0:ℝ) (T:ℝ)) = (T:ℝ) := by
        simpa only [sub_zero] using (Real.volume_real_Icc_of_le (a := (0:ℝ)) (b := (T:ℝ)) T.property)
      rw [setIntegral_const,hVol,smul_eq_mul]
    _ ≤ 1 := hSmall

private theorem scalarReference_eq_map (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianCompactOneLowerParameters 0 T) :
    brownianCompactOneLowerReference 0 σ hT p =
      brownianPathLaw.map (fun z ↦ fun _ : Fin 1 ↦ scaledBrownianBridgePath σ T (p.1.1 0) (p.1.2 0) z) := by
  let F (_ : Fin 1) := scaledBrownianBridgeReferenceMeasure σ T (p.1.1 0) (p.1.2 0)
  let J (z : C(ℝ≥0,ℝ)) : BrownianBridgeFamily 1 := fun _ ↦ z
  have mJ : Measurable J := Measurable.of_eval fun _ ↦ measurable_id
  rw [brownianCompactOneLowerReference_apply,brownianBridgeFamilyReferenceKernel_apply_pi]
  have hF : (fun j : Fin 1 ↦ scaledBrownianBridgeReferenceMeasure σ T
      ((brownianCompactOneLowerBandParameters 0 T p).1 j)
      ((brownianCompactOneLowerBandParameters 0 T p).2.1 j)) = F := by
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst j
    rfl
  rw [hF]
  have hP : (Measure.pi F).map (fun f ↦ f 0) = F 0 := by
    rw [Measure.pi_map_eval]
    have hEmpty : (Finset.univ.erase (0:Fin 1)) = ∅ := by
      ext j
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp
    rw [hEmpty,Finset.prod_empty,one_smul]
  have hJ : J ∘ (fun f : BrownianBridgeFamily 1 ↦ f 0) = id := by
    funext f j
    rw [show j = 0 from Subsingleton.elim j 0]
    rfl
  rw [← Measure.map_id (μ := Measure.pi F),← hJ,← Measure.map_map mJ (measurable_pi_apply 0),hP]
  change (brownianPathLaw.map (scaledBrownianBridgePath σ T (p.1.1 0) (p.1.2 0))).map J = _
  have mS : Measurable (scaledBrownianBridgePath σ T (p.1.1 0) (p.1.2 0)) :=
    (measurable_brownianBridgePath T (p.1.1 0/σ) (p.1.2 0/σ)).const_smul σ
  exact Measure.map_map mJ mS

/-- Centered Brownian reference mass of bridges staying above a constant. -/
theorem measure_compl_brownianBridgeDip_zero {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) {K : ℝ} (hK : 0 < K) :
    brownianPathLaw (brownianBridgeDip σ T 0 0 (-K))ᶜ =
      1-ENNReal.ofReal (exp (-2*K^2/(σ^2*(T:ℝ)))) := by
  rw [measure_compl (measurableSet_brownianBridgeDip ..) (measure_ne_top _ _),measure_univ,
    measure_brownianBridgeDip hσ hT (by linarith) (by linarith)]
  congr 4
  ring

/-- Given a lower wall uniformly below the affine interpolation, the
normalizer includes the exact mass of free bridges above a constant. -/
theorem eventually_brownianSoftNearestLowerAcceptance_ge_of_lowWall
    {σ κ K : ℝ} (hσ : 0 < σ) (hκ : 0 ≤ κ) (hK : 0 < K) {T : ℝ≥0} (hT : 0 < T) :
    ∀ᶠ c : ℝ≥0 in atTop, ∀ p : BrownianCompactOneLowerParameters 0 T,
      (∀ s : Iic T, p.2 s+K+1 ≤ brownianBridgeAffineCenter T (p.1.1 0) (p.1.2 0) s.val) →
      ENNReal.ofReal (exp (-1))*(1-ENNReal.ofReal (exp (-2*K^2/(σ^2*(T:ℝ))))) ≤
        brownianSoftNearestLowerAcceptance 0 σ hT (scaledPrefactorExponentialBridgeHamiltonian κ c) p := by
  filter_upwards [eventually_interaction_ge_exp_neg_one (T := T) hκ] with c hc
  intro p hWall
  let H := scaledPrefactorExponentialBridgeHamiltonian κ c
  let F (z : C(ℝ≥0,ℝ)) : BrownianBridgeFamily 1 :=
    fun _ ↦ scaledBrownianBridgePath σ T (p.1.1 0) (p.1.2 0) z
  let W (f : BrownianBridgeFamily 1) := brownianSoftBridgeTopBlockWeight T H
    ((brownianCompactOneLowerBandParameters 0 T p).2.2.1,f)
  have mF : Measurable F := Measurable.of_eval fun _ ↦ (measurable_brownianBridgePath T (p.1.1 0/σ) (p.1.2 0/σ)).const_smul σ
  have mW : Measurable W := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp (measurable_const.prodMk measurable_id)
  rw [brownianSoftNearestLowerAcceptance_eq,scalarReference_eq_map]
  change _ ≤ ∫⁻ f, W f ∂brownianPathLaw.map F
  rw [lintegral_map mW mF]
  let B := (brownianBridgeDip σ T 0 0 (-K))ᶜ
  have mB : MeasurableSet B := (measurableSet_brownianBridgeDip ..).compl
  rw [← measure_compl_brownianBridgeDip_zero hσ hT hK]
  change ENNReal.ofReal (exp (-1))*brownianPathLaw B ≤ _
  rw [← setLIntegral_const]
  refine (lintegral_mono_ae (g := fun z ↦ W (F z)) ?_).trans (setLIntegral_le_lintegral _ _)
  filter_upwards [ae_restrict_mem mB (μ := brownianPathLaw)] with z hz
  let g := (brownianCompactOneLowerBandParameters 0 T p).2.2.1 0
  have hG (s : ℝ≥0) (hs : s ≤ T) : g s+1 ≤ F z 0 s := by
    have hz' : -K ≤ scaledBrownianBridgePath σ T 0 0 z s := by
      exact le_of_not_gt fun h ↦ hz ⟨s,hs,h⟩
    have hw := hWall ⟨s,hs⟩
    have hEq : g s = p.2 ⟨s,hs⟩ := by
      change p.2 ⟨min s T,min_le_right _ _⟩ = _
      congr 1
      exact Subtype.ext (min_eq_left hs)
    change g s+1 ≤ scaledBrownianBridgePath σ T (p.1.1 0) (p.1.2 0) z s
    rw [hEq,scaled_bridge_centered hσ.ne']
    linarith only [hz',hw]
  simpa [W,brownianSoftBridgeTopBlockWeight,brownianSoftBridgeChainWeight,consecutiveGridProduct]
    using hc (F z 0) g hG

/-- In a fixed window, an interior rise above the endpoint chord is
bounded by the free centered bridge rise divided by any acceptance bound. -/
theorem brownianSoftNearestLowerCompactKernel_chordRise_le {σ : ℝ}
    (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (p : BrownianCompactOneLowerParameters 0 T) {δ : ℝ≥0∞}
    (hδ : δ ≤ brownianSoftNearestLowerAcceptance 0 σ hT H p)
    {s : Iic T} {q : ℝ} (hq : 0 < q) :
    brownianSoftNearestLowerCompactKernel 0 σ hT H p
      {f | brownianBridgeAffineCenter T (p.1.1 0) (p.1.2 0) s.val+q < f 0 s} ≤
        δ⁻¹*ENNReal.ofReal (exp (-2*q^2/(σ^2*(T:ℝ)))) := by
  let C : Set (Fin 1 → C(Iic T,ℝ)) :=
    {f | brownianBridgeAffineCenter T (p.1.1 0) (p.1.2 0) s.val+q < f 0 s}
  let mC : MeasurableSet C := measurableSet_lt measurable_const
    ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply 0))
  let R := brownianCompactOneLowerReference 0 σ hT p
  let W (f : BrownianBridgeFamily 1) := brownianSoftBridgeTopBlockWeight T H
    ((brownianCompactOneLowerBandParameters 0 T p).2.2.1,f)
  let r := brownianBridgeWindowRestrict (ι := Fin 1) T
  let F (z : C(ℝ≥0,ℝ)) : BrownianBridgeFamily 1 :=
    fun _ ↦ scaledBrownianBridgePath σ T (p.1.1 0) (p.1.2 0) z
  have mr : Measurable r := measurable_brownianBridgeWindowRestrict T
  have mF : Measurable F := Measurable.of_eval fun _ ↦ (measurable_brownianBridgePath T (p.1.1 0/σ) (p.1.2 0/σ)).const_smul σ
  change brownianSoftNearestLowerCompactKernel 0 σ hT H p C ≤ _
  rw [brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map 0 σ hT H hH,
    brownianSoftBridgeBandTopProbability_toMeasure 0 σ hT H hH]
  change ((∫⁻ f, W f ∂brownianBridgeFamilyReferenceKernel σ hT (brownianCompactOneLowerBandParameters 0 T p))⁻¹ •
    (brownianBridgeFamilyReferenceKernel σ hT (brownianCompactOneLowerBandParameters 0 T p)).withDensity W).map r C ≤ _
  rw [Measure.map_smul _ mr.aemeasurable,smul_apply,smul_eq_mul,Measure.map_apply mr mC,
    withDensity_apply _ (mr mC),← brownianCompactOneLowerReference_apply,← brownianSoftNearestLowerAcceptance_eq]
  apply mul_le_mul' (ENNReal.inv_le_inv.mpr hδ)
  calc
    _ ≤ (∫⁻ _ in r ⁻¹' C, (1:ℝ≥0∞) ∂R) := by
      apply lintegral_mono
      exact fun f ↦ brownianSoftBridgeTopBlockWeight_le_one _ _ hH _
    _ = brownianPathLaw (F ⁻¹' (r ⁻¹' C)) := by
      change (∫⁻ _ in r ⁻¹' C, (1:ℝ≥0∞) ∂R) = _
      simp only [lintegral_const,Measure.restrict_apply_univ,one_mul]
      unfold R
      rw [scalarReference_eq_map,Measure.map_apply mF (mr mC)]
    _ ≤ brownianPathLaw (brownianBridgeRise σ T 0 0 q) := by
      apply measure_mono
      intro z hz
      change brownianBridgeAffineCenter T (p.1.1 0) (p.1.2 0) s.val+q <
        scaledBrownianBridgePath σ T (p.1.1 0) (p.1.2 0) z s.val at hz
      rw [scaled_bridge_centered hσ.ne'] at hz
      exact ⟨s.val,s.property,by linarith only [hz]⟩
    _ = _ := by
      rw [measure_brownianBridgeRise hσ hT hq hq]
      congr 2
      ring

end HalfSpaceKPZ
