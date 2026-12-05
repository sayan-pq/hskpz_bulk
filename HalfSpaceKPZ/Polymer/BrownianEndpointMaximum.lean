module

public import HalfSpaceKPZ.Polymer.BrownianPitmanOnePoint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Joint terminal-position and maximum density of Brownian motion -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Joint density of terminal height `b` and running maximum `a`. -/
@[expose] def brownianEndpointMaximumDensity (T : ℝ≥0) (p : ℝ × ℝ) : ℝ :=
  if max 0 p.1 < p.2 then 2*(2*p.2-p.1)/(T:ℝ)*heatKernel T (2*p.2-p.1) else 0

private theorem measurable_brownianEndpointMaximumDensity (T : ℝ≥0) :
    Measurable (brownianEndpointMaximumDensity T) := by
  unfold brownianEndpointMaximumDensity
  apply Measurable.ite (measurableSet_lt (measurable_const.max measurable_fst) measurable_snd) _ measurable_const
  simp only [heatKernel_apply]
  fun_prop

private theorem brownianEndpointMaximumDensity_nonnegative (T : ℝ≥0) (p : ℝ × ℝ) :
    0 ≤ brownianEndpointMaximumDensity T p := by
  unfold brownianEndpointMaximumDensity
  split_ifs with h
  · have hp : 0 ≤ 2*p.2-p.1 := by linarith only [(le_max_left (0:ℝ) p.1).trans_lt h,(le_max_right (0:ℝ) p.1).trans_lt h]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hp) (NNReal.coe_nonneg _)) (heatKernel_nonneg _ _)
  · exact le_rfl

private theorem heatKernel_reflectedBarrier_factor (T : ℝ≥0) (b a : ℝ) :
    heatKernel T b*exp (-2*a*(a-b)/(T:ℝ)) = heatKernel T (2*a-b) := by
  by_cases hT : T = 0
  · simp [hT,heatKernel_apply]
  · have hT0 : (T:ℝ) ≠ 0 := by exact_mod_cast hT
    rw [heatKernel_apply,heatKernel_apply,mul_assoc,← exp_add]
    congr 2
    field_simp
    ring

/-- The CDF in the maximum coordinate, with arbitrary measurable constraints
on the terminal height, obtained by conditioning on that height. -/
theorem measure_brownianEndpoint_runningMaximum_le {T : ℝ≥0} (hT : 0 < T)
    {V : Set ℝ} (mV : MeasurableSet V) (a : ℝ) :
    brownianPathLaw {p | p T ∈ V ∧ brownianRunningMaximum T p ≤ a} =
      ∫⁻ b in V, if max 0 b < a then ENNReal.ofReal (heatKernel T b-heatKernel T (2*a-b)) else 0 := by
  let M := continuousCenteredBrownianBridge T
  let ν := brownianPathLaw.map M
  let F (p : C(ℝ≥0,ℝ)) := (p T,M p)
  let S : Set (ℝ × C(ℝ≥0,ℝ)) := {w | w.1 ∈ V ∧ ∀ u ≤ T, w.2 u+(u:ℝ)/(T:ℝ)*w.1 ≤ a}
  have mM : Measurable M := measurable_continuousCenteredBrownianBridge T
  have mF : Measurable F := (ContinuousMap.measurable_eval T).prodMk mM
  have mS : MeasurableSet S := by
    have he : S = Prod.fst ⁻¹' V ∩ ⋂ u : Iic T,
        {w : ℝ × C(ℝ≥0,ℝ) | w.2 u.val+(u.val:ℝ)/(T:ℝ)*w.1 ≤ a} := by
      ext w
      simp only [S,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_iInter,Subtype.forall,mem_Iic]
    rw [he]
    exact (mV.preimage measurable_fst).inter ((isClosed_iInter fun u : Iic T ↦ isClosed_le
      (((continuous_eval_const u.val).comp continuous_snd).add (continuous_const.mul continuous_fst))
      continuous_const).measurableSet)
  have hMap : brownianPathLaw.map F = (gaussianReal 0 T).prod ν := by
    have h := (indepFun_continuousCenteredBrownianBridge_endpoint hT).map_prod_eq_prod_map_map
      (ContinuousMap.measurable_eval T).aemeasurable mM.aemeasurable
    rw [(isBrownianReal_eval_brownianPathLaw.hasLaw_eval T).map_eq] at h
    exact h
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mM.aemeasurable).2 inferInstance
  have hE : {p | p T ∈ V ∧ brownianRunningMaximum T p ≤ a} = F ⁻¹' S := by
    ext p
    have he (u : ℝ≥0) (hu : u ≤ T) : M p u + (u:ℝ)/(T:ℝ)*p T = p u := by
      simp only [M,continuousCenteredBrownianBridge,ContinuousMap.coe_mk,min_eq_left hu,sub_add_cancel]
    change (p T ∈ V ∧ brownianRunningMaximum T p ≤ a) ↔ (p T ∈ V ∧ ∀ u ≤ T,M p u+(u:ℝ)/(T:ℝ)*p T ≤ a)
    rw [brownianRunningMaximum_le_iff]
    exact and_congr_right fun _ ↦ forall_congr' fun u ↦ imp_congr_right fun hu ↦ by rw [he _ hu]
  let G (b : ℝ) := if max 0 b < a then 1-ENNReal.ofReal (exp (-2*a*(a-b)/(T:ℝ))) else 0
  have mG : Measurable G := by
    unfold G
    refine Measurable.ite (measurableSet_lt (measurable_const.max measurable_id) measurable_const) ?_ measurable_const
    exact measurable_const.sub (ENNReal.continuous_ofReal.measurable.comp (by fun_prop))
  have hFiber (b : ℝ) : ν ((Prod.mk b) ⁻¹' S) = V.indicator G b := by
    by_cases hb : b ∈ V
    · rw [indicator_of_mem hb,Measure.map_apply mM (measurable_prodMk_left mS)]
      have he : M ⁻¹' ((Prod.mk b) ⁻¹' S) = {p | ∀ u ≤ T,brownianBridgePath T 0 b p u ≤ a} := by
        ext p
        have hp (u : ℝ≥0) (hu : u ≤ T) : M p u+(u:ℝ)/(T:ℝ)*b = brownianBridgePath T 0 b p u := by
          simp only [M,continuousCenteredBrownianBridge,brownianBridgePath,ContinuousMap.coe_mk,
            min_eq_left hu,bridge,centeredBridge,zero_add,sub_zero]
        change (b ∈ V ∧ ∀ u ≤ T,M p u+(u:ℝ)/(T:ℝ)*b ≤ a) ↔ _
        simp only [hb,true_and,mem_ofPred_eq]
        exact forall_congr' fun u ↦ imp_congr_right fun hu ↦ by rw [hp _ hu]
      rw [he,measure_bridge_upper_barrier hT]
      have hb' : 0 < min a (a-b) ↔ max 0 b < a := by
        simp only [lt_min_iff,max_lt_iff]
        exact and_congr_right fun _ ↦ sub_pos
      simp only [hb',G]
    · rw [indicator_of_notMem hb]
      rw [show ((Prod.mk b) ⁻¹' S) = ∅ by ext p; simp [S,hb],measure_empty]
  have hδ : gaussianReal 0 T = volume.withDensity (fun b ↦ ENNReal.ofReal (heatKernel T b)) := by
    rw [gaussianReal_of_var_ne_zero _ hT.ne']
    rfl
  rw [hE,← Measure.map_apply mF mS,hMap,Measure.prod_apply mS]
  simp_rw [hFiber]
  rw [lintegral_indicator mV,hδ,restrict_withDensity mV,
    lintegral_withDensity_eq_lintegral_mul _ ((continuous_heatKernel T).measurable.ennreal_ofReal) mG]
  apply lintegral_congr
  intro b
  change ENNReal.ofReal (heatKernel T b)*G b = _
  by_cases hb : max 0 b < a
  · simp only [G,ite_eq_left hb]
    rw [mul_comm,ENNReal.sub_mul (fun _ _ ↦ ENNReal.ofReal_ne_top),one_mul,
      mul_comm (ENNReal.ofReal (exp (-2*a*(a-b)/(T:ℝ)))) _,← ENNReal.ofReal_mul (heatKernel_nonneg _ _),
      heatKernel_reflectedBarrier_factor,ENNReal.ofReal_sub _ (heatKernel_nonneg _ _)]
  · simp only [G,ite_eq_right hb,mul_zero]

private theorem lintegral_endpointMaximumDensity_Iic (T : ℝ≥0) (b a : ℝ) :
    (∫⁻ z in Iic a, ENNReal.ofReal (brownianEndpointMaximumDensity T (b,z))) =
      if max 0 b < a then ENNReal.ofReal (heatKernel T b-heatKernel T (2*a-b)) else 0 := by
  let c := max 0 b
  let f (z : ℝ) := 2*(2*z-b)/(T:ℝ)*heatKernel T (2*z-b)
  have hIndicator : (fun z ↦ ENNReal.ofReal (brownianEndpointMaximumDensity T (b,z))) =
      (Ioi c).indicator (fun z ↦ ENNReal.ofReal (f z)) := by
    funext z
    by_cases hz : c < z
    · rw [indicator_of_mem hz]
      simp only [brownianEndpointMaximumDensity,ite_eq_left (show max 0 b < z from hz),f]
    · rw [indicator_of_notMem hz]
      simp only [brownianEndpointMaximumDensity,ite_eq_right (show ¬max 0 b < z from hz),ENNReal.ofReal_zero]
  rw [hIndicator,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  change (∫⁻ z in Ioi c ∩ Iic a, ENNReal.ofReal (f z)) = _
  rw [show Ioi c ∩ Iic a = Ioc c a by rfl]
  by_cases ha : c < a
  · rw [ite_eq_left ha]
    have hC : Continuous f := by
      have h : Continuous (fun z : ℝ ↦ 2*z-b) := (continuous_id.const_mul 2).sub continuous_const
      exact ((h.const_mul 2).div_const _).mul ((continuous_heatKernel T).comp h)
    have hD (z : ℝ) : HasDerivAt (fun z ↦ -heatKernel T (2*z-b)) (f z) z := by
      convert ((hasDerivAt_heatKernel T (2*z-b)).comp z
        (((hasDerivAt_id z).const_mul 2).sub_const b)).neg using 1
      · rfl
      · dsimp [f]
        ring
    have hInt := hC.intervalIntegrable (μ := volume) c a
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc c a)] f := by
      apply (ae_restrict_iff' measurableSet_Ioc).2
      exact ae_of_all _ fun z hz ↦ by
        have he : f z = brownianEndpointMaximumDensity T (b,z) := by
          simp only [brownianEndpointMaximumDensity,ite_eq_left (show max 0 b < z from hz.1),f]
        rw [he]
        exact brownianEndpointMaximumDensity_nonnegative _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt.1 hnn,
      ← intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hD z) hInt]
    have hb : 2*c-b = |b| := by
      by_cases hp : 0 ≤ b
      · rw [abs_of_nonneg hp]
        dsimp [c]
        rw [max_eq_right hp]
        ring
      · rw [abs_of_neg (lt_of_not_ge hp)]
        dsimp [c]
        rw [max_eq_left (le_of_not_ge hp)]
        ring
    have he : heatKernel T |b| = heatKernel T b := by
      rcases le_or_gt 0 b with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h,heatKernel_neg]
    rw [hb,he]
    congr 1
    ring
  · rw [ite_eq_right ha,Ioc_eq_empty ha,Measure.restrict_empty,lintegral_zero_measure]

/-- The joint law underlying the rank-two Pitman transform. -/
theorem map_brownianEndpoint_runningMaximum_eq_density {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw.map (fun p ↦ (p T,brownianRunningMaximum T p)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (brownianEndpointMaximumDensity T p)) := by
  let F (p : C(ℝ≥0,ℝ)) := (p T,brownianRunningMaximum T p)
  let μ := brownianPathLaw.map F
  let ν := (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (brownianEndpointMaximumDensity T p))
  have mF : Measurable F := (ContinuousMap.measurable_eval T).prodMk (measurable_brownianRunningMaximum T)
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).2 inferInstance
  change μ = ν
  apply Measure.ext_prod
  intro V U mV mU
  let μV := (μ.restrict (Prod.fst ⁻¹' V)).map Prod.snd
  let νV := (ν.restrict (Prod.fst ⁻¹' V)).map Prod.snd
  have hSlice (ρ : Measure (ℝ × ℝ)) {S : Set ℝ} (mS : MeasurableSet S) :
      (ρ.restrict (Prod.fst ⁻¹' V)).map Prod.snd S = ρ (V ×ˢ S) := by
    rw [Measure.map_apply measurable_snd mS,Measure.restrict_apply (mS.preimage measurable_snd)]
    congr 1
    ext w
    exact and_comm
  have hEq : μV = νV := by
    apply Measure.ext_of_Iic
    intro a
    rw [hSlice μ measurableSet_Iic,hSlice ν measurableSet_Iic,
      Measure.map_apply mF (mV.prod measurableSet_Iic),
      withDensity_apply _ (mV.prod measurableSet_Iic),
      setLIntegral_prod _ (measurable_brownianEndpointMaximumDensity T).ennreal_ofReal.aemeasurable]
    simp_rw [lintegral_endpointMaximumDensity_Iic]
    exact measure_brownianEndpoint_runningMaximum_le hT mV a
  rw [← hSlice μ mU,← hSlice ν mU]
  exact congrArg (fun η : Measure ℝ ↦ η U) hEq

/-- The gap and hidden maximum entrance density. Given a positive gap
the hidden maximum has uniform Lebesgue density on the interval from
zero to that gap. -/
@[expose] def brownianPitmanHiddenEntranceDensity (T : ℝ≥0) (p : ℝ × ℝ) : ℝ :=
  if p.2 ∈ Ioo 0 p.1 then 2*p.1/(T:ℝ)*heatKernel T p.1 else 0

theorem brownianPitmanHiddenEntranceDensity_eq (T : ℝ≥0) (r m : ℝ) :
    brownianPitmanHiddenEntranceDensity T (r,m) =
      besselThreeEntranceDensity T r * (Ioo 0 r).indicator (fun _ ↦ r⁻¹) m := by
  by_cases hm : m ∈ Ioo 0 r
  · have hr : 0 < r := hm.1.trans hm.2
    rw [brownianPitmanHiddenEntranceDensity,ite_eq_left hm,indicator_of_mem hm,
      besselThreeEntranceDensity,ite_eq_left hr]
    field_simp
  · rw [brownianPitmanHiddenEntranceDensity,ite_eq_right hm,indicator_of_notMem hm,mul_zero]

private def reverseEndpoint (w : ℝ × ℝ) : ℝ × ℝ := (2*w.2-w.1,w.2)

private theorem measurable_reverseEndpoint : Measurable reverseEndpoint := by
  unfold reverseEndpoint
  fun_prop

private theorem measurePreserving_reverseEndpoint :
    MeasurePreserving reverseEndpoint (volume.prod volume) (volume.prod volume) := by
  refine ⟨measurable_reverseEndpoint,?_⟩
  ext S mS
  rw [Measure.map_apply measurable_reverseEndpoint mS,
    Measure.prod_apply_symm (mS.preimage measurable_reverseEndpoint),Measure.prod_apply_symm mS]
  apply lintegral_congr
  intro m
  have h := Measure.measurePreserving_sub_left (volume : Measure ℝ) (2*m)
  have hm : Measurable (fun x : ℝ ↦ (x,m)) := measurable_id.prodMk measurable_const
  calc
    _ = ((volume : Measure ℝ).map (fun x ↦ 2*m-x)) ((fun x ↦ (x,m)) ⁻¹' S) :=
      (Measure.map_apply h.measurable (mS.preimage hm)).symm
    _ = _ := congrArg (fun ρ : Measure ℝ ↦ ρ ((fun x ↦ (x,m)) ⁻¹' S)) h.map_eq

private theorem hiddenEntranceDensity_reverseEndpoint (T : ℝ≥0) (w : ℝ × ℝ) :
    brownianPitmanHiddenEntranceDensity T (reverseEndpoint w) = brownianEndpointMaximumDensity T w := by
  obtain ⟨b,m⟩ := w
  have he : m ∈ Ioo 0 (2*m-b) ↔ max 0 b < m := by
    simp only [mem_Ioo,max_lt_iff]
    exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith
  simp only [brownianPitmanHiddenEntranceDensity,brownianEndpointMaximumDensity,reverseEndpoint,he]

private theorem measurable_brownianPitmanHiddenEntranceDensity (T : ℝ≥0) :
    Measurable (brownianPitmanHiddenEntranceDensity T) := by
  have hInv (w : ℝ × ℝ) : reverseEndpoint (reverseEndpoint w) = w := by
    ext <;> simp only [reverseEndpoint]
    ring
  have he : brownianPitmanHiddenEntranceDensity T = brownianEndpointMaximumDensity T ∘ reverseEndpoint := by
    funext w
    rw [Function.comp_apply,← hiddenEntranceDensity_reverseEndpoint,hInv]
  rw [he]
  exact (measurable_brownianEndpointMaximumDensity T).comp measurable_reverseEndpoint

/-- The joint entrance law of the Pitman gap and hidden maximum. -/
theorem map_brownianPitmanGap_runningMaximum_eq_density {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw.map (fun p ↦ (brownianPitmanGap T p,brownianRunningMaximum T p)) =
      (volume.prod volume).withDensity (fun w ↦ ENNReal.ofReal (brownianPitmanHiddenEntranceDensity T w)) := by
  let F (p : C(ℝ≥0,ℝ)) := (p T,brownianRunningMaximum T p)
  have mF : Measurable F := (ContinuousMap.measurable_eval T).prodMk (measurable_brownianRunningMaximum T)
  change brownianPathLaw.map (reverseEndpoint ∘ F) = _
  rw [← Measure.map_map measurable_reverseEndpoint mF,map_brownianEndpoint_runningMaximum_eq_density hT]
  apply Measure.ext_of_lintegral
  intro f mf
  have mh : Measurable (fun x ↦ f (reverseEndpoint x)) := mf.comp measurable_reverseEndpoint
  rw [lintegral_map mf measurable_reverseEndpoint,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_brownianEndpointMaximumDensity T).ennreal_ofReal
      mh,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_brownianPitmanHiddenEntranceDensity T).ennreal_ofReal mf]
  have mg : Measurable (fun w ↦ ENNReal.ofReal (brownianPitmanHiddenEntranceDensity T w)*f w) :=
    (measurable_brownianPitmanHiddenEntranceDensity T).ennreal_ofReal.mul mf
  change (∫⁻ w, ENNReal.ofReal (brownianEndpointMaximumDensity T w)*f (reverseEndpoint w) ∂volume.prod volume) =
    ∫⁻ w, ENNReal.ofReal (brownianPitmanHiddenEntranceDensity T w)*f w ∂volume.prod volume
  rw [← measurePreserving_reverseEndpoint.lintegral_comp mg]
  exact lintegral_congr fun w ↦ by rw [hiddenEntranceDensity_reverseEndpoint]

end HalfSpaceKPZ.Polymer
