import AHPortCompat
import AggarwalHuang.RecenteringLargeBlockProfiles
import AggarwalHuang.RecenteringBlockWallComparison

/-!
# Lemma 20.2 by two asymmetric bridge comparisons

The lower comparison uses the full unroofed sample; the upper
comparison first conditions on its top curves. The latter sample's
finite roof is automatically below the upper comparison's absent roof.
-/

namespace AggarwalHuang

open Filter MeasureTheory ProbabilityTheory Set
open SixVertexJams SixVertexJams.Airy SixVertexJams.Brownian SixVertexJams.Dyson
open SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def prop20DeepMovedAiry (lower : Bool) (n : ℕ) (L : Ensemble) : Ensemble :=
  affineShift 0 (prop20DepthShift lower n) (parabolicRescale (prop20DepthScale lower n) L)

theorem measurable_prop20DeepMovedAiry (lower : Bool) (n : ℕ) :
    Measurable (prop20DeepMovedAiry lower n) :=
  (measurable_affineShift _ _).comp (measurable_parabolicRescale _)

def prop20DeepAiryGood (lower : Bool) (n : ℕ) : Set Ensemble :=
  {L | ∀ i : Fin (prop20Bottom n + 2 + prop20DepthIndexShift n),
    ∀ t ∈ Icc (-prop20Radius n) (prop20Radius n),
      |L i t - (curvedAiryReferenceHeight (prop20DepthScale lower n) i t +
        prop20DepthShift lower n)| ≤ prop20SandwichEndpointError n i}

theorem measurableSet_prop20DeepAiryGood (lower : Bool) (n : ℕ) :
    MeasurableSet (prop20DeepAiryGood lower n) := by
  let T := prop20Radius n
  let q := prop20DepthScale lower n
  let c := prop20DepthShift lower n
  let R := prop20Bottom n+2+prop20DepthIndexShift n
  have h : prop20DeepAiryGood lower n =
      ⋂ i : Fin R, ⋂ t : Icc (-T) T,
        {L : Ensemble | |L i t - (curvedAiryReferenceHeight q i t+c)| ≤
          prop20SandwichEndpointError n i} := by
    ext L
    simp only [prop20DeepAiryGood, mem_setOf_eq, mem_iInter, Subtype.forall, T, q, c, R]
  rw [h]
  apply IsClosed.measurableSet
  refine isClosed_iInter fun i : Fin R => isClosed_iInter fun t : Icc (-T) T => ?_
  exact isClosed_le ((((continuous_eval_const (x := (t:ℝ))).comp
    (continuous_apply i.val)).sub continuous_const).abs) continuous_const

private theorem measure_prop20DeepAiryGood_compl
    {A : ProbabilityMeasure Ensemble} (hA : IsStationaryAiryLaw (A : Measure Ensemble))
    (hS : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ lower : Bool,
      (((A : Measure Ensemble).map scaledParabolicAiry).map (prop20DeepMovedAiry lower n))
        (prop20DeepAiryGood lower n)ᶜ ≤ ENNReal.ofReal (12*C/prop20Size n) := by
  obtain ⟨B,C,c,hB,hC,hc,hQ⟩ := airyReferenceDeviation_path hA hS
  refine ⟨C,hC,?_⟩
  have h := eventually_rescaledAiry_profile_bounds hB hC.le hc
    (by simpa only [airyRankScale, airyReferenceResidual] using hQ)
  filter_upwards [h, eventually_prop20Depth_parameters, eventually_prop20DepthScale_mem]
    with n hn hR hScale lower
  rw [Measure.map_apply (measurable_prop20DeepMovedAiry lower n) (measurableSet_prop20DeepAiryGood lower n).compl]
  have hr : ((prop20Bottom n + 2 + prop20DepthIndexShift n : ℕ) : ℝ) ≤
      3 * prop20Size n ^ (15 : ℕ) := by
    change _ ≤ 3 * ((n:ℝ)+1)^15
    exact_mod_cast hR.2.2.2
  have hSub : prop20DeepMovedAiry lower n ⁻¹' (prop20DeepAiryGood lower n)ᶜ ⊆
      {L : Ensemble | ∃ i : Fin (prop20Bottom n+2+prop20DepthIndexShift n),
        ∃ t ∈ Icc (-prop20Radius n) (prop20Radius n),
          prop20SandwichEndpointError n i <
          |affineShift 0 (prop20DepthShift lower n) (parabolicRescale (prop20DepthScale lower n) L) i t -
            (curvedAiryReferenceHeight (prop20DepthScale lower n) i t + prop20DepthShift lower n)|} := by
    intro L hL
    change ¬ (∀ i : Fin (prop20Bottom n+2+prop20DepthIndexShift n),
      ∀ t ∈ Icc (-prop20Radius n) (prop20Radius n), _ ≤ _) at hL
    push_neg at hL
    exact hL
  exact (measure_mono hSub).trans (hn _ hr _ (hScale lower) _)

private theorem physTime_mem_Icc {T : ℝ} (hT : 0 < T) (t : UnitTime) :
    physicalTime (-T) T t ∈ Icc (-T) T := by
  rw [physicalTime_apply]
  have hs : 0 ≤ T - -T := by linarith
  exact ⟨by linarith only [mul_nonneg hs t.property.1],
    by linarith only [mul_le_of_le_one_right hs t.property.2]⟩

private theorem time_sq_le {T t : ℝ} (ht : t ∈ Icc (-T) T) : t^2 ≤ T^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2

private def prop20SmallFloorThreshold (above : Bool) (n : ℕ) : UnitPath :=
  let T := prop20Radius n
  let k := prop20SmallBottom n + 1
  ⟨fun t => airyReferenceHeight k (physicalTime (-T) T t) +
      if above then -prop20SmallFloorError n else prop20SmallFloorError n, by
    unfold airyReferenceHeight
    fun_prop⟩

private theorem eventually_Airy_threshold
    : ∀ᶠ n in atTop, ∀ lower : Bool, ∀ L ∈ prop20DeepAiryGood lower n, ∀ t : UnitTime,
      if lower then prop20SmallFloorThreshold true n t ≤
        L (prop20DepthComparisonRank lower n) (physicalTime (-prop20Radius n) (prop20Radius n) t)
      else L (prop20DepthComparisonRank lower n) (physicalTime (-prop20Radius n) (prop20Radius n) t)
        ≤ prop20SmallFloorThreshold false n t := by
  filter_upwards [eventually_prop20Depth_target_profile, eventually_prop20Depth_parameters]
    with n hn hR lower L hL t
  let j := prop20DepthComparisonRank lower n
  let T := prop20Radius n
  have hLt : j < prop20Bottom n+2+prop20DepthIndexShift n := by
    cases lower
    · change prop20SmallBottom n+1-prop20DepthIndexShift n < _
      omega
    · change prop20SmallBottom n+1+prop20DepthIndexShift n < _
      omega
  obtain ⟨hAbove,hBelow⟩ := abs_le.mp (hn lower _ (physTime_mem_Icc (pos_prop20Radius n) t)
    (L j (physicalTime (-T) T t)) (hL ⟨j,hLt⟩ _ (physTime_mem_Icc (pos_prop20Radius n) t)))
  dsimp only [prop20SmallFloorThreshold, ContinuousMap.coe_mk]
  cases lower
  · simp only [Bool.false_eq_true, if_false] at *
    linarith only [hBelow]
  · simp only [if_true] at *
    linarith only [hAbove]

private theorem eventually_depthWall_order :
    ∀ᶠ n in atTop, ∀ L : Ensemble, FitsProp20Boundary n L →
      ∀ A ∈ prop20DeepAiryGood true n, ∀ B ∈ prop20DeepAiryGood false n,
      let T := prop20Radius n
      let M := prop20Bottom n
      let s := prop20DepthIndexShift n
      (∀ i ≤ M, ∀ t ∈ ({-T,T} : Set ℝ), A (s+i) t ≤ L i t) ∧
      (∀ i ≤ M-s, ∀ t ∈ ({-T,T} : Set ℝ), L (s+i) t ≤ B i t) ∧
      (∀ t ∈ Icc (-T) T, A (s+M+1) t ≤ L (M+1) t ∧ L (M+1) t ≤ B (M-s+1) t) := by
  filter_upwards [eventually_prop20Depth_endpoint_order, eventually_prop20Depth_floor_order,
    eventually_prop20Depth_parameters] with n hn hfloor hp L hFit A hA B hB
  dsimp only
  let M := prop20Bottom n
  let s := prop20DepthIndexShift n
  let T := prop20Radius n
  have hsM : s ≤ M := hp.2.1.trans hp.2.2.1
  have hTime (t : ℝ) (ht : t ∈ ({-T,T} : Set ℝ)) : t ∈ Icc (-T) T := by
    have hT := pos_prop20Radius n
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact ⟨le_rfl, by linarith⟩
    · rw [mem_singleton_iff.mp ht]
      exact ⟨by linarith, le_rfl⟩
  have he (i : ℕ) (hi : i ≤ M) (t : ℝ) (ht : t ∈ ({-T,T} : Set ℝ)) :
      |L i t - airyReferenceHeight i t| ≤ prop20SandwichEndpointError n i := by
    have hh := hFit.1 ⟨i,Nat.lt_succ_of_le hi⟩
    change |L i (-T) - airyReferenceHeight i (-T)| + |L i T - airyReferenceHeight i T| ≤
      prop20SandwichEndpointError n i at hh
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) hh
    · rw [mem_singleton_iff.mp ht]
      exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) hh
  refine ⟨fun i hi t ht => ?_, fun i hi t ht => ?_, fun t ht => ?_⟩
  · apply (hn i t (L i t) (A (s+i) t) 0 (time_sq_le (hTime t ht))).1 (he i hi t ht)
    have h := hA ⟨s+i, by omega⟩ t (hTime t ht)
    simpa only [prop20DepthScale, prop20DepthShift, if_true, sub_eq_add_neg, Nat.add_comm s i] using h
  · have hId : s+i = i+s := Nat.add_comm ..
    rw [hId]
    apply (hn i t (L (i+s) t) 0 (B i t) (time_sq_le (hTime t ht))).2 (he (i+s) (by omega) t ht)
    exact hB ⟨i, by omega⟩ t (hTime t ht)
  · have hI : M-s+1 = M+1-s := by omega
    have hI' : s+M+1 = M+1+s := by omega
    rw [hI, hI']
    apply hfloor t (L (M+1) t) (A (M+1+s) t) (B (M+1-s) t) (L M (-T)) (time_sq_le ht)
      (he M le_rfl (-T) (mem_insert _ _)) (hFit.2 t ht)
    · simpa only [prop20DepthScale, prop20DepthShift, if_true, sub_eq_add_neg] using
        hA ⟨M+1+s,by omega⟩ t ht
    · exact hB ⟨M+1-s,by omega⟩ t ht


private theorem prop20DeepAiryGood_nonempty (lower : Bool) (n : ℕ) :
    (prop20DeepAiryGood lower n).Nonempty := by
  let L : Ensemble := fun i =>
    ⟨fun t => curvedAiryReferenceHeight (prop20DepthScale lower n) i t + prop20DepthShift lower n,
      by unfold curvedAiryReferenceHeight; fun_prop⟩
  refine ⟨L, fun i t _ => ?_⟩
  simp only [L, ContinuousMap.coe_mk, sub_self, abs_zero, prop20SandwichEndpointError]
  have hx : 1 ≤ prop20Size n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  exact mul_nonneg (pow_nonneg (Real.log_nonneg hx) _) (Real.rpow_nonneg (by positivity) _)

private theorem constant_le_conditional_add_bad {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {E : Set X} (hE : MeasurableSet E)
    {W : X → ℝ≥0∞} (hW : Measurable W) {p : ℝ≥0∞} (hp : p ≤ 1)
    (hC : ∀ᵐ x ∂μ, x ∈ E → p ≤ W x) : p ≤ (∫⁻ x, W x ∂μ) + μ Eᶜ := by
  have h : ∀ᵐ x ∂μ, p ≤ W x + Eᶜ.indicator (1 : X → ℝ≥0∞) x := by
    filter_upwards [hC] with x hx
    by_cases h : x ∈ E
    · rw [indicator_of_notMem (by simpa using h), add_zero]
      exact hx h
    · rw [indicator_of_mem (by simpa using h), Pi.one_apply]
      exact hp.trans le_add_self
  calc
    _ = ∫⁻ _ : X, p ∂μ := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono_ae h
    _ = _ := by
      rw [lintegral_add_left hW, lintegral_indicator hE.compl]
      simp only [Pi.one_apply, lintegral_const, one_mul, Measure.restrict_apply_univ]

private theorem rankProfile_extractBlock {k m : ℕ} {T : ℝ}
    (i : Fin (m+1)) (g : UnitPath) (above : Bool) (L : Ensemble)
    (h : ∀ t : UnitTime, if above then g t ≤ L (k+i) (physicalTime (-T) T t)
      else L (k+i) (physicalTime (-T) T t) ≤ g t) :
    extractBlock (-T) T k m L ∈ bridgeProfile above i g := h
set_option maxHeartbeats 4000000 in
/-- Uniform exceptional-probability bound in Lemma 20.2, derived from the
verified Airy path bound and the two asymmetric bridge comparisons. -/
theorem hasProp20SmallFloorRigidity_of_Airy
    {A : ProbabilityMeasure Ensemble} (hA : IsStationaryAiryLaw (A : Measure Ensemble))
    (hS : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry)) :
    ∃ bad : ℕ → ℝ, Tendsto bad atTop (𝓝 0) ∧ HasProp20SmallFloorRigidity bad := by
  let S := (A : Measure Ensemble).map scaledParabolicAiry
  letI : IsProbabilityMeasure S := Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  obtain ⟨C,hC,hGood⟩ := measure_prop20DeepAiryGood_compl hA hS
  let b (n : ℕ) := 12*C/prop20Size n
  have hBt : Tendsto (fun n => 4*b n) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_prop20Size).const_mul (4*(12*C))
    simpa only [b, div_eq_mul_inv, mul_assoc, mul_zero, Function.comp_apply] using h
  refine ⟨fun n => 4*b n, hBt, ?_⟩
  filter_upwards [hGood, eventually_prop20Depth_parameters, eventually_prop20DepthScale_mem,
    eventually_depthWall_order, eventually_Airy_threshold] with n hBad hRanks hScale hOrder hTh L hFit hAcc
  let T := prop20Radius n
  let M := prop20Bottom n
  let K := prop20SmallBottom n+1
  let s := prop20DepthIndexShift n
  let r := M-s
  let hT := pos_prop20Radius n
  let hab : -T < T := (neg_lt_zero.mpr hT).trans hT
  have hsM : s ≤ M := hRanks.2.1.trans hRanks.2.2.1
  have hs : 0 < s := hRanks.1
  let i : Fin (M+1) := ⟨K,Nat.lt_succ_of_le hRanks.2.2.1⟩
  let j : Fin (r+1) := ⟨K-s,by have := hRanks.2.2.1; unfold r; omega⟩
  let e (above : Bool) := prop20SmallFloorThreshold above n
  let G (lower : Bool) := prop20DeepAiryGood lower n
  let ν (lower : Bool) := S.map (prop20DeepMovedAiry lower n)
  let Q := avoidanceBlockMeasure 1 (-T) T 0 M L
  letI : IsProbabilityMeasure Q := avoidanceBlockMeasure_isProbability 1 (-T) T 0 M L hAcc
  letI (lower : Bool) : IsProbabilityMeasure (ν lower) :=
    Measure.isProbabilityMeasure_map (measurable_prop20DeepMovedAiry lower n).aemeasurable
  have hGibbs (lower : Bool) : HasBrownianGibbs 1 (ν lower) := by
    have hp : 0 < prop20DepthScale lower n := (show (0:ℝ)<1/2 by norm_num).trans_le (hScale lower).1
    change HasBrownianGibbs 1 (S.map
      (affineShift 0 (prop20DepthShift lower n) ∘ parabolicRescale (prop20DepthScale lower n)))
    rw [← Measure.map_map (measurable_affineShift _ _) (measurable_parabolicRescale _)]
    exact (hS.parabolic_rescale hp).add_affine _ _
  have hGoodProb (lower : Bool) : (ν lower) (G lower)ᶜ ≤ ENNReal.ofReal (b n) := hBad lower
  have hGoodM (lower : Bool) : MeasurableSet (G lower) := measurableSet_prop20DeepAiryGood lower n
  have hEnds (lower : Bool) : (G lower).Nonempty := prop20DeepAiryGood_nonempty lower n
  let Pₗ := bridgeProfile true i (e true)
  let Pᵤ := bridgeProfile false j (e false)
  let P := bridgeProfile false i (e false)
  have hPl : MeasurableSet Pₗ := measurableSet_bridgeProfile _ _ _
  have hPu : MeasurableSet Pᵤ := measurableSet_bridgeProfile _ _ _
  have hLeftMem : -T ∈ ({-T,T}:Set ℝ) := mem_insert _ _
  have hRightMem : T ∈ ({-T,T}:Set ℝ) := mem_insert_of_mem _ (mem_singleton _)
  have hLower : Q Pₗᶜ ≤ ENNReal.ofReal (b n) + ENNReal.ofReal (b n) := by
    let F := bridgeProfile true i (e true)
    have hF : MeasurableSet F := measurableSet_bridgeProfile _ _ _
    have hIncl : G true ⊆ extractBlock (-T) T s M ⁻¹' F := by
      intro Z hZ
      apply rankProfile_extractBlock i (e true) true Z
      intro t
      have h := hTh true Z hZ t
      change (e true) t ≤ Z (K+s) (physicalTime (-T) T t) at h
      change (e true) t ≤ Z (s+K) (physicalTime (-T) T t)
      simpa only [Nat.add_comm s K] using h
    have hEx : (ν true) (extractBlock (-T) T s M ⁻¹' F)ᶜ ≤ ENNReal.ofReal (b n) :=
      (measure_mono (compl_subset_compl.mpr hIncl)).trans (hGoodProb true)
    let J (Z : Ensemble) := avoidanceBlockMeasure 1 (-T) T s M Z Fᶜ
    have hApos := ((hGibbs true).2.2 (-T) T s M hab).1
    have hB : ∀ᵐ Z ∂ν true, Z ∈ G true → Q Pₗᶜ ≤ J Z := by
      filter_upwards [hApos] with Z hZ hZG
      obtain ⟨U,hU⟩ := hEnds false
      obtain ⟨hle,_,hlf⟩ := hOrder L hFit Z hZG U hU
      have hC := (avoidanceBlock_profile_compare (m := M) hab
        (fun v => by simpa only [zero_add] using hle v (Nat.le_of_lt_succ v.isLt) (-T) hLeftMem)
        (fun v => by simpa only [zero_add] using hle v (Nat.le_of_lt_succ v.isLt) T hRightMem)
        (fun t ht => by simpa only [zero_add] using (hlf t ht).1)
        (fun h => False.elim (Nat.lt_irrefl 0 h)) hZ hAcc i (e true)).1
      letI := avoidanceBlockMeasure_isProbability 1 (-T) T s M Z hZ
      change Q Pₗᶜ ≤ avoidanceBlockMeasure 1 (-T) T s M Z Fᶜ
      rw [prob_compl_eq_one_sub hPl, prob_compl_eq_one_sub hF]
      exact tsub_le_tsub_left hC _
    have hExpect := measure_extractBlock_eq_lintegral (hGibbs true) hab s M hF.compl
    rw [← preimage_compl] at hEx
    have hSmall : (∫⁻ Z, J Z ∂ν true) ≤ ENNReal.ofReal (b n) := hExpect ▸ hEx
    have hJ : Measurable J := Kernel.measurable_coe (avoidanceKernel 1 (-T) T s M) hF.compl
    exact (constant_le_conditional_add_bad (ν true) (hGoodM true) hJ
      ((measure_mono (subset_univ _)).trans_eq measure_univ) hB).trans
      (add_le_add hSmall (hGoodProb true))
  have hUpper : Q Pᶜ ≤ ENNReal.ofReal (b n) + ENNReal.ofReal (b n) := by
    let F := bridgeProfile false j (e false)
    have hF : MeasurableSet F := measurableSet_bridgeProfile _ _ _
    have hIncl : G false ⊆ extractBlock (-T) T 0 r ⁻¹' F := by
      intro Z hZ
      apply rankProfile_extractBlock j (e false) false Z
      intro t
      have h := hTh false Z hZ t
      change Z (K-s) (physicalTime (-T) T t) ≤ (e false) t at h
      simpa only [zero_add, Bool.false_eq_true, ite_false] using h
    have hEx : (ν false) (extractBlock (-T) T 0 r ⁻¹' Fᶜ) ≤ ENNReal.ofReal (b n) :=
      (measure_mono (by rw [preimage_compl]; exact compl_subset_compl.mpr hIncl)).trans (hGoodProb false)
    let J (Z : Ensemble) := avoidanceBlockMeasure 1 (-T) T 0 r Z Fᶜ
    have hApos := ((hGibbs false).2.2 (-T) T 0 r hab).1
    let U (Z : Block M) := extendTopBridge T L Z
    let Utail := selectBridgeTail s hsM
    have hNested := avoidingBridge_nestedTailEvent_of_pos hs hsM hT L hPu.compl
    have hExt : ∀ᵐ Z ∂Q, ∀ v : Fin (M+1),
        U Z v (-T) = L v (-T) ∧ U Z v T = L v T := by
      have h0 : ∀ᵐ Z ∂Q, ∀ v : Fin (M+1), Z v unitTimeZero = L v (-T) ∧ Z v unitTimeOne = L v T :=
        Measure.ae_smul_measure ((blockBridgeMeasure_endpoints_ae 1 (-T) T M L).filter_mono
          (ae_mono Measure.restrict_le_self)) _
      filter_upwards [h0] with Z hZ v
      constructor
      · have ht0 := (extendTopBridge_apply_physical hT L Z v unitTimeZero).trans (hZ v).1
        simpa only [U, unitTimeZero, physicalTime_apply, ZeroMemClass.coe_zero, mul_zero, add_zero] using ht0
      · have ht1' : physicalTime (-T) T unitTimeOne = T := by simp [unitTimeOne]
        have ht1 := (extendTopBridge_apply_physical hT L Z v unitTimeOne).trans (hZ v).2
        change U Z v (physicalTime (-T) T unitTimeOne) = L v T at ht1
        rwa [ht1'] at ht1
    have hFloor (Z : Block M) (t : ℝ) : U Z (s+r+1) t = L (M+1) t := by
      have hEq : s+r+1 = M+1 := by dsimp [r]; omega
      change extendTopBridge T L Z (s+r+1) t = _
      rw [hEq]
      simp only [extendTopBridge, dif_neg (Nat.not_succ_le_self M)]
    have hMass : Q Pᶜ = ∫⁻ Z, avoidanceBlockMeasure 1 (-T) T s r (U Z) Pᵤᶜ ∂Q := by
      have he : Utail ⁻¹' Pᵤᶜ = Pᶜ := by
        ext Z
        apply not_congr
        change (∀ t : UnitTime, (Utail Z) j t ≤ (e false) t) ↔ ∀ t : UnitTime, Z i t ≤ (e false) t
        have hIndex : (⟨s+j.val,by have := j.isLt; unfold r at this; omega⟩ : Fin (M+1)) = i := by
          apply Fin.ext
          change s+(K-s) = K
          exact Nat.add_sub_of_le hRanks.2.1
        change (∀ t : UnitTime, Z ⟨s+j.val,_⟩ t ≤ (e false) t) ↔ _
        rw [hIndex]
      rw [← he]
      exact hNested.2
    have hCompared : ∀ᵐ W ∂ν false, W ∈ G false → Q Pᶜ ≤ J W := by
      filter_upwards [hApos] with W hW hWG
      rw [hMass]
      have hP' : ∀ᵐ Z ∂Q, avoidanceBlockMeasure 1 (-T) T s r (U Z) Pᵤᶜ ≤ J W := by
        filter_upwards [hNested.1,hExt] with Z hZ hZEnds
        obtain ⟨A',hA'⟩ := hEnds true
        obtain ⟨_,hle,hlf⟩ := hOrder L hFit A' hA' W hWG
        have hLeft (v : Fin (r+1)) : U Z (s+v) (-T) ≤ W (0+v) (-T) := by
          have hv : v.val ≤ r := Nat.le_of_lt_succ v.isLt
          let w : Fin (M+1) := ⟨s+v.val,by dsimp [r] at hv; omega⟩
          simp only [zero_add]
          change U Z w (-T) ≤ W v (-T)
          rw [(hZEnds w).1]
          exact hle v hv (-T) hLeftMem
        have hRight (v : Fin (r+1)) : U Z (s+v) T ≤ W (0+v) T := by
          have hv : v.val ≤ r := Nat.le_of_lt_succ v.isLt
          let w : Fin (M+1) := ⟨s+v.val,by dsimp [r] at hv; omega⟩
          simp only [zero_add]
          change U Z w T ≤ W v T
          rw [(hZEnds w).2]
          exact hle v hv T hRightMem
        have hf (t : ℝ) (ht : t ∈ Icc (-T) T) : U Z (s+r+1) t ≤ W (0+r+1) t := by
          rw [hFloor]
          simpa only [zero_add] using (hlf t ht).2
        have hComp := (avoidanceBlock_profile_compare (m := r) hab hLeft hRight hf
          (fun h => False.elim (Nat.lt_irrefl 0 h)) hZ hW j (e false)).2
        letI := avoidanceBlockMeasure_isProbability 1 (-T) T s r (U Z) hZ
        letI := avoidanceBlockMeasure_isProbability 1 (-T) T 0 r W hW
        change avoidanceBlockMeasure 1 (-T) T 0 r W F ≤
          avoidanceBlockMeasure 1 (-T) T s r (U Z) Pᵤ at hComp
        change avoidanceBlockMeasure 1 (-T) T s r (U Z) Pᵤᶜ ≤
          avoidanceBlockMeasure 1 (-T) T 0 r W Fᶜ
        rw [prob_compl_eq_one_sub hPu, prob_compl_eq_one_sub hF]
        exact tsub_le_tsub_left hComp _
      exact (lintegral_mono_ae hP').trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    have hJ : Measurable J := Kernel.measurable_coe (avoidanceKernel 1 (-T) T 0 r) hF.compl
    have hSmall : (∫⁻ Z, J Z ∂ν false) ≤ ENNReal.ofReal (b n) := by
      rw [← measure_extractBlock_eq_lintegral (hGibbs false) hab 0 r hF.compl]
      exact hEx
    exact (constant_le_conditional_add_bad (ν false) (hGoodM false) hJ
      ((measure_mono (subset_univ _)).trans_eq measure_univ) hCompared).trans
      (add_le_add hSmall (hGoodProb false))
  have hSub : extendTopBridge T L ⁻¹' (prop20SmallFloorGood n)ᶜ ⊆ Pₗᶜ ∪ Pᶜ := by
    intro Z hZ
    by_contra hN
    have hBelow : Z ∈ Pₗ := by
      by_contra hb
      exact hN (Or.inl hb)
    have hAbove : Z ∈ P := by
      by_contra ha
      exact hN (Or.inr ha)
    apply hZ
    intro t ht
    let q := unitTimeOfInterval (-T) T hab ⟨t,ht⟩
    have hEq : physicalTime (-T) T q = t := by
      dsimp only [q]
      rw [physicalTime_apply, unitTimeOfInterval_val]
      have hNZ : T - -T ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
      calc
        (-T) + (T - -T) * ((t - -T) / (T - -T)) =
            (-T) + (t - -T) := by rw [mul_div_cancel₀ _ hNZ]
        _ = t := by ring
    have hA : extendTopBridge T L Z K t = Z i q := by
      conv_lhs => rw [← hEq]
      exact extendTopBridge_apply_physical hT L Z i q
    have hl := hBelow q
    have hu := hAbove q
    change airyReferenceHeight K (physicalTime (-T) T q) + -prop20SmallFloorError n ≤ Z i q at hl
    change Z i q ≤ airyReferenceHeight K (physicalTime (-T) T q) + prop20SmallFloorError n at hu
    rw [hEq] at hl hu
    change |extendTopBridge T L Z K t - airyReferenceHeight K t| ≤ prop20SmallFloorError n
    rw [hA]
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have hSize : 0 ≤ prop20Size n := by
    change 0 ≤ (n : ℝ) + 1
    exact add_nonneg (Nat.cast_nonneg n) zero_le_one
  have hB0 : 0 ≤ b n := div_nonneg (mul_nonneg (by norm_num) hC.le) hSize
  have hMass : Q (extendTopBridge T L ⁻¹' (prop20SmallFloorGood n)ᶜ) ≤ ENNReal.ofReal (4*b n) := by
    refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hLower hUpper).trans_eq ?_))
    rw [← ENNReal.ofReal_add hB0 hB0, ← ENNReal.ofReal_add (add_nonneg hB0 hB0) (add_nonneg hB0 hB0)]
    congr 1
    ring
  change (Q.map (extendTopBridge T L)).real (prop20SmallFloorGood n)ᶜ ≤ 4*b n
  rw [measureReal_def, Measure.map_apply (measurable_extendTopBridge T L) (measurableSet_prop20SmallFloorGood n).compl]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hB0))

/-- Proposition 20.1 for the actual diffusion-one parabolic Airy ensemble. -/
theorem hasProp20BridgeLimit_of_Airy
    {A : ProbabilityMeasure Ensemble} (hA : IsStationaryAiryLaw (A : Measure Ensemble))
    (hS : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry)) :
    HasProp20BridgeLimit ((A : Measure Ensemble).map scaledParabolicAiry) := by
  obtain ⟨_, hBad, hFloor⟩ := hasProp20SmallFloorRigidity_of_Airy hA hS
  exact hasProp20BridgeLimit_of_smallFloorRigidity hA hS hBad hFloor

end

end AggarwalHuang
