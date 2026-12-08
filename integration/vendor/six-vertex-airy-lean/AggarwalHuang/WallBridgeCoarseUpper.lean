import AggarwalHuang.FreeBridgeCoarseUpper

/-!
# The upper coarse-position estimate with a lower wall

The proof of Lemma 4.35 applies to the actual normalized bridge law
above any continuous lower wall dominated by the coarse endpoint
profile. Infinite lower walls are included.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem exists_wallBridgeCoarseUpper_cutoff_of_Airy_pos_time {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K : ℕ,3 ≤ K ∧ ∃ C c : ℝ,0 < C ∧ 0 < c ∧
      ∀ m : ℕ,K ≤ m+1 → ∀ T : ℝ,0 < T → T ≤ ((m+1:ℕ):ℝ)^D → ∀ M : ℝ,
      ∀ (x y : Fin (m+1) → ℝ) (l : UnitTime → EReal),Continuous l →
      0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l (fun _ => ⊤)) →
      (∀ i : Fin (m+1),Real.sqrt T*x i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B ∧
        Real.sqrt T*y i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B) →
      (∀ t : UnitTime,l t ≤
        (((M-(((m+1:ℕ):ℝ)+1)^(2/3:ℝ)/B)/Real.sqrt T:ℝ):EReal)) →
      normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l (fun _ => ⊤))
        (freeBridgeCoarseUpperBand B T M m)ᶜ ≤
        ENNReal.ofReal (C*Real.exp (-c*(Real.log (m+1))^2)) := by
  obtain ⟨K₁,hK₁,hHalf⟩ := coarseReferenceExteriorEvent_measure_half_nonneg_time hA hG hB hD
  obtain ⟨K₂,hK₂,C,c,hC,hc,hTail⟩ := coarseShiftedAiryLaw_upperCrossing_le_nonneg_time hA hG hB hD
  have hLogAt : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K₃,hK₃⟩ := eventually_atTop.mp (hLogAt.eventually_ge_atTop (2/c))
  let K := max K₁ (max K₂ K₃)
  have hOne : K₁ ≤ K := le_max_left _ _
  have hTwo : K₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hThree : K₃ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hK₁.trans hOne,2*C,c/2,by positivity,by positivity,?_⟩
  intro m hm T hT hTn M x y l hl hAccepted hEndpoints hFloor
  let n := m+1
  let ν := coarseShiftedAiryLaw A B T M n
  let E := coarseReferenceExteriorEvent B T M m
  let P := normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l (fun _ => ⊤))
  let g (i : Fin (m+1)) : UnitPath := ContinuousMap.const UnitTime
    ((M+9*Real.pi^2*B^3*T^2/64-((i.val:ℝ)+1)^(2/3:ℝ)/B+2*(Real.log n)^2)/Real.sqrt T)
  let F (i : Fin (m+1)) := (bridgeProfile false i (g i))ᶜ
  have hTP : 0 < T := hT
  have hSqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTP
  have hν : HasBrownianGibbs 1 ν := hasBrownianGibbs_coarseShiftedAiryLaw hG hB T M n
  have hEM : MeasurableSet[exteriorSigma 0 m 0 T] E := measurableSet_coarseReferenceExteriorEvent B T M m
  have hHalf' : (1:ℝ≥0∞)/2 ≤ ν E := by
    have h := hHalf m (hOne.trans hm) T hT.le hTn M
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] using h
  have hX (Y : Ensemble) (hY : Y ∈ E) : x ≤ normalizedEndpoint 0 T 0 0 m Y := by
    intro i
    change x i ≤ (Y i.val 0-0)/Real.sqrt (T-0)
    simp only [sub_zero]
    exact (le_div_iff₀ hSqrt).mpr (by
      rw [mul_comm]
      exact (hEndpoints i).1.trans ((hY.1 i).1))
  have hY (Y : Ensemble) (hYE : Y ∈ E) : y ≤ normalizedEndpoint 0 T 0 T m Y := by
    intro i
    change y i ≤ (Y i.val T-0)/Real.sqrt (T-0)
    simp only [sub_zero]
    exact (le_div_iff₀ hSqrt).mpr (by
      rw [mul_comm]
      exact (hEndpoints i).2.trans ((hYE.1 i).2))
  have hWall (Y : Ensemble) (hYE : Y ∈ E) : l ≤ normalizedFloor 0 T 0 m Y := by
    intro t
    have hTime : physicalTime 0 T t ∈ Icc 0 T := by
      simp only [physicalTime_apply,sub_zero,zero_add]
      exact ⟨mul_nonneg hTP.le t.property.1,
        (mul_le_mul_of_nonneg_left t.property.2 hTP.le).trans_eq (mul_one T)⟩
    apply (hFloor t).trans
    apply EReal.coe_le_coe_iff.mpr
    simp only [sub_zero]
    exact div_le_div_of_nonneg_right (hYE.2 _ hTime) hSqrt.le
  have hRef (i : Fin (m+1)) :
      ν (extractBlock 0 T 0 m ⁻¹' (normalizeTopBlock 0 T 0 ⁻¹' F i)) ≤
        ENNReal.ofReal (C*Real.exp (-c*(Real.log n)^2)) := by
    apply (measure_mono (t := coarseReferenceUpperCrossing B T M n i.val) ?_).trans
      (hTail n (hTwo.trans hm) T hT.le hTn M i.val (by have := i.isLt; dsimp only [n]; omega))
    intro Y hY
    have hFail : ¬∀ t : UnitTime,normalizeTopBlock 0 T 0 (extractBlock 0 T 0 m Y) i t ≤ g i t := hY
    obtain ⟨t,ht⟩ := not_forall.mp hFail
    have hStrict := lt_of_not_ge ht
    have hTime : physicalTime 0 T t ∈ Icc 0 T := by
      simp only [physicalTime_apply,sub_zero,zero_add]
      exact ⟨mul_nonneg hTP.le t.property.1,
        (mul_le_mul_of_nonneg_left t.property.2 hTP.le).trans_eq (mul_one T)⟩
    refine ⟨physicalTime 0 T t,hTime,?_⟩
    change (M+9*Real.pi^2*B^3*T^2/64-((i.val:ℝ)+1)^(2/3:ℝ)/B+2*(Real.log n)^2)/Real.sqrt T <
      normalizeTopBlock 0 T 0 (extractBlock 0 T 0 m Y) i t at hStrict
    simp only [normalizeTopBlock_apply,extractBlock,zero_add,ContinuousMap.comp_apply,sub_zero] at hStrict
    exact (div_lt_div_iff_of_pos_right hSqrt).mp hStrict
  have hEach (i : Fin (m+1)) :
      P (F i) ≤ ENNReal.ofReal (2*(C*Real.exp (-c*(Real.log n)^2))) := by
    have h := fixedBridge_upperCrossing_le_gibbsReference hν hTP m x y l hl hAccepted hEM hHalf' hX hY hWall i (g i)
    exact h.trans ((mul_le_mul_left' (hRef i) 2).trans_eq
      (by rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]))
  have hUnion : (freeBridgeCoarseUpperBand B T M m)ᶜ=⋃ i : Fin (m+1),F i := by
    have hGood : freeBridgeCoarseUpperBand B T M m=⋂ i : Fin (m+1),bridgeProfile false i (g i) := by
      ext Z
      simp only [freeBridgeCoarseUpperBand,mem_setOf_eq,mem_iInter,bridgeProfile,Bool.false_eq_true,
        if_false,g,ContinuousMap.const_apply,le_div_iff₀ hSqrt]
      constructor <;> intro h i t <;>
        simpa only [n,Nat.cast_add,Nat.cast_one,mul_comm] using h i t
    rw [hGood,compl_iInter]
  rw [hUnion]
  have hSum : P (⋃ i,F i) ≤
      ENNReal.ofReal ((n:ℝ)*(2*(C*Real.exp (-c*(Real.log n)^2)))) := by
    refine (measure_iUnion_le F).trans ((ENNReal.tsum_le_tsum hEach).trans_eq ?_)
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine hSum.trans (ENNReal.ofReal_le_ofReal ?_)
  suffices hFinal : (n:ℝ)*(2*(C*Real.exp (-c*(Real.log n)^2))) ≤
      (2*C)*Real.exp (-(c/2)*(Real.log n)^2) by
    simpa only [n,Nat.cast_add,Nat.cast_one] using hFinal
  have hnP : 0 < (n:ℝ) := by dsimp only [n]; positivity
  have hLog : 2/c ≤ Real.log (n:ℝ) := hK₃ n (hThree.trans hm)
  have hLogN : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by dsimp only [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  have hTwoLog : 2 ≤ c*Real.log (n:ℝ) := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hLog
  have hExponent : Real.log (n:ℝ)-c*(Real.log n)^2 ≤ -(c/2)*(Real.log n)^2 := by
    have hProduct := mul_le_mul_of_nonneg_right hTwoLog hLogN
    nlinarith only [hProduct]
  calc
    _ = (2*C)*Real.exp (Real.log (n:ℝ)-c*(Real.log n)^2) := by
      rw [Real.exp_sub,Real.exp_log hnP,
        show -c*(Real.log n)^2=-(c*(Real.log n)^2) by ring,Real.exp_neg]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (by positivity)


theorem exists_wallBridgeCoarseUpper_cutoff_of_Airy {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K : ℕ,3 ≤ K ∧ ∃ C c : ℝ,0 < C ∧ 0 < c ∧
      ∀ m : ℕ,K ≤ m+1 → ∀ T : ℝ,1 ≤ T → T ≤ ((m+1:ℕ):ℝ)^D → ∀ M : ℝ,
      ∀ (x y : Fin (m+1) → ℝ) (l : UnitTime → EReal),Continuous l →
      0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l (fun _ => ⊤)) →
      (∀ i : Fin (m+1),Real.sqrt T*x i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B ∧
        Real.sqrt T*y i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B) →
      (∀ t : UnitTime,l t ≤
        (((M-(((m+1:ℕ):ℝ)+1)^(2/3:ℝ)/B)/Real.sqrt T:ℝ):EReal)) →
      normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l (fun _ => ⊤))
        (freeBridgeCoarseUpperBand B T M m)ᶜ ≤
        ENNReal.ofReal (C*Real.exp (-c*(Real.log (m+1))^2)) := by
  obtain ⟨K,hK,C,c,hC,hc,h⟩ := exists_wallBridgeCoarseUpper_cutoff_of_Airy_pos_time hA hG hB hD
  refine ⟨K,hK,C,c,hC,hc,?_⟩
  intro m hm T hT hTn M x y l hl hAccepted hEndpoints hFloor
  exact h m hm T (zero_lt_one.trans_le hT) hTn M x y l hl hAccepted hEndpoints hFloor

/-- The independently constructed Airy law supplies the reference in
the upper coarse-position estimate with an arbitrary lower wall. -/
theorem exists_wallBridgeCoarseUpper_cutoff {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K : ℕ,3 ≤ K ∧ ∃ C c : ℝ,0 < C ∧ 0 < c ∧
      ∀ m : ℕ,K ≤ m+1 → ∀ T : ℝ,1 ≤ T → T ≤ ((m+1:ℕ):ℝ)^D → ∀ M : ℝ,
      ∀ (x y : Fin (m+1) → ℝ) (l : UnitTime → EReal),Continuous l →
      0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l (fun _ => ⊤)) →
      (∀ i : Fin (m+1),Real.sqrt T*x i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B ∧
        Real.sqrt T*y i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B) →
      (∀ t : UnitTime,l t ≤
        (((M-(((m+1:ℕ):ℝ)+1)^(2/3:ℝ)/B)/Real.sqrt T:ℝ):EReal)) →
      normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l (fun _ => ⊤))
        (freeBridgeCoarseUpperBand B T M m)ᶜ ≤
        ENNReal.ofReal (C*Real.exp (-c*(Real.log (m+1))^2)) := by
  obtain ⟨A,hA,hG⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  exact exists_wallBridgeCoarseUpper_cutoff_of_Airy hA hG hB hD

theorem exists_wallBridgeCoarseUpper_cutoff_pos_time {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K : ℕ,3 ≤ K ∧ ∃ C c : ℝ,0 < C ∧ 0 < c ∧
      ∀ m : ℕ,K ≤ m+1 → ∀ T : ℝ,0 < T → T ≤ ((m+1:ℕ):ℝ)^D → ∀ M : ℝ,
      ∀ (x y : Fin (m+1) → ℝ) (l : UnitTime → EReal),Continuous l →
      0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l (fun _ => ⊤)) →
      (∀ i : Fin (m+1),Real.sqrt T*x i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B ∧
        Real.sqrt T*y i ≤ M-((i.val:ℝ)+1)^(2/3:ℝ)/B) →
      (∀ t : UnitTime,l t ≤
        (((M-(((m+1:ℕ):ℝ)+1)^(2/3:ℝ)/B)/Real.sqrt T:ℝ):EReal)) →
      normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l (fun _ => ⊤))
        (freeBridgeCoarseUpperBand B T M m)ᶜ ≤
        ENNReal.ofReal (C*Real.exp (-c*(Real.log (m+1))^2)) := by
  obtain ⟨A,hA,hG⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  exact exists_wallBridgeCoarseUpper_cutoff_of_Airy_pos_time hA hG hB hD

end
end AggarwalHuang
