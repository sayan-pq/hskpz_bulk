import AggarwalHuang.TopBridgeLowerGibbsReference
import AggarwalHuang.AiryCoarseLowerReference
import AggarwalHuang.FreeBridgeCoarseBottom

/-!
# The lower comparison in Lemma 4.35 at every finite bridge rank

The true bottom curve supplies the lower wall for the invariant
resampling of the preceding ranks. The shifted Airy reference lies
below this wall and below the prescribed endpoints on its good exterior.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def freeBridgeCoarseLowerCrossing (A B T M : ℝ) (m : ℕ) (i : Fin (m+2)) : Set (Block (m+1)) :=
  {p | ∃ t : UnitTime,Real.sqrt T*p i t <
    coarseLowerReferenceProfile A B T M (m+2) i.val (physicalTime 0 T t)}

/-- The actual finite bridge has the exact lower Airy profile at every
rank, up to the bottom-curve failure and the reference crossing failure. -/
theorem exists_freeBridgeCoarseLowerRank_cutoff_of_Airy {Q : ProbabilityMeasure Ensemble}
    (hQ : Airy.IsStationaryAiryLaw (Q : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((Q : Measure Ensemble).map scaledParabolicAiry))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K : ℕ,4 ≤ K ∧ ∃ C₀ C₁ c : ℝ,0 < C₀ ∧ 0 < C₁ ∧ 0 < c ∧
      ∀ m : ℕ,K ≤ m+2 → ∀ T : ℝ,0 < T → T ≤ A*((m+2:ℕ):ℝ)^(1/3:ℝ) → ∀ M : ℝ,
      ∀ {x y : Fin (m+2) → ℝ},StrictAnti x → StrictAnti y →
      (∀ i : Fin (m+2),-B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*x i ∧
        -B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*y i) →
      ∀ i : Fin (m+2),freeOrderedBridgeMeasure x y (freeBridgeCoarseLowerCrossing A B T M m i) ≤
        ENNReal.ofReal (C₀*Real.exp (-(1/5:ℝ)*((m+2:ℕ):ℝ)))+
          2*ENNReal.ofReal (C₁*Real.exp (-c*(Real.log (m+2))^2)) := by
  obtain ⟨K₀,hK₀,C₀,hC₀,hBottom⟩ := freeBridge_coarse_bottom_lowerTail
  obtain ⟨K₁,hK₁,hHalf⟩ := coarseLowerReferenceExteriorEvent_measure_half hQ hG hA hB
  obtain ⟨K₂,hK₂,C₁,c,hC₁,hc,hTail⟩ := coarseLowerAiryLaw_lowerCrossing_le hQ hG hA hB
  let K := max K₀ (max K₁ K₂)
  have hZero : K₀ ≤ K := le_max_left _ _
  have hOne : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hTwo : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hK₀.trans hZero,C₀,C₁,c,hC₀,hC₁,hc,?_⟩
  intro m hm T hT hTn M x y hx hy hEndpoints i
  let n := m+2
  let P := freeOrderedBridgeMeasure x y
  let ν := coarseLowerAiryLaw Q A B T M n
  let D := coarseLowerReferenceExteriorEvent A B T M m
  let G : Set (Block (m+1)) := {p | ∀ t : UnitTime,
    -M-(B+4*Real.sqrt A)*(n:ℝ)^(2/3:ℝ) ≤ Real.sqrt T*p (Fin.last (m+1)) t}
  have hSqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hTime (t : UnitTime) : physicalTime 0 T t ∈ Icc 0 T := by
    simp only [physicalTime_apply,sub_zero,zero_add]
    exact ⟨mul_nonneg hT.le t.property.1,
      (mul_le_mul_of_nonneg_left t.property.2 hT.le).trans_eq (mul_one T)⟩
  have hGM : MeasurableSet G := by
    have hEq : G=⋂ t : UnitTime,{p : Block (m+1) |
        -M-(B+4*Real.sqrt A)*(n:ℝ)^(2/3:ℝ) ≤ Real.sqrt T*p (Fin.last (m+1)) t} := by
      ext p
      simp only [G,mem_setOf_eq,mem_iInter]
    rw [hEq]
    exact (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet
  have hGBad : P Gᶜ ≤ ENNReal.ofReal (C₀*Real.exp (-(1/5:ℝ)*(n:ℝ))) := by
    have h := hBottom (m+1) (by simpa only [Nat.add_assoc] using hZero.trans hm)
      A T B M hA hT hB hTn hx hy (fun j => (hEndpoints j).1) (fun j => (hEndpoints j).2)
    have hEq : Gᶜ={p : Block (m+1) | ∃ t : UnitTime,Real.sqrt T*p (Fin.last (m+1)) t <
        -M-(B+4*Real.sqrt A)*(n:ℝ)^(2/3:ℝ)} := by
      ext p
      simp only [G,mem_compl_iff,mem_setOf_eq,not_forall,not_le]
    rw [hEq]
    simpa [P,Nat.add_assoc,n,Nat.cast_add,Nat.cast_one,add_assoc] using h
  by_cases hi : i.val < m+1
  · let j : Fin (m+1) := ⟨i.val,hi⟩
    have hTop : m+1 < m+2 := by omega
    have hPick : topBridgePick hTop j=i := Fin.ext rfl
    let g : UnitPath := ⟨fun t =>
      coarseLowerReferenceProfile A B T M n i.val (physicalTime 0 T t)/Real.sqrt T,
      by unfold coarseLowerReferenceProfile; fun_prop⟩
    have hAccepted : 0 < independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
      rw [unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered,freeBridgeOrdered_eq_freeBlockOrdered]
      exact independentUnitBridges_freeBlockOrdered_pos hx hy
    have hν : HasBrownianGibbs 1 ν := hasBrownianGibbs_coarseLowerAiryLaw hG hB T M n
    have hDM : MeasurableSet[exteriorSigma 0 m 0 T] D :=
      measurableSet_coarseLowerReferenceExteriorEvent A B T M m
    have hHalf' : (1:ℝ≥0∞)/2 ≤ ν D := by
      have h := hHalf m (hOne.trans hm) T hT.le hTn M
      simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat] using h
    have hX (Y : Ensemble) (hYD : Y ∈ D) :
        normalizedEndpoint 0 T 0 0 m Y ≤ fun r => x (topBridgePick hTop r) := by
      intro r
      change (Y r.val 0-0)/Real.sqrt (T-0) ≤ x (topBridgePick hTop r)
      simp only [sub_zero]
      apply (div_le_iff₀ hSqrt).mpr
      have hE := (hEndpoints (topBridgePick hTop r)).1
      change -B*((r.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*x (topBridgePick hTop r) at hE
      nlinarith only [(hYD.1 r).1,hE]
    have hY (Y : Ensemble) (hYD : Y ∈ D) :
        normalizedEndpoint 0 T 0 T m Y ≤ fun r => y (topBridgePick hTop r) := by
      intro r
      change (Y r.val T-0)/Real.sqrt (T-0) ≤ y (topBridgePick hTop r)
      simp only [sub_zero]
      apply (div_le_iff₀ hSqrt).mpr
      have hE := (hEndpoints (topBridgePick hTop r)).2
      change -B*((r.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*y (topBridgePick hTop r) at hE
      nlinarith only [(hYD.1 r).2,hE]
    have hWall (p : Block (m+1)) (hp : p ∈ G) (Y : Ensemble) (hYD : Y ∈ D) :
        normalizedFloor 0 T 0 m Y ≤ fun t => (p (topBridgeLowerIndex hTop) t:EReal) := by
      intro t
      apply EReal.coe_le_coe_iff.mpr
      change (Y (m+1) (physicalTime 0 T t)-0)/Real.sqrt (T-0) ≤ p (topBridgeLowerIndex hTop) t
      simp only [sub_zero]
      apply (div_le_iff₀ hSqrt).mpr
      have hL := hYD.2 _ (hTime t)
      have hP := hp t
      have hIndex : topBridgeLowerIndex hTop=Fin.last (m+1) := Fin.ext rfl
      rw [hIndex]
      have hNon : 0 ≤ (n:ℝ)^(2/3:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      change Y (m+1) (physicalTime 0 T t) ≤
        -M-(B+4*Real.sqrt A+1/3)*((m+2:ℕ):ℝ)^(2/3:ℝ) at hL
      nlinarith only [hL,hP,hNon]
    have hCompare := topBridge_lowerCrossing_le_gibbsReference hTop x y (fun _ => ⊥)
      continuous_const hAccepted hν hT hDM hHalf' hX hY hGM hWall j g
    rw [← freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance] at hCompare
    have hEvent : {p : Block (m+1) | ∃ t : UnitTime,p (topBridgePick hTop j) t < g t}=
        freeBridgeCoarseLowerCrossing A B T M m i := by
      ext p
      simp only [freeBridgeCoarseLowerCrossing,mem_setOf_eq,g,ContinuousMap.coe_mk,
        hPick,lt_div_iff₀ hSqrt]
      constructor <;> rintro ⟨t,ht⟩ <;> exact ⟨t,by simpa only [mul_comm,n] using ht⟩
    rw [hEvent] at hCompare
    have hRef : ν (extractBlock 0 T 0 m ⁻¹'
        (normalizeTopBlock 0 T 0 ⁻¹' (bridgeProfile true j g)ᶜ)) ≤
        ENNReal.ofReal (C₁*Real.exp (-c*(Real.log n)^2)) := by
      apply (measure_mono (t := coarseLowerReferenceCrossing A B T M n i.val) ?_).trans
        (hTail n (hTwo.trans hm) T hT.le hTn M i.val (by have := i.isLt; dsimp only [n]; omega))
      intro Y hY
      have hFail : ¬∀ t : UnitTime,g t ≤ normalizeTopBlock 0 T 0 (extractBlock 0 T 0 m Y) j t := hY
      obtain ⟨t,ht⟩ := not_forall.mp hFail
      have hStrict := lt_of_not_ge ht
      refine ⟨physicalTime 0 T t,hTime t,?_⟩
      change normalizeTopBlock 0 T 0 (extractBlock 0 T 0 m Y) j t <
        coarseLowerReferenceProfile A B T M n i.val (physicalTime 0 T t)/Real.sqrt T at hStrict
      simp only [normalizeTopBlock_apply,extractBlock,zero_add,ContinuousMap.comp_apply,sub_zero] at hStrict
      exact (div_lt_div_iff_of_pos_right hSqrt).mp hStrict
    have hBound := hCompare.trans (add_le_add hGBad (mul_le_mul_right hRef 2))
    simpa only [n,Nat.cast_add,Nat.cast_ofNat] using hBound
  · have hLast : i=Fin.last (m+1) := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    have hSub : freeBridgeCoarseLowerCrossing A B T M m i ⊆ Gᶜ := by
      rintro p ⟨t,ht⟩ hpG
      have hProfile := coarseLowerAiryReferenceHeight_le_floor hA hB
        (n := n) (j := i.val) (by rw [hLast]; dsimp only [n]; rfl) hT.le hTn _ (hTime t)
      rw [coarseLowerReferenceProfile_eq hB] at ht
      have hP := hpG t
      rw [hLast] at ht
      rw [hLast] at hProfile
      have hNon : 0 ≤ (n:ℝ)^(2/3:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hLog : 0 ≤ (Real.log (m+2))^2 := sq_nonneg _
      dsimp only [n] at hProfile hP hNon
      simp only [Nat.cast_add,Nat.cast_ofNat] at ht hProfile hP hNon
      nlinarith only [ht,hProfile,hP,hNon,hLog]
    exact (measure_mono hSub).trans (hGBad.trans le_self_add)

end
end AggarwalHuang
