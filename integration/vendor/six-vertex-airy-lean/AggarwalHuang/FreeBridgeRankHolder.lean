import AggarwalHuang.BridgeHolderEndpointShift
import AggarwalHuang.FreeBridgeEnvelope
import AggarwalHuang.StrictWatermelonTopConditional

/-!
# Interior increments of free nonintersecting bridges

Condition on the paths below the chosen rank. Its conditional law is
the bottom path of the upper block above the adjacent path. The
upper envelope bounds that random lower wall.
-/

namespace AggarwalHuang

open MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def upperBridgeEnvelope {m : ℕ} (F : ℝ) : Set (Block m) :=
  {p | ∀ t : UnitTime, p 0 t ≤ F}

theorem isClosed_upperBridgeEnvelope {m : ℕ} (F : ℝ) :
    IsClosed (upperBridgeEnvelope (m := m) F) := by
  have h : upperBridgeEnvelope (m := m) F =
      ⋂ t : UnitTime, {p : Block m | p 0 t ≤ F} := by
    ext p
    simp [upperBridgeEnvelope]
  rw [h]
  exact isClosed_iInter fun t => isClosed_le
    ((continuous_eval_const t).comp (continuous_apply 0)) continuous_const

set_option maxHeartbeats 600000 in
theorem exists_freeBridge_subtop_holder :
    ∃ Q₀ ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ (n l : ℕ)
      (x y : Fin ((n+1)+(l+1)) → ℝ) (hx : StrictAnti x) (hy : StrictAnti y)
      (κ M F : ℝ), 0 < κ → κ < 1/2 → 0 ≤ M → 0 ≤ F →
      (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      ∀ Q ≥ Q₀,
        let W := (freeBrownianBlockLaw x y hx hy : Measure (Block ((n+1)+l)))
        W (rankInteriorHolderFailure (Fin.castAdd (l+1) (Fin.last n)) κ
            (18*(Q+(F+M+2*Q)/κ)+2*M)) ≤
          W (upperBridgeEnvelope F)ᶜ+
            ENNReal.ofReal (C*Real.exp (5*((n+1:ℕ):ℝ)-Q^2/16)) := by
  obtain ⟨Q₀,hQ₀,C,hC,hHolder⟩ := exists_avoidingUnitBridge_bottom_holder_shifted
  refine ⟨Q₀,hQ₀,C,hC,?_⟩
  intro n l x y hx hy κ M F hκ hκ' hM hF hX hY Q hQ W
  let H := 18*(Q+(F+M+2*Q)/κ)+2*M
  let A := upperBridgeEnvelope (m := l) F
  let B := rankInteriorHolderFailure (Fin.last n) κ H
  let R := Fin.castAdd (l+1) (Fin.last n)
  let T := rankInteriorHolderFailure R κ H
  let q := ENNReal.ofReal (C*Real.exp (5*((n+1:ℕ):ℝ)-Q^2/16))
  let e := mergeWatermelonBlocks n l
  let ω := strictWatermelonSplitLaw (n := n) (m := l) x y hx hy
  let a (i : Fin (n+1)) := x (Fin.castAdd (l+1) i)
  let b (i : Fin (n+1)) := y (Fin.castAdd (l+1) i)
  let E (p : Block l) := unitBridgeAvoidanceEvent (n := n+1) (fun t => (p 0 t:EReal)) (fun _ => ⊤)
  have hA : MeasurableSet A := (isClosed_upperBridgeEnvelope F).measurableSet
  have hB : MeasurableSet B := (isOpen_rankInteriorHolderFailure _ _ _).measurableSet
  haveI : IsProbabilityMeasure ω := strictWatermelonSplitLaw_isProbability hx hy
  haveI : IsProbabilityMeasure ω.fst := inferInstance
  have hMap {S : Set (Block l × Block n)} (hS : MeasurableSet S) : ω S = W (e.symm ⁻¹' S) := by
    unfold ω strictWatermelonSplitLaw
    exact Measure.map_apply e.symm.measurable hS
  have hPull : e.symm ⁻¹' (univ ×ˢ B) = T := by
    ext p
    simp only [mem_preimage,mem_prod,mem_univ,true_and,B,T,rankInteriorHolderFailure,
      mem_setOf_eq,e,splitWatermelon_top,R]
    rfl
  have hInside : ω (A ×ˢ B) ≤ q := by
    obtain ⟨_,_,_,hCond⟩ := strictWatermelon_topConditional (n := n) (m := l) hx hy
    have hRect := strictWatermelonSplitLaw_rectangle (n := n) (m := l) hx hy hA hB
    change ω (A ×ˢ B) = ∫⁻ p in A, normalizedRestriction (independentUnitBridges a b) (E p) B ∂ω.fst at hRect
    rw [hRect]
    have hEv : ∀ᵐ p ∂ω.fst.restrict A, normalizedRestriction (independentUnitBridges a b) (E p) B ≤ q := by
      filter_upwards [ae_restrict_mem (μ := ω.fst) hA,hCond.filter_mono
        (ae_mono Measure.restrict_le_self)] with p hp hPos
      exact hHolder n a b (p 0) κ M F hκ hκ' hM hF (hX _) (hY _) hp hPos.1 Q hQ
    have hMass : ω.fst A ≤ 1 := prob_le_one
    exact (lintegral_mono_ae hEv).trans (by
      rw [lintegral_const,Measure.restrict_apply_univ]
      exact (mul_le_mul_right hMass q).trans_eq (mul_one q))
  have hOutside : ω (Aᶜ ×ˢ (univ : Set (Block n))) ≤ W (upperBridgeEnvelope F)ᶜ := by
    rw [hMap (hA.compl.prod MeasurableSet.univ)]
    apply measure_mono_ae
    have hOrder : ∀ᵐ p ∂W, p ∈ freeBlockOrdered ((n+1)+l) := by
      rw [ae_iff]
      change W (freeBlockOrdered ((n+1)+l))ᶜ = 0
      have hEq := freeBrownianBlockLaw_apply_ratio (m := (n+1)+l) hx hy
        (isOpen_freeBlockOrdered ((n+1)+l)).measurableSet.compl
      rw [show W (freeBlockOrdered ((n+1)+l))ᶜ = _ from hEq,
        compl_inter_self,measure_empty,ENNReal.zero_div]
    filter_upwards [hOrder] with p hp
    intro hz hg
    apply hz.1
    intro t
    rw [show (e.symm p).1 0 t = p (Fin.natAdd (n+1) (0:Fin (l+1))) t from by
      dsimp only [e]
      rw [splitWatermelon_lower]]
    have hRank : (0 : Fin ((n+1)+(l+1))) < Fin.natAdd (n+1) (0 : Fin (l+1)) := by
      change (0:ℕ) < n+1+0
      omega
    have hp' : p ∈ freeBridgeOrdered ((n+1)+(l+1)) := by
      rw [freeBridgeOrdered,unitBridgeAvoidance_noWalls_eq]
      exact hp
    exact (mem_freeBridgeOrdered.mp hp' t _ _ hRank).le.trans (hg t)
  have hSub : univ ×ˢ B ⊆ (Aᶜ ×ˢ (univ : Set (Block n))) ∪ (A ×ˢ B) := by
    rintro ⟨p,z⟩ hp
    by_cases hp' : p ∈ A
    · exact Or.inr ⟨hp',hp.2⟩
    · exact Or.inl ⟨hp',mem_univ _⟩
  have h := (measure_mono (μ := ω) hSub).trans
    ((measure_union_le _ _).trans (add_le_add hOutside hInside))
  rw [hMap (MeasurableSet.univ.prod hB),hPull] at h
  exact h

end

end AggarwalHuang
