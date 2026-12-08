import SixVertexJams.CollarMiddle
import SixVertexJams.FreeBridgeExtremalTails

namespace SixVertexJams.RowBridge.CollarCut

noncomputable section

set_option maxHeartbeats 1300000 in
/-- A uniform free middle bound transfers through the wall and collar
conditioning with the exact small-acceptance error. -/
theorem eventProbability_le_uniform_middle_bound {m n B : ℕ} (J : CollarCut n)
    (W : Weights) (hW : W.admissible) (D : Data m n B)
    (hUpper : D.upper = Wall.absent n) (hOut : 0 < partition W 0 (D.collar J))
    {κ δ K : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hMean : κ ≤ partition W 0 D / partition W 0 (D.collar J))
    (G : J.Observation m B → Prop) (E : Array m J.middleLength B → Prop)
    (hFree : ∀ x : Array m n B, Allowed 0 D.free x → G (J.observe x) →
      (@eventProbability _ _ _ W 0 (J.middleData x) E (Classical.decPred E)) ≤ K) :
    (@eventProbability _ _ _ W 0 D (fun x => G (J.observe x) ∧ E (J.extractMiddle x))
      (Classical.decPred _)) ≤
        δ / κ + K / δ := by
  classical
  let R := J.reweighting W 0 D
  let F (x : Array m n B) := G (J.observe x) ∧ E (J.extractMiddle x)
  letI : DecidablePred F := Classical.decPred F
  change @eventProbability _ _ _ W 0 D F (Classical.decPred F) ≤ _
  rw [← J.reweighting_fullProbability_eq W 0 D hUpper F]
  apply R.fullProbability_le_uniform_base_bound (weight_nonneg W 0 D.free)
    (J.outerWeight_nonneg W 0 D.lower) (J.middleWeight_nonneg W 0 D)
    (J.middleWeight_le_one W hW 0 D)
    (by rwa [J.reweighting_outerPartition_eq]) hκ hδ hK
    (by
      unfold R Gibbs.CollarWeights.meanAcceptance
      rwa [J.reweighting_outerPartition_eq, J.reweighting_fullPartition_eq W 0 D hUpper]) F
  intro e hAcc
  let S := @Gibbs.fiber _ _ _ (Classical.decEq _) J.observe e
  have hObs (x : Array m n B) (hxs : x ∈ S) : J.observe x = e :=
    (@Gibbs.mem_fiber _ _ _ (Classical.decEq _) J.observe e x).mp hxs
  by_cases hg : G e
  · have hMass : 0 < ∑ x ∈ S, weight W 0 D.free x := by
      have hNN := Finset.sum_nonneg (s := S) (fun x _ => weight_nonneg W 0 D.free x)
      by_contra! hh
      have hZero : (∑ x ∈ S, weight W 0 D.free x) = 0 := le_antisymm hh hNN
      have hAc0 : R.acceptance e = 0 := by
        unfold R reweighting Gibbs.CollarWeights.acceptance
        change _ / (∑ x ∈ S, weight W 0 D.free x) = 0
        rw [hZero, div_zero]
      exact (not_lt_of_ge hδ.le) (hAc0 ▸ hAcc)
    obtain ⟨x, hxS, hx0⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun y (_ : y ∈ S) => weight_nonneg W 0 D.free y)).mp hMass
    have hx := (weight_pos_iff W 0 D.free x).mp hx0
    have hEqS : S = @Gibbs.fiber _ _ _ (Classical.decEq _) J.observe (J.observe x) := by
      dsimp [S]
      rw [hObs x hxS]
    have hF : S.filter F = S.filter (fun y => E (J.extractMiddle y)) := by
      apply Finset.filter_congr
      intro y hy
      simp [F, hObs y hy, hg]
    change @Gibbs.probabilityOn _ S (weight W 0 D.free) F (Classical.decPred F) ≤ K
    unfold Gibbs.probabilityOn
    rw [hF, hEqS]
    change @Gibbs.probabilityOn _ _ (weight W 0 D.free) (fun y => E (J.extractMiddle y)) _ ≤ K
    have h := J.conditional_free_eq_middle_eventProbability W D x hx E
    rw [h]
    exact hFree x hx (by rwa [hObs x hxS])
  · have hEmpty : S.filter F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyS, hyF⟩ := Finset.mem_filter.mp hy
      exact hg (hObs y hyS ▸ hyF.1)
    change @Gibbs.probabilityOn _ S (weight W 0 D.free) F (Classical.decPred F) ≤ K
    unfold Gibbs.probabilityOn
    rw [hEmpty, Finset.sum_empty, zero_div]
    exact hK

end

end SixVertexJams.RowBridge.CollarCut
