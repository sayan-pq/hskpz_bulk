import SixVertexJams.BridgeSeparation

namespace SixVertexJams.RowBridge.CollarCut

open scoped BigOperators

noncomputable section

/-- Simultaneous disjoint scalar tubes in a lowered free multi-bridge give a
lower bound on mean collar acceptance in the actual wall bridge. -/
theorem prod_tubeProbability_le_meanAcceptance {m n B : ℕ} (J : CollarCut n)
    (W : Weights) (hW : W.admissible) (o : ℤ) (D F : Data m n B)
    (hUpper : D.upper = Wall.absent n) (hOrd : F.Ordered (D.collar J))
    (hOut : 0 < partition W o (D.collar J))
    (E : Fin (m + 1) → Array 0 n B → Prop) [∀ j, DecidablePred (E j)]
    (hScalar : ∀ j, 0 < partition W o (F.rankBridge j))
    (hEvents : ∀ j, 0 < eventProbability W o (F.rankBridge j) (E j))
    (hGap : ∀ x : Array m n B, (∀ j, E j (rankPath x j)) → StrictInteractionGaps o F x)
    (C : Array m n B → Prop)
    (hInc : ∀ ⦃x y⦄, x ≤ y → C x → C y)
    (hClear : ∀ x, C x → J.middleWeight W o D x = 1)
    (hSubset : ∀ x : Array m n B, (∀ j, E j (rankPath x j)) → C x) :
    (∏ j, eventProbability W o (F.rankBridge j) (E j)) ≤
      partition W o D / partition W o (D.collar J) := by
  classical
  obtain ⟨hF, hTube⟩ := prod_rankEventProbability_le_of_fullInteraction W hW o F E hScalar hEvents
    (fun x hx => interactionWeight_eq_one_of_strictGaps W o F x (hGap x hx))
  refine hTube.trans (le_trans ?_
    (J.free_eventProbability_le_meanAcceptance W hW o D F hUpper hOrd hF hOut C hInc hClear))
  unfold eventProbability
  apply div_le_div_of_nonneg_right _ hF.le
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => weight_nonneg W o F x)
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSubset x (Finset.mem_filter.mp hx).2⟩

end

end SixVertexJams.RowBridge.CollarCut
