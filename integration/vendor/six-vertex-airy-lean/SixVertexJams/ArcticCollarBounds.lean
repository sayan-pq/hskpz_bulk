import SixVertexJams.CollarConfigurationBound
import SixVertexJams.ArcticTightnessFromBounds

namespace SixVertexJams.WindowLowerTail

open Set Spectral Probe Brownian LineEnsemble RowBridge

noncomputable section

/-- The smaller rectangular block picked out by the two inner collar rows. -/
def arcticMiddleBlock {N m n : ℕ} (B : Resampling.Block N m n) (J : CollarCut n) :
    Resampling.Block N m J.middleLength where
  firstRank := B.firstRank
  firstRow := B.absRow J.left
  allPresent := by
    have h := B.allPresent
    show B.firstRank + m < B.firstRow + J.left.val
    omega
  lastRow_le := by
    have h := B.lastRow_le
    have ht := J.right.isLt
    have hJ : J.left.val ≤ J.right.val := J.ordered
    unfold CollarCut.middleLength Resampling.Block.absRow
    omega

@[simp] theorem arcticMiddleBlock_firstRank {N m n : ℕ} (B : Resampling.Block N m n) (J : CollarCut n) :
    (arcticMiddleBlock B J).firstRank = B.firstRank := rfl

@[simp] theorem arcticMiddleBlock_firstRow {N m n : ℕ} (B : Resampling.Block N m n) (J : CollarCut n) :
    (arcticMiddleBlock B J).firstRow = B.absRow J.left := rfl

@[simp] theorem arcticMiddleBlock_endRow {N m n : ℕ} (B : Resampling.Block N m n) (J : CollarCut n) :
    (arcticMiddleBlock B J).endRow = B.absRow J.right := by
  have h := Nat.add_sub_of_le (show J.left.val ≤ J.right.val from J.ordered)
  change B.firstRow + J.left.val + J.middleLength = B.firstRow + J.right.val
  rw [Nat.add_assoc, CollarCut.middleLength, h]

@[simp] theorem arcticMiddleBlock_absRow {N m n : ℕ} (B : Resampling.Block N m n) (J : CollarCut n)
    (t : Fin (J.middleLength + 1)) :
    (arcticMiddleBlock B J).absRow t = B.absRow (J.middleRow t) := by
  change B.firstRow + J.left.val + t.val = B.firstRow + (J.left.val + t.val)
  exact Nat.add_assoc _ _ _

theorem arcticMiddleBlock_extract_eq {N m n : ℕ} (B : Resampling.Block N m n) (J : CollarCut n)
    (X : PathCoordinates N) :
    (arcticMiddleBlock B J).extract X = J.extractMiddle (B.extract X) := by
  funext p
  rcases p with ⟨j, t⟩
  have hC {r r' k k' : ℕ} (hr : r = r') (hk : k = k')
      (p : r ≤ N) (p' : r' ≤ N) (q : k < r) (q' : k' < r') :
      Resampling.coordinate X p q = Resampling.coordinate X p' q' := by
    subst r'
    subst k'
    rfl
  exact hC (arcticMiddleBlock_absRow B J t) rfl _ _ _ _

/-- The finite collar bound applies to events of the actual continuous
middle curve segment, in the same normalized coordinates as the enclosure. -/
theorem probabilityOnConfigurations_arcticMiddle_le {n m d : ℕ}
    (P : Parameters) (B : Resampling.Block (n + 1) m d) (hTop : B.firstRank = 0)
    (J : CollarCut d) (hLen : 0 < J.middleLength) {u : ℝ} (hu : 0 < u)
    {κ δ K : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hK : 0 ≤ K)
    (outerGood : Data m d (n + 1) → Prop) (innerGood : J.Observation m (n + 1) → Prop)
    (E : Block m → Prop)
    (hMean : ∀ σ : Configuration (n + 1), let D := B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)
      outerGood D → κ ≤ RowBridge.partition P.weights 0 D / RowBridge.partition P.weights 0 (D.collar J))
    (hFree : ∀ σ : Configuration (n + 1), let D := B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)
      outerGood D → ∀ x : Array m d (n + 1), Allowed 0 D.free x → innerGood (J.observe x) →
        (@eventProbability _ _ _ P.weights 0 (J.middleData x)
          (fun y => E (rescaledArray 0 (arcticBlockIntercept P n u (B.absRow J.left)) (stepMean P.weights u)
            (probeVerticalScale P n u) y)) (Classical.decPred _)) ≤ K) :
    probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
      E (extractBlock (arcticGridTime P n u (B.absRow J.left)) (arcticGridTime P n u (B.absRow J.right))
          0 m (arcticEnsemble P σ u))) ≤
      probabilityOnConfigurations P.weights (fun σ => ¬outerGood (B.data (Configuration.pathCoordinatesEquiv (n + 1) σ))) +
        probabilityOnConfigurations P.weights (fun σ => ¬innerGood (J.observe
          (B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ)))) + δ / κ + K / δ := by
  classical
  let E' (y : Array m J.middleLength (n + 1)) := E (rescaledArray 0
    (arcticBlockIntercept P n u (B.absRow J.left)) (stepMean P.weights u) (probeVerticalScale P n u) y)
  let bad (σ : Configuration (n + 1)) := ¬innerGood (J.observe (B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ)))
  let goodEvent (σ : Configuration (n + 1)) := innerGood (J.observe
    (B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ))) ∧
    E' (J.extractMiddle (B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ)))
  have hCompare (σ : Configuration (n + 1)) :
      E (extractBlock (arcticGridTime P n u (B.absRow J.left)) (arcticGridTime P n u (B.absRow J.right))
        0 m (arcticEnsemble P σ u)) → goodEvent σ ∨ bad σ := by
    intro hE
    by_cases hG : innerGood (J.observe (B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ)))
    · left
      refine ⟨hG, ?_⟩
      have h := arcticRescaledArray_eq_extractBlock (arcticMiddleBlock B J) P σ hu hLen
      rw [arcticMiddleBlock_extract_eq, arcticMiddleBlock_firstRow, arcticMiddleBlock_endRow,
        arcticMiddleBlock_firstRank, hTop] at h
      change E _ 
      exact h ▸ hE
    · exact Or.inr hG
  have hTransfer := probabilityOnConfigurations_le_collar_middle_bound B hTop J P.weights P.weights_admissible
    hκ hδ hK outerGood innerGood E' hMean hFree
  have hP := (probabilityOnConfigurations_mono P.weights hCompare).trans
    (probabilityOnConfigurations_or_le P.weights goodEvent bad)
  change probabilityOnConfigurations P.weights goodEvent ≤ _ at hTransfer
  dsimp only [bad] at hP
  linarith only [hP, hTransfer]

end

end SixVertexJams.WindowLowerTail
