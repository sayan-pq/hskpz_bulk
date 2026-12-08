import SixVertexJams.ArcticCollarHeightBoxes
import SixVertexJams.ArcticRoundedCollars

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe Brownian LineEnsemble RowBridge
open scoped Topology

noncomputable section

set_option maxHeartbeats 2200000 in
/-- The finite arctic Step 2 comparison with the remaining free-bridge
estimate stated on the actual middle interval and height scale. -/
theorem exists_eventually_arcticCollar_event_bound (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    {v a b : ℝ} (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v)) (hab : a < b)
    {m : ℕ} {d : ℕ → ℕ} (hd : ∀ i, 0 < d i)
    (B : ∀ i, Resampling.Block (N i + 1) m (d i)) (J : ∀ i, CollarCut (d i))
    (hTop : ∀ i, (B i).firstRank = 0) (hLower : ∀ i, (B i).lowerRank < (B i).firstRow)
    (hInner : ∀ i, 0 < (J i).middleLength)
    (ha : Tendsto (fun i => arcticGridTime P (N i) (u i) (B i).firstRow) atTop (𝓝 a))
    (hb : Tendsto (fun i => arcticGridTime P (N i) (u i) (B i).endRow) atTop (𝓝 b))
    (hGrid : ∀ᶠ i in atTop, ∀ t : Fin (d i + 1), (J i).left ≤ t → t ≤ (J i).right →
      (bridgeGrid (d i) t : ℝ) ∈ Icc (1 / 3) (2 / 3))
    (E : ℝ → ℝ → ℝ → Block m → Prop)
    (hFree : ∀ M > 0, ∀ ε > 0, ∃ ρ > 0, ∀ᶠ i in atTop,
      let l := arcticGridTime P (N i) (u i) ((B i).absRow (J i).left)
      let r := arcticGridTime P (N i) (u i) ((B i).absRow (J i).right)
      let A := arcticBlockIntercept P (N i) (u i) ((B i).absRow (J i).left)
      let Q := probeVerticalScale P (N i) (u i)
      let w := stepMean P.weights (u i)
      ∀ D : Data m (J i).middleLength (N i + 1), D.lower = Wall.absent _ → D.upper = Wall.absent _ →
        0 < RowBridge.partition P.weights 0 D →
        (∀ j : Fin (m + 1), |((D.start j).val - A) / Q| ≤ M ∧
          |((D.finish j).val - A - w * (J i).middleLength) / Q| ≤ M) →
        (@eventProbability _ _ _ P.weights 0 D (fun y => E ρ l r (rescaledArray 0 A w Q y))
          (Classical.decPred _)) ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ i in atTop,
      let l := arcticGridTime P (N i) (u i) ((B i).absRow (J i).left)
      let r := arcticGridTime P (N i) (u i) ((B i).absRow (J i).right)
      probabilityOnConfigurations P.weights (fun σ : Configuration (N i + 1) =>
        E ρ l r (extractBlock l r 0 m (arcticEnsemble P σ (u i)))) ≤ ε := by
  classical
  let T := max |a| |b| + 1
  have hT₀ : 0 ≤ T := by dsimp [T]; positivity
  have hTa : |a| < T := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hTb : |b| < T := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have huS : ∀ᶠ i in atTop, u i ∈ Icc (v / 2) (2 * v) := hU (Icc_mem_nhds (by linarith) (by linarith))
  have hRange : v / 2 ≤ 2 * v := by linarith only [hv]
  obtain ⟨M, hM, hMbox⟩ := exists_arcticHeightBox P (half_pos hv) hRange hT₀
    (show 0 < ε / 4 by positivity) (m + 1)
  obtain ⟨κ, hκ, hMean⟩ := exists_eventually_arcticCollar_normalizer P hN hu hv hU hab hd B J hTop M ha hb hGrid
  let δ := ε * κ / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let K := ε * δ / 8
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨ρ, hρ, hFreeρ⟩ := hFree M hM K hK
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hN.eventually hMbox, huS, hMean, hFreeρ, ha.abs.eventually_lt_const hTa, hb.abs.eventually_lt_const hTb]
    with i hi hSi hMean' hFree' hTa' hTb'
  dsimp only
  let l := arcticGridTime P (N i) (u i) ((B i).absRow (J i).left)
  let r := arcticGridTime P (N i) (u i) ((B i).absRow (J i).right)
  let bad (σ : Configuration (N i + 1)) := ∃ j : Fin (m + 2), ∃ t : ℝ, |t| ≤ T ∧
    M < |arcticEnsemble P σ (u i) j.val t|
  let outer := arcticCollarOuterBox P (B i) (u i) M
  let inner := arcticCollarInnerBox P (B i) (J i) (u i) M
  have hBox (σ : Configuration (N i + 1)) (hσ : ¬bad σ) :
      let X := Configuration.pathCoordinatesEquiv (N i + 1) σ
      outer ((B i).data X) ∧ inner ((J i).observe ((B i).extract X)) := by
    apply arcticCollar_boxes_of_height_bound P (B i) (J i) (hu i) (hTop i) (hLower i)
    · intro t
      apply abs_le.mpr
      have hMono := (strictMono_arcticGridTime P (N i) (hu i)).monotone
      have h₀ : (B i).firstRow ≤ (B i).absRow t := by unfold Resampling.Block.absRow; omega
      have h₁ : (B i).absRow t ≤ (B i).endRow := by
        unfold Resampling.Block.absRow Resampling.Block.endRow
        have := t.isLt
        omega
      exact ⟨(abs_le.mp hTa'.le).1.trans (hMono h₀), (hMono h₁).trans (abs_le.mp hTb'.le).2⟩
    · intro j t ht
      exact le_of_not_gt fun he => hσ ⟨j, t, ht, he⟩
  have hBound := probabilityOnConfigurations_arcticMiddle_le P (B i) (hTop i) (J i) (hInner i)
    (hu i) hκ hδ hK.le outer inner (E ρ l r) hMean' ?_
  · have hOb : probabilityOnConfigurations P.weights (fun σ : Configuration (N i + 1) =>
        ¬outer ((B i).data (Configuration.pathCoordinatesEquiv (N i + 1) σ))) ≤
        probabilityOnConfigurations P.weights bad :=
      probabilityOnConfigurations_mono P.weights (fun σ h => not_not.mp (fun hn => h (hBox σ hn).1))
    have hIb : probabilityOnConfigurations P.weights (fun σ : Configuration (N i + 1) =>
        ¬inner ((J i).observe ((B i).extract (Configuration.pathCoordinatesEquiv (N i + 1) σ)))) ≤
        probabilityOnConfigurations P.weights bad :=
      probabilityOnConfigurations_mono P.weights (fun σ h => not_not.mp (fun hn => h (hBox σ hn).2))
    have hP : probabilityOnConfigurations P.weights bad < ε / 4 := hi (u i) hSi
    have hδκ : δ / κ = ε / 8 := by dsimp only [δ]; field_simp
    have hKδ : K / δ = ε / 8 := by dsimp only [K]; field_simp
    rw [hδκ, hKδ] at hBound
    linarith only [hBound, hOb, hIb, hP, hε]
  · intro σ
    dsimp only
    intro hOut x hx hIn
    let D := (B i).data (Configuration.pathCoordinatesEquiv (N i + 1) σ)
    have hPos : 0 < RowBridge.partition P.weights 0 ((J i).middleData x) :=
      partition_pos_iff_feasible.mpr ⟨(J i).extractMiddle x, (J i).extractMiddle_allowed (D := D) hx rfl⟩
    exact hFree' ((J i).middleData x) rfl rfl hPos
      (arcticCollarInnerBox_middleData P (B i) (J i) (u i) M x hIn)

end

end SixVertexJams.WindowLowerTail
