import SixVertexJams.CollarMiddleEventBound
import SixVertexJams.ArcticBlockLimit

namespace SixVertexJams.WindowLowerTail

open RowBridge

noncomputable section

set_option maxHeartbeats 1450000 in
/-- Transfer a free middle bridge bound to an actual top configuration block,
paying for atypical exteriors and for collars with small acceptance. -/
theorem probabilityOnConfigurations_le_collar_middle_bound {N m n : ℕ}
    (B : Resampling.Block N m n) (hTop : B.firstRank = 0) (J : CollarCut n)
    (W : Weights) (hW : W.admissible)
    {κ δ K : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hK : 0 ≤ K)
    (outerGood : Data m n N → Prop) (innerGood : J.Observation m N → Prop)
    (E : Array m J.middleLength N → Prop)
    (hMean : ∀ σ : Configuration N, let D := B.data (Configuration.pathCoordinatesEquiv N σ)
      outerGood D → κ ≤ RowBridge.partition W 0 D / RowBridge.partition W 0 (D.collar J))
    (hFree : ∀ σ : Configuration N, let D := B.data (Configuration.pathCoordinatesEquiv N σ)
      outerGood D → ∀ x : Array m n N, Allowed 0 D.free x → innerGood (J.observe x) →
        (@eventProbability _ _ _ W 0 (J.middleData x) E (Classical.decPred E)) ≤ K) :
    probabilityOnConfigurations W (fun σ : Configuration N =>
      innerGood (J.observe (B.extract (Configuration.pathCoordinatesEquiv N σ))) ∧
        E (J.extractMiddle (B.extract (Configuration.pathCoordinatesEquiv N σ)))) ≤
      probabilityOnConfigurations W (fun σ => ¬outerGood (B.data (Configuration.pathCoordinatesEquiv N σ))) +
        (δ / κ + K / δ) := by
  classical
  let key (σ : Configuration N) := B.configurationExterior σ
  let good (e : B.ExteriorPoint → Fin N) := ∃ σ : Configuration N, key σ = e ∧
    outerGood (B.data (Configuration.pathCoordinatesEquiv N σ))
  let F (x : Array m n N) := innerGood (J.observe x) ∧ E (J.extractMiddle x)
  let f (σ : Configuration N) := F (B.extract (Configuration.pathCoordinatesEquiv N σ))
  have hg (σ : Configuration N) : good (key σ) ↔ outerGood (B.data (Configuration.pathCoordinatesEquiv N σ)) := by
    refine ⟨?_, fun hx => ⟨σ, rfl, hx⟩⟩
    rintro ⟨τ, hτ, hg⟩
    change B.exterior (Configuration.pathCoordinatesEquiv N τ) =
      B.exterior (Configuration.pathCoordinatesEquiv N σ) at hτ
    rw [← B.data_eq_of_exterior hτ]
    exact hg
  have hConst : 0 ≤ δ / κ + K / δ := by positivity
  have hLocal (σ : Configuration N) (hGood : good (key σ)) :
      @Gibbs.probabilityOn _ (@Gibbs.fiber _ _ _ (Classical.decEq _) key (key σ))
        (Configuration.weight W) f (Classical.decPred f) ≤ δ / κ + K / δ := by
    let D := B.data (Configuration.pathCoordinatesEquiv N σ)
    have hG : outerGood D := (hg σ).mp hGood
    have hS : @Gibbs.fiber _ _ _ (Classical.decEq _) key (key σ) = B.configurationFiberFinset σ := by
      ext τ
      rw [@Gibbs.mem_fiber _ _ _ (Classical.decEq _) key (key σ) τ, B.mem_configurationFiberFinset]
    letI : DecidablePred F := Classical.decPred F
    rw [hS]
    change Gibbs.probabilityOn (B.configurationFiberFinset σ) (Configuration.weight W)
      (fun τ => F (B.extract (Configuration.pathCoordinatesEquiv N τ))) ≤ _
    rw [B.conditional_eq_rowBridge W σ F]
    have hUp : D.upper = Wall.absent n := by simp [D, Resampling.Block.data, hTop, Wall.absent]
    have hp : 0 < RowBridge.partition W 0 D := arcticBlock_partition_pos B W σ
    have hLe : RowBridge.partition W 0 D ≤ RowBridge.partition W 0 (D.collar J) := by
      unfold RowBridge.partition
      apply Finset.sum_le_sum
      intro x _
      rw [J.weight_eq_collar_mul_middle W 0 D hUp]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (J.middleWeight_le_one W hW 0 D x) (weight_nonneg W 0 (D.collar J) x)
    exact J.eventProbability_le_uniform_middle_bound W hW D hUp (hp.trans_le hLe) hκ hδ hK
      (hMean σ hG) innerGood E (hFree σ hG)
  have hResult := @Gibbs.probabilityOn_le_failure_add_of_fibers _ _ _ (Classical.decEq _) key good f
    (Classical.decPred good) (Classical.decPred f) (Configuration.weight W)
    (Configuration.weight_pos W) (Configuration.partition_pos N W) _ hConst hLocal
  unfold probabilityOnConfigurations
  have hFilter :
      @Finset.filter (Configuration N) (fun σ => ¬good (key σ))
        (fun σ => @instDecidableNot (good (key σ)) (Classical.decPred good (key σ))) Finset.univ =
      @Finset.filter (Configuration N) (fun σ => ¬outerGood (B.data (Configuration.pathCoordinatesEquiv N σ)))
        (Classical.decPred _) Finset.univ := by
    apply Finset.ext
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_congr (hg σ)
  unfold Gibbs.probabilityOn at hResult ⊢
  rwa [hFilter] at hResult

end

end SixVertexJams.WindowLowerTail
