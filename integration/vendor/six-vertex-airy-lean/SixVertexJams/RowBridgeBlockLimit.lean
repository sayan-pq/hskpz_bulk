import AHPortCompat
import SixVertexJams.RowBridgeScalarLimit
import SixVertexJams.RowBridgeInteractionLimit
import SixVertexJams.FiniteProductWeak

namespace SixVertexJams.RowBridge

open Set Filter MeasureTheory Brownian Probe LineEnsemble
open scoped Topology ENNReal

noncomputable section

theorem rescaledDrawLaw_eq_finProbabilityProduct {m n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data m n B) (h : ∀ j, 0 < partition W o (D.rankBridge j)) (a v R : ℝ) :
    rescaledDrawLaw W o D h a v R =
      finProbabilityProduct (fun j => rescaledScalarBridgeLaw W o (D.rankBridge j) (h j) a v R) := by
  apply Subtype.ext
  let μ (j : Fin (m + 1)) := probabilityMeasure W o (D.rankBridge j) (h j)
  let G := rescaledArray (m := m) (n := n) (B := B) o a v R
  let F (_j : Fin (m + 1)) : Array 0 n B → UnitPath := rescaledColumnPath a v R ∘ scalarColumns o
  let e := rankPathEquiv m n B
  have hG : Measurable G := measurable_of_countable _
  have he : Measurable e.symm := measurable_of_countable _
  have hF (j : Fin (m + 1)) : Measurable (F j) := measurable_of_countable _
  have hComp : G ∘ e.symm = fun x j => F j (x j) := by
    funext x j
    have h' := congrFun (e.apply_symm_apply x) j
    change F j ((e (e.symm x)) j) = F j (x j)
    rw [h']
  letI (j : Fin (m + 1)) : IsProbabilityMeasure ((μ j).map (F j)) :=
    Measure.isProbabilityMeasure_map (hF j).aemeasurable
  change ((Measure.pi μ).map e.symm).map G = Measure.pi fun j => (μ j).map (F j)
  rw [Measure.map_map hG he, hComp, Measure.pi_map_pi (fun j => (hF j).aemeasurable)]

set_option maxHeartbeats 1100000 in
theorem tendsto_rescaledDrawLaw {m : ℕ} (W : Weights) {S : Set ℝ}
    (hS : IsCompact S) (hSpos : S ⊆ Ioi 0)
    (n B : ℕ → ℕ) (D : ∀ i, Data m (n i) (B i)) (o : ℕ → ℤ) (a lam R : ℕ → ℝ)
    (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hEnd : ∀ i j, (D i).start j ≤ (D i).finish j)
    (hRank : ∀ i j, 0 < partition W (o i) ((D i).rankBridge j))
    (hLam : ∀ i, 0 < lam i) (hLamS : ∀ᶠ i in atTop, lam i ∈ S) (hR : ∀ i, 0 < R i)
    {diffusion a₀ b₀ : ℝ} (hd : 0 < diffusion) (hab : a₀ < b₀) (k : ℕ) (L : Ensemble)
    (hStart : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).start j) : ℝ) - a i) / R i) atTop (𝓝 (L (k + j) a₀)))
    (hFinish : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).finish j) : ℝ) - a i - stepMean W (lam i) * (n i : ℝ)) / R i)
        atTop (𝓝 (L (k + j) b₀)))
    (hScale : Tendsto (fun i => probeBlockScale W (lam i) (n i) / R i) atTop
      (𝓝 (Real.sqrt (diffusion * (b₀ - a₀))))) :
    Tendsto (fun i => rescaledDrawLaw W (o i) (D i) (hRank i) (a i) (stepMean W (lam i)) (R i)) atTop
      (𝓝 (blockBridgeLaw diffusion a₀ b₀ k m L)) := by
  let c := Real.sqrt (diffusion * (b₀ - a₀))
  have hc : 0 < c := Real.sqrt_pos.2 (mul_pos hd (sub_pos.2 hab))
  let μs (i : ℕ) (j : Fin (m + 1)) :=
    rescaledScalarBridgeLaw W (o i) ((D i).rankBridge j) (hRank i j) (a i) (stepMean W (lam i)) (R i)
  let μ (j : Fin (m + 1)) : ProbabilityMeasure UnitPath :=
    ⟨affineUnitBridgeMeasure c (L (k + j) a₀) (L (k + j) b₀), inferInstance⟩
  have hμ (j : Fin (m + 1)) : Tendsto (fun i => μs i j) atTop (𝓝 (μ j)) :=
    tendsto_rescaledScalarBridgeLaw W hS hSpos n B (fun i => (D i).rankBridge j)
      o a lam R hn hN (fun i => hEnd i j) (fun i => hRank i j) hLam hLamS hR hc
      (hStart j) (hFinish j) hScale
  have hl := tendsto_finProbabilityProduct μs μ hμ
  have he : finProbabilityProduct μ = blockBridgeLaw diffusion a₀ b₀ k m L := by
    apply Subtype.ext
    exact (blockBridgeMeasure_eq_pi diffusion a₀ b₀ k m L).symm
  rw [he] at hl
  exact hl.congr (fun i => (rescaledDrawLaw_eq_finProbabilityProduct W (o i) (D i) (hRank i)
    (a i) (stepMean W (lam i)) (R i)).symm)

set_option maxHeartbeats 2000000 in
/-- The genuine interpolated Gibbs bridge converges to the Brownian
avoidance kernel when its deterministic boundary data converge to a strictly
ordered block and the common normalization has the claimed diffusion. -/
theorem tendsto_rescaledBridgeLaw {m : ℕ} (W : Weights) (hW : W.admissible) {S : Set ℝ}
    (hS : IsCompact S) (hSpos : S ⊆ Ioi 0)
    (n B : ℕ → ℕ) (D : ∀ i, Data m (n i) (B i)) (o : ℕ → ℤ) (a lam R : ℕ → ℝ)
    (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hEnd : ∀ i j, (D i).start j ≤ (D i).finish j)
    (hD : ∀ i, 0 < partition W (o i) (D i))
    (hLam : ∀ i, 0 < lam i) (hLamS : ∀ᶠ i in atTop, lam i ∈ S) (hR : ∀ i, 0 < R i)
    {diffusion a₀ b₀ : ℝ} (hd : 0 < diffusion) (hab : a₀ < b₀) (k : ℕ) (L : Ensemble)
    (hL : StrictlyOrdered L)
    (hStart : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).start j) : ℝ) - a i) / R i) atTop (𝓝 (L (k + j) a₀)))
    (hFinish : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).finish j) : ℝ) - a i - stepMean W (lam i) * (n i : ℝ)) / R i)
        atTop (𝓝 (L (k + j) b₀)))
    (hScale : Tendsto (fun i => probeBlockScale W (lam i) (n i) / R i) atTop
      (𝓝 (Real.sqrt (diffusion * (b₀ - a₀)))))
    (hDrift : Tendsto (fun i => stepMean W (lam i) / R i) atTop (𝓝 0))
    (hNoUpper : k = 0 → ∀ i, (D i).upper = Wall.absent (n i))
    (hLowerActive : ∀ i t, (D i).lower.orderActive t = true)
    (hUpperActive : 0 < k → ∀ i t, (D i).upper.orderActive t = true)
    (hLower : ∀ ε > 0, ∀ᶠ i in atTop, ∀ t : Fin (n i + 1),
      |rescaleColumn (a i) (stepMean W (lam i)) (R i) t ((D i).lower.height t) -
        lowerWallPath a₀ b₀ k m L (bridgeGrid (n i) t)| ≤ ε)
    (hUpper : ∀ ε > 0, ∀ᶠ i in atTop, 0 < k → ∀ t : Fin (n i + 1),
      |rescaleColumn (a i) (stepMean W (lam i)) (R i) t ((D i).upper.height t) -
        upperWallPath a₀ b₀ k L (bridgeGrid (n i) t)| ≤ ε) :
    Tendsto (fun i => rescaledBridgeLaw W (o i) (D i) (hD i) (a i) (stepMean W (lam i)) (R i))
      atTop (𝓝 (avoidanceBlockLaw hd hab k m L hL)) := by
  let v (i : ℕ) := stepMean W (lam i)
  let hRank (i : ℕ) (j : Fin (m + 1)) : 0 < partition W (o i) ((D i).rankBridge j) :=
    partition_withoutWalls_pos W (o i) ((D i).rankBridge j) (hn i) (hEnd i j)
  let μs (i : ℕ) := rescaledDrawLaw W (o i) (D i) (hRank i) (a i) (v i) (R i)
  let F (i : ℕ) := rescaledArray (m := m) (n := n i) (B := B i) (o i) (a i) (v i) (R i)
  let V (i : ℕ) := range (F i)
  let w (i : ℕ) := rescaledInteraction W (o i) (D i) (a i) (v i) (R i)
  have hFree : Tendsto μs atTop (𝓝 (blockBridgeLaw diffusion a₀ b₀ k m L)) :=
    tendsto_rescaledDrawLaw W hS hSpos n B D o a lam R hn hN hEnd hRank hLam hLamS hR hd hab k L
      hStart hFinish hScale
  have hYes (g : Block m) (hA : AcceptsBlock a₀ b₀ k m L g)
      (stage : ℕ → ℕ) (z : ℕ → Block m) (hStage : Tendsto stage atTop atTop)
      (hz : Tendsto z atTop (𝓝 g)) (hZ : ∀ i, z i ∈ V (stage i)) :
      ∀ᶠ i in atTop, w (stage i) (z i) = 1 := by
    choose x hx using hZ
    have hx' : Tendsto (fun i => F (stage i) (x i)) atTop (𝓝 g) := hz.congr fun i => (hx i).symm
    have he := eventually_interactionWeight_one_of_acceptsBlock W (o ∘ stage) (fun i => D (stage i)) x
      (a ∘ stage) (v ∘ stage) (R ∘ stage) (fun i => hn (stage i)) (hN.comp hStage)
      (fun i => hR (stage i)) (hDrift.comp hStage) a₀ b₀ k L g hA hx'
      (fun hk i => hNoUpper hk (stage i))
      (fun ε hε => hStage.eventually (hLower ε hε)) (fun ε hε => hStage.eventually (hUpper ε hε))
    filter_upwards [he] with i hi
    rw [← hx i, show F (stage i) (x i) = rescaledArray (o (stage i)) (a (stage i)) (v (stage i)) (R (stage i)) (x i) from rfl]
    unfold w
    rw [rescaledInteraction_rescaledArray W (o (stage i)) (D (stage i)) _ _ (hn (stage i)) (hR (stage i)).ne']
    exact hi ▸ ENNReal.ofReal_one
  have hNo (g : Block m) (hC : g ∈ CrossingBlock a₀ b₀ k m L)
      (stage : ℕ → ℕ) (z : ℕ → Block m) (hStage : Tendsto stage atTop atTop)
      (hz : Tendsto z atTop (𝓝 g)) (hZ : ∀ i, z i ∈ V (stage i)) :
      ∀ᶠ i in atTop, w (stage i) (z i) = 0 := by
    choose x hx using hZ
    have hx' : Tendsto (fun i => F (stage i) (x i)) atTop (𝓝 g) := hz.congr fun i => (hx i).symm
    have he := eventually_interactionWeight_zero_of_crossingBlock W (o ∘ stage) (fun i => D (stage i)) x
      (a ∘ stage) (v ∘ stage) (R ∘ stage) (fun i => hn (stage i)) (hN.comp hStage)
      (fun i => hR (stage i)) a₀ b₀ k L g hC hx'
      (fun i t => hLowerActive (stage i) t) (fun hk i t => hUpperActive hk (stage i) t)
      (fun ε hε => hStage.eventually (hLower ε hε)) (fun ε hε => hStage.eventually (hUpper ε hε))
    filter_upwards [he] with i hi
    rw [← hx i, show F (stage i) (x i) = rescaledArray (o (stage i)) (a (stage i)) (v (stage i)) (R (stage i)) (x i) from rfl]
    unfold w
    rw [rescaledInteraction_rescaledArray W (o (stage i)) (D (stage i)) _ _ (hn (stage i)) (hR (stage i)).ne']
    exact hi ▸ ENNReal.ofReal_zero
  obtain ⟨ρs, hρ, hLim⟩ := tendsto_weighted_blockDraws hd hab k m L hL μs hFree V w
    (fun i => ae_rescaledDrawLaw_mem_range W (o i) (D i) (hRank i) (a i) (v i) (R i))
    (fun i => rescaledInteraction_le_one W hW (o i) (D i) (a i) (v i) (R i)) hYes hNo
  apply hLim.congr
  intro i
  apply finiteMeasure_normalize_of_proportional_probability (ρs i) _
    (ENNReal.ofReal ((∏ j, partition W (o i) ((D i).rankBridge j)) / partition W (o i) (D i)))
  rw [hρ i]
  exact rescaledBridgeLaw_eq_weighted_drawLaw W (o i) (D i) (hD i) (hRank i) (a i) (v i) (hn i) (hR i).ne'

end

end SixVertexJams.RowBridge
