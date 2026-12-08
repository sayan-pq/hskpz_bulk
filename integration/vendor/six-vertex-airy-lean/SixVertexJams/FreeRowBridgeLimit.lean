import SixVertexJams.FreeBrownianBlockLaw
import SixVertexJams.RowBridgeBlockLimit

/-!
# Free lattice bridges with separated endpoints
-/

namespace SixVertexJams.RowBridge

open Set Filter MeasureTheory Brownian Probe LineEnsemble Dyson
open scoped Topology ENNReal

noncomputable section

private def chordEnsemble {m : ℕ} (x y : Fin (m + 1) → ℝ) : Ensemble :=
  fun i => if hi : i < m + 1 then
    ⟨fun t => x ⟨i, hi⟩ + (y ⟨i, hi⟩ - x ⟨i, hi⟩) * t, by fun_prop⟩
  else 0

private theorem chordEnsemble_endpoints {m : ℕ} (x y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    chordEnsemble x y i 0 = x i ∧ chordEnsemble x y i 1 = y i := by
  simp [chordEnsemble, i.isLt]

private theorem blockBridgeLaw_chordEnsemble_eq {m : ℕ} (x y : Fin (m + 1) → ℝ) :
    (blockBridgeLaw 1 0 1 0 m (chordEnsemble x y) : Measure (Block m)) =
      independentUnitBridges x y := by
  change blockBridgeMeasure 1 0 1 0 m (chordEnsemble x y) = _
  rw [blockBridgeMeasure_eq_pi, independentUnitBridges]
  congr 1
  funext i
  simp only [zero_add, chordEnsemble_endpoints x y i |>.1, chordEnsemble_endpoints x y i |>.2,
    sub_zero, mul_one, Real.sqrt_one]
  unfold affineUnitBridgeMeasure brownianUnitBridgeFromTo
  congr 1
  funext f
  simp [add_comm]

set_option maxHeartbeats 2400000 in
/-- A free lattice bridge with separated limiting endpoints converges to
the actual normalized Brownian nonintersection law, without walls. -/
theorem tendsto_rescaledFreeBridgeLaw {m : ℕ} (W : Weights) (hW : W.admissible) {S : Set ℝ}
    (hS : IsCompact S) (hSpos : S ⊆ Ioi 0)
    (n B : ℕ → ℕ) (D : ∀ i, Data m (n i) (B i)) (o : ℕ → ℤ) (a lam R : ℕ → ℝ)
    (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hEnd : ∀ i j, (D i).start j ≤ (D i).finish j)
    (hD : ∀ i, 0 < partition W (o i) (D i))
    (hLam : ∀ i, 0 < lam i) (hLamS : ∀ᶠ i in atTop, lam i ∈ S) (hR : ∀ i, 0 < R i)
    {x y : Fin (m + 1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (hStart : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).start j) : ℝ) - a i) / R i) atTop (𝓝 (x j)))
    (hFinish : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).finish j) : ℝ) - a i - stepMean W (lam i) * (n i : ℝ)) / R i)
        atTop (𝓝 (y j)))
    (hScale : Tendsto (fun i => probeBlockScale W (lam i) (n i) / R i) atTop (𝓝 1))
    (hDrift : Tendsto (fun i => stepMean W (lam i) / R i) atTop (𝓝 0))
    (hLower : ∀ i, (D i).lower = Wall.absent (n i))
    (hUpper : ∀ i, (D i).upper = Wall.absent (n i)) :
    Tendsto (fun i => rescaledBridgeLaw W (o i) (D i) (hD i) (a i) (stepMean W (lam i)) (R i))
      atTop (𝓝 (freeBrownianBlockLaw x y hx hy)) := by
  let v (i : ℕ) := stepMean W (lam i)
  let hRank (i : ℕ) (j : Fin (m + 1)) : 0 < partition W (o i) ((D i).rankBridge j) :=
    partition_withoutWalls_pos W (o i) ((D i).rankBridge j) (hn i) (hEnd i j)
  let μs (i : ℕ) := rescaledDrawLaw W (o i) (D i) (hRank i) (a i) (v i) (R i)
  let μ : ProbabilityMeasure (Block m) := ⟨independentUnitBridges x y, inferInstance⟩
  let F (i : ℕ) := rescaledArray (m := m) (n := n i) (B := B i) (o i) (a i) (v i) (R i)
  let V (i : ℕ) := range (F i)
  let w (i : ℕ) := rescaledInteraction W (o i) (D i) (a i) (v i) (R i)
  have hμ : blockBridgeLaw 1 0 1 0 m (chordEnsemble x y) = μ :=
    Subtype.ext (blockBridgeLaw_chordEnsemble_eq x y)
  have hFree : Tendsto μs atTop (𝓝 μ) := by
    rw [← hμ]
    apply tendsto_rescaledDrawLaw W hS hSpos n B D o a lam R hn hN hEnd hRank hLam hLamS hR
      zero_lt_one zero_lt_one 0 (chordEnsemble x y)
    · intro j
      rw [zero_add, (chordEnsemble_endpoints x y j).1]
      exact hStart j
    · intro j
      rw [zero_add, (chordEnsemble_endpoints x y j).2]
      exact hFinish j
    · simpa only [sub_zero, mul_one, Real.sqrt_one] using hScale
  let A := freeBlockOrdered m
  let C := freeBlockCrossing m
  have hA : IsOpen A := isOpen_freeBlockOrdered m
  have hC : IsOpen C := isOpen_freeBlockCrossing m
  have hFull : (μ : Measure (Block m)) (A ∪ C) = 1 := by
    apply (prob_compl_eq_zero_iff (hA.union hC).measurableSet).mp
    exact mem_ae_iff.mp (ae_freeBlockOrdered_or_crossing hx hy)
  have hCover : (μ : Measure (Block m)).real A + (μ : Measure (Block m)).real C = 1 := by
    rw [← measureReal_union (disjoint_freeBlockOrdered_crossing m) hC.measurableSet]
    change ((μ : Measure (Block m)) (A ∪ C)).toReal = 1
    rw [hFull, ENNReal.toReal_one]
  have hPos : 0 < (μ : Measure (Block m)) A := independentUnitBridges_freeBlockOrdered_pos hx hy
  have hPosR : 0 < (μ : Measure (Block m)).real A :=
    ENNReal.toReal_pos hPos.ne' (measure_ne_top _ _)
  have hYes (g : Block m) (hg : g ∈ A)
      (stage : ℕ → ℕ) (z : ℕ → Block m) (hStage : Tendsto stage atTop atTop)
      (hz : Tendsto z atTop (𝓝 g)) (hZ : ∀ i, z i ∈ V (stage i)) :
      ∀ᶠ i in atTop, w (stage i) (z i) = 1 := by
    choose z' hZ' using hZ
    have hz' : Tendsto (fun i => F (stage i) (z' i)) atTop (𝓝 g) :=
      hz.congr fun i => (hZ' i).symm
    have he := eventually_interactionWeight_one_of_ordered_free W (o ∘ stage) (fun i => D (stage i)) z'
      (a ∘ stage) (v ∘ stage) (R ∘ stage) (fun i => hn (stage i)) (hN.comp hStage)
      (fun i => hR (stage i)) (hDrift.comp hStage) g (mem_freeBlockOrdered.mp hg) hz'
      (fun i => hLower (stage i)) (fun i => hUpper (stage i))
    filter_upwards [he] with i hi
    rw [← hZ' i, show F (stage i) (z' i) =
      rescaledArray (o (stage i)) (a (stage i)) (v (stage i)) (R (stage i)) (z' i) from rfl]
    unfold w
    rw [rescaledInteraction_rescaledArray W (o (stage i)) (D (stage i)) _ _ (hn (stage i)) (hR (stage i)).ne']
    exact hi ▸ ENNReal.ofReal_one
  have hNo (g : Block m) (hg : g ∈ C)
      (stage : ℕ → ℕ) (z : ℕ → Block m) (hStage : Tendsto stage atTop atTop)
      (hz : Tendsto z atTop (𝓝 g)) (hZ : ∀ i, z i ∈ V (stage i)) :
      ∀ᶠ i in atTop, w (stage i) (z i) = 0 := by
    obtain ⟨j, t, hCross⟩ := hg
    choose z' hZ' using hZ
    have hz' : Tendsto (fun i => F (stage i) (z' i)) atTop (𝓝 g) :=
      hz.congr fun i => (hZ' i).symm
    have he := eventually_interactionWeight_zero_of_internalCrossing W (o ∘ stage)
      (fun i => D (stage i)) z' (a ∘ stage) (v ∘ stage) (R ∘ stage)
      (fun i => hn (stage i)) (hN.comp hStage) (fun i => hR (stage i)) g j t hCross hz'
    filter_upwards [he] with i hi
    rw [← hZ' i, show F (stage i) (z' i) =
      rescaledArray (o (stage i)) (a (stage i)) (v (stage i)) (R (stage i)) (z' i) from rfl]
    unfold w
    rw [rescaledInteraction_rescaledArray W (o (stage i)) (D (stage i)) _ _ (hn (stage i)) (hR (stage i)).ne']
    exact hi ▸ ENNReal.ofReal_zero
  obtain ⟨ρs, hρ, hLim⟩ := tendsto_weighted_draws_of_local_exact_weights hFree A C hA hC hCover hPosR V w
    (fun i => ae_rescaledDrawLaw_mem_range W (o i) (D i) (hRank i) (a i) (v i) (R i))
    (fun i => rescaledInteraction_le_one W hW (o i) (D i) (a i) (v i) (R i))
    (fun g hg => eventually_exact_weight_of_sequential V w 1 g (hYes g hg))
    (fun g hg => eventually_exact_weight_of_sequential V w 0 g (hNo g hg))
  let ρ : FiniteMeasure (Block m) := ⟨(μ : Measure (Block m)).restrict A, inferInstance⟩
  have hρ0 : ρ ≠ 0 := by
    intro h
    have he := congrArg (fun f : FiniteMeasure (Block m) => (f : Measure (Block m)) univ) h
    change ((μ : Measure (Block m)).restrict A) univ = 0 at he
    rw [Measure.restrict_apply_univ] at he
    exact hPos.ne' he
  have hNorm : Tendsto (fun i => (ρs i).normalize) atTop (𝓝 (freeBrownianBlockLaw x y hx hy)) :=
    FiniteMeasure.tendsto_normalize_of_tendsto hLim hρ0
  apply hNorm.congr
  intro i
  apply finiteMeasure_normalize_of_proportional_probability (ρs i) _
    (ENNReal.ofReal ((∏ j, partition W (o i) ((D i).rankBridge j)) / partition W (o i) (D i)))
  rw [hρ i]
  exact rescaledBridgeLaw_eq_weighted_drawLaw W (o i) (D i) (hD i) (hRank i) (a i) (v i) (hn i) (hR i).ne'

end

end SixVertexJams.RowBridge
