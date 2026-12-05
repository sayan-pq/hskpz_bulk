module

public import HalfSpaceKPZ.Probability.BrownianBridgeWindowDeviations
public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgeKernel

/-! # Short-window ordering reduces to one-sided coordinate excursions -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- The pinned bridges are strictly ordered throughout the window. -/
@[expose] def brownianReferenceDriversOrdered (m : ℕ) (σ : ℝ) (T : ℝ≥0) (x y : Fin (m+1) → ℝ) :
    Set (BrownianBridgeFamily (m+1)) :=
  {p | ∀ i j : Fin (m+1), i < j → ∀ u ≤ T,
    scaledBrownianBridgePath σ T (x j) (y j) (p j) u <
      scaledBrownianBridgePath σ T (x i) (y i) (p i) u}

theorem measurableSet_brownianReferenceDriversOrdered (m : ℕ) (σ : ℝ) (T : ℝ≥0)
    (x y : Fin (m+1) → ℝ) : MeasurableSet (brownianReferenceDriversOrdered m σ T x y) := by
  let B (p : BrownianBridgeFamily (m+1)) (i : Fin (m+1)) :=
    scaledBrownianBridgePath σ T (x i) (y i) (p i)
  have mB : Measurable B := Measurable.of_eval fun i ↦
    ((measurable_brownianBridgePath _ _ _).const_smul σ).comp (measurable_pi_apply i)
  let A := brownianBridgeBandEvent (n := m+1) T
    (Fin.elim0 : BrownianBridgeFamily 0) (Fin.elim0 : BrownianBridgeFamily 0)
  have mA : MeasurableSet A := measurableSet_brownianBridgeBandEvent T _ _
  have hEq : brownianReferenceDriversOrdered m σ T x y = B ⁻¹' A := by
    ext p
    simp [brownianReferenceDriversOrdered,A,brownianBridgeBandEvent,B]
  rw [hEq]
  exact mA.preimage mB

/-- Lower excursions of the nonbottom coordinates and upper excursions of every
coordinate suffice to control failed order. The driver laws may depend on the
window and may already have been conditioned on a bottom dip. -/
theorem tendsto_brownianReferenceDriversOrdered_one {m : ℕ} {σ : ℝ} {T : ℕ → ℝ≥0}
    {x y : ℕ → Fin (m+1) → ℝ} {z : Fin (m+1) → ℝ} (hz : StrictAnti z)
    (P : ℕ → Measure (BrownianBridgeFamily (m+1))) [∀ n, IsProbabilityMeasure (P n)]
    (hDip : ∀ i < Fin.last m, ∀ r < z i, Tendsto (fun n ↦ P n ((fun p ↦ p i) ⁻¹'
      brownianBridgeDip σ (T n) (x n i) (y n i) r)) atTop (𝓝 0))
    (hRise : ∀ i, ∀ r > z i, Tendsto (fun n ↦ P n ((fun p ↦ p i) ⁻¹'
      brownianBridgeRise σ (T n) (x n i) (y n i) r)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P n (brownianReferenceDriversOrdered m σ (T n) (x n) (y n))) atTop (𝓝 1) := by
  classical
  let I := {q : Fin (m+1) × Fin (m+1) // q.1 < q.2}
  have hLevels (q : I) : ∃ a b, z q.val.2 < a ∧ a < b ∧ b < z q.val.1 := by
    obtain ⟨a,ha,hb⟩ := exists_between (hz q.property)
    obtain ⟨b,hb₁,hb₂⟩ := exists_between hb
    exact ⟨a,b,ha,hb₁,hb₂⟩
  choose a b ha hab hb using hLevels
  let C (n : ℕ) (q : I) := ((fun p : BrownianBridgeFamily (m+1) ↦ p q.val.1) ⁻¹'
      brownianBridgeDip σ (T n) (x n q.val.1) (y n q.val.1) (b q)) ∪
    ((fun p : BrownianBridgeFamily (m+1) ↦ p q.val.2) ⁻¹'
      brownianBridgeRise σ (T n) (x n q.val.2) (y n q.val.2) (a q))
  let O (n : ℕ) := brownianReferenceDriversOrdered m σ (T n) (x n) (y n)
  have hSub (n : ℕ) : (O n)ᶜ ⊆ ⋃ q : I, C n q := by
    intro p hp
    have hn : ¬ (∀ i j : Fin (m+1), i < j → ∀ u ≤ T n,
      scaledBrownianBridgePath σ (T n) (x n j) (y n j) (p j) u <
        scaledBrownianBridgePath σ (T n) (x n i) (y n i) (p i) u) := hp
    push Not at hn
    obtain ⟨i,j,hij,u,hu,hf⟩ := hn
    let q : I := ⟨(i,j),hij⟩
    apply mem_iUnion.mpr
    refine ⟨q,?_⟩
    by_cases hd : scaledBrownianBridgePath σ (T n) (x n i) (y n i) (p i) u < b q
    · exact Or.inl ⟨u,hu,hd⟩
    · exact Or.inr ⟨u,hu,(hab q).trans_le ((le_of_not_gt hd).trans hf)⟩
  have hC (q : I) : Tendsto (fun n ↦ P n (C n q)) atTop (𝓝 0) := by
    have hFirst := hDip q.val.1 (q.property.trans_le (Fin.le_last q.val.2)) _ (hb q)
    have hSecond := hRise q.val.2 _ (ha q)
    have hSum := hFirst.add hSecond
    simp only [add_zero] at hSum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun _ ↦ measure_union_le _ _)
  have hSum : Tendsto (fun n ↦ ∑ q : I, P n (C n q)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun q _ ↦ hC q))
  have hComp : Tendsto (fun n ↦ P n (O n)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall fun _ ↦ zero_le)
    exact Eventually.of_forall fun n ↦ (measure_mono (hSub n)).trans (by
      simpa only [tsum_fintype] using measure_iUnion_le (μ := P n) (C n))
  have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hComp
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h
  refine h.congr fun n ↦ ?_
  change 1-P n (O n)ᶜ = P n (O n)
  rw [← measure_univ (μ := P n), ← measure_compl
    ((measurableSet_brownianReferenceDriversOrdered m σ (T n) (x n) (y n)).compl :
      MeasurableSet (O n)ᶜ) (measure_ne_top (P n) _), compl_compl]

end HalfSpaceKPZ
