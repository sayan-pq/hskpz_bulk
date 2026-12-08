import SixVertexJams.FreeBridgePadding
import SixVertexJams.LatticeCoalescingSandwich

namespace SixVertexJams.RowBridge

open Set Filter MeasureTheory Probe LineEnsemble
open scoped Topology

noncomputable section

set_option maxHeartbeats 1500000 in
/-- Endpoint approximation for free bridges in an arbitrarily placed
finite column interval. The law is preserved exactly by padding. -/
theorem tendsto_rescaledFreeBridgeLaw_of_endpoint_approximation_padded {m : ℕ}
    (W : Weights) (hW : W.admissible) {S : Set ℝ} (hS : IsCompact S) (hSpos : S ⊆ Ioi 0)
    (n B : ℕ → ℕ) (D : ∀ i, Data m (n i) (B i)) (o : ℕ → ℤ) (a lam R : ℕ → ℝ)
    (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hD : ∀ i, 0 < partition W (o i) (D i))
    (hLam : ∀ i, 0 < lam i) (hLamS : ∀ᶠ i in atTop, lam i ∈ S) (hR : ∀ i, 0 < R i)
    (hRT : Tendsto R atTop atTop)
    {x y : Fin (m + 1) → ℝ} (hx : Antitone x) (hy : Antitone y)
    (hStart : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).start j) : ℝ) - a i) / R i) atTop (𝓝 (x j)))
    (hFinish : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).finish j) : ℝ) - a i - stepMean W (lam i) * (n i : ℝ)) / R i)
        atTop (𝓝 (y j)))
    (hScale : Tendsto (fun i => probeBlockScale W (lam i) (n i) / R i) atTop (𝓝 1))
    (hDrift : Tendsto (fun i => stepMean W (lam i) / R i) atTop (𝓝 0))
    (hLower : ∀ i, (D i).lower = Wall.absent (n i))
    (hUpper : ∀ i, (D i).upper = Wall.absent (n i))
    (e : ℕ → ℝ) (he : ∀ k, 0 < e k) {μ : ProbabilityMeasure (Block m)}
    (hLo : Tendsto (fun k => freeBrownianBlockLaw (freeBridgeLower x (e k)) (freeBridgeLower y (e k))
      (strictAnti_freeBridgeLower hx (he k)) (strictAnti_freeBridgeLower hy (he k))) atTop (𝓝 μ))
    (hHi : Tendsto (fun k => freeBrownianBlockLaw (freeBridgeRaise x (e k)) (freeBridgeRaise y (e k))
      (strictAnti_freeBridgeRaise hx (he k)) (strictAnti_freeBridgeRaise hy (he k))) atTop (𝓝 μ)) :
    Tendsto (fun i => rescaledBridgeLaw W (o i) (D i) (hD i) (a i) (stepMean W (lam i)) (R i))
      atTop (𝓝 μ) := by
  let k (i : ℕ) := ⌈R i ^ 2⌉₊
  let B' (i : ℕ) := B i + 2 * k i
  let D' (i : ℕ) : Data m (n i) (B' i) := padFreeData (k i) (D i)
  let o' (i : ℕ) : ℤ := o i - k i
  have hD' (i : ℕ) : 0 < partition W (o' i) (D' i) := by
    change 0 < partition W (o i - k i) (padFreeData (k i) (D i))
    rw [partition_padFreeData W _ _ (hLower i) (hUpper i)]
    exact hD i
  have hCapacity (C : ℝ) (_hC : 0 < C) :
      ∀ᶠ i in atTop, ∀ j : Fin (m + 1),
        C * R i ≤ ((D' i).start j).val ∧ ((D' i).finish j).val + C * R i < B' i := by
    filter_upwards [hRT.eventually_ge_atTop C] with i hi
    intro j
    have hPad : C * R i ≤ (k i : ℝ) := by
      calc
        _ ≤ R i * R i := mul_le_mul_of_nonneg_right hi (hR i).le
        _ = R i ^ 2 := (pow_two _).symm
        _ ≤ _ := Nat.le_ceil _
    simp only [D', padFreeData, padSite, B', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hStart₀ : (0 : ℝ) ≤ ((D i).start j).val := Nat.cast_nonneg _
    have hFinishB : (((D i).finish j).val : ℝ) < B i := by exact_mod_cast (D i).finish j |>.isLt
    exact ⟨by linarith only [hPad, hStart₀], by linarith only [hPad, hFinishB]⟩
  have hStart' (j : Fin (m + 1)) : Tendsto (fun i => ((column (o' i) ((D' i).start j) : ℝ) - a i) / R i)
      atTop (𝓝 (x j)) := by simpa only [o', D', padFreeData, column_padSite] using hStart j
  have hFinish' (j : Fin (m + 1)) : Tendsto
      (fun i => ((column (o' i) ((D' i).finish j) : ℝ) - a i - stepMean W (lam i) * (n i : ℝ)) / R i)
      atTop (𝓝 (y j)) := by simpa only [o', D', padFreeData, column_padSite] using hFinish j
  have h := tendsto_rescaledFreeBridgeLaw_of_endpoint_approximation W hW hS hSpos n B' D' o' a lam R
    hn hN hD' hLam hLamS hR hRT hx hy hStart' hFinish' hScale hDrift (fun _ => rfl) (fun _ => rfl)
    hCapacity e he hLo hHi
  exact h.congr fun i => rescaledBridgeLaw_padFreeData W (o i) (D i) (hLower i) (hUpper i) (k i)
    (hD i) (hD' i) (a i) (stepMean W (lam i)) (R i)

end

end SixVertexJams.RowBridge
