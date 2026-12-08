import SixVertexJams.FreeBridgeCoalescence
import SixVertexJams.ClosedBrownianFreeBridge

namespace SixVertexJams.RowBridge

open Set Filter MeasureTheory Probe Brownian LineEnsemble
open scoped Topology

noncomputable section

/-- The free lattice bridge limit in Lemma 6.3, including colliding
limiting endpoints and arbitrary placement in the column interval. -/
theorem tendsto_rescaledFreeBridgeLaw_closed {m : ℕ}
    (W : Weights) (hW : W.admissible) {S : Set ℝ} (hS : IsCompact S) (hSpos : S ⊆ Ioi 0)
    (n B : ℕ → ℕ) (D : ∀ i, Data m (n i) (B i)) (o : ℕ → ℤ) (a lam R : ℕ → ℝ)
    (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hD : ∀ i, 0 < partition W (o i) (D i))
    (hLam : ∀ i, 0 < lam i) (hLamS : ∀ᶠ i in atTop, lam i ∈ S) (hR : ∀ i, 0 < R i)
    (hRT : Tendsto R atTop atTop)
    {x y : descendingChamber m}
    (hStart : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).start j) : ℝ) - a i) / R i) atTop (𝓝 (x.val j)))
    (hFinish : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).finish j) : ℝ) - a i - stepMean W (lam i) * (n i : ℝ)) / R i)
        atTop (𝓝 (y.val j)))
    (hScale : Tendsto (fun i => probeBlockScale W (lam i) (n i) / R i) atTop (𝓝 1))
    (hDrift : Tendsto (fun i => stepMean W (lam i) / R i) atTop (𝓝 0))
    (hLower : ∀ i, (D i).lower = Wall.absent (n i))
    (hUpper : ∀ i, (D i).upper = Wall.absent (n i)) :
    Tendsto (fun i => rescaledBridgeLaw W (o i) (D i) (hD i) (a i) (stepMean W (lam i)) (R i))
      atTop (𝓝 (freeClosedBrownianBlockLaw x y)) := by
  let e (i : ℕ) := 1 / (i + 1 : ℝ)
  have he (i : ℕ) : 0 < e i := by dsimp [e]; positivity
  have heT : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLow (z : Fin (m + 1) → ℝ) : Tendsto (fun i => freeBridgeLower z (e i)) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (tendsto_const_nhds (x := z j)).sub (heT.const_mul ((j.val : ℝ) + 1))
    simpa only [freeBridgeLower, mul_zero, sub_zero] using h
  have hHigh (z : Fin (m + 1) → ℝ) : Tendsto (fun i => freeBridgeRaise z (e i)) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (tendsto_const_nhds (x := z j)).add (heT.const_mul ((m : ℝ) + 1 - j.val))
    simpa only [freeBridgeRaise, mul_zero, add_zero] using h
  apply tendsto_rescaledFreeBridgeLaw_of_endpoint_approximation_padded W hW hS hSpos n B D o a lam R
    hn hN hD hLam hLamS hR hRT x.property y.property hStart hFinish hScale hDrift hLower hUpper e he
  · exact tendsto_freeBrownianBlockLaw_of_ordered_endpoints _ _
      (fun i => strictAnti_freeBridgeLower x.property (he i)) (fun i => strictAnti_freeBridgeLower y.property (he i))
      (hLow x.val) (hLow y.val)
  · exact tendsto_freeBrownianBlockLaw_of_ordered_endpoints _ _
      (fun i => strictAnti_freeBridgeRaise x.property (he i)) (fun i => strictAnti_freeBridgeRaise y.property (he i))
      (hHigh x.val) (hHigh y.val)

theorem positive_probeBlockScale (W : Weights) {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n) :
    0 < probeBlockScale W u n := by
  unfold probeBlockScale
  exact mul_pos (Real.sqrt_pos.2 (rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hu))
    (Real.sqrt_pos.2 (by exact_mod_cast hn))

/-- The variance-normalized specialization, with tilts confined to a
compact positive set as in the paper. -/
theorem tendsto_diffusiveFreeBridgeLaw_closed {m : ℕ}
    (W : Weights) (hW : W.admissible) {S : Set ℝ} (hS : IsCompact S) (hSpos : S ⊆ Ioi 0)
    (n B : ℕ → ℕ) (D : ∀ i, Data m (n i) (B i)) (o : ℕ → ℤ) (a lam : ℕ → ℝ)
    (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hD : ∀ i, 0 < partition W (o i) (D i))
    (hLam : ∀ i, 0 < lam i) (hLamS : ∀ᶠ i in atTop, lam i ∈ S)
    {x y : descendingChamber m}
    (hStart : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).start j) : ℝ) - a i) / probeBlockScale W (lam i) (n i))
      atTop (𝓝 (x.val j)))
    (hFinish : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).finish j) : ℝ) - a i - stepMean W (lam i) * (n i : ℝ)) /
        probeBlockScale W (lam i) (n i)) atTop (𝓝 (y.val j)))
    (hLower : ∀ i, (D i).lower = Wall.absent (n i))
    (hUpper : ∀ i, (D i).upper = Wall.absent (n i)) :
    Tendsto (fun i => rescaledBridgeLaw W (o i) (D i) (hD i) (a i) (stepMean W (lam i))
      (probeBlockScale W (lam i) (n i))) atTop (𝓝 (freeClosedBrownianBlockLaw x y)) := by
  let R (i : ℕ) := probeBlockScale W (lam i) (n i)
  have hR (i : ℕ) : 0 < R i := positive_probeBlockScale W (hLam i) (hn i)
  have hRtop := tendsto_probeScale_atTop W hS hSpos lam n hLamS hN
  have hScale : Tendsto (fun i => R i / R i) atTop (𝓝 1) := by
    convert tendsto_const_nhds using 1
    funext i
    exact div_self (hR i).ne'
  have hC : ContinuousOn (stepMean W) S := fun u hu =>
    (hasDerivAt_stepMean W (hSpos hu)).continuousAt.continuousWithinAt
  have hSn : S.Nonempty := by obtain ⟨i, hi⟩ := hLamS.exists; exact ⟨lam i, hi⟩
  obtain ⟨u, hu, hMax⟩ := hS.exists_isMaxOn hSn (hC.abs)
  let C := |stepMean W u|
  have hB : ∀ᶠ i in atTop, |stepMean W (lam i) / R i| ≤ C / R i := by
    filter_upwards [hLamS] with i hi
    rw [abs_div, abs_of_pos (hR i)]
    exact div_le_div_of_nonneg_right (hMax hi) (hR i).le
  have hDrift : Tendsto (fun i => stepMean W (lam i) / R i) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq, sub_zero]
    have h : Tendsto (fun i => C / R i) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp hRtop).const_mul C
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hB h
  exact tendsto_rescaledFreeBridgeLaw_closed W hW hS hSpos n B D o a lam R hn hN hD hLam hLamS hR hRtop
    hStart hFinish hScale hDrift hLower hUpper

end

end SixVertexJams.RowBridge
