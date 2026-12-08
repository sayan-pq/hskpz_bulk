import SixVertexJams.FreeLatticeBridgeLimit
import SixVertexJams.BridgeWindowBounds

namespace SixVertexJams.RowBridge

open Set Filter MeasureTheory Probe Brownian LineEnsemble
open scoped Topology ENNReal

noncomputable section

set_option maxHeartbeats 2800000 in
/-- The small-gap assertion of Lemma 6.3. The bound is uniform over all
finite free bridge data with endpoints in a fixed rescaled box. -/
theorem exists_uniform_diffusiveFreeBridge_smallGap {m : ℕ}
    (W : Weights) (hW : W.admissible) {S : Set ℝ} (hS : IsCompact S) (hSpos : S ⊆ Ioi 0)
    {J : Set UnitTime} (hJ : IsCompact J) (hJin : J ⊆ Ioo unitTimeZero unitTimeOne)
    (M : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ (_hn : 0 < n) (lam : ℝ), lam ∈ S →
      ∀ (B : ℕ) (o : ℤ) (a : ℝ) (D : Data m n B) (hD : 0 < partition W o D),
        D.lower = Wall.absent n → D.upper = Wall.absent n →
        (∀ j : Fin (m + 1),
          |((column o (D.start j) : ℝ) - a) / probeBlockScale W lam n| ≤ M ∧
          |((column o (D.finish j) : ℝ) - a - stepMean W lam * (n : ℝ)) /
            probeBlockScale W lam n| ≤ M) →
        (rescaledBridgeLaw W o D hD a (stepMean W lam) (probeBlockScale W lam n) : Measure (Block m))
          (blockSmallGap J δ) ≤ ε := by
  classical
  by_contra! hBad
  let η (i : ℕ) := 1 / (i + 1 : ℝ)
  have hPick (i : ℕ) : ∃ n ≥ i, 0 < n ∧ ∃ lam ∈ S,
      ∃ (B : ℕ) (o : ℤ) (a : ℝ) (D : Data m n B), ∃ hD : 0 < partition W o D,
        D.lower = Wall.absent n ∧ D.upper = Wall.absent n ∧
        (∀ j : Fin (m + 1),
          |((column o (D.start j) : ℝ) - a) / probeBlockScale W lam n| ≤ M ∧
          |((column o (D.finish j) : ℝ) - a - stepMean W lam * (n : ℝ)) /
            probeBlockScale W lam n| ≤ M) ∧
        ε < (rescaledBridgeLaw W o D hD a (stepMean W lam) (probeBlockScale W lam n) : Measure (Block m))
          (blockSmallGap J (η i)) := by
    have hNo := not_eventually.mp (hBad (η i) (by dsimp [η]; positivity))
    obtain ⟨n, hn, hA⟩ := frequently_atTop.mp hNo i
    push_neg at hA
    exact ⟨n, hn, hA⟩
  choose n hn hPos lam hLam B o a D hD hRest using hPick
  have hN : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  let R (i : ℕ) := probeBlockScale W (lam i) (n i)
  have hR (i : ℕ) : 0 < R i := positive_probeBlockScale W (hSpos (hLam i)) (hPos i)
  let x (i : ℕ) (j : Fin (m + 1)) := ((column (o i) ((D i).start j) : ℝ) - a i) / R i
  let y (i : ℕ) (j : Fin (m + 1)) :=
    ((column (o i) ((D i).finish j) : ℝ) - a i - stepMean W (lam i) * (n i : ℝ)) / R i
  let K := {z : Fin (m + 1) → ℝ | ∀ j, z j ∈ Icc (-M) M}
  have hK : IsCompact K := isCompact_pi_infinite fun _ => isCompact_Icc
  have hK' (i : ℕ) : (x i, y i) ∈ K ×ˢ K :=
    ⟨fun j => abs_le.mp ((hRest i).2.2.1 j).1, fun j => abs_le.mp ((hRest i).2.2.1 j).2⟩
  obtain ⟨z, _, f, hf, hF⟩ := (hK.prod hK).tendsto_subseq hK'
  have hfTop : Tendsto f atTop atTop := hf.tendsto_atTop
  have hX (j : Fin (m + 1)) : Tendsto (fun i => x (f i) j) atTop (𝓝 (z.1 j)) :=
    ((continuous_apply j).comp continuous_fst).continuousAt.tendsto.comp hF
  have hY (j : Fin (m + 1)) : Tendsto (fun i => y (f i) j) atTop (𝓝 (z.2 j)) :=
    ((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp hF
  have hStart : Antitone z.1 := by
    intro j k hjk
    apply le_of_tendsto_of_tendsto' (hX k) (hX j)
    intro i
    have hOrd : (D (f i)).start k ≤ (D (f i)).start j := by
      obtain ⟨g, hg⟩ := partition_pos_iff_feasible.mp (hD (f i))
      have h (i' : Fin (m + 1)) : g (i', 0) = (D (f i)).start i' := hg (.start i')
      rw [← h k, ← h j]
      have hG : Antitone (fun q : Fin (m + 1) => g (q, 0)) :=
        Fin.antitone_iff_succ_le.mpr fun q => (show g (q.succ, 0) < g (q.castSucc, 0) from hg (.order q 0)).le
      exact hG hjk
    apply div_le_div_of_nonneg_right _ (hR (f i)).le
    unfold column
    push_cast
    exact sub_le_sub_right (add_le_add_left (by exact_mod_cast hOrd : (((D (f i)).start k).val : ℝ) ≤
      ((D (f i)).start j).val) _) _
  have hFinish : Antitone z.2 := by
    intro j k hjk
    apply le_of_tendsto_of_tendsto' (hY k) (hY j)
    intro i
    have hOrd : (D (f i)).finish k ≤ (D (f i)).finish j := by
      obtain ⟨g, hg⟩ := partition_pos_iff_feasible.mp (hD (f i))
      let t := Fin.last (n (f i))
      have h (i' : Fin (m + 1)) : g (i', t) = (D (f i)).finish i' := hg (.finish i')
      rw [← h k, ← h j]
      have hG : Antitone (fun q : Fin (m + 1) => g (q, t)) :=
        Fin.antitone_iff_succ_le.mpr fun q => (show g (q.succ, t) < g (q.castSucc, t) from hg (.order q t)).le
      exact hG hjk
    apply div_le_div_of_nonneg_right _ (hR (f i)).le
    unfold column
    push_cast
    exact sub_le_sub_right (sub_le_sub_right (add_le_add_left (by exact_mod_cast hOrd :
      (((D (f i)).finish k).val : ℝ) ≤ ((D (f i)).finish j).val) _) _) _
  let X : descendingChamber m := ⟨z.1, hStart⟩
  let Y : descendingChamber m := ⟨z.2, hFinish⟩
  have hμ := tendsto_diffusiveFreeBridgeLaw_closed W hW hS hSpos (n ∘ f) (B ∘ f)
    (fun i => D (f i)) (o ∘ f) (a ∘ f) (lam ∘ f) (fun i => hPos (f i)) (hN.comp hfTop)
    (fun i => hD (f i)) (fun i => hSpos (hLam (f i))) (Eventually.of_forall fun i => hLam (f i))
    (x := X) (y := Y) hX hY (fun i => (hRest (f i)).1) (fun i => (hRest (f i)).2.1)
  have hStrict : ∀ᵐ L ∂(freeClosedBrownianBlockLaw X Y : Measure (Block m)),
      ∀ (i : Fin m) (t : UnitTime), t ∈ J → L i.succ t < L i.castSucc t :=
    (ae_freeClosedBrownianBlockLaw_interiorOrder X Y).mono fun L hL i t ht =>
      hL t (hJin ht).1 (hJin ht).2 (Fin.castSucc_lt_succ (i := i))
  obtain ⟨δ, hδ, hBound⟩ := eventually_blockSmallGap_le_of_weak hJ hμ hStrict ε hε
  have hη : Tendsto (η ∘ f) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hfTop
  obtain ⟨i, hi, hηi⟩ := (hBound.and (hη.eventually_lt_const hδ)).exists
  have hSub : blockSmallGap (m := m) J (η (f i)) ⊆ blockSmallGap J δ := by
    rintro L ⟨j, t, ht, hg⟩
    exact ⟨j, t, ht, hg.trans hηi.le⟩
  exact (not_lt_of_ge ((measure_mono hSub).trans hi)) (hRest (f i)).2.2.2

end

end SixVertexJams.RowBridge
