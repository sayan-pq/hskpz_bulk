module

public import HalfSpaceKPZ.Polymer.LineEnsemblePitmanRecord
public import HalfSpaceKPZ.Polymer.LineEnsemblePitmanTransformedGapCut

/-! # Early clock criteria in the transformed gaps -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- A first sweep can chain strict raw records or early transformed
gap extrema, with a common upper bound on the following jump clock. -/
theorem rightmostLineEnsembleGeodesic_tropicalSweep_clock_le_of_gap_chain
    (f : ℕ → C(ℝ,ℝ)) (base k p : ℕ) (hp : p ≤ k)
    {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t)
    (X : ℕ → ℝ) (hX : Monotone X) (hStart : s ≤ X 0)
    (hEvidence : ∀ j < p,
      let g := lineEnsembleTropicalPitmanSequence f a
        (lineEnsembleTropicalSweepOrder (base+(k-j)) j)
      let r := base+(k-(j+1))
      let d := g (r+1)-g r
      let q := lineEnsembleTropicalPitmanPair g r a
      let D := q (r+1)-q r
      pitmanRunningMaximum d a (X j) < pitmanRunningMaximum d a (X (j+1)) ∨
        ∃ u ∈ Ico (X j) (X (j+1)), pitmanRunningMaximum D (X (j+1)) t < D u) :
    rightmostLineEnsembleGeodesic
      (lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalSweepOrder (base+(k-p)) p))
      base k hst ⟨p,by omega⟩ ≤ X p := by
  induction p with
  | zero =>
    exact ((isGreatest_rightmostLineEnsembleGeodesic _ base k hst).1.1.2.1).trans_le hStart
  | succ p ih =>
    have hpk : p < k := by omega
    let g := lineEnsembleTropicalPitmanSequence f a
      (lineEnsembleTropicalSweepOrder (base+(k-p)) p)
    let i : Fin k := ⟨p,hpk⟩
    have hPrev : rightmostLineEnsembleGeodesic g base k hst i.castSucc.castSucc ≤ X p :=
      ih hpk.le (fun j hj ↦ hEvidence j (hj.trans (Nat.lt_succ_self _)))
    have hNext : rightmostLineEnsembleGeodesic g base k hst i.succ.succ ≤ t := by
      let p := rightmostLineEnsembleGeodesic g base k hst
      have hp := (isGreatest_rightmostLineEnsembleGeodesic g base k hst).1
      exact (hp.1.1 (Fin.le_last i.succ.succ)).trans_eq hp.1.2.2
    have hGate : rightmostLineEnsembleGeodesic
        (lineEnsembleTropicalPitmanPair g (base+(k-i.succ.val)) a)
        base k hst i.castSucc.succ < X (p+1) := by
      rcases hEvidence p (Nat.lt_succ_self _) with h | h
      · exact rightmostLineEnsembleGeodesic_tropicalPitmanPair_clock_lt_of_record
          g base k i has hst hPrev (hX (Nat.le_succ _)) h
      · obtain ⟨u, hu, h⟩ := h
        apply rightmostLineEnsembleGeodesic_tropicalPitmanPair_clock_lt_of_transformed_gap
          g base k i has hst hu.2 (hPrev.trans hu.1) hNext
        dsimp only
        intro v hv
        let q := lineEnsembleTropicalPitmanPair g (base+(k-i.succ.val)) a
        let D := q (base+(k-i.succ.val)+1)-q (base+(k-i.succ.val))
        have hMax := (exists_pitmanRunningMaximum_eq D (hv.1.trans hv.2)).2 v hv
        change pitmanRunningMaximum D (X (p+1)) t < D u at h
        have hD := hMax.trans_lt h
        change q (base+(k-i.succ.val)+1) v-q (base+(k-i.succ.val)) v <
          q (base+(k-i.succ.val)+1) u-q (base+(k-i.succ.val)) u at hD
        change q (base+(k-i.succ.val)) u-q (base+(k-i.succ.val)+1) u <
          q (base+(k-i.succ.val)) v-q (base+(k-i.succ.val)+1) v
        linarith only [hD]
    have hBase : base+(k-(p+1))+1 = base+(k-p) := by omega
    rw [lineEnsembleTropicalSweepOrder,hBase,lineEnsembleTropicalPitmanSequence_append]
    exact hGate.le

/-- Later sweeps can only advance a clock that has already been controlled
by a first-sweep chain. -/
theorem rightmostLineEnsembleGeodesic_tropicalMelon_clock_le_of_gap_chain
    (f : ℕ → C(ℝ,ℝ)) (base k p : ℕ) (hp : p ≤ k)
    {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t)
    (X : ℕ → ℝ) (hX : Monotone X) (hStart : s ≤ X 0)
    (hEvidence : ∀ j < p,
      let g := lineEnsembleTropicalPitmanSequence f a
        (lineEnsembleTropicalSweepOrder (base+(k-j)) j)
      let r := base+(k-(j+1))
      let d := g (r+1)-g r
      let q := lineEnsembleTropicalPitmanPair g r a
      let D := q (r+1)-q r
      pitmanRunningMaximum d a (X j) < pitmanRunningMaximum d a (X (j+1)) ∨
        ∃ u ∈ Ico (X j) (X (j+1)), pitmanRunningMaximum D (X (j+1)) t < D u) :
    rightmostLineEnsembleGeodesic (lineEnsembleTropicalMelon f base k a)
      base k hst ⟨p,by omega⟩ ≤ X p := by
  let early := lineEnsembleTropicalSweepOrder (base+(k-p)) p
  have hClock := rightmostLineEnsembleGeodesic_tropicalSweep_clock_le_of_gap_chain
    f base k p hp has hst X hX hStart hEvidence
  rcases k with _|k
  · have hP : p = 0 := by omega
    subst p
    exact hClock
  · let late := lineEnsembleTropicalSweepOrder base (k+1-p) ++
      lineEnsembleTropicalMelonOrder (base+1) k
    have hSplit := lineEnsembleTropicalSweepOrder_split base p (k+1-p)
    rw [Nat.add_sub_of_le hp] at hSplit
    have hOrder : lineEnsembleTropicalMelonOrder base (k+1) = early ++ late := by
      rw [lineEnsembleTropicalMelonOrder,hSplit,List.append_assoc]
    have hLate : ∀ q ∈ late, base ≤ q ∧ q < base+(k+1) := by
      intro q hq
      apply mem_lineEnsembleTropicalMelonOrder
      rw [hOrder]
      exact List.mem_append_right _ hq
    change rightmostLineEnsembleGeodesic
      (lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalMelonOrder base (k+1)))
      base (k+1) hst _ ≤ X p
    rw [hOrder,lineEnsembleTropicalPitmanSequence_append]
    exact ((rightmostLineEnsembleGeodesic_tropicalPitmanSequence_le
      (lineEnsembleTropicalPitmanSequence f a early) base (k+1) late hLate has hst) _).trans hClock

theorem lineEnsembleTropicalPitmanSequence_off_above
    (f : ℕ → C(ℝ,ℝ)) (a : ℝ) (order : List ℕ) (r : ℕ)
    (hr : ∀ b ∈ order, r < b) : lineEnsembleTropicalPitmanSequence f a order r = f r := by
  induction order generalizing f with
  | nil => rfl
  | cons b order ih =>
    change lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanPair f b a) a order r = _
    rw [ih _ (fun j hj ↦ hr j (List.mem_cons_of_mem _ hj))]
    have h := hr b List.mem_cons_self
    exact lineEnsembleTropicalPitmanPair_off f a (by omega) (by omega)

end HalfSpaceKPZ.Polymer
