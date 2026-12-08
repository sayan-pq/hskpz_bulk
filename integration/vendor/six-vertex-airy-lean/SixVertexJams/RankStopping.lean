import SixVertexJams.ArcticEnsembleScaling

namespace SixVertexJams.WindowLowerTail

noncomputable section

/-- Endpoints of a scalar block on the specified rank and containing row `s`. -/
structure RankInterval (N j s : ℕ) where
  left : ℕ
  right : ℕ
  rank_lt_left : j < left
  left_lt : left < s
  right_lt : s < right
  right_le : right ≤ N

namespace RankInterval

def length {N j s : ℕ} (I : RankInterval N j s) : ℕ := I.right - I.left

def block {N j s : ℕ} (I : RankInterval N j s) : Resampling.Block N 0 I.length where
  firstRank := j
  firstRow := I.left
  allPresent := by simpa using I.rank_lt_left
  lastRow_le := by
    have := I.left_lt
    have := I.right_lt
    simpa [length, Nat.add_sub_of_le (by omega : I.left ≤ I.right)] using I.right_le

theorem endRow_eq {N j s : ℕ} (I : RankInterval N j s) : I.block.endRow = I.right := by
  have := I.left_lt
  have := I.right_lt
  exact Nat.add_sub_of_le (by omega : I.left ≤ I.right)

theorem length_pos {N j s : ℕ} (I : RankInterval N j s) : 0 < I.length := by
  have := I.left_lt
  have := I.right_lt
  unfold length
  omega

def middle {N j s : ℕ} (I : RankInterval N j s) : Fin (I.length + 1) :=
  ⟨s - I.left, by
    have := I.left_lt
    have := I.right_lt
    unfold length
    omega⟩

/-- Exterior equality fixes every inspected row after a successful inward scan. -/
theorem rankPosition_eq_of_exterior {N j s : ℕ} (I : RankInterval N j s) {σ τ : Configuration N}
    (h : I.block.configurationExterior σ = I.block.configurationExterior τ)
    {r : ℕ} (hout : r ≤ I.left ∨ I.right ≤ r) :
    rankPosition σ j r = rankPosition τ j r := by
  by_cases hr : j < r ∧ r ≤ N
  · rw [rankPosition, dif_pos hr, rankPosition, dif_pos hr]
    have h' := I.block.coordinate_eq_of_exterior h hr.2 hr.1 (by
      simp only [Resampling.Block.Inside, endRow_eq]
      change ¬ (I.block.firstRank ≤ j ∧ j ≤ I.block.lastRank ∧ I.left < r ∧ r < I.right)
      omega)
    rw [h']
  · simp [rankPosition, hr]

theorem scalarColumns_extract {N j s : ℕ} (I : RankInterval N j s) (σ : Configuration N)
    (t : Fin (I.length + 1)) :
    RowBridge.scalarColumns 0 (I.block.extract (Configuration.pathCoordinatesEquiv N σ)) t + 1 =
      rankPosition σ j (I.left + t.val) := by
  have hr : j < I.left + t.val ∧ I.left + t.val ≤ N :=
    ⟨by have := I.rank_lt_left; omega, I.block.absRow_le t⟩
  rw [rankPosition, dif_pos hr]
  simp only [RowBridge.scalarColumns, RowBridge.column, zero_add]
  rfl

theorem scalarColumns_middle {N j s : ℕ} (I : RankInterval N j s) (σ : Configuration N) :
    RowBridge.scalarColumns 0 (I.block.extract (Configuration.pathCoordinatesEquiv N σ)) I.middle + 1 =
      rankPosition σ j s := by
  rw [I.scalarColumns_extract, show I.left + I.middle.val = s from
    Nat.add_sub_of_le I.left_lt.le]

theorem data_partition_pos {N j s : ℕ} (I : RankInterval N j s) (W : Weights) (σ : Configuration N) :
    0 < RowBridge.partition W 0 (I.block.data (Configuration.pathCoordinatesEquiv N σ)) := by
  let P := Configuration.pathCoordinatesEquiv N σ
  apply RowBridge.partition_pos_iff_feasible.mpr
  refine ⟨I.block.extract P, (I.block.compatible_iff_allowed P _).mp ?_⟩
  exact I.block.extract_compatible rfl

end RankInterval

/-- Left and right witness windows for the specified rank. -/
structure RankWitnessWindows (N j s : ℕ) where
  left : Finset ℕ
  right : Finset ℕ
  left_rows : ∀ r ∈ left, j < r ∧ r < s
  right_rows : ∀ r ∈ right, s < r ∧ r ≤ N

namespace RankWitnessWindows

/-- The test uses the same affine witness line in the two windows. -/
def witness {N : ℕ} (j : ℕ) (a v : ℝ) (σ : Configuration N) (r : ℕ) : Prop :=
  a + v * r ≤ (rankPosition σ j r : ℝ)

local instance {N : ℕ} (j : ℕ) (a v : ℝ) (σ : Configuration N) : DecidablePred (witness j a v σ) :=
  Classical.decPred _

def scan {N j s : ℕ} (H : RankWitnessWindows N j s) (a v : ℝ) (σ : Configuration N) :
    Option (RankInterval N j s) :=
  (Gibbs.inwardScan H.left H.right (witness j a v σ)).bind fun d =>
    if h : (j < d.1 ∧ d.1 < s) ∧ (s < d.2 ∧ d.2 ≤ N) then
      some ⟨d.1, d.2, h.1.1, h.1.2, h.2.1, h.2.2⟩
    else none

theorem scan_eq_some_iff {N j s : ℕ} (H : RankWitnessWindows N j s) (a v : ℝ) (σ : Configuration N)
    (I : RankInterval N j s) :
    H.scan a v σ = some I ↔ Gibbs.inwardScan H.left H.right (witness j a v σ) = some (I.left, I.right) := by
  constructor
  · intro h
    cases hs : Gibbs.inwardScan H.left H.right (witness j a v σ) with
    | none => simp [scan, hs] at h
    | some d =>
      simp only [scan, hs, Option.bind_some] at h
      split at h
      · have hI := Option.some.inj h
        exact congrArg (fun J : RankInterval N j s => some (J.left, J.right)) hI
      · cases h
  · intro h
    have hh : (j < I.left ∧ I.left < s) ∧ (s < I.right ∧ I.right ≤ N) :=
      ⟨⟨I.rank_lt_left, I.left_lt⟩, ⟨I.right_lt, I.right_le⟩⟩
    simp only [scan, h, Option.bind_some, dif_pos hh]

theorem scan_eq_none_iff {N j s : ℕ} (H : RankWitnessWindows N j s) (a v : ℝ) (σ : Configuration N) :
    H.scan a v σ = none ↔
      (∀ r ∈ H.left, ¬witness j a v σ r) ∨ (∀ r ∈ H.right, ¬witness j a v σ r) := by
  rw [← Gibbs.inwardScan_eq_none_iff]
  cases h : Gibbs.inwardScan H.left H.right (witness j a v σ) with
  | none => simp [scan, h]
  | some d =>
    obtain ⟨hl, hr⟩ := Gibbs.inwardScan_hits _ _ h
    have hh := And.intro (H.left_rows d.1 hl.1) (H.right_rows d.2 hr.1)
    simp [scan, h, hh]

theorem scan_hits {N j s : ℕ} (H : RankWitnessWindows N j s) {a v : ℝ} {σ : Configuration N}
    {I : RankInterval N j s} (h : H.scan a v σ = some I) :
    (I.left ∈ H.left ∧ witness j a v σ I.left) ∧
      (I.right ∈ H.right ∧ witness j a v σ I.right) :=
  Gibbs.inwardScan_hits _ _ ((H.scan_eq_some_iff a v σ I).mp h)

theorem scan_eq_of_exterior {N j s : ℕ} (H : RankWitnessWindows N j s) {a v : ℝ} {σ τ : Configuration N}
    {I : RankInterval N j s} (h : H.scan a v σ = some I)
    (hExterior : I.block.configurationExterior σ = I.block.configurationExterior τ) :
    H.scan a v τ = some I := by
  apply (H.scan_eq_some_iff a v τ I).mpr
  apply Gibbs.inwardScan_eq_of_agrees _ _ ((H.scan_eq_some_iff a v σ I).mp h)
  intro r hr
  unfold witness
  rw [I.rankPosition_eq_of_exterior hExterior hr]

/-- Observe the successful interval and its exterior together. -/
def observation {N j s : ℕ} (H : RankWitnessWindows N j s) (a v : ℝ) (σ : Configuration N) :
    Option (Σ I : RankInterval N j s, I.block.ExteriorPoint → Fin N) :=
  (H.scan a v σ).map fun I => ⟨I, I.block.configurationExterior σ⟩

theorem observation_eq_none_iff {N j s : ℕ} (H : RankWitnessWindows N j s) (a v : ℝ) (σ : Configuration N) :
    H.observation a v σ = none ↔ H.scan a v σ = none := by
  cases h : H.scan a v σ <;> simp [observation, h]

/-- The fiber of a successful selection is precisely its Gibbs exterior
fiber, with no extra interior conditioning. -/
theorem observation_eq_iff_of_scan {N j s : ℕ} (H : RankWitnessWindows N j s)
    {a v : ℝ} {σ τ : Configuration N} {I : RankInterval N j s}
    (h : H.scan a v σ = some I) :
    H.observation a v τ = H.observation a v σ ↔
      I.block.configurationExterior τ = I.block.configurationExterior σ := by
  constructor
  · intro hEqual
    cases hτ : H.scan a v τ with
    | none => simp [observation, h, hτ] at hEqual
    | some J =>
      have hSigma : (⟨J, J.block.configurationExterior τ⟩ :
          Σ I : RankInterval N j s, I.block.ExteriorPoint → Fin N) = ⟨I, I.block.configurationExterior σ⟩ :=
        Option.some.inj (by simpa only [observation, h, hτ, Option.map_some] using hEqual)
      have hJ : J = I := congrArg Sigma.fst hSigma
      subst J
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hSigma
  · intro hExterior
    have hτ := H.scan_eq_of_exterior h hExterior.symm
    simp [observation, h, hτ, hExterior]

end RankWitnessWindows

/-- Transfer a uniform successful-fiber bound to the unconditional law. -/
theorem probabilityOnConfigurations_le_rankWindowFailure_add {N j s : ℕ}
    (H : RankWitnessWindows N j s) (W : Weights) (a v : ℝ)
    (event : Configuration N → Prop) {K : ℝ} (hK : 0 ≤ K)
    (hLocal : ∀ σ I, H.scan a v σ = some I →
      @Gibbs.probabilityOn _ (I.block.configurationFiberFinset σ) (Configuration.weight W)
        event (Classical.decPred event) ≤ K) :
    probabilityOnConfigurations W event ≤ probabilityOnConfigurations W (fun σ : Configuration N =>
      (∀ r ∈ H.left, ¬RankWitnessWindows.witness j a v σ r) ∨
      (∀ r ∈ H.right, ¬RankWitnessWindows.witness j a v σ r)) + K := by
  classical
  let key := H.observation a v
  let good := fun k : Option (Σ I : RankInterval N j s, I.block.ExteriorPoint → Fin N) => k ≠ none
  have hBad : (fun σ => ¬good (key σ)) = (fun σ =>
      (∀ r ∈ H.left, ¬RankWitnessWindows.witness j a v σ r) ∨
      (∀ r ∈ H.right, ¬RankWitnessWindows.witness j a v σ r)) := by
    funext σ
    apply propext
    simp only [good, key, ne_eq, not_not, H.observation_eq_none_iff, H.scan_eq_none_iff]
  rw [← hBad]
  unfold probabilityOnConfigurations
  have hDec (d d' : DecidablePred (fun σ => ¬good (key σ))) :
      @Gibbs.probabilityOn _ Finset.univ (Configuration.weight W) (fun σ => ¬good (key σ)) d =
      @Gibbs.probabilityOn _ Finset.univ (Configuration.weight W) (fun σ => ¬good (key σ)) d' :=
    congrArg _ (Subsingleton.elim d d')
  rw [hDec _ (fun σ => @instDecidableNot (good (key σ)) (Classical.decPred good (key σ)))]
  apply @Gibbs.probabilityOn_le_failure_add_of_fibers _ _ _ (Classical.decEq _) key good event
    (Classical.decPred good) (Classical.decPred event) (Configuration.weight W)
    (Configuration.weight_pos W) (Configuration.partition_pos N W) K hK
  intro σ hGood
  cases h : H.scan a v σ with
  | none => exact False.elim (hGood ((H.observation_eq_none_iff a v σ).mpr h))
  | some I =>
    have hFiber : @Gibbs.fiber _ _ _ (Classical.decEq _) key (key σ) =
        I.block.configurationFiberFinset σ := by
      ext τ
      rw [@Gibbs.mem_fiber _ _ _ (Classical.decEq _) key (key σ) τ,
        Resampling.Block.mem_configurationFiberFinset]
      exact H.observation_eq_iff_of_scan h
    rw [hFiber]
    exact hLocal σ I h

end

end SixVertexJams.WindowLowerTail
