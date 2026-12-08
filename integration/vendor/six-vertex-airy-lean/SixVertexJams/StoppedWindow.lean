import SixVertexJams.ResamplingWeights
import SixVertexJams.ProbeGeometry
import SixVertexJams.ScalarWallBridge

namespace SixVertexJams

open scoped BigOperators

noncomputable section

namespace Gibbs

/-- Average a bound on all successful fibers and add the probability of failing
to select a fiber. Only the finite image of the observation is used. -/
theorem probabilityOn_le_failure_add_of_fibers
    {Ω Key : Type*} [Fintype Ω] [DecidableEq Key]
    (key : Ω → Key) (good : Key → Prop) (event : Ω → Prop)
    [DecidablePred good] [DecidablePred event]
    (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (hTotal : 0 < ∑ x, w x)
    {K : ℝ} (hK : 0 ≤ K)
    (hLocal : ∀ x, good (key x) → probabilityOn (fiber key (key x)) w event ≤ K) :
    probabilityOn Finset.univ w event ≤
      probabilityOn Finset.univ w (fun x => ¬good (key x)) + K := by
  classical
  let keys := (Finset.univ : Finset Ω).image key
  let eventWeight := fun x => if event x then w x else 0
  let upperWeight := fun x => (if ¬good (key x) then w x else 0) + K * w x
  have hS (f : Ω → ℝ) :
      (∑ k ∈ keys, ∑ x ∈ fiber key k, f x) = ∑ x, f x :=
    Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem key hx) f
  have hLocalSum : ∀ k ∈ keys,
      (∑ x ∈ fiber key k, eventWeight x) ≤ ∑ x ∈ fiber key k, upperWeight x := by
    intro k hk
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hk
    by_cases hGood : good (key x)
    · have hFiber : 0 < ∑ y ∈ fiber key (key x), w y := by
        apply (hw x).trans_le
        exact Finset.single_le_sum (fun y _ => (hw y).le) (by simp)
      have h := (div_le_iff₀ hFiber).mp (hLocal x hGood)
      calc
        _ ≤ K * ∑ y ∈ fiber key (key x), w y := by
          simpa only [probabilityOn, Finset.sum_filter, eventWeight] using h
        _ = ∑ y ∈ fiber key (key x), upperWeight y := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy
          have hKey := (mem_fiber _ _ _).mp hy
          simp [upperWeight, hKey, hGood]
    · apply Finset.sum_le_sum
      intro y hy
      have hKey := (mem_fiber _ _ _).mp hy
      have hLe : eventWeight y ≤ w y := by
        by_cases h : event y <;> simp [eventWeight, h, (hw y).le]
      simpa [upperWeight, hKey, hGood] using
        hLe.trans (le_add_of_nonneg_right (mul_nonneg hK (hw y).le))
  have hAll : (∑ x, eventWeight x) ≤ ∑ x, upperWeight x := by
    rw [← hS eventWeight, ← hS upperWeight]
    exact Finset.sum_le_sum hLocalSum
  unfold probabilityOn
  apply (div_le_iff₀ hTotal).2
  rw [add_mul, div_mul_cancel₀ _ hTotal.ne']
  simpa only [Finset.sum_filter, eventWeight, upperWeight, Finset.sum_add_distrib, Finset.mul_sum]
    using hAll

/-- The two endpoints selected by the inward scan satisfy the test in their
respective windows. -/
theorem inwardScan_hits (left right : Finset ℕ) {test : ℕ → Prop} [DecidablePred test]
    {a b : ℕ} (h : inwardScan left right test = some (a, b)) :
    (a ∈ left ∧ test a) ∧ (b ∈ right ∧ test b) := by
  cases hLeft : firstHit left test <;> cases hRight : firstHit (Row := ℕᵒᵈ) right test <;>
    simp [inwardScan, hLeft, hRight] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl := (firstHit_eq_some_iff left test _).mp hLeft
  have hr := (firstHit_eq_some_iff (Row := ℕᵒᵈ) right test _).mp hRight
  exact ⟨⟨hl.1, hl.2.1⟩, ⟨hr.1, hr.2.1⟩⟩

/-- The scan fails exactly when a window has no witness. -/
theorem inwardScan_eq_none_iff (left right : Finset ℕ) (test : ℕ → Prop) [DecidablePred test] :
    inwardScan left right test = none ↔
      (∀ r ∈ left, ¬test r) ∨ (∀ r ∈ right, ¬test r) := by
  have hHit {R : Type} [LinearOrder R] (s : Finset R) (p : R → Prop) [DecidablePred p] :
      firstHit s p = none ↔ ∀ r ∈ s, ¬p r := by
    unfold firstHit
    by_cases h : (s.filter p).Nonempty
    · rw [dif_pos h]
      constructor
      · intro hf
        cases hf
      · intro hf
        obtain ⟨r, hr⟩ := h
        exact False.elim (hf r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2)
    · rw [dif_neg h]
      constructor
      · exact fun _ r hr hp => h ⟨r, Finset.mem_filter.mpr ⟨hr, hp⟩⟩
      · exact fun _ => rfl
  have hRight : firstHit (Row := ℕᵒᵈ) right test = none ↔ (∀ r : ℕ, r ∈ right → ¬test r) :=
    hHit (R := ℕᵒᵈ) right test
  rw [← hHit left test, ← hRight]
  cases hLeft : firstHit left test <;> cases hRight : firstHit (Row := ℕᵒᵈ) right test <;>
    simp [inwardScan, hLeft, hRight]

end Gibbs

namespace WindowLowerTail

/-- The one-based path column indexed by the number of completed rows. The
zero value outside the physical row range is used only to totalize the scan. -/
def outerPosition {N : ℕ} (σ : Configuration N) (r : ℕ) : ℤ :=
  if h : 0 < r ∧ r ≤ N then
    ((Resampling.coordinate (Configuration.pathCoordinatesEquiv N σ) h.2 h.1).val : ℤ) + 1
  else 0

theorem outerPosition_eq_exitPosition {N : ℕ} (σ : Configuration N) (r : Fin N) :
    outerPosition σ (r.val + 1) = Probe.exitPosition σ r := by
  have h : 0 < r.val + 1 ∧ r.val + 1 ≤ N := ⟨Nat.succ_pos _, r.isLt⟩
  rw [outerPosition, dif_pos h, Probe.exitPosition, Probe.outerColumn_eq_pathColumn]
  rfl

/-- Legitimate endpoints for the scalar block that contains row `s`. -/
structure Interval (N s : ℕ) where
  left : ℕ
  right : ℕ
  left_pos : 0 < left
  left_lt : left < s
  right_lt : s < right
  right_le : right ≤ N

namespace Interval

def length {N s : ℕ} (I : Interval N s) : ℕ := I.right - I.left

def block {N s : ℕ} (I : Interval N s) : Resampling.Block N 0 I.length where
  firstRank := 0
  firstRow := I.left
  allPresent := I.left_pos
  lastRow_le := by
    have := I.left_lt
    have := I.right_lt
    simpa [length, Nat.add_sub_of_le (by omega : I.left ≤ I.right)] using I.right_le

theorem endRow_eq {N s : ℕ} (I : Interval N s) : I.block.endRow = I.right := by
  have := I.left_lt
  have := I.right_lt
  exact Nat.add_sub_of_le (by omega : I.left ≤ I.right)

theorem length_pos {N s : ℕ} (I : Interval N s) : 0 < I.length := by
  have := I.left_lt
  have := I.right_lt
  unfold length
  omega

def middle {N s : ℕ} (I : Interval N s) : Fin (I.length + 1) :=
  ⟨s - I.left, by
    have := I.left_lt
    have := I.right_lt
    unfold length
    omega⟩

/-- Exterior equality fixes every inspected row after a successful inward scan. -/
theorem outerPosition_eq_of_exterior {N s : ℕ} (I : Interval N s) {σ τ : Configuration N}
    (h : I.block.configurationExterior σ = I.block.configurationExterior τ)
    {r : ℕ} (hout : r ≤ I.left ∨ I.right ≤ r) :
    outerPosition σ r = outerPosition τ r := by
  by_cases hr : 0 < r ∧ r ≤ N
  · rw [outerPosition, dif_pos hr, outerPosition, dif_pos hr]
    have h' := I.block.coordinate_eq_of_exterior h hr.2 hr.1 (by
      simp only [Resampling.Block.Inside, endRow_eq]
      change ¬ (I.block.firstRank ≤ 0 ∧ 0 ≤ I.block.lastRank ∧ I.left < r ∧ r < I.right)
      omega)
    rw [h']
  · simp [outerPosition, hr]

theorem scalarColumns_extract {N s : ℕ} (I : Interval N s) (σ : Configuration N)
    (t : Fin (I.length + 1)) :
    RowBridge.scalarColumns 0 (I.block.extract (Configuration.pathCoordinatesEquiv N σ)) t + 1 =
      outerPosition σ (I.left + t.val) := by
  have hr : 0 < I.left + t.val ∧ I.left + t.val ≤ N :=
    ⟨by have := I.left_pos; omega, I.block.absRow_le t⟩
  rw [outerPosition, dif_pos hr]
  simp only [RowBridge.scalarColumns, RowBridge.column, zero_add]
  rfl

theorem scalarColumns_middle {N s : ℕ} (I : Interval N s) (σ : Configuration N) :
    RowBridge.scalarColumns 0 (I.block.extract (Configuration.pathCoordinatesEquiv N σ)) I.middle + 1 =
      outerPosition σ s := by
  rw [I.scalarColumns_extract, show I.left + I.middle.val = s from
    Nat.add_sub_of_le I.left_lt.le]

theorem data_upper_absent {N s : ℕ} (I : Interval N s) (σ : Configuration N) :
    (I.block.data (Configuration.pathCoordinatesEquiv N σ)).upper = RowBridge.Wall.absent I.length := by
  simp [Resampling.Block.data, block, RowBridge.Wall.absent]

theorem data_partition_pos {N s : ℕ} (I : Interval N s) (W : Weights) (σ : Configuration N) :
    0 < RowBridge.partition W 0 (I.block.data (Configuration.pathCoordinatesEquiv N σ)) := by
  let P := Configuration.pathCoordinatesEquiv N σ
  apply RowBridge.partition_pos_iff_feasible.mpr
  refine ⟨I.block.extract P, (I.block.compatible_iff_allowed P _).mp ?_⟩
  exact I.block.extract_compatible rfl

end Interval

/-- Left and right witness windows, indexed by completed rows. -/
structure WitnessWindows (N s : ℕ) where
  left : Finset ℕ
  right : Finset ℕ
  left_rows : ∀ r ∈ left, 0 < r ∧ r < s
  right_rows : ∀ r ∈ right, s < r ∧ r ≤ N

namespace WitnessWindows

/-- The test uses the same affine witness line in the two windows. -/
def witness {N : ℕ} (a v : ℝ) (σ : Configuration N) (r : ℕ) : Prop :=
  a + v * r ≤ (outerPosition σ r : ℝ)

local instance {N : ℕ} (a v : ℝ) (σ : Configuration N) : DecidablePred (witness a v σ) :=
  Classical.decPred _

def scan {N s : ℕ} (H : WitnessWindows N s) (a v : ℝ) (σ : Configuration N) :
    Option (Interval N s) :=
  (Gibbs.inwardScan H.left H.right (witness a v σ)).bind fun d =>
    if h : (0 < d.1 ∧ d.1 < s) ∧ (s < d.2 ∧ d.2 ≤ N) then
      some ⟨d.1, d.2, h.1.1, h.1.2, h.2.1, h.2.2⟩
    else none

theorem scan_eq_some_iff {N s : ℕ} (H : WitnessWindows N s) (a v : ℝ) (σ : Configuration N)
    (I : Interval N s) :
    H.scan a v σ = some I ↔ Gibbs.inwardScan H.left H.right (witness a v σ) = some (I.left, I.right) := by
  constructor
  · intro h
    cases hs : Gibbs.inwardScan H.left H.right (witness a v σ) with
    | none => simp [scan, hs] at h
    | some d =>
      simp only [scan, hs, Option.bind_some] at h
      split at h
      · have hI := Option.some.inj h
        exact congrArg (fun J : Interval N s => some (J.left, J.right)) hI
      · cases h
  · intro h
    have hh : (0 < I.left ∧ I.left < s) ∧ (s < I.right ∧ I.right ≤ N) :=
      ⟨⟨I.left_pos, I.left_lt⟩, ⟨I.right_lt, I.right_le⟩⟩
    simp only [scan, h, Option.bind_some, dif_pos hh]

theorem scan_eq_none_iff {N s : ℕ} (H : WitnessWindows N s) (a v : ℝ) (σ : Configuration N) :
    H.scan a v σ = none ↔
      (∀ r ∈ H.left, ¬witness a v σ r) ∨ (∀ r ∈ H.right, ¬witness a v σ r) := by
  rw [← Gibbs.inwardScan_eq_none_iff]
  cases h : Gibbs.inwardScan H.left H.right (witness a v σ) with
  | none => simp [scan, h]
  | some d =>
    obtain ⟨hl, hr⟩ := Gibbs.inwardScan_hits _ _ h
    have hh := And.intro (H.left_rows d.1 hl.1) (H.right_rows d.2 hr.1)
    simp [scan, h, hh]

theorem scan_hits {N s : ℕ} (H : WitnessWindows N s) {a v : ℝ} {σ : Configuration N}
    {I : Interval N s} (h : H.scan a v σ = some I) :
    (I.left ∈ H.left ∧ witness a v σ I.left) ∧
      (I.right ∈ H.right ∧ witness a v σ I.right) :=
  Gibbs.inwardScan_hits _ _ ((H.scan_eq_some_iff a v σ I).mp h)

theorem scan_eq_of_exterior {N s : ℕ} (H : WitnessWindows N s) {a v : ℝ} {σ τ : Configuration N}
    {I : Interval N s} (h : H.scan a v σ = some I)
    (hExterior : I.block.configurationExterior σ = I.block.configurationExterior τ) :
    H.scan a v τ = some I := by
  apply (H.scan_eq_some_iff a v τ I).mpr
  apply Gibbs.inwardScan_eq_of_agrees _ _ ((H.scan_eq_some_iff a v σ I).mp h)
  intro r hr
  unfold witness
  rw [I.outerPosition_eq_of_exterior hExterior hr]

/-- Observe the successful interval and its exterior together. -/
def observation {N s : ℕ} (H : WitnessWindows N s) (a v : ℝ) (σ : Configuration N) :
    Option (Σ I : Interval N s, I.block.ExteriorPoint → Fin N) :=
  (H.scan a v σ).map fun I => ⟨I, I.block.configurationExterior σ⟩

theorem observation_eq_none_iff {N s : ℕ} (H : WitnessWindows N s) (a v : ℝ) (σ : Configuration N) :
    H.observation a v σ = none ↔ H.scan a v σ = none := by
  cases h : H.scan a v σ <;> simp [observation, h]

/-- The fiber of a successful selection is precisely its Gibbs exterior
fiber, with no extra interior conditioning. -/
theorem observation_eq_iff_of_scan {N s : ℕ} (H : WitnessWindows N s)
    {a v : ℝ} {σ τ : Configuration N} {I : Interval N s}
    (h : H.scan a v σ = some I) :
    H.observation a v τ = H.observation a v σ ↔
      I.block.configurationExterior τ = I.block.configurationExterior σ := by
  constructor
  · intro hEqual
    cases hτ : H.scan a v τ with
    | none => simp [observation, h, hτ] at hEqual
    | some J =>
      have hSigma : (⟨J, J.block.configurationExterior τ⟩ :
          Σ I : Interval N s, I.block.ExteriorPoint → Fin N) = ⟨I, I.block.configurationExterior σ⟩ :=
        Option.some.inj (by simpa only [observation, h, hτ, Option.map_some] using hEqual)
      have hJ : J = I := congrArg Sigma.fst hSigma
      subst J
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hSigma
  · intro hExterior
    have hτ := H.scan_eq_of_exterior h hExterior.symm
    simp [observation, h, hτ, hExterior]

end WitnessWindows

/-- Finite event probability in the domain-wall model. -/
def probabilityOnConfigurations {N : ℕ} (W : Weights) (event : Configuration N → Prop) : ℝ := by
  classical
  exact Gibbs.probabilityOn Finset.univ (Configuration.weight W) event

theorem probabilityOnConfigurations_eq_sum {N : ℕ} (W : Weights)
    (event : Configuration N → Prop) [DecidablePred event] :
    probabilityOnConfigurations W event = ∑ σ : Configuration N,
      if event σ then Configuration.probability W σ else 0 := by
  classical
  unfold probabilityOnConfigurations Gibbs.probabilityOn Configuration.probability Configuration.partition
  rw [Finset.sum_filter, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : event σ <;> simp [h]

/-- Transfer a uniform successful-fiber bound to the unconditional law. -/
theorem probabilityOnConfigurations_le_twoWindowFailure_add {N s : ℕ}
    (H : WitnessWindows N s) (W : Weights) (a v : ℝ)
    (event : Configuration N → Prop) {K : ℝ} (hK : 0 ≤ K)
    (hLocal : ∀ σ I, H.scan a v σ = some I →
      @Gibbs.probabilityOn _ (I.block.configurationFiberFinset σ) (Configuration.weight W)
        event (Classical.decPred event) ≤ K) :
    probabilityOnConfigurations W event ≤ probabilityOnConfigurations W (fun σ : Configuration N =>
      (∀ r ∈ H.left, ¬WitnessWindows.witness a v σ r) ∨
      (∀ r ∈ H.right, ¬WitnessWindows.witness a v σ r)) + K := by
  classical
  let key := H.observation a v
  let good := fun k : Option (Σ I : Interval N s, I.block.ExteriorPoint → Fin N) => k ≠ none
  have hBad : (fun σ => ¬good (key σ)) = (fun σ =>
      (∀ r ∈ H.left, ¬WitnessWindows.witness a v σ r) ∨
      (∀ r ∈ H.right, ¬WitnessWindows.witness a v σ r)) := by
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

end WindowLowerTail

end

end SixVertexJams
