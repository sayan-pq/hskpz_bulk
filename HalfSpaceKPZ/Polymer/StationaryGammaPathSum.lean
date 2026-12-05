module

public import HalfSpaceKPZ.Polymer.StationaryGammaProfile
public import HalfSpaceKPZ.Polymer.JointPolymerLimit
import HalfSpaceKPZ.Polymer.PolymerAnchorStrip

/-! # The stationary initial-profile sum of polymer kernels -/

public section

open MeasureTheory
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The partition function with only the first vertex weight omitted. The
empty path from a site to itself has weight one. -/
@[expose] def partitionAfterStart (w : Site → ℝ) (p q : Site) : ℝ :=
  ∑ u : Fin (stepCount p q) → Bool,
    if endpoint p (List.ofFn u) = q then (((vertices p (List.ofFn u)).tail).map w).prod else 0

theorem partition_eq_mul_partitionAfterStart (w : Site → ℝ) (p q : Site) :
    partition w p q = w p * partitionAfterStart w p q := by
  unfold partition partitionAfterStart
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : endpoint p (List.ofFn u) = q
  · rw [ite_eq_left h, ite_eq_left h]
    generalize List.ofFn u = steps
    cases steps <;> simp [pathWeight, vertices]
  · simp [h]

theorem partitionAfterStart_eq_div (w : Site → ℝ) {p q : Site} (hw : w p ≠ 0) :
    partitionAfterStart w p q = partition w p q / w p := by
  rw [partition_eq_mul_partitionAfterStart, mul_comm, mul_div_cancel_right₀ _ hw]

theorem partitionAfterStart_eq_last_step (w : Site → ℝ) {p q : Site}
    (hw : w p ≠ 0) (ht : time p < time q) :
    partitionAfterStart w p q = w q * (partitionAfterStart w p (q.1,q.2-1) +
      partitionAfterStart w p (q.1-1,q.2)) := by
  simp only [partitionAfterStart_eq_div w hw]
  rw [partition_eq_last_step w ht]
  ring

/-- The time-zero sites of the half-space are the sites `(n,-n)`. -/
@[expose] def stationaryGammaInitialSite (n : ℕ) : EvenSite :=
  ⟨((n : ℤ),-(n : ℤ)), ⟨(n : ℤ), by simp [position, sub_neg_eq_add]⟩⟩

@[simp] theorem time_stationaryGammaInitialSite (n : ℕ) :
    time (stationaryGammaInitialSite n).val = 0 := by
  simp [stationaryGammaInitialSite, time]

private theorem partitionAfterStart_time_zero (w : Site → ℝ) {p q : Site}
    (hw : w p ≠ 0) (ht : time p = time q) :
    partitionAfterStart w p q = if p = q then 1 else 0 := by
  rw [partitionAfterStart_eq_div w hw]
  by_cases he : p = q
  · subst q
    simp [hw]
  · rw [ite_eq_right he, partition_eq_zero_of_not_le w _, zero_div]
    rintro ⟨h₁,h₂⟩
    apply he
    unfold time at ht
    exact Prod.ext (by omega) (by omega)

/-- A profile evolved by the last-step recursion is the finite sum of
first-vertex-excluded kernels against its time-zero data. The cutoff may
be any integer column bound for the endpoint. -/
theorem stationary_initial_profile_eq_pathSum (w Z : Site → ℝ) (initial : ℕ → ℝ)
    (hweight : ∀ n, w (stationaryGammaInitialSite n).val ≠ 0)
    (hinit : ∀ q, time q = 0 → Z q = if 0 ≤ q.1 then initial q.1.toNat else 0)
    (hstep : ∀ t : ℕ, ∀ q, time q = (t : ℤ) + 1 →
      Z q = w q * (Z (q.1,q.2-1) + Z (q.1-1,q.2)))
    (M t : ℕ) (q : Site) (ht : time q = t) (hM : q.1 ≤ M) :
    Z q = ∑ n ∈ Finset.range (M + 1),
      initial n * partitionAfterStart w (stationaryGammaInitialSite n).val q := by
  induction t generalizing q with
  | zero =>
    have ht0 : time q = 0 := ht
    have hterm (n : ℕ) : partitionAfterStart w (stationaryGammaInitialSite n).val q =
        if (stationaryGammaInitialSite n).val = q then 1 else 0 :=
      partitionAfterStart_time_zero w (hweight _) (by rw [time_stationaryGammaInitialSite, ht0])
    rw [hinit q ht0]
    by_cases hp : 0 ≤ q.1
    · let n := q.1.toNat
      have hnat : (n : ℤ) = q.1 := Int.toNat_of_nonneg hp
      have he : (stationaryGammaInitialSite n).val = q := by
        apply Prod.ext
        · exact hnat
        · unfold time at ht0
          change -(n : ℤ) = q.2
          omega
      have hn : n ∈ Finset.range (M + 1) := by
        rw [Finset.mem_range]
        omega
      rw [ite_eq_left hp, Finset.sum_eq_single_of_mem n hn]
      · rw [hterm, ite_eq_left he, mul_one]
      · intro k _ hk
        rw [hterm, ite_eq_right ?_, mul_zero]
        intro hk'
        apply hk
        have hh := congrArg Prod.fst (hk'.trans he.symm)
        change (k : ℤ) = (n : ℤ) at hh
        omega
    · rw [ite_eq_right hp]
      symm
      apply Finset.sum_eq_zero
      intro n _
      rw [hterm, ite_eq_right ?_, mul_zero]
      intro hn
      apply hp
      have hn' := congrArg Prod.fst hn
      change (n : ℤ) = q.1 at hn'
      omega
  | succ t ih =>
    have ht' : time q = (t : ℤ) + 1 := by simpa using ht
    have htS : time (q.1,q.2-1) = t := by simp [time] at ht' ⊢; omega
    have htW : time (q.1-1,q.2) = t := by simp [time] at ht' ⊢; omega
    have hMw : (q.1 - 1,q.2).1 ≤ M := by dsimp; omega
    rw [hstep t q ht', ih (q.1,q.2-1) htS hM, ih (q.1-1,q.2) htW hMw,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [partitionAfterStart_eq_last_step w (q := q) (hweight n) (by rw [time_stationaryGammaInitialSite, ht']; omega)]
    ring

/-- In the actual stationary sample, the profile is the time-zero sum of
the half-space kernels with the first vertex excluded. -/
theorem stationaryGammaLatticeProfile_eq_pathSum (θ α : ℝ) (z : StationaryGammaSample)
    (t M : ℕ) (q : Site) (ht : time q = t) (hM : q.1 ≤ M)
    (hw : ∀ n, halfWeights (bulkWeight z.2) (boundaryWeight θ α z.2)
      (stationaryGammaInitialSite n).val ≠ 0) :
    stationaryGammaLatticeProfile θ α z q = ∑ n ∈ Finset.range (M + 1),
      stationaryGammaLatticeProfile θ α z (stationaryGammaInitialSite n).val *
        partitionAfterStart (halfWeights (bulkWeight z.2) (boundaryWeight θ α z.2))
          (stationaryGammaInitialSite n).val q := by
  apply stationary_initial_profile_eq_pathSum _ _ _ hw _ _ M t q ht hM
  · intro p hp
    by_cases h : 0 ≤ p.1
    · rw [ite_eq_left h]
      congr 1
      have hnat := Int.toNat_of_nonneg h
      unfold time at hp
      apply Prod.ext
      · exact hnat.symm
      · change p.2 = -(p.1.toNat : ℤ)
        omega
    · rw [ite_eq_right h, stationaryGammaLatticeProfile]
      have hpos : ¬ 0 ≤ position p := by unfold time at hp; unfold position; omega
      simp [hpos]
  · intro s p hp
    by_cases h : 0 ≤ position p
    · simpa only [add_comm] using stationaryGammaLatticeProfile_step θ α z hp h
    · have hdiag : ¬p.1 = p.2 := by unfold position at h; omega
      have hbulk : ¬p.2 < p.1 := by unfold position at h; omega
      simp [stationaryGammaLatticeProfile, h, halfWeights, hdiag, hbulk]

/-- The exact spatial Riemann-sum factor for the JOINT-normalized inclusive
kernels. The remaining denominator removes the source vertex from each kernel. -/
theorem stationaryGammaLatticeProfile_eq_normalized_kernel_sum (N : ℕ) (hN : 0 < N) (α : ℝ)
    (z : StationaryGammaSample) (t M : ℕ) (q : EvenSite) (ht : time q.val = t) (hM : q.val.1 ≤ M)
    (hw : ∀ n, halfWeights (bulkWeight z.2) (boundaryWeight (latticeTheta N) α z.2)
      (stationaryGammaInitialSite n).val ≠ 0) :
    (N : ℝ) ^ (t / 2) * stationaryGammaLatticeProfile (latticeTheta N) α z q.val =
      (2 / Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.range (M + 1),
        stationaryGammaLatticeProfile (latticeTheta N) α z (stationaryGammaInitialSite n).val *
          (normalizedLogGammaPartition N .reflected α (stationaryGammaInitialSite n) q z.2 /
            (2 * Real.sqrt (N : ℝ) * halfWeights (bulkWeight z.2) (boundaryWeight (latticeTheta N) α z.2)
              (stationaryGammaInitialSite n).val)) := by
  rw [stationaryGammaLatticeProfile_eq_pathSum _ _ z t M _ ht hM hw, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hcount : stepCount (stationaryGammaInitialSite n).val q.val = t := by
    simp [stepCount, ht]
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  rw [partitionAfterStart_eq_div _ (hw n), normalizedLogGammaPartition, hcount, pow_succ]
  field_simp [hw n, hs.ne']
  ring_nf
  rw [Real.sq_sqrt (by positivity : 0 ≤ (N : ℝ))]


/-- Excluding the starting vertex removes every dependence on weights at the
starting time or earlier. -/
theorem partitionAfterStart_eq_of_eqOn_future {w v : Site → ℝ} (p q : Site)
    (h : ∀ s, time p < time s → w s = v s) :
    partitionAfterStart w p q = partitionAfterStart v p q := by
  unfold partitionAfterStart
  apply Finset.sum_congr rfl
  intro u _
  by_cases he : endpoint p (List.ofFn u) = q
  · rw [ite_eq_left he, ite_eq_left he]
    generalize List.ofFn u = steps
    congr 1
    apply List.map_congr_left
    intro s hs
    apply h
    cases steps with
    | nil => simp [vertices] at hs
    | cons b bs =>
      have hp := time_le_of_mem_vertices (show s ∈ vertices (step p b) bs from hs)
      rw [time_step] at hp
      omega
  · simp [he]

/-- All the time-zero source weights are positive in the stationary
log-gamma sample. -/
theorem ae_stationaryGammaInitialWeight_pos {θ α : ℝ} (ha : 0 < θ - α) (hb : 0 < θ + α) :
    ∀ᵐ z ∂stationaryGammaSampleLaw θ α, ∀ n,
      0 < halfWeights (bulkWeight z.2) (boundaryWeight θ α z.2) (stationaryGammaInitialSite n).val := by
  have hθ : 0 < θ := by linarith
  let _ := isProbabilityMeasure_environmentLaw hθ
  have hs : QuasiMeasurePreserving Prod.snd (stationaryGammaSampleLaw θ α) (environmentLaw θ) :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [hs.ae (ae_bulkWeight_pos hθ)] with z hz
  intro n
  cases n with
  | zero =>
    change 0 < halfWeights (bulkWeight z.2) (boundaryWeight θ α z.2) (0,0)
    rw [halfWeights_diagonal]
    exact boundaryWeight_pos hb z.2 0
  | succ n =>
    have hn : (stationaryGammaInitialSite (n+1)).val.2 < (stationaryGammaInitialSite (n+1)).val.1 := by
      change -((n+1 : ℕ) : ℤ) < ((n+1 : ℕ) : ℤ)
      omega
    rw [halfWeights, ite_eq_left hn]
    exact hz _

end HalfSpaceKPZ.Polymer
