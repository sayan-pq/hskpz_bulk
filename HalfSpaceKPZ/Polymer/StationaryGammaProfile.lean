module

public import HalfSpaceKPZ.Polymer.StationaryGammaEnvironment
import Mathlib.MeasureTheory.Group.Arithmetic

/-! # The stationary ratio process as a lattice height profile -/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The normalized initial profile and its subsequent inclusive up-right
height evolution. Rows are anti-diagonals and are indexed from the wall out.
The inputs are reciprocals, so the physical vertex weights are their inverses. -/
@[expose] noncomputable def stationaryGammaProfile (x : StationaryGammaProcessInput → ℝ) :
    ℕ → ℕ → ℝ
  | 0, n => ∏ j ∈ Finset.range n, x (.inl (true,j)) / x (.inl (false,j))
  | t + 1, n =>
    if Odd t then
      match n with
      | 0 => (x (.inr (t,.inr ())))⁻¹ * stationaryGammaProfile x t 0
      | k + 1 =>
        (x (.inr (t,.inl k)))⁻¹ * (stationaryGammaProfile x t k + stationaryGammaProfile x t (k+1))
    else
      (x (.inr (t,.inl n)))⁻¹ * (stationaryGammaProfile x t n + stationaryGammaProfile x t (n+1))

theorem stationaryGammaProfile_pos {x : StationaryGammaProcessInput → ℝ}
    (hx : ∀ p, 0 < x p) (t n : ℕ) : 0 < stationaryGammaProfile x t n := by
  induction t generalizing n with
  | zero =>
    exact Finset.prod_pos fun _ _ ↦ div_pos (hx _) (hx _)
  | succ t ih =>
    by_cases ht : Odd t
    · cases n with
      | zero =>
        simpa only [stationaryGammaProfile, ite_eq_left ht] using mul_pos (inv_pos.mpr (hx _)) (ih 0)
      | succ n =>
        simpa only [stationaryGammaProfile, ite_eq_left ht] using
          mul_pos (inv_pos.mpr (hx (.inr (t,.inl n)))) (add_pos (ih n) (ih (n+1)))
    · simpa only [stationaryGammaProfile, ite_eq_right ht] using
        mul_pos (inv_pos.mpr (hx (.inr (t,.inl n)))) (add_pos (ih n) (ih (n+1)))

private theorem stationaryGammaUpdate_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < (stationaryGammaUpdate ((a,b),c)).1 ∧ 0 < (stationaryGammaUpdate ((a,b),c)).2 := by
  have hsum := add_pos ha hb
  have hr : a / (a + b) < 1 := (div_lt_one hsum).2 (by linarith)
  exact ⟨mul_pos hc (div_pos ha hsum), mul_pos hc (sub_pos.mpr hr)⟩

private theorem stationaryGammaSliceStep_pos {v : StationaryGammaSliceSource → ℝ}
    (hv : ∀ p, 0 < v p) (odd : Bool) (p : StationaryGammaEdge) :
    0 < stationaryGammaSliceStep odd v p := by
  obtain ⟨flag,n⟩ := p
  cases odd
  · have h := stationaryGammaSliceStep_even_bulk v n
    have hp := stationaryGammaUpdate_pos (hv (.inl (false,n))) (hv (.inl (true,n))) (hv (.inr (.inl n)))
    cases flag
    · exact lt_of_lt_of_eq hp.1 (congrArg Prod.fst h).symm
    · exact lt_of_lt_of_eq hp.2 (congrArg Prod.snd h).symm
  · cases flag
    · exact lt_of_lt_of_eq
        (stationaryGammaUpdate_pos (hv _) (hv _) (hv _)).1
        (congrArg Prod.fst (stationaryGammaSliceStep_odd_bulk v n)).symm
    · cases n with
      | zero => rw [stationaryGammaSliceStep_odd_wall]; exact hv _
      | succ n =>
        exact lt_of_lt_of_eq
          (stationaryGammaUpdate_pos (hv _) (hv _) (hv _)).2
          (congrArg Prod.snd (stationaryGammaSliceStep_odd_bulk v n)).symm

private theorem stationaryGammaProcessSlice_pos {x : StationaryGammaProcessInput → ℝ}
    (hx : ∀ p, 0 < x p) (t : ℕ) (p : StationaryGammaEdge) :
    0 < stationaryGammaProcessSlice x t p := by
  induction t generalizing p with
  | zero => exact hx _
  | succ t ih =>
    rw [stationaryGammaProcessSlice]
    apply stationaryGammaSliceStep_pos _ _ p
    intro i
    cases i with
    | inl i => exact ih i
    | inr i => exact hx _

private theorem stationaryGammaUpdate_eq_of_shared_height {a b c A B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (h : a * B = b * A) :
    stationaryGammaUpdate ((a,b),c) =
      (A / (c⁻¹ * (A+B)), B / (c⁻¹ * (A+B))) := by
  apply Prod.ext
  · change c * (a / (a+b)) = A / (c⁻¹ * (A+B))
    field_simp [hc.ne', (add_pos ha hb).ne', (add_pos hA hB).ne']
    linear_combination h
  · change c * (1 - a / (a+b)) = B / (c⁻¹ * (A+B))
    field_simp [hc.ne', (add_pos ha hb).ne', (add_pos hA hB).ne']
    linear_combination -h

private theorem stationaryGammaProfile_bulk_step {x : StationaryGammaProcessInput → ℝ} {t n : ℕ}
    (hx : ∀ p, 0 < x p)
    (hbalance :
      stationaryGammaProcessSlice x t (false, n + if Odd t then 1 else 0) * stationaryGammaProfile x t (n+1) =
      stationaryGammaProcessSlice x t (true,n) * stationaryGammaProfile x t n) :
    let m := n + if Odd t then 1 else 0
    (stationaryGammaProcessSlice x (t+1) (false,n) * stationaryGammaProfile x (t+1) m =
      stationaryGammaProfile x t n) ∧
    (stationaryGammaProcessSlice x (t+1) (true,m) * stationaryGammaProfile x (t+1) m =
      stationaryGammaProfile x t (n+1)) := by
  let δ : ℕ := if Odd t then 1 else 0
  let R := stationaryGammaProcessSlice x t
  let v := Sum.elim R (fun p ↦ x (.inr (t,p)))
  let A := stationaryGammaProfile x t n
  let B := stationaryGammaProfile x t (n+1)
  let c := x (.inr (t,.inl n))
  have hupdate := stationaryGammaUpdate_eq_of_shared_height
    (stationaryGammaProcessSlice_pos hx t (false,n+δ))
    (stationaryGammaProcessSlice_pos hx t (true,n)) (hx (.inr (t,.inl n)))
    (stationaryGammaProfile_pos hx t n) (stationaryGammaProfile_pos hx t (n+1)) hbalance
  change stationaryGammaUpdate ((R (false,n+δ),R (true,n)),c) = _ at hupdate
  have hz : stationaryGammaProfile x (t+1) (n+δ) = c⁻¹ * (A+B) := by
    by_cases ht : Odd t <;> simp [δ, ht, stationaryGammaProfile, A, B, c]
  have hRoute :
      (stationaryGammaProcessSlice x (t+1) (false,n),
        stationaryGammaProcessSlice x (t+1) (true,n+δ)) =
      stationaryGammaUpdate ((R (false,n+δ),R (true,n)),c) := by
    by_cases ht : Odd t
    · simpa only [stationaryGammaProcessSlice, ht, decide_true, δ, ite_true, v, R, c,
        Sum.elim_inl, Sum.elim_inr] using
        stationaryGammaSliceStep_odd_bulk v n
    · simpa only [stationaryGammaProcessSlice, ht, decide_false, δ, ite_false, add_zero, v, R, c,
        Sum.elim_inl, Sum.elim_inr] using
        stationaryGammaSliceStep_even_bulk v n
  have hR := hRoute.trans hupdate
  change (_ * stationaryGammaProfile x (t+1) (n+δ) = A) ∧
    (_ * stationaryGammaProfile x (t+1) (n+δ) = B)
  have hzpos := stationaryGammaProfile_pos hx (t+1) (n+δ)
  rw [hz] at hzpos
  constructor
  · rw [show stationaryGammaProcessSlice x (t+1) (false,n) = A / (c⁻¹ * (A+B)) from congrArg Prod.fst hR, hz]
    exact div_mul_cancel₀ _ hzpos.ne'
  · rw [show stationaryGammaProcessSlice x (t+1) (true,n+δ) = B / (c⁻¹ * (A+B)) from congrArg Prod.snd hR, hz]
    exact div_mul_cancel₀ _ hzpos.ne'

/-- Adjacent spatial heights and the ratio process share the same incoming
predecessor factor at every discrete time, including the wall and the
normalized initial slice. -/
theorem stationaryGammaProfile_edge_balance {x : StationaryGammaProcessInput → ℝ} (hx : ∀ p, 0 < x p)
    (t n : ℕ) :
    stationaryGammaProcessSlice x t (false, n + if Odd t then 1 else 0) * stationaryGammaProfile x t (n+1) =
      stationaryGammaProcessSlice x t (true,n) * stationaryGammaProfile x t n := by
  induction t generalizing n with
  | zero =>
    simp only [stationaryGammaProcessSlice, stationaryGammaProfile, Nat.not_odd_zero, ite_false, add_zero,
      Finset.prod_range_succ]
    field_simp [(hx (.inl (false,n))).ne']
  | succ t iht =>
    have hbulk (i) := stationaryGammaProfile_bulk_step hx (iht i)
    by_cases ht : Odd t
    · have hnext : ¬Odd (t + 1) := by
        rw [Nat.odd_iff] at ht ⊢
        omega
      cases n with
      | zero =>
        have hf := (hbulk 0).1
        have hv : stationaryGammaProcessSlice x (t+1) (true,0) =
            x (.inr (t,.inr ())) := by
          simpa only [stationaryGammaProcessSlice, ht, decide_true, Sum.elim_inr] using
            stationaryGammaSliceStep_odd_wall
              (Sum.elim (stationaryGammaProcessSlice x t) (fun p ↦ x (.inr (t,p))))
        rw [ite_eq_right hnext, add_zero, hv]
        have hzero : stationaryGammaProfile x (t+1) 0 =
            (x (.inr (t,.inr ())))⁻¹ * stationaryGammaProfile x t 0 := by
          rw [stationaryGammaProfile, ite_eq_left ht]
        rw [hzero, ← mul_assoc, mul_inv_cancel₀ (hx _).ne', one_mul]
        simpa only [ht, ite_true, zero_add] using hf
      | succ i =>
        have hf := (hbulk (i+1)).1
        have hv := (hbulk i).2
        simp only [ht, ite_true] at hf hv
        rw [ite_eq_right hnext, add_zero, hf, hv]
    · have hnext : Odd (t + 1) := by
        rw [Nat.odd_iff] at ht ⊢
        omega
      have hf := (hbulk (n+1)).1
      have hv := (hbulk n).2
      simp only [ht, ite_false, add_zero] at hf hv
      rw [ite_eq_left hnext, hf, hv]

/-- On every even-time slice the spatial log increments of the recursively
evolved heights are exactly the log increments of the stationary ratios. -/
theorem stationaryGammaProfile_logIncrement_eq {x : StationaryGammaProcessInput → ℝ}
    (hx : ∀ p, 0 < x p) {t : ℕ} (ht : ¬Odd t) (n : ℕ) :
    Real.log (stationaryGammaProfile x t (n+1)) - Real.log (stationaryGammaProfile x t n) =
      stationaryGammaLogIncrement (stationaryGammaProcessSlice x t) n := by
  have hH := stationaryGammaProcessSlice_pos hx t (false,n)
  have hV := stationaryGammaProcessSlice_pos hx t (true,n)
  have hZ₁ := stationaryGammaProfile_pos hx t (n+1)
  have hZ₀ := stationaryGammaProfile_pos hx t n
  have hb := stationaryGammaProfile_edge_balance hx t n
  simp only [ht, ite_false, add_zero] at hb
  have hlog := congrArg Real.log hb
  rw [Real.log_mul hH.ne' hZ₁.ne', Real.log_mul hV.ne' hZ₀.ne'] at hlog
  unfold stationaryGammaLogIncrement
  linarith

/-- The lattice site indexed by `n` on time `t`, starting at the site
nearest the wall. -/
@[expose] def stationaryGammaProfileSite (t n : ℕ) : Site :=
  ((t / 2 : ℕ) + (n : ℤ) + (t % 2 : ℕ), (t / 2 : ℕ) - (n : ℤ))

theorem time_stationaryGammaProfileSite (t n : ℕ) :
    time (stationaryGammaProfileSite t n) = t := by
  have ht : (↑(t % 2) : ℤ) + 2 * ↑(t / 2) = t := by exact_mod_cast Nat.mod_add_div t 2
  unfold time stationaryGammaProfileSite
  dsimp
  omega

theorem position_stationaryGammaProfileSite (t n : ℕ) :
    position (stationaryGammaProfileSite t n) = 2 * (n : ℤ) + (t % 2 : ℕ) := by
  unfold position stationaryGammaProfileSite
  dsimp
  omega

theorem stationaryGammaProfileSite_surjective_on_slice {p : Site} {t : ℕ}
    (ht : time p = t) (hp : 0 ≤ position p) :
    ∃ n, stationaryGammaProfileSite t n = p := by
  refine ⟨(position p).toNat / 2, ?_⟩
  have hpos : (↑(position p).toNat : ℤ) = position p := Int.toNat_of_nonneg hp
  have hmod : (↑(t % 2) : ℤ) = ↑((position p).toNat % 2) := by
    simp only [Int.natCast_emod]
    rw [hpos, ← ht]
    change (p.1 + p.2) % 2 = (p.1 - p.2) % 2
    omega
  have hx : (↑((position p).toNat % 2) : ℤ) + 2 * ↑((position p).toNat / 2) = (position p).toNat := by
    exact_mod_cast Nat.mod_add_div (position p).toNat 2
  have he : position (stationaryGammaProfileSite t ((position p).toNat / 2)) = position p := by
    rw [position_stationaryGammaProfileSite, hmod]
    omega
  have hs := time_position_coordinates (stationaryGammaProfileSite t ((position p).toNat / 2))
  rw [time_stationaryGammaProfileSite, he] at hs
  have hp' := time_position_coordinates p
  rw [ht] at hp'
  exact hs.symm.trans hp'

theorem stationaryGammaBulkSite_eq_profileSite (t n : ℕ) :
    stationaryGammaBulkSite t n = stationaryGammaProfileSite (t+1) (n + t % 2) := by
  apply Prod.ext <;> dsimp [stationaryGammaBulkSite, stationaryGammaProfileSite] <;> omega

theorem stationaryGammaBulkSite_west (t n : ℕ) :
    ((stationaryGammaBulkSite t n).1 - 1, (stationaryGammaBulkSite t n).2) =
      stationaryGammaProfileSite t n := by
  apply Prod.ext
  · dsimp [stationaryGammaBulkSite, stationaryGammaProfileSite]
    omega
  · rfl

theorem stationaryGammaBulkSite_south (t n : ℕ) :
    ((stationaryGammaBulkSite t n).1, (stationaryGammaBulkSite t n).2 - 1) =
      stationaryGammaProfileSite t (n+1) := by
  apply Prod.ext <;> dsimp [stationaryGammaBulkSite, stationaryGammaProfileSite] <;> omega

theorem stationaryGammaDiagonalIndex_eq_profileSite {t : ℕ} (ht : Odd t) :
    (stationaryGammaDiagonalIndex t, stationaryGammaDiagonalIndex t) = stationaryGammaProfileSite (t+1) 0 := by
  rw [Nat.odd_iff] at ht
  rw [stationaryGammaDiagonalIndex, ite_eq_left ht]
  apply Prod.ext <;> dsimp [stationaryGammaProfileSite] <;> omega

theorem stationaryGammaDiagonalIndex_south {t : ℕ} (ht : Odd t) :
    (stationaryGammaDiagonalIndex t, stationaryGammaDiagonalIndex t - 1) =
      stationaryGammaProfileSite t 0 := by
  rw [Nat.odd_iff] at ht
  rw [stationaryGammaDiagonalIndex, ite_eq_left ht]
  apply Prod.ext <;> dsimp [stationaryGammaProfileSite] <;> omega

/-- The stationary profile at a lattice site. Sites outside the future
half-space carry height zero. -/
@[expose] noncomputable def stationaryGammaLatticeProfile (θ α : ℝ)
    (z : StationaryGammaSample) (p : Site) : ℝ :=
  if 0 ≤ time p ∧ 0 ≤ position p then
    stationaryGammaProfile (stationaryGammaSampleInput θ α z) (time p).toNat ((position p).toNat / 2)
  else 0

theorem stationaryGammaLatticeProfile_apply_profileSite (θ α : ℝ) (z : StationaryGammaSample) (t n : ℕ) :
    stationaryGammaLatticeProfile θ α z (stationaryGammaProfileSite t n) =
      stationaryGammaProfile (stationaryGammaSampleInput θ α z) t n := by
  unfold stationaryGammaLatticeProfile
  rw [time_stationaryGammaProfileSite, position_stationaryGammaProfileSite]
  have h : (2 * (n : ℤ) + (t % 2 : ℕ)).toNat / 2 = n := by omega
  rw [ite_eq_left (show 0 ≤ (t : ℤ) ∧ 0 ≤ 2 * (n : ℤ) + (t % 2 : ℕ) from
    ⟨by positivity, by positivity⟩), Int.toNat_natCast, h]

/-- The bulk profile obeys the lattice polymer recursion at every bulk site
of the next slice. -/
theorem stationaryGammaLatticeProfile_bulk (θ α : ℝ) (z : StationaryGammaSample) (t n : ℕ) :
    let p := stationaryGammaBulkSite t n
    stationaryGammaLatticeProfile θ α z p =
      bulkWeight z.2 p *
        (stationaryGammaLatticeProfile θ α z (p.1-1,p.2) +
          stationaryGammaLatticeProfile θ α z (p.1,p.2-1)) := by
  dsimp only
  rw [stationaryGammaBulkSite_west, stationaryGammaBulkSite_south,
    stationaryGammaLatticeProfile_apply_profileSite, stationaryGammaLatticeProfile_apply_profileSite]
  conv =>
    lhs
    rw [stationaryGammaBulkSite_eq_profileSite, stationaryGammaLatticeProfile_apply_profileSite]
  have hw : (stationaryGammaSampleInput θ α z (.inr (t,.inl n)))⁻¹ =
      bulkWeight z.2 (stationaryGammaBulkSite t n) := by
    change ((bulkWeight z.2 (stationaryGammaBulkSite t n))⁻¹)⁻¹ = _
    rw [inv_inv]
  by_cases ht : Odd t
  · have hm : t % 2 = 1 := Nat.odd_iff.mp ht
    rw [hm, stationaryGammaProfile, ite_eq_left ht, hw]
  · have hm : t % 2 = 0 := by rw [Nat.odd_iff] at ht; omega
    rw [hm, add_zero]
    conv =>
      lhs
      rw [stationaryGammaProfile.eq_def]
    simp only [ite_eq_right ht, hw]

/-- On the wall the profile obeys the one-predecessor half-space recursion. -/
theorem stationaryGammaLatticeProfile_wall (θ α : ℝ) (z : StationaryGammaSample) {t : ℕ} (ht : Odd t) :
    let i := stationaryGammaDiagonalIndex t
    stationaryGammaLatticeProfile θ α z (i,i) =
      boundaryWeight θ α z.2 i * stationaryGammaLatticeProfile θ α z (i,i-1) := by
  dsimp only
  rw [stationaryGammaDiagonalIndex_south ht, stationaryGammaDiagonalIndex_eq_profileSite ht,
    stationaryGammaLatticeProfile_apply_profileSite, stationaryGammaLatticeProfile_apply_profileSite,
    stationaryGammaProfile, ite_eq_left ht]
  change ((boundaryWeight θ α z.2 (stationaryGammaDiagonalIndex t))⁻¹)⁻¹ * _ = _
  rw [inv_inv]

/-- Initialization comes from the sampled ratios and is normalized at the
origin. -/
theorem stationaryGammaLatticeProfile_initial (θ α : ℝ) (z : StationaryGammaSample) (n : ℕ) :
    stationaryGammaLatticeProfile θ α z (n,-(n : ℤ)) =
      ∏ j ∈ Finset.range n, z.1 (true,j) / z.1 (false,j) := by
  have hp : stationaryGammaProfileSite 0 n = ((n : ℤ),-(n : ℤ)) := by simp [stationaryGammaProfileSite]
  rw [← hp, stationaryGammaLatticeProfile_apply_profileSite]
  rfl

theorem ae_stationaryGammaSampleInput_pos {θ α : ℝ} (ha : 0 < θ - α) (hb : 0 < θ + α) :
    ∀ᵐ z ∂stationaryGammaSampleLaw θ α, ∀ p, 0 < stationaryGammaSampleInput θ α z p := by
  let inst (p : StationaryGammaProcessInput) :
      IsProbabilityMeasure (stationaryGammaProcessInputLaw (θ - α) (θ + α) p) :=
    isProbabilityMeasure_stationaryGammaProcessInputLaw ha hb p
  rw [ae_all_iff]
  intro p
  have hp := (measurable_pi_apply p).comp (measurable_stationaryGammaSampleInput θ α)
  apply (ae_map_iff hp.aemeasurable measurableSet_Ioi).mp
  change ∀ᵐ x ∂((stationaryGammaSampleLaw θ α).map
    ((fun x ↦ x p) ∘ stationaryGammaSampleInput θ α)), 0 < x
  rw [← Measure.map_map (measurable_pi_apply p) (measurable_stationaryGammaSampleInput θ α),
    map_stationaryGammaSampleInput ha hb, Measure.infinitePi_map_eval]
  rcases p with ⟨flag,n⟩ | ⟨t,n | n⟩
  · cases flag <;> exact gammaMeasure_ae_pos _
  · exact gammaMeasure_ae_pos _
  · exact gammaMeasure_ae_pos _

/-- Under the actual lattice environment with independent product initial
ratios, all log-height increments at each even time have the same
independent product law as at time zero. -/
theorem map_stationaryGammaLatticeProfile_logIncrements {θ α : ℝ}
    (ha : 0 < θ - α) (hb : 0 < θ + α) {t : ℕ} (ht : ¬Odd t) :
    (stationaryGammaSampleLaw θ α).map
      (fun z n ↦ Real.log (stationaryGammaLatticeProfile θ α z (stationaryGammaProfileSite t (n+1))) -
        Real.log (stationaryGammaLatticeProfile θ α z (stationaryGammaProfileSite t n))) =
      Measure.infinitePi (fun _ : ℕ ↦ stationaryGammaLogIncrementLaw (θ - α) (θ + α)) := by
  have hm : Measurable stationaryGammaLogIncrement := Measurable.of_eval fun n ↦
    (measurable_pi_apply (true,n)).log.sub (measurable_pi_apply (false,n)).log
  calc
    _ = (stationaryGammaSampleLaw θ α).map
        (fun z ↦ stationaryGammaLogIncrement (stationaryGammaProcessSlice (stationaryGammaSampleInput θ α z) t)) := by
      apply Measure.map_congr
      filter_upwards [ae_stationaryGammaSampleInput_pos ha hb] with z hz
      funext n
      simp only [stationaryGammaLatticeProfile_apply_profileSite]
      exact stationaryGammaProfile_logIncrement_eq hz ht n
    _ = _ := by
      let f (z : StationaryGammaSample) :=
        stationaryGammaProcessSlice (stationaryGammaSampleInput θ α z) t
      have hf : Measurable f :=
        (measurable_stationaryGammaProcessSlice t).comp (measurable_stationaryGammaSampleInput θ α)
      change (stationaryGammaSampleLaw θ α).map (stationaryGammaLogIncrement ∘ f) = _
      rw [← Measure.map_map hm hf]
      change ((stationaryGammaSampleLaw θ α).map
        (fun z ↦ stationaryGammaProcessSlice (stationaryGammaSampleInput θ α z) t)).map _ = _
      rw [map_stationaryGammaSampleSlice ha hb]
      exact map_stationaryGammaLogIncrement ha hb

/-- The profile is the half-space polymer height with its random initial
profile and the actual bulk and boundary weights. -/
theorem stationaryGammaLatticeProfile_step (θ α : ℝ) (z : StationaryGammaSample)
    {p : Site} {t : ℕ} (ht : time p = (t : ℤ) + 1) (hp : 0 ≤ position p) :
    stationaryGammaLatticeProfile θ α z p =
      halfWeights (bulkWeight z.2) (boundaryWeight θ α z.2) p *
        (stationaryGammaLatticeProfile θ α z (p.1 - 1,p.2) +
         stationaryGammaLatticeProfile θ α z (p.1,p.2 - 1)) := by
  have hbulk (n : ℕ) :
      let q := stationaryGammaBulkSite t n
      stationaryGammaLatticeProfile θ α z q =
        halfWeights (bulkWeight z.2) (boundaryWeight θ α z.2) q *
          (stationaryGammaLatticeProfile θ α z (q.1 - 1,q.2) +
           stationaryGammaLatticeProfile θ α z (q.1,q.2 - 1)) := by
    simpa only [halfWeights, ite_eq_left (stationaryGammaBulkSite_below_wall t n)] using
      stationaryGammaLatticeProfile_bulk θ α z t n
  have ht' : time p = ((t + 1 : ℕ) : ℤ) := by simpa using ht
  obtain ⟨n, rfl⟩ := stationaryGammaProfileSite_surjective_on_slice ht' hp
  by_cases ho : Odd t
  · cases n with
    | zero =>
      rw [← stationaryGammaDiagonalIndex_eq_profileSite ho, halfWeights_diagonal,
        stationaryGammaLatticeProfile_wall θ α z ho]
      have hzero (i : ℤ) : stationaryGammaLatticeProfile θ α z (i-1,i) = 0 := by
        have hpos : ¬0 ≤ position (i-1,i) := by unfold position; dsimp; omega
        simp [stationaryGammaLatticeProfile, hpos]
      rw [hzero, zero_add]
    | succ n =>
      have hm := Nat.odd_iff.mp ho
      simpa only [stationaryGammaBulkSite_eq_profileSite t n, hm] using hbulk n
  · have hm : t % 2 = 0 := by rw [Nat.odd_iff] at ho; omega
    simpa only [stationaryGammaBulkSite_eq_profileSite t n, hm, add_zero] using hbulk n

/-- The stationary time-zero profile is independent of all lattice noise. -/
theorem indepFun_stationaryGammaLatticeProfile_initial {θ α : ℝ}
    (ha : 0 < θ - α) (hb : 0 < θ + α) :
    IndepFun (fun z (n : ℕ) ↦ stationaryGammaLatticeProfile θ α z ((n : ℤ),-(n : ℤ)))
      Prod.snd (stationaryGammaSampleLaw θ α) := by
  have hθ : 0 < θ := by linarith
  let _ := isProbabilityMeasure_environmentLaw hθ
  let inst (p : StationaryGammaEdge) : IsProbabilityMeasure (stationaryGammaEdgeLaw (θ - α) (θ + α) p) :=
    isProbabilityMeasure_stationaryGammaProcessInputLaw ha hb (.inl p)
  let f (u : StationaryGammaEdge → ℝ) (n : ℕ) :=
    ∏ j ∈ Finset.range n, u (true,j) / u (false,j)
  have hf : Measurable f := Measurable.of_eval fun _ ↦
    Finset.measurable_prod _ fun _ _ ↦ (measurable_pi_apply _).div (measurable_pi_apply _)
  simp_rw [stationaryGammaLatticeProfile_initial]
  exact indepFun_prod hf measurable_id

end HalfSpaceKPZ.Polymer
