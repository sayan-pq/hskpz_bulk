import SixVertexJams.ProbeBernstein
import Mathlib.Analysis.Real.Sqrt

/-!
# Parabolic envelopes for the centered probe walk
-/

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace SixVertexJams.Probe

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The event that a finite centered path exceeds the parabolic envelope.
The scale `Q` is the positive cube root of the mesh size in Lemma 5.3. -/
def parabolicDeviationEvent (S : ℕ → Ω → ℝ) (N : ℕ) (b Q h : ℝ) : Set Ω :=
  {ω | ∃ k ≤ N, h < |S k ω| / Q - b * (k : ℝ) ^ 2 / Q ^ 4}

private theorem centerRate {Q h ell : ℝ} (hh : 0 < h) (hEll : 0 < ell)
    (hUpper : ell ≤ 2 * Real.sqrt h * Q ^ 2) :
    h * Real.sqrt h / 2 ≤ (h * Q) ^ 2 / ell := by
  apply (le_div_iff₀ hEll).mpr
  have hS := Real.sq_sqrt hh.le
  calc
    _ ≤ (h * Real.sqrt h / 2) * (2 * Real.sqrt h * Q ^ 2) :=
      mul_le_mul_of_nonneg_left hUpper (by positivity)
    _ = h * (Real.sqrt h ^ 2) * Q ^ 2 := by ring
    _ = _ := by rw [hS]; ring

private theorem shellRate {Q h b d R : ℝ} (hQ : 0 < Q) (hh : 0 < h) (hb : 0 < b)
    (hd : 0 < d) (hR : 1 ≤ R) (hScale : R * Real.sqrt h * Q ^ 2 ≤ d) :
    (b ^ 2 / 2) * R * (h * Real.sqrt h) ≤ (b * d ^ 2 / Q ^ 3) ^ 2 / (2 * d) ∧
      b * R * (h * Q) ≤ b * d ^ 2 / Q ^ 3 := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hS2 := Real.sq_sqrt hh.le
  have hS3 : Real.sqrt h ^ 3 = h * Real.sqrt h := by rw [pow_succ _ 2, hS2]
  have hR2 : R ≤ R ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hR hRpos.le]
  have hR3 : R ≤ R ^ 3 := by
    refine hR2.trans ?_
    simpa only [pow_succ R 2, mul_one] using mul_le_mul_of_nonneg_left hR (sq_nonneg R)
  have hD2 := pow_le_pow_left₀ (by positivity : 0 ≤ R * Real.sqrt h * Q ^ 2) hScale 2
  have hD3 := pow_le_pow_left₀ (by positivity : 0 ≤ R * Real.sqrt h * Q ^ 2) hScale 3
  constructor
  · calc
      _ ≤ (b ^ 2 / 2) * R ^ 3 * (h * Real.sqrt h) := by gcongr
      _ = ((b ^ 2 / 2) / Q ^ 6) * (R * Real.sqrt h * Q ^ 2) ^ 3 := by
        rw [← hS3]
        field_simp
      _ ≤ ((b ^ 2 / 2) / Q ^ 6) * d ^ 3 := mul_le_mul_of_nonneg_left hD3 (by positivity)
      _ = _ := by field_simp
  · calc
      _ ≤ b * R ^ 2 * (h * Q) := by gcongr
      _ = (b / Q ^ 3) * (R * Real.sqrt h * Q ^ 2) ^ 2 := by
        simp only [mul_pow, hS2]
        field_simp
      _ ≤ (b / Q ^ 3) * d ^ 2 := mul_le_mul_of_nonneg_left hD2 (by positivity)
      _ = _ := by ring

private theorem naturals_le_pow_two (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; omega

private theorem exists_dyadicShell {ell k N : ℕ} (hEll : 0 < ell) (hK : ell < k) (hN : k ≤ N) :
    ∃ j ≤ N, 2 ^ j * ell < k ∧ k ≤ 2 * (2 ^ j * ell) := by
  have hLast : k ≤ 2 * (2 ^ N * ell) := by
    calc
      k ≤ N + 1 := by omega
      _ ≤ 2 ^ N := naturals_le_pow_two N
      _ ≤ 2 ^ N * ell := by simpa using Nat.mul_le_mul_left (2 ^ N) (show 1 ≤ ell by omega)
      _ ≤ 2 * (2 ^ N * ell) := by omega
  have h_exists : ∃ j : ℕ, k ≤ 2 * (2 ^ j * ell) := ⟨N, hLast⟩
  let j := Nat.find h_exists
  have hJ : j ≤ N := Nat.find_min' h_exists hLast
  refine ⟨j, hJ, ?_, Nat.find_spec h_exists⟩
  generalize he : j = t
  cases t with
  | zero => simpa using hK
  | succ i =>
    have hFail : ¬ k ≤ 2 * (2 ^ i * ell) := Nat.find_min h_exists
      (show i < Nat.find h_exists by change i < j; rw [he]; omega)
    rw [pow_succ, mul_assoc, mul_comm 2 ell, ← mul_assoc, mul_comm _ 2]
    exact Nat.lt_of_not_ge hFail

private theorem geometricalTail {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) (j : ℕ) :
    Real.exp (-c * (2 : ℝ) ^ j * T) ≤ Real.exp (-c * T) * Real.exp (-c) ^ j := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hJ : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast naturals_le_pow_two j
  have hMul : (j : ℝ) ≤ (j : ℝ) * T := by
    simpa using mul_le_mul_of_nonneg_left hT (show 0 ≤ (j : ℝ) by positivity)
  have hW : T + j ≤ (2 : ℝ) ^ j * T := by
    calc
      _ ≤ T + (j : ℝ) * T := by gcongr
      _ = (j + 1 : ℝ) * T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hW hc.le]

set_option maxHeartbeats 450000 in
/-- The dyadic-shell implication from the maximal Bernstein bound (5.3) to the
one-sided parabolic-envelope tail of Lemma 5.3. -/
theorem measure_parabolicDeviation_le_of_bernstein [IsProbabilityMeasure μ]
    (S : ℕ → Ω → ℝ) (N : ℕ) {b Q h c : ℝ} (hb : 0 < b) (hQ : 1 ≤ Q)
    (hh : 1 ≤ h) (hc : 0 < c)
    (hMax : ∀ (d : ℕ), 0 < d → ∀ u : ℝ, 0 < u →
      μ.real {ω | ∃ k ≤ d, u ≤ |S k ω|} ≤ 2 * Real.exp (-c * min (u ^ 2 / d) u)) :
    let κ := c * min (1 / 2) (min (b ^ 2 / 2) b)
    μ.real (parabolicDeviationEvent S N b Q h) ≤
      (2 + 2 * (1 - Real.exp (-κ))⁻¹) * Real.exp (-κ * min (h * Real.sqrt h) (h * Q)) := by
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hhpos : 0 < h := zero_lt_one.trans_le hh
  let T := min (h * Real.sqrt h) (h * Q)
  let δ := min (1 / 2) (min (b ^ 2 / 2) b)
  let κ := c * δ
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) hb)
  have hκ : 0 < κ := mul_pos hc hδ
  have hδA : δ ≤ 1 / 2 := min_le_left _ _
  have hδB : δ ≤ b ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδC : δ ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  have hS : 1 ≤ Real.sqrt h := Real.one_le_sqrt.mpr hh
  have hT : 1 ≤ T := le_min (one_le_mul_of_one_le_of_one_le hh hS)
    (one_le_mul_of_one_le_of_one_le hh hQ)
  have hSize : 1 ≤ Real.sqrt h * Q ^ 2 := one_le_mul_of_one_le_of_one_le hS (one_le_pow₀ hQ)
  let ell := ⌈Real.sqrt h * Q ^ 2⌉₊
  have hell : 0 < ell := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hSize)
  have hellL : Real.sqrt h * Q ^ 2 ≤ ell := Nat.le_ceil _
  have hellH : (ell : ℝ) ≤ 2 * Real.sqrt h * Q ^ 2 := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hSize)
    linarith
  let A : Set Ω := {ω | ∃ k ≤ ell, h * Q ≤ |S k ω|}
  let d (j : ℕ) := 2 ^ j * ell
  let B (j : ℕ) : Set Ω := {ω | ∃ k ≤ 2 * d j, b * (d j : ℝ) ^ 2 / Q ^ 3 ≤ |S k ω|}
  have hDpos (j : ℕ) : 0 < d j := Nat.mul_pos (pow_pos (by decide) _) hell
  have hA : μ.real A ≤ 2 * Real.exp (-κ * T) := by
    refine (hMax ell hell (h * Q) (mul_pos hhpos hQpos)).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hPow : δ * T ≤ min ((h * Q) ^ 2 / (ell : ℝ)) (h * Q) := by
      apply le_min
      · calc
          _ ≤ δ * (h * Real.sqrt h) := mul_le_mul_of_nonneg_left (min_le_left _ _) hδ.le
          _ ≤ (1 / 2) * (h * Real.sqrt h) := mul_le_mul_of_nonneg_right hδA (by positivity)
          _ = h * Real.sqrt h / 2 := by ring
          _ ≤ _ := centerRate hhpos (by exact_mod_cast hell) hellH
      · calc
          _ ≤ δ * (h * Q) := mul_le_mul_of_nonneg_left (min_le_right _ _) hδ.le
          _ ≤ (1 : ℝ) * (h * Q) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := one_mul _
    simpa only [κ, neg_mul, mul_assoc] using mul_le_mul_of_nonpos_left hPow (neg_nonpos.mpr hc.le)
  have hB (j : ℕ) : μ.real (B j) ≤ 2 * Real.exp (-κ * T) * Real.exp (-κ) ^ j := by
    have hdR : 0 < (d j : ℝ) := by exact_mod_cast hDpos j
    let u := b * (d j : ℝ) ^ 2 / Q ^ 3
    let R := (2 : ℝ) ^ j
    have hR : 1 ≤ R := by exact one_le_pow₀ (by norm_num)
    have hScale : R * Real.sqrt h * Q ^ 2 ≤ d j := by
      rw [show (d j : ℝ) = R * ell by simp [d, R], mul_assoc]
      exact mul_le_mul_of_nonneg_left hellL (by positivity)
    have hShell := shellRate hQpos hhpos hb hdR hR hScale
    have hPow : δ * R * T ≤ min (u ^ 2 / (2 * (d j : ℝ))) u := by
      apply le_min
      · calc
          _ ≤ δ * R * (h * Real.sqrt h) := by gcongr; exact min_le_left _ _
          _ ≤ (b ^ 2 / 2) * R * (h * Real.sqrt h) := by gcongr
          _ ≤ _ := hShell.1
      · calc
          _ ≤ δ * R * (h * Q) := by gcongr; exact min_le_right _ _
          _ ≤ b * R * (h * Q) := by gcongr
          _ ≤ _ := hShell.2
    refine (hMax (2 * d j) (Nat.mul_pos (by decide) (hDpos j)) u (by positivity)).trans ?_
    rw [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 2 * Real.exp (-κ * R * T) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        simpa only [κ, neg_mul, mul_assoc] using mul_le_mul_of_nonpos_left hPow (neg_nonpos.mpr hc.le)
      _ ≤ _ := by
        rw [mul_assoc 2 (Real.exp (-κ * T))]
        exact mul_le_mul_of_nonneg_left (geometricalTail hκ hT j) (by norm_num : 0 ≤ (2 : ℝ))
  have hCover : parabolicDeviationEvent S N b Q h ⊆ A ∪ ⋃ j ∈ Finset.range (N + 1), B j := by
    rintro ω ⟨k, hk, hOver⟩
    have hOver' : h < |S k ω| / Q - b * (k : ℝ) ^ 2 / Q ^ 4 := hOver
    by_cases hCentral : k ≤ ell
    · refine Or.inl ⟨k, hCentral, ((lt_div_iff₀ hQpos).mp ?_).le⟩
      linarith [show 0 ≤ b * (k : ℝ) ^ 2 / Q ^ 4 by positivity]
    · obtain ⟨j, hj, hL, hR⟩ := exists_dyadicShell hell (not_le.mp hCentral) hk
      refine Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), k, hR, ?_⟩⟩)
      have hShift : b * (k : ℝ) ^ 2 / Q ^ 4 < |S k ω| / Q := by linarith
      refine le_trans ?_ ((lt_div_iff₀ hQpos).mp hShift).le
      calc
        _ ≤ b * (k : ℝ) ^ 2 / Q ^ 3 := by gcongr
        _ = _ := by field_simp
  have hDecay : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ)
  have hGeo := hasSum_geometric_of_lt_one (Real.exp_pos (-κ)).le hDecay
  have hSum : (∑ j ∈ Finset.range (N + 1), Real.exp (-κ) ^ j) ≤ (1 - Real.exp (-κ))⁻¹ := by
    rw [← hGeo.tsum_eq]
    exact hGeo.summable.sum_le_tsum _ (fun _ _ => by positivity)
  change μ.real (parabolicDeviationEvent S N b Q h) ≤
    (2 + 2 * (1 - Real.exp (-κ))⁻¹) * Real.exp (-κ * T)
  calc
    _ ≤ μ.real A + ∑ j ∈ Finset.range (N + 1), μ.real (B j) :=
      (measureReal_mono hCover).trans ((measureReal_union_le _ _).trans
        (add_le_add_right (measureReal_biUnion_finset_le _ _) _))
    _ ≤ 2 * Real.exp (-κ * T) + ∑ j ∈ Finset.range (N + 1),
        2 * Real.exp (-κ * T) * Real.exp (-κ) ^ j :=
      add_le_add hA (Finset.sum_le_sum fun j _ => hB j)
    _ ≤ 2 * Real.exp (-κ * T) + 2 * Real.exp (-κ * T) * (1 - Real.exp (-κ))⁻¹ := by
      rw [← Finset.mul_sum]
      gcongr
    _ = _ := by ring

/-- Version of the parabolic-envelope bound for every nonnegative threshold. -/
theorem measure_parabolicDeviation_nonneg_le_of_bernstein [IsProbabilityMeasure μ]
    (S : ℕ → Ω → ℝ) (N : ℕ) {b Q h c : ℝ} (hb : 0 < b) (hQ : 1 ≤ Q)
    (hh : 0 ≤ h) (hc : 0 < c)
    (hMax : ∀ (d : ℕ), 0 < d → ∀ u : ℝ, 0 < u →
      μ.real {ω | ∃ k ≤ d, u ≤ |S k ω|} ≤ 2 * Real.exp (-c * min (u ^ 2 / d) u)) :
    let κ := c * min (1 / 2) (min (b ^ 2 / 2) b)
    let C := max (2 + 2 * (1 - Real.exp (-κ))⁻¹) (Real.exp κ)
    μ.real (parabolicDeviationEvent S N b Q h) ≤ C * Real.exp (-κ * min (h * Real.sqrt h) (h * Q)) := by
  dsimp only
  let κ := c * min (1 / 2) (min (b ^ 2 / 2) b)
  have hκ : 0 < κ := mul_pos hc (lt_min (by norm_num) (lt_min (by positivity) hb))
  by_cases hOne : 1 ≤ h
  · exact (measure_parabolicDeviation_le_of_bernstein S N hb hQ hOne hc hMax).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hRoot : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr (le_of_not_ge hOne)
    have hT : min (h * Real.sqrt h) (h * Q) ≤ 1 := (min_le_left _ _).trans <|
      (mul_le_mul_of_nonneg_left hRoot hh).trans (by simpa using le_of_not_ge hOne)
    calc
      _ ≤ 1 := measureReal_le_one
      _ = Real.exp κ * Real.exp (-κ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hT hκ.le]))
        (Real.exp_pos _).le ((Real.exp_pos _).le.trans (le_max_right _ _))

private theorem measure_centeredPrefix_max_at_depth (X : ℕ → Ω → ℝ)
    (hInd : iIndepFun X μ) (hM : ∀ j, Measurable (X j)) (d : ℕ) (hd : 0 < d)
    {C z0 u : ℝ} (hC : 0 < C) (hz0 : 0 < z0) (hu : 0 < u)
    (hInt : ∀ j z, |z| ≤ z0 → Integrable (fun ω => Real.exp (z * X j ω)) μ)
    (hMGF : ∀ j z, |z| ≤ z0 → mgf (X j) μ z ≤ Real.exp (C * z ^ 2)) :
    μ.real {ω | ∃ k ≤ d, u ≤ |centeredPrefix X k ω|} ≤
      2 * Real.exp (-(min (1 / (4 * C)) (z0 / 2)) * min (u ^ 2 / d) u) := by
  cases d with
  | zero => omega
  | succ d =>
    have hSet : {ω | ∃ k ≤ d + 1, u ≤ |centeredPrefix X k ω|} =
        {ω | ∃ k ≤ d, u ≤ |centeredPrefix X (k + 1) ω|} := by
      ext ω
      constructor
      · rintro ⟨k, hk, hU⟩
        cases k with
        | zero =>
          have : u ≤ 0 := by simpa [centeredPrefix] using hU
          exact (not_le_of_gt hu this).elim
        | succ k => exact ⟨k, by omega, hU⟩
      · rintro ⟨k, hk, hU⟩
        exact ⟨k + 1, by omega, hU⟩
    rw [hSet, Nat.cast_succ]
    exact measure_max_centeredPrefix_abs_ge_le_bernstein X hInd hM d hC hz0 hu.le hInt hMGF

private def reverseBefore (anchor j : ℕ) : ℕ :=
  if j < anchor then anchor - 1 - j else j

private theorem reverseBefore_injective (anchor : ℕ) : Function.Injective (reverseBefore anchor) := by
  apply Function.Involutive.injective
  intro j
  by_cases hj : j < anchor
  · have hRev : anchor - 1 - j < anchor := by omega
    simp only [reverseBefore, if_pos hj, if_pos hRev]
    omega
  · simp only [reverseBefore, if_neg hj]

omit [MeasurableSpace Ω] in
private theorem centeredPrefix_forward (X : ℕ → Ω → ℝ) (anchor k : ℕ) (ω : Ω) :
    centeredPrefix (fun i => X (anchor + i)) k ω =
      centeredPrefix X (anchor + k) ω - centeredPrefix X anchor ω := by
  simp only [centeredPrefix, Finset.sum_range_add, add_sub_cancel_left]

omit [MeasurableSpace Ω] in
private theorem centeredPrefix_backward (X : ℕ → Ω → ℝ) {anchor k : ℕ} (hk : k ≤ anchor) (ω : Ω) :
    centeredPrefix (fun i => X (reverseBefore anchor i)) k ω =
      centeredPrefix X anchor ω - centeredPrefix X (anchor - k) ω := by
  cases anchor with
  | zero =>
    have : k = 0 := by omega
    simp [this, centeredPrefix]
  | succ a =>
    unfold centeredPrefix
    have hRev : (∑ j ∈ Finset.range k, X (reverseBefore (a + 1) j) ω) =
        ∑ j ∈ Finset.range k, X (a - j) ω := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < a + 1 := (Finset.mem_range.mp hj).trans_le hk
      simp only [reverseBefore, if_pos hj', Nat.add_sub_cancel]
    rw [hRev, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_reflect (fun j => X j ω) 0 hk, Nat.sub_zero]
    try simp only [Nat.Ico_zero_eq_range]
    rw [
      ← Finset.sum_range_add_sum_Ico (fun j => X j ω) (Nat.sub_le (a + 1) k), add_sub_cancel_left]

/-- The event in Lemma 5.3 whose probability is bounded by the parabolic-tail estimate. -/
def anchoredDeviationEvent (X : ℕ → Ω → ℝ) (N anchor : ℕ) (b Q h : ℝ) : Set Ω :=
  {ω | ∃ r ≤ N, h < |centeredPrefix X r ω - centeredPrefix X anchor ω| / Q -
    b * ((r : ℝ) - (anchor : ℝ)) ^ 2 / Q ^ 4}

omit [MeasurableSpace Ω] in
private theorem anchoredDeviation_subset (X : ℕ → Ω → ℝ) (N anchor : ℕ) (ha : anchor ≤ N)
    (b Q h : ℝ) : anchoredDeviationEvent X N anchor b Q h ⊆
      parabolicDeviationEvent (centeredPrefix (fun i => X (anchor + i))) N b Q h ∪
      parabolicDeviationEvent (centeredPrefix (fun i => X (reverseBefore anchor i))) N b Q h := by
  rintro ω ⟨r, hr, hEvent⟩
  by_cases hR : anchor ≤ r
  · have hN : anchor + (r - anchor) = r := by omega
    have hK : r - anchor ≤ N := by omega
    refine Or.inl ⟨r - anchor, hK, ?_⟩
    rw [centeredPrefix_forward, hN, Nat.cast_sub hR]
    exact hEvent
  · have hR' : r ≤ anchor := by omega
    have hN : anchor - (anchor - r) = r := by omega
    have hK : anchor - r ≤ N := by omega
    refine Or.inr ⟨anchor - r, hK, ?_⟩
    rw [centeredPrefix_backward X (Nat.sub_le _ _) ω, hN, abs_sub_comm, Nat.cast_sub hR']
    rw [← neg_sub (r : ℝ) (anchor : ℝ), neg_sq]
    exact hEvent

/-- The tail bound of Lemma 5.3 for a finite sequence of independently sampled
probe increments, with arbitrary tilts in a compact positive set. -/
theorem exists_anchoredDeviation_tail (W : Weights) {Theta : Set ℝ}
    (hTheta : IsCompact Theta) (hPos : Theta ⊆ Ioi 0) {b : ℝ} (hb : 0 < b) :
    ∃ C > 0, ∃ c > 0, ∀ {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
      {N : ℕ} (lam : Fin N → ℝ) (hLam : ∀ j, lam j ∈ Theta)
      (X : Fin N → Ω' → ℕ), (∀ j, Measurable (X j)) → iIndepFun X ν →
      (∀ j, IdentDistrib (X j) id ν (stepPMF W (hPos (hLam j))).toMeasure) →
      ∀ (anchor : ℕ), anchor ≤ N → ∀ {Q h : ℝ}, 1 ≤ Q → 0 ≤ h →
      ν.real (anchoredDeviationEvent (finiteCenteredSteps W lam X) N anchor b Q h) ≤
        C * Real.exp (-c * min (h * Real.sqrt h) (h * Q)) := by
  obtain ⟨B, hB, z0, hz0, hBounds⟩ := exists_stepCenteredLogMGF_bound_compact W hTheta hPos
  let c0 := min (1 / (4 * B)) (z0 / 2)
  let c := c0 * min (1 / 2) (min (b ^ 2 / 2) b)
  let C0 := max (2 + 2 * (1 - Real.exp (-c))⁻¹) (Real.exp c)
  have hc0 : 0 < c0 := lt_min (by positivity) (by positivity)
  have hc : 0 < c := mul_pos hc0 (lt_min (by norm_num) (lt_min (by positivity) hb))
  have hC0 : 0 < C0 := (Real.exp_pos _).trans_le (le_max_right _ _)
  refine ⟨2 * C0, by positivity, c, hc, ?_⟩
  intro Ω' inst ν N lam hLam X hM hInd hLaw anchor hA Q h hQ hh
  letI : IsProbabilityMeasure ν := hInd.isProbabilityMeasure
  let Y := finiteCenteredSteps W lam X
  have hIndY : iIndepFun Y ν := iIndepFun_finiteCenteredSteps W lam X hInd
  have hMeasY := measurable_finiteCenteredSteps W lam X hM
  have hLocal := finiteCenteredSteps_mgf_bound W hPos hB.le hBounds lam hLam X (by infer_instance) hLaw
  have hSide (e : ℕ → ℕ) (he : Function.Injective e) :
      ν.real (parabolicDeviationEvent (centeredPrefix (fun i => Y (e i))) N b Q h) ≤
        C0 * Real.exp (-c * min (h * Real.sqrt h) (h * Q)) := by
    apply measure_parabolicDeviation_nonneg_le_of_bernstein _ _ hb hQ hh hc0
    intro d hd u hu
    exact measure_centeredPrefix_max_at_depth _ (hIndY.precomp he) (fun j => hMeasY (e j))
      d hd hB hz0 hu (fun j z hz => (hLocal (e j) z hz).1) (fun j z hz => (hLocal (e j) z hz).2)
  have hRight := hSide (anchor + ·) (fun _ _ h' => Nat.add_left_cancel h')
  have hLeft := hSide (reverseBefore anchor) (reverseBefore_injective anchor)
  refine (measureReal_mono (anchoredDeviation_subset Y N anchor hA b Q h)).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  rw [mul_assoc, two_mul]
  exact add_le_add hRight hLeft

/-- The nonnegative maximum of the parabolically penalized centered displacement. -/
def anchoredEnvelope (X : ℕ → Ω → ℝ) (N anchor : ℕ) (b Q : ℝ) (ω : Ω) : ℝ :=
  max 0 ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun r =>
    |centeredPrefix X r ω - centeredPrefix X anchor ω| / Q -
      b * ((r : ℝ) - (anchor : ℝ)) ^ 2 / Q ^ 4)

omit [MeasurableSpace Ω] in
theorem anchoredEnvelope_nonneg (X : ℕ → Ω → ℝ) (N anchor : ℕ) (b Q : ℝ) (ω : Ω) :
    0 ≤ anchoredEnvelope X N anchor b Q ω := le_max_left _ _

theorem measurable_anchoredEnvelope (X : ℕ → Ω → ℝ) (N anchor : ℕ) (b Q : ℝ)
    (hM : ∀ j, Measurable (X j)) : Measurable (anchoredEnvelope X N anchor b Q) := by
  have hPrefix (r : ℕ) : Measurable (centeredPrefix X r) :=
    (Finset.range r).measurable_fun_sum (fun j _ => hM j)
  exact measurable_const.max (Finset.measurable_range_sup'' fun r _ =>
    (((continuous_abs.measurable.comp ((hPrefix r).sub (hPrefix anchor))).div_const _).sub_const _))

omit [MeasurableSpace Ω] in
theorem anchoredEnvelope_tail_event (X : ℕ → Ω → ℝ) (N anchor : ℕ) (b Q : ℝ) {h : ℝ}
    (hh : 0 ≤ h) : {ω | h < anchoredEnvelope X N anchor b Q ω} = anchoredDeviationEvent X N anchor b Q h := by
  ext ω
  simp only [Set.mem_setOf_eq, anchoredEnvelope, anchoredDeviationEvent, lt_max_iff, not_lt.mpr hh,
    false_or, Finset.lt_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]

theorem exponentialMoment_of_exponentialTail [IsProbabilityMeasure μ] {V : Ω → ℝ}
    (hM : Measurable V) (hV : ∀ ω, 0 ≤ V ω) {a D : ℝ} (ha : 0 < a)
    (hTail : ∀ h : ℝ, 0 ≤ h → μ.real {ω | h < V ω} ≤ D * Real.exp (-(a + 1) * h)) :
    Integrable (fun ω => Real.exp (a * V ω)) μ ∧
      (∫ ω, Real.exp (a * V ω) ∂μ) ≤ max 1 D * Real.exp (2 * a + 1) / (1 - Real.exp (-1)) := by
  let A (j : ℕ) : Set Ω := {ω | (j : ℝ) ≤ V ω ∧ V ω < j + 1}
  let L := max 1 D * Real.exp (2 * a + 1)
  let f := fun ω => ENNReal.ofReal (Real.exp (a * V ω))
  have hA : (⋃ j, A j) = univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⌊V ω⌋₊, Nat.floor_le (hV ω), Nat.lt_floor_add_one _⟩
  have hMass (j : ℕ) : μ.real (A j) ≤ max 1 D * Real.exp (-(a + 1) * ((j : ℝ) - 1)) := by
    cases j with
    | zero =>
      have hE : 1 ≤ Real.exp (-(a + 1) * ((0 : ℕ) - (1 : ℝ))) := by
        rw [Real.one_le_exp_iff]
        norm_num
        linarith
      exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hE)
    | succ j =>
      have hSub : A (j + 1) ⊆ {ω | (j : ℝ) < V ω} := by
        intro ω hω
        have h : ((j + 1 : ℕ) : ℝ) ≤ V ω := hω.1
        rw [Nat.cast_add, Nat.cast_one] at h
        exact lt_of_lt_of_le (lt_add_one _) h
      calc
        _ ≤ μ.real {ω | (j : ℝ) < V ω} := measureReal_mono hSub
        _ ≤ D * Real.exp (-(a + 1) * (j : ℝ)) := hTail j (by positivity)
        _ ≤ _ := by rw [Nat.cast_succ, add_sub_cancel_right]; gcongr; exact le_max_right _ _
  have hOne (j : ℕ) : (∫⁻ ω in A j, f ω ∂μ) ≤ ENNReal.ofReal (L * Real.exp (-1) ^ j) := by
    let u := Real.exp (a * (j + 1 : ℝ))
    have hu : 0 < u := Real.exp_pos _
    calc
      _ ≤ ∫⁻ _ in A j, ENNReal.ofReal u ∂μ := by
        apply setLIntegral_mono measurable_const
        intro ω hω
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.2.le ha.le))
      _ = ENNReal.ofReal (u * μ.real (A j)) := by
        rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.ofReal_mul hu.le,
          Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (u * (max 1 D * Real.exp (-(a + 1) * ((j : ℝ) - 1)))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hMass j) hu.le)
      _ = _ := by
        congr 1
        dsimp only [u, L]
        rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        ring_nf
  have hGeo := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
  have hSum := hGeo.mul_left L
  have hMajorNonneg (j : ℕ) : 0 ≤ L * Real.exp (-1) ^ j := by
    exact mul_nonneg (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _))
      (Real.exp_pos _).le) (pow_nonneg (Real.exp_pos _).le _)
  have hBound : (∫⁻ ω, f ω ∂μ) ≤ ENNReal.ofReal (L * (1 - Real.exp (-1))⁻¹) := by
    rw [← Measure.restrict_univ (μ := μ), ← hA]
    exact (lintegral_iUnion_le A f).trans ((ENNReal.tsum_le_tsum hOne).trans_eq
      (by rw [← ENNReal.ofReal_tsum_of_nonneg hMajorNonneg hSum.summable, hSum.tsum_eq]))
  have hExpMeas : Measurable (fun ω => Real.exp (a * V ω)) := ((measurable_const.mul hM).exp)
  have hExp : Integrable (fun ω => Real.exp (a * V ω)) μ := by
    refine ⟨hExpMeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp only [Real.enorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    exact hBound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hExp, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) hExpMeas.aestronglyMeasurable]
  have hBound' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rw [ENNReal.toReal_ofReal (by
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.exp_pos _).le)
      (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))))] at hBound'
  exact hBound'.trans_eq (by rw [div_eq_mul_inv])

/-- Uniform exponential moments of the envelope for sufficiently large scale,
with constants independent of the mesh size, the anchor and the tilt sequence. -/
theorem exists_anchoredEnvelope_exponentialMoment (W : Weights) {Theta : Set ℝ}
    (hTheta : IsCompact Theta) (hPos : Theta ⊆ Ioi 0) {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    ∃ Q0 ≥ 1, ∃ M > 0, ∀ {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
      {N : ℕ} (lam : Fin N → ℝ) (hLam : ∀ j, lam j ∈ Theta)
      (X : Fin N → Ω' → ℕ), (∀ j, Measurable (X j)) → iIndepFun X ν →
      (∀ j, IdentDistrib (X j) id ν (stepPMF W (hPos (hLam j))).toMeasure) →
      ∀ (anchor : ℕ), anchor ≤ N → ∀ {Q : ℝ}, Q0 ≤ Q →
      let V := anchoredEnvelope (finiteCenteredSteps W lam X) N anchor b Q
      Integrable (fun ω => Real.exp (a * V ω)) ν ∧ (∫ ω, Real.exp (a * V ω) ∂ν) ≤ M := by
  obtain ⟨C, hC, c, hc, hTail⟩ := exists_anchoredDeviation_tail W hTheta hPos hb
  let Q0 := max 1 ((a + 1) / c)
  let h0 := Q0 ^ 2
  let D := max C (Real.exp ((a + 1) * h0))
  have hQ0 : 1 ≤ Q0 := le_max_left _ _
  have hcQ0 : a + 1 ≤ c * Q0 := (div_le_iff₀' hc).mp (le_max_right _ _)
  let M := max 1 D * Real.exp (2 * a + 1) / (1 - Real.exp (-1))
  have hMpos : 0 < M := by
    refine div_pos (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (Real.exp_pos _)) ?_
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨Q0, hQ0, M, hMpos, ?_⟩
  intro Ω' inst ν N lam hLam X hM hInd hLaw anchor hAnchor Q hQ
  letI : IsProbabilityMeasure ν := hInd.isProbabilityMeasure
  let V := anchoredEnvelope (finiteCenteredSteps W lam X) N anchor b Q
  have hVM : Measurable V := measurable_anchoredEnvelope _ _ _ _ _
    (measurable_finiteCenteredSteps W lam X hM)
  apply exponentialMoment_of_exponentialTail hVM (anchoredEnvelope_nonneg _ _ _ _ _) ha
  intro h hh
  by_cases hLarge : h0 ≤ h
  · have hSqrt : Q0 ≤ Real.sqrt h :=
      (Real.le_sqrt (zero_le_one.trans hQ0) hh).mpr hLarge
    have hLo : h * Q0 ≤ min (h * Real.sqrt h) (h * Q) := le_min
      (mul_le_mul_of_nonneg_left hSqrt hh) (mul_le_mul_of_nonneg_left hQ hh)
    have hE : (a + 1) * h ≤ c * min (h * Real.sqrt h) (h * Q) := by
      calc
        _ ≤ (c * Q0) * h := mul_le_mul_of_nonneg_right hcQ0 hh
        _ = c * (h * Q0) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLo hc.le
    rw [anchoredEnvelope_tail_event _ _ _ _ _ hh]
    refine (hTail lam hLam X hM hInd hLaw anchor hAnchor (hQ0.trans hQ) hh).trans ?_
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (hC.le.trans (le_max_left _ _))
  · have hExp : Real.exp ((a + 1) * h) ≤ Real.exp ((a + 1) * h0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hLarge) (by positivity))
    calc
      _ ≤ 1 := measureReal_le_one
      _ = Real.exp ((a + 1) * h) * Real.exp (-(a + 1) * h) := by rw [← Real.exp_add]; ring_nf; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hExp.trans (le_max_right _ _)) (Real.exp_pos _).le

end

end SixVertexJams.Probe
