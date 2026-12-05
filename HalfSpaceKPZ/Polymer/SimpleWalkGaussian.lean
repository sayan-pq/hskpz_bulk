module

public import HalfSpaceKPZ.Polymer.SimpleWalkLocalLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform Gaussian upper bound for the simple-walk kernel -/

public section

open Real Set

namespace HalfSpaceKPZ.Polymer

private theorem entropy_neg (u : ℝ) : entropy (-u) = entropy u := by
  unfold entropy
  rw [← sub_eq_add_neg, sub_neg_eq_add]
  ring

private theorem hasDerivAt_entropy_sub_sq {u : ℝ} (hlo : -1 < u) (hhi : u < 1) :
    HasDerivAt (fun z ↦ entropy z - z ^ 2 / 2)
      (1 / 2 * log ((1 + u) / (1 - u)) - u) u := by
  have huplus : 0 < 1 + u := by linarith
  have huminus : 0 < 1 - u := by linarith
  have hplus : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 u := (hasDerivAt_id u).const_add _
  have hminus : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) u := (hasDerivAt_id u).const_sub _
  unfold entropy
  refine ((((hplus.mul (hplus.log huplus.ne')).add
    (hminus.mul (hminus.log huminus.ne'))).div_const 2).sub
    ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv ?_
  rw [log_div huplus.ne' huminus.ne']
  field_simp [huplus.ne', huminus.ne']
  ring

private theorem sq_div_two_le_entropy_of_nonneg {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    u ^ 2 / 2 ≤ entropy u := by
  let F : ℝ → ℝ := fun z ↦ entropy z - z ^ 2 / 2
  let F' : ℝ → ℝ := fun z ↦ 1 / 2 * log ((1 + z) / (1 - z)) - z
  have hd (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : HasDerivAt F (F' x) x :=
    hasDerivAt_entropy_sub_sq (by linarith [hx.1]) hx.2
  have hm : MonotoneOn F (Ico (0 : ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _) (f' := F')
    · exact fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Ico (0 : ℝ) 1 := interior_subset hx
      have h := sum_range_le_log_div hx'.1 hx'.2 1
      norm_num [Finset.sum_range_succ] at h
      exact sub_nonneg.mpr h
  have hF0 : F 0 = 0 := by simp [F, entropy]
  have hx := hm (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 from ⟨le_rfl, zero_lt_one⟩) ⟨hu, hu1⟩ hu
  rw [hF0] at hx
  exact sub_nonneg.mp hx

/-- The entropy penalty is at least Gaussian, throughout its open domain. -/
theorem sq_div_two_le_entropy {u : ℝ} (hu : |u| < 1) : u ^ 2 / 2 ≤ entropy u := by
  rcases le_or_gt 0 u with hu0 | hu0
  · exact sq_div_two_le_entropy_of_nonneg hu0 ((le_abs_self _).trans_lt hu)
  · have h := sq_div_two_le_entropy_of_nonneg (neg_nonneg.mpr hu0.le) ((neg_le_abs _).trans_lt hu)
    simpa only [neg_sq, entropy_neg] using h

private noncomputable def ratioBound : ℝ := max (Stirling.stirlingSeq 1 / π) 1

private theorem one_le_ratioBound : 1 ≤ ratioBound := le_max_right _ _
private theorem ratioBound_pos : 0 < ratioBound := zero_lt_one.trans_le one_le_ratioBound

private theorem stirling_ratio_le (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    Stirling.stirlingSeq (k + l) / (Stirling.stirlingSeq k * Stirling.stirlingSeq l) ≤
      ratioBound := by
  have hn : 0 < k + l := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k + l = m + 1 := ⟨k + l - 1, by omega⟩
  have htop : Stirling.stirlingSeq (k + l) ≤ Stirling.stirlingSeq 1 := by
    simpa only [hm, Function.comp_apply, Nat.succ_eq_add_one, zero_add] using
      Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hsk := Stirling.sqrt_pi_le_stirlingSeq hk.ne'
  have hsl := Stirling.sqrt_pi_le_stirlingSeq hl.ne'
  have hbot : π ≤ Stirling.stirlingSeq k * Stirling.stirlingSeq l := by
    rw [← mul_self_sqrt pi_nonneg]
    exact mul_le_mul hsk hsl (sqrt_nonneg _) ((sqrt_nonneg _).trans hsk)
  have hs1 : 0 < Stirling.stirlingSeq 1 := Stirling.stirlingSeq'_pos 0
  have hboth : 0 < Stirling.stirlingSeq k * Stirling.stirlingSeq l := pi_pos.trans_le hbot
  calc
    _ ≤ Stirling.stirlingSeq 1 / (Stirling.stirlingSeq k * Stirling.stirlingSeq l) :=
      div_le_div_of_nonneg_right htop hboth.le
    _ ≤ Stirling.stirlingSeq 1 / π :=
      div_le_div_of_nonneg_left hs1.le pi_pos hbot
    _ ≤ ratioBound := le_max_left _ _

private theorem exp_neg_le_four_div_sqrt {n : ℝ} (hn : 0 < n) :
    exp (-n / 16) ≤ 4 / sqrt n := by
  have hs : sqrt n / 4 ≤ n / 16 + 1 := by
    nlinarith [sq_nonneg (sqrt n / 4 - 1 / 2), sq_sqrt hn.le]
  have h := hs.trans (add_one_le_exp (n / 16))
  apply (le_div_iff₀ (sqrt_pos.mpr hn)).2
  rw [show -n / 16 = -(n / 16) by ring, exp_neg, inv_mul_eq_div]
  exact (div_le_iff₀ (exp_pos _)).2 (by linarith)

private theorem gaussian_tail_absorb {n d : ℝ} (hn : 0 < n)
    (hd : n / 16 ≤ d ^ 2 / (4 * n)) :
    exp (-(d ^ 2) / (2 * n)) ≤ 4 / sqrt n * exp (-(d ^ 2) / (4 * n)) := by
  have hstep : exp (-(d ^ 2) / (4 * n)) ≤ 4 / sqrt n :=
    (exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hd)).trans
      (exp_neg_le_four_div_sqrt hn)
  rw [show -(d ^ 2) / (2 * n) = -(d ^ 2) / (4 * n) + -(d ^ 2) / (4 * n) by ring,
    exp_add]
  exact mul_le_mul_of_nonneg_right hstep (exp_pos _).le

private theorem boundary_binomial_gaussian (n : ℕ) {d : ℝ} (hn : 0 < n)
    (hd : d ^ 2 = (n : ℝ) ^ 2) :
    (1 / 2 : ℝ) ^ n ≤ 4 / sqrt (n : ℝ) * exp (-(d ^ 2) / (4 * (n : ℝ))) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : (1 / 2 : ℝ) ≤ log 2 := by
    have h := le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num)
    norm_num at h
    linarith
  have hp : (1 / 2 : ℝ) ^ n ≤ exp (-(d ^ 2) / (2 * (n : ℝ))) := by
    rw [← exp_log (show 0 < (1 / 2 : ℝ) ^ n from by positivity), log_pow, log_div one_ne_zero
      (by norm_num : (2 : ℝ) ≠ 0), log_one]
    apply exp_le_exp.mpr
    rw [hd, show -(n : ℝ) ^ 2 / (2 * (n : ℝ)) = -(n : ℝ) / 2 by
      field_simp [hnr.ne']]
    nlinarith
  refine hp.trans (gaussian_tail_absorb hnr ?_)
  apply (le_div_iff₀ (by positivity)).2
  rw [hd]
  nlinarith

private theorem sqrt_ratio_center {k l n : ℝ} (hn : 0 < n)
    (hk : n / 4 ≤ k) (hl : n / 4 ≤ l) :
    sqrt (2 * n) / (sqrt (2 * k) * sqrt (2 * l)) ≤ 4 / sqrt n := by
  have hkl : sqrt (n / 2) * sqrt (n / 2) ≤ sqrt (2 * k) * sqrt (2 * l) :=
    mul_le_mul (sqrt_le_sqrt (by linarith)) (sqrt_le_sqrt (by linarith))
      (sqrt_nonneg _) (sqrt_nonneg _)
  calc
    _ ≤ sqrt (2 * n) / (sqrt (n / 2) * sqrt (n / 2)) :=
      div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity) hkl
    _ = 2 * sqrt 2 / sqrt n := by
      rw [mul_self_sqrt (by positivity), sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hnroot : sqrt n ≠ 0 := by positivity
      field_simp [hn.ne', hnroot]
      nlinarith [sq_sqrt hn.le]
    _ ≤ 4 / sqrt n := by
      apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
      have h2 : sqrt (2 : ℝ) ≤ 2 := (sqrt_le_iff).2 (by constructor <;> norm_num)
      linarith

private theorem sqrt_ratio_tail {k l n : ℝ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hn : n = k + l) :
    sqrt (2 * n) / (sqrt (2 * k) * sqrt (2 * l)) ≤ 1 := by
  have hp : 0 ≤ 2 * k := by positivity
  have hq : 0 ≤ 2 * l := by positivity
  apply div_le_one_of_le₀ _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [← sqrt_mul hp]
  apply sqrt_le_sqrt
  nlinarith [mul_nonneg (show 0 ≤ k - 1 by linarith) (show 0 ≤ l - 1 by linarith)]

private theorem choose_mass_le_gaussian (k l : ℕ) (hn : 0 < k + l) :
    ((1 / 2 : ℝ) ^ (k + l)) * ((k + l).choose k : ℝ) ≤
      (4 * ratioBound) / sqrt ((k + l : ℕ) : ℝ) *
        exp (-(((k : ℝ) - (l : ℝ)) ^ 2) / (4 * ((k + l : ℕ) : ℝ))) := by
  let n := k + l
  let d := (k : ℝ) - (l : ℝ)
  let u := d / (n : ℝ)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn_cast : (n : ℝ) = (k : ℝ) + (l : ℝ) := by simp [n]
  change (1 / 2 : ℝ) ^ n * (n.choose k : ℝ) ≤
    4 * ratioBound / sqrt (n : ℝ) * exp (-(d ^ 2) / (4 * (n : ℝ)))
  by_cases hk : k = 0
  · have hq : n.choose k = 1 := by simp [hk]
    have hd : d ^ 2 = (n : ℝ) ^ 2 := by simp [d, n, hk]
    rw [hq, Nat.cast_one, mul_one]
    refine (boundary_binomial_gaussian n hn hd).trans ?_
    gcongr
    linarith [one_le_ratioBound]
  by_cases hl : l = 0
  · have hq : n.choose k = 1 := by simp [n, hl]
    have hd : d ^ 2 = (n : ℝ) ^ 2 := by simp [d, n, hl]
    rw [hq, Nat.cast_one, mul_one]
    refine (boundary_binomial_gaussian n hn hd).trans ?_
    gcongr
    linarith [one_le_ratioBound]
  have hk₀ : 0 < k := Nat.pos_of_ne_zero hk
  have hl₀ : 0 < l := Nat.pos_of_ne_zero hl
  have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₀
  have hl₁ : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl₀
  have habsd : |d| < (n : ℝ) := by
    rw [abs_lt, hn_cast]
    dsimp [d]
    constructor <;> linarith
  have habsu : |u| < 1 := by
    rw [show u = d / (n : ℝ) from rfl, abs_div, abs_of_pos hnr, div_lt_one₀ hnr]
    exact habsd
  have he : exp (-(n : ℝ) * entropy u) ≤ exp (-(d ^ 2) / (2 * (n : ℝ))) := by
    apply exp_le_exp.mpr
    have hb := mul_le_mul_of_nonneg_left (sq_div_two_le_entropy habsu) hnr.le
    have hv : (n : ℝ) * (u ^ 2 / 2) = d ^ 2 / (2 * (n : ℝ)) := by
      dsimp [u]
      field_simp [hnr.ne']
    rw [hv] at hb
    simpa only [neg_div, neg_mul] using neg_le_neg hb
  have hmass : (1 / 2 : ℝ) ^ n * (n.choose k : ℝ) =
    Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq l) *
      (sqrt (2 * (n : ℝ)) / (sqrt (2 * (k : ℝ)) * sqrt (2 * (l : ℝ)))) *
      exp (-(n : ℝ) * entropy u) :=
    choose_mass_stirling k l hk₀ hl₀
  rw [hmass]
  have hR := ratioBound_pos
  have hr := stirling_ratio_le k l hk₀ hl₀
  by_cases hcenter : |u| ≤ 1 / 2
  · have ha := abs_le.mp hcenter
    have hleft := (le_div_iff₀ hnr).1 ha.1
    have hright := (div_le_iff₀ hnr).1 ha.2
    have hk' : (n : ℝ) / 4 ≤ (k : ℝ) := by dsimp [d] at hleft; linarith
    have hl' : (n : ℝ) / 4 ≤ (l : ℝ) := by dsimp [d] at hright; linarith
    have hroot := sqrt_ratio_center hnr hk' hl'
    have hd : exp (-(d ^ 2) / (2 * (n : ℝ))) ≤ exp (-(d ^ 2) / (4 * (n : ℝ))) := by
      apply exp_le_exp.mpr
      have hh : d ^ 2 / (4 * (n : ℝ)) ≤ d ^ 2 / (2 * (n : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      simpa only [neg_div] using neg_le_neg hh
    calc
      _ ≤ ratioBound * (4 / sqrt (n : ℝ)) * exp (-(d ^ 2) / (4 * (n : ℝ))) := by
        exact mul_le_mul (mul_le_mul hr hroot (by positivity) hR.le) (he.trans hd)
          (exp_pos _).le (by positivity)
      _ = _ := by ring
  · have ha : (n : ℝ) / 2 ≤ |d| := by
      have ht : 1 / 2 < |u| := lt_of_not_ge hcenter
      rw [show u = d / (n : ℝ) from rfl, abs_div, abs_of_pos hnr] at ht
      have hh := (lt_div_iff₀ hnr).1 ht
      linarith
    have hsq : (n : ℝ) / 16 ≤ d ^ 2 / (4 * (n : ℝ)) := by
      have hh := (sq_le_sq).2 (show |(n : ℝ) / 2| ≤ |d| from by
        rw [abs_of_nonneg (by positivity)]; exact ha)
      apply (le_div_iff₀ (by positivity)).2
      nlinarith
    have hroot := sqrt_ratio_tail hk₁ hl₁ hn_cast
    calc
      _ ≤ ratioBound * 1 * exp (-(d ^ 2) / (2 * (n : ℝ))) := by
        exact mul_le_mul (mul_le_mul hr hroot (by positivity) hR.le) he
          (exp_pos _).le (by positivity)
      _ ≤ ratioBound * 1 * (4 / sqrt (n : ℝ) * exp (-(d ^ 2) / (4 * (n : ℝ)))) := by
        exact mul_le_mul_of_nonneg_left (gaussian_tail_absorb hnr hsq) (by positivity)
      _ = _ := by ring

/-- A global Gaussian upper bound for the full-line walk with the lattice parity factor absorbed
in the absolute constant. -/
theorem simpleWalkMass_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ j : ℤ,
      simpleWalkMass n j ≤ C / sqrt (n : ℝ) * exp (-(j : ℝ) ^ 2 / (4 * (n : ℝ))) := by
  have hR := ratioBound_pos
  refine ⟨4 * ratioBound, by positivity, ?_⟩
  intro n hn j
  by_cases hout : (n : ℤ) < |j|
  · rw [simpleWalkMass_eq_zero_of_outside _ _ hout]
    positivity
  by_cases hpar : Even ((n : ℤ) + j)
  · obtain ⟨r, hr⟩ := hpar
    have hrange := abs_le.mp (le_of_not_gt hout)
    let k := r.toNat
    let l := n - k
    have hrr : (k : ℤ) = r := Int.toNat_of_nonneg (by omega)
    have hk : k ≤ n := by omega
    have hkl : k + l = n := Nat.add_sub_of_le hk
    have hj : j = 2 * (k : ℤ) - (n : ℤ) := by omega
    have hj' : (j : ℝ) = (k : ℝ) - (l : ℝ) := by
      have hi : j = (k : ℤ) - (l : ℤ) := by omega
      exact_mod_cast hi
    have hq : simpleWalkMass n j = (1 / 2 : ℝ) ^ n * (n.choose k : ℝ) := by
      rw [hj, simpleWalkMass_eq_choose]
    rw [hq, hj']
    simpa only [hkl] using choose_mass_le_gaussian k l (hkl ▸ hn)
  · rw [simpleWalkMass_eq_zero_of_not_even _ _ hpar]
    positivity

/-- The full and killed transitions share the same uniform Gaussian envelope. -/
theorem full_and_killedTransition_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (i j : ℤ), 0 ≤ i → 0 ≤ j →
      walkTransitionMass .full n i j ≤ C / sqrt n * exp (-((j - i : ℤ) : ℝ) ^ 2 / (4 * n)) ∧
      walkTransitionMass .killed n i j ≤ C / sqrt n * exp (-((j - i : ℤ) : ℝ) ^ 2 / (4 * n)) := by
  obtain ⟨C, hC, hgauss⟩ := simpleWalkMass_le_gaussian
  refine ⟨C, hC, fun n hn i j hi hj ↦ ?_⟩
  rw [walkTransitionMass_full, walkTransitionMass_killed_nonneg hi hj]
  exact ⟨hgauss n hn _, (sub_le_self _ (simpleWalkMass_nonneg n _)).trans (hgauss n hn _)⟩

end HalfSpaceKPZ.Polymer
