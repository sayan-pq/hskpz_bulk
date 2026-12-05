module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Dyadic chaining on a continuous path -/

public section

open Filter Real Set
open scoped Topology BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The dyadic point with index `k` at level `n`. -/
@[expose] noncomputable def dyadicPathPoint (n k : ℕ) : ℝ := (k:ℝ)/(2:ℝ)^n

theorem dyadicPathPoint_mem_unitInterval {n k : ℕ} (hk : k ≤ 2^n) :
    dyadicPathPoint n k ∈ Icc (0:ℝ) 1 := by
  unfold dyadicPathPoint
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  simpa only [one_mul,Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_le.mpr hk : (k:ℝ) ≤ ↑(2^n:ℕ))

private theorem dyadicPathPoint_double (n k : ℕ) : dyadicPathPoint (n+1) (2*k) = dyadicPathPoint n k := by
  unfold dyadicPathPoint
  push_cast
  rw [pow_succ]
  field_simp

private theorem dyadicPathPoint_floor_tendsto (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n : ℕ ↦ dyadicPathPoint n ⌊y*(2:ℝ)^n⌋₊) atTop (𝓝[Icc (0:ℝ) 1] y) := by
  let k (n : ℕ) := ⌊y*(2:ℝ)^n⌋₊
  have hp (n : ℕ) : 0 < (2:ℝ)^n := by positivity
  have hk (n : ℕ) : k n ≤ 2^n := by
    change ⌊y*(2:ℝ)^n⌋₊ ≤ 2^n
    have h := (Nat.floor_le (mul_nonneg hy.1 (hp n).le)).trans
      (mul_le_of_le_one_left (hp n).le hy.2)
    exact_mod_cast h
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall fun n ↦ dyadicPathPoint_mem_unitInterval (hk n)⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hI : Tendsto (fun n : ℕ ↦ ((2:ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  apply squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hI
  intro n
  have h₁ : (k n : ℝ) ≤ y*(2:ℝ)^n := Nat.floor_le (mul_nonneg hy.1 (hp n).le)
  have h₂ : y*(2:ℝ)^n < (k n : ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : dyadicPathPoint n (k n) ≤ y := (div_le_iff₀ (hp n)).mpr h₁
  change ‖dyadicPathPoint n (k n)-y‖ ≤ _
  rw [Real.norm_of_nonpos (sub_nonpos.mpr h₃),neg_sub,sub_le_iff_le_add]
  rw [add_comm]
  have he : (dyadicPathPoint n (k n)+((2:ℝ)^n)⁻¹)*(2:ℝ)^n = (k n : ℝ)+1 := by
    unfold dyadicPathPoint
    rw [add_mul,div_mul_cancel₀ _ (hp n).ne',inv_mul_cancel₀ (hp n).ne']
  exact le_of_mul_le_mul_right (h₂.le.trans_eq he.symm) (hp n)

/-- Bounds on all adjacent dyadic increments, with geometrically decaying
thresholds, control the supremum of a continuous path relative to its start. -/
theorem norm_path_sub_origin_le_of_dyadic (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0:ℝ) 1))
    {M q : ℝ} (hM : 0 ≤ M) (hq : 0 ≤ q) (hq₁ : q < 1)
    (h : ∀ n k : ℕ, k < 2^n → ‖f (dyadicPathPoint n (k+1))-f (dyadicPathPoint n k)‖ ≤ M*q^n)
    (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : ‖f y-f 0‖ ≤ M/(1-q) := by
  have hDyadic (n k : ℕ) (hk : k ≤ 2^n) :
      ‖f (dyadicPathPoint n k)-f 0‖ ≤ ∑ j ∈ Finset.range (n+1), M*q^j := by
    induction n generalizing k with
    | zero =>
      have hk' : k = 0 ∨ k = 1 := by simpa only [pow_zero] using Nat.le_one_iff_eq_zero_or_eq_one.mp hk
      rcases hk' with rfl | rfl
      · simpa [dyadicPathPoint] using hM
      · simpa [dyadicPathPoint] using h 0 0 (by decide)
    | succ n ih =>
      have hparent : k/2 ≤ 2^n := by
        rw [pow_succ] at hk
        omega
      have hsplit : 2*(k/2)+k%2 = k := Nat.div_add_mod k 2
      rw [Finset.sum_range_succ]
      by_cases hk₀ : k % 2 = 0
      · have he : dyadicPathPoint (n+1) k = dyadicPathPoint n (k/2) := by
          have he : 2*(k/2) = k := by omega
          nth_rw 1 [← he]
          exact dyadicPathPoint_double n (k/2)
        rw [he]
        exact (ih _ hparent).trans (le_add_of_nonneg_right (mul_nonneg hM (pow_nonneg hq _)))
      · have he : 2*(k/2)+1 = k := by omega
        have hInc : ‖f (dyadicPathPoint (n+1) k)-f (dyadicPathPoint n (k/2))‖ ≤ M*q^(n+1) := by
          have hlt : 2*(k/2) < 2^(n+1) := by omega
          simpa only [he,dyadicPathPoint_double] using h (n+1) (2*(k/2)) hlt
        refine (norm_sub_le_norm_sub_add_norm_sub _ (f (dyadicPathPoint n (k/2))) _).trans ?_
        exact (add_le_add hInc (ih _ hparent)).trans_eq (add_comm _ _)
  have hB (n : ℕ) : (∑ j ∈ Finset.range (n+1), M*q^j) ≤ M/(1-q) := by
    have hs := (summable_geometric_of_lt_one hq hq₁).mul_left M
    refine (hs.sum_le_tsum _ (fun j _ ↦ mul_nonneg hM (pow_nonneg hq _))).trans_eq ?_
    rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq₁,div_eq_mul_inv]
  have ht := (hf y hy).tendsto.comp (dyadicPathPoint_floor_tendsto y hy)
  have hNorm := (ht.sub (tendsto_const_nhds (x := f 0))).norm
  apply le_of_tendsto' hNorm
  intro n
  have hk : ⌊y*(2:ℝ)^n⌋₊ ≤ 2^n := by
    have h := (Nat.floor_le (mul_nonneg hy.1 (by positivity))).trans
      (mul_le_of_le_one_left (by positivity : 0 ≤ (2:ℝ)^n) hy.2)
    exact_mod_cast h
  exact (hDyadic n _ hk).trans (hB n)

end HalfSpaceKPZ.Polymer
