module

public import HalfSpaceKPZ.Probability.DyadicCover
public import HalfSpaceKPZ.Probability.GeometricRegularity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hölder modifications from uniform polynomial tails -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- A uniform polynomial increment tail, expressed through the distance of
the two parameter values. -/
@[expose] def UniformIncrementTail {D Ω : Type*} [PseudoMetricSpace D] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : D → Ω → ℝ) (M β p : ℝ) : Prop :=
  ∀ x y τ, 0 < τ →
    μ {ω | τ < dist (X x ω) (X y ω)} ≤ ENNReal.ofReal (M * dist x y ^ β / τ ^ p)

private theorem measure_nearGridPairs_le {D Ω : Type*} [PseudoMetricSpace D] [MeasurableSpace Ω]
    {μ : Measure Ω} {X : D → Ω → ℝ} {M β p α : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (hTail : UniformIncrementTail μ X M β p) {N P : ℕ}
    (g : Fin N → D) (f : Fin P → D) (n : ℕ) :
    μ {ω | ∃ i j, dist (g i) (f j) ≤ 3 * (1/2:ℝ)^n ∧
      (((1/2:ℝ)^α)^n) < dist (X (g i) ω) (X (f j) ω)} ≤
      (N : ℝ≥0∞) * (P : ℝ≥0∞) * ENNReal.ofReal (M * 3^β * (((1/2:ℝ)^(β-α*p))^n)) := by
  let E (i : Fin N) (j : Fin P) := {ω | dist (g i) (f j) ≤ 3 * (1/2:ℝ)^n ∧
    (((1/2:ℝ)^α)^n) < dist (X (g i) ω) (X (f j) ω)}
  let A := ENNReal.ofReal (M * 3^β * (((1/2:ℝ)^(β-α*p))^n))
  have hE (i j) : μ (E i j) ≤ A := by
    by_cases h : dist (g i) (f j) ≤ 3 * (1/2:ℝ)^n
    · have hpos : 0 < (((1/2:ℝ)^α)^n) := by positivity
      have hB := hTail (g i) (f j) _ hpos
      simp only [E, h, true_and]
      refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ M * (3 * (1/2:ℝ)^n)^β / ((((1/2:ℝ)^α)^n)^p) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg h hβ) hM)
            (Real.rpow_nonneg hpos.le _)
        _ = _ := by
          have hr : (0:ℝ) < 1/2 := by norm_num
          have hnum : (((1/2:ℝ)^n)^β) = (1/2:ℝ)^((n:ℝ)*β) := by
            rw [Real.rpow_mul hr.le, Real.rpow_natCast]
          have hden : ((((1/2:ℝ)^α)^n)^p) = (1/2:ℝ)^(α*((n:ℝ)*p)) := by
            rw [Real.rpow_mul hr.le, Real.rpow_mul (Real.rpow_nonneg hr.le α), Real.rpow_natCast]
          rw [Real.mul_rpow (by norm_num) (by positivity), hnum, hden, ← mul_assoc, mul_div_assoc,
            ← Real.rpow_sub hr, ← Real.rpow_mul_natCast hr.le]
          congr 2
          ring
    · have hz : E i j = ∅ := by
        ext ω
        exact ⟨fun hω ↦ (h hω.1).elim, fun hω ↦ hω.elim⟩
      rw [hz, measure_empty]
      exact zero_le
  have hU : {ω | ∃ i j, dist (g i) (f j) ≤ 3*(1/2:ℝ)^n ∧
        (((1/2:ℝ)^α)^n) < dist (X (g i) ω) (X (f j) ω)} =
        ⋃ i, ⋃ j, E i j := by ext ω; simp [E]
  rw [hU]
  calc
    _ ≤ ∑' i : Fin N, ∑' j : Fin P, μ (E i j) :=
      (measure_iUnion_le _).trans (tsum_le_tsum fun _ ↦ measure_iUnion_le _)
    _ ≤ ∑' _ : Fin N, ∑' _ : Fin P, A :=
      tsum_le_tsum fun i ↦ tsum_le_tsum fun j ↦ hE i j
    _ = _ := by simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc, A]

/-- A uniform increment tail bounds the probability of each exceptional
grid event by a geometric sequence. -/
theorem measure_geometricGridBadEvent_le
    {D Ω : Type*} [PseudoMetricSpace D] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : D → Ω → ℝ} {M β p α : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (hTail : UniformIncrementTail μ X M β p) (L R : ℕ)
    (grid : ∀ n, Fin (L * R^n) → D) (n : ℕ) :
    μ (geometricGridBadEvent X grid (1/2:ℝ) α n) ≤
      ENNReal.ofReal ((L:ℝ)^2 * (1+R) * (M * 3^β) * ((R:ℝ)^2 * (1/2:ℝ)^(β-α*p))^n) := by
  have hm₁ := measure_nearGridPairs_le hM hβ hTail (grid n) (grid n) n (α := α)
  have hm₂ := measure_nearGridPairs_le hM hβ hTail (grid n) (grid (n+1)) n (α := α)
  have hUnion : geometricGridBadEvent X grid (1/2:ℝ) α n =
      {ω | ∃ i j, dist (grid n i) (grid n j) ≤ 3 * (1/2:ℝ)^n ∧
        (((1/2:ℝ)^α)^n) < dist (X (grid n i) ω) (X (grid n j) ω)} ∪
      {ω | ∃ i j, dist (grid n i) (grid (n+1) j) ≤ 3 * (1/2:ℝ)^n ∧
        (((1/2:ℝ)^α)^n) < dist (X (grid n i) ω) (X (grid (n+1) j) ω)} := rfl
  rw [hUnion]
  refine (measure_union_le _ _).trans ((add_le_add hm₁ hm₂).trans_eq ?_)
  have h₁ : 0 ≤ (L:ℝ) * (R:ℝ)^n := by positivity
  have h₂ : 0 ≤ (L:ℝ) * (R:ℝ)^(n+1) := by positivity
  rw [← ENNReal.ofReal_natCast (L * R^n), ← ENNReal.ofReal_natCast (L * R^(n+1))]
  push_cast
  rw [← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₁,
    ← ENNReal.ofReal_mul (mul_nonneg h₁ h₁), ← ENNReal.ofReal_mul (mul_nonneg h₁ h₂),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [mul_pow, pow_succ (R:ℝ) n, ← pow_mul]
  ring

/-- A geometric grid with exponentially growing size suffices for a Hölder
modification when the increment tails overcome the squared size of the grid. -/
theorem exists_holder_modification_of_uniformIncrementTail
    {D Ω : Type*} [PseudoMetricSpace D] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : D → Ω → ℝ) (hX : ∀ x, Measurable (X x)) {M β p α : ℝ}
    (hM : 0 ≤ M) (hβ : 0 < β) (hα : 0 < α) (hTail : UniformIncrementTail μ X M β p)
    (L R : ℕ) (hR : (R:ℝ)^2 * (1/2:ℝ)^(β-α*p) < 1)
    (grid : ∀ n, Fin (L * R^n) → D) (pick : ∀ n, D → Fin (L * R^n))
    (hcover : ∀ n x, dist (grid n (pick n x)) x ≤ (1/2:ℝ)^n) :
    ∃ Y : D → Ω → ℝ, (∀ x, X x =ᵐ[μ] Y x) ∧ ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y, dist x y ≤ 1 → dist (Y x ω) (Y y ω) ≤ C * dist x y ^ α := by
  have hProb (x : D) : TendstoInMeasure μ (fun n ↦ X (grid n (pick n x))) atTop (X x) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hε₂ : 0 < ε/2 := by positivity
    have ht : Tendsto (fun n : ℕ ↦ ((1/2:ℝ)^β)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
    have ht' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (M * (((1/2:ℝ)^β)^n) / (ε/2)^p)) atTop (𝓝 0) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ht.const_mul M).div_const ((ε/2)^p))
      change Tendsto (fun n : ℕ ↦ ENNReal.ofReal (M * (((1/2:ℝ)^β)^n) / (ε/2)^p)) atTop
        (𝓝 (ENNReal.ofReal (M * 0 / (ε/2)^p))) at h
      simpa only [mul_zero, zero_div, ENNReal.ofReal_zero] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ ↦ zero_le) ?_
    intro n
    refine (measure_mono (fun ω h ↦ show ε/2 < dist (X (grid n (pick n x)) ω) (X x ω) from
      (by linarith : ε/2 < ε).trans_le h)).trans ((hTail _ _ _ hε₂).trans (ENNReal.ofReal_le_ofReal ?_))
    have hpow : ((1/2:ℝ)^β)^n = (((1/2:ℝ)^n)^β) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2), mul_comm β (n:ℝ),
        Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2), Real.rpow_natCast]
    rw [hpow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hcover n x) hβ.le) hM)
      (Real.rpow_nonneg hε₂.le _)
  apply exists_holder_modification_of_geometric_grids X grid pick (by norm_num) (by norm_num) hα hX hcover hProb
  let Q := (1/2:ℝ)^(β-α*p)
  let B := (L:ℝ)^2 * (1+R) * (M * 3^β)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hsum : Summable (fun n : ℕ ↦ B * ((R:ℝ)^2 * Q)^n) :=
    (summable_geometric_of_lt_one (mul_nonneg (sq_nonneg _) hQ) hR).mul_left B
  let F (n : ℕ) := Real.toNNReal (B * ((R:ℝ)^2 * Q)^n)
  have hF (n : ℕ) : (F n : ℝ) = B * ((R:ℝ)^2 * Q)^n := Real.coe_toNNReal _ (by positivity)
  have hFin : (∑' n, (F n : ℝ≥0∞)) ≠ ∞ := ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr
    (hsum.congr fun n ↦ (hF n).symm)
  refine ne_top_of_le_ne_top hFin (tsum_le_tsum fun n ↦ ?_)
  change μ (geometricGridBadEvent X grid (1/2:ℝ) α n) ≤ (F n : ℝ≥0∞)
  rw [ENNReal.ofNNReal_toNNReal]
  exact measure_geometricGridBadEvent_le hM hβ.le hTail L R grid n

end HalfSpaceKPZ
