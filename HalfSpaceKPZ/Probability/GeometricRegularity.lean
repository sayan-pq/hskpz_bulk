module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Hölder regularity from geometric approximations -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

private theorem exists_geometric_scale {r d : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ n : ℕ, r ^ (n+1) < d ∧ d ≤ r ^ n := by
  classical
  have h : ∃ n : ℕ, r ^ (n+1) < d := by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).eventually_lt_const hd).exists
    refine ⟨n, ?_⟩
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg hr.le _) hr₁.le).trans_lt hn
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases he : Nat.find h with
  | zero => simpa only [pow_zero] using hd₁
  | succ n =>
    exact le_of_not_gt (Nat.find_min h (he ▸ Nat.lt_succ_self n))

/-- Bounds on consecutive approximations and on pairs at the current
resolution imply a Hölder bound on the pointwise limit. -/
theorem holder_of_geometric_approximation {D E : Type*} [PseudoMetricSpace D] [MetricSpace E]
    [CompleteSpace E] [Nonempty E] (F : ℕ → D → E) {r α C : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hα : 0 < α) (hC : 0 ≤ C)
    (hstep : ∀ n x, dist (F n x) (F (n+1) x) ≤ C * (r ^ α) ^ n)
    (hclose : ∀ n x y, dist x y ≤ r ^ n → dist (F n x) (F n y) ≤ C * (r ^ α) ^ n) :
    (∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (limUnder atTop (fun n ↦ F n x)))) ∧
    ∀ x y, dist x y ≤ 1 →
      dist (limUnder atTop (fun n ↦ F n x)) (limUnder atTop (fun n ↦ F n y)) ≤
        ((2 * (C / (1 - r ^ α)) + C) / r ^ α) * dist x y ^ α := by
  let q := r ^ α
  let G (x : D) := limUnder atTop (fun n ↦ F n x)
  let B := 2 * (C / (1 - q)) + C
  have hq : 0 < q := Real.rpow_pos_of_pos hr _
  have hq₁ : q < 1 := Real.rpow_lt_one hr.le hr₁ hα
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hlim (x : D) : Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)) :=
    (cauchySeq_of_le_geometric q C hq₁ (fun n ↦ hstep n x)).tendsto_limUnder
  refine ⟨hlim, ?_⟩
  have hnear (n : ℕ) (x : D) : dist (F n x) (G x) ≤ C * q ^ n / (1 - q) :=
    dist_le_of_le_geometric_of_tendsto q C hq₁ (fun k ↦ hstep k x) (hlim x) n
  have hbound (n : ℕ) (x y : D) (h : dist x y ≤ r ^ n) : dist (G x) (G y) ≤ B * q^n := by
    have h₁ := dist_triangle (G x) (F n x) (G y)
    have h₂ := dist_triangle (F n x) (F n y) (G y)
    have hx := hnear n x
    have hy := hnear n y
    rw [dist_comm] at hx
    have h₃ := hclose n x y h
    dsimp only [B]
    rw [add_mul, mul_assoc, div_mul_eq_mul_div]
    linarith only [h₁, h₂, hx, hy, h₃]
  intro x y hxy
  by_cases hzero : dist x y = 0
  · have h : dist (G x) (G y) ≤ 0 := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).const_mul B
      rw [mul_zero] at ht
      exact ge_of_tendsto ht (Eventually.of_forall fun n ↦
        hbound n x y (by rw [hzero]; positivity))
    simpa only [hzero, Real.zero_rpow hα.ne', mul_zero] using h
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hzero)
    obtain ⟨n, hrn, hrn'⟩ := exists_geometric_scale hr hr₁ hpos hxy
    have he (n : ℕ) : (r ^ n) ^ α = q ^ n := by
      rw [← Real.rpow_natCast_mul hr.le, mul_comm, Real.rpow_mul_natCast hr.le]
    have hn : q ^ n ≤ dist x y ^ α / q := by
      rw [le_div_iff₀ hq, ← pow_succ, ← he]
      exact Real.rpow_le_rpow (pow_nonneg hr.le _) hrn.le hα.le
    exact (hbound n x y hrn').trans ((mul_le_mul_of_nonneg_left hn hB).trans_eq (by ring))

/-- Geometric approximations that converge in probability at each point give
a Hölder modification when their pathwise grid estimates hold on one event. -/
theorem exists_holder_modification_of_geometric_approximation
    {D Ω : Type*} [PseudoMetricSpace D] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : D → Ω → ℝ) (F : ℕ → D → Ω → ℝ) {r α : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hα : 0 < α)
    (hm : ∀ n x, Measurable (F n x))
    (hprob : ∀ x, TendstoInMeasure μ (fun n ↦ F n x) atTop (X x))
    (hpath : ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ n x, dist (F n x ω) (F (n+1) x ω) ≤ C * (r ^ α) ^ n) ∧
      (∀ n x y, dist x y ≤ r ^ n → dist (F n x ω) (F n y ω) ≤ C * (r ^ α) ^ n)) :
    ∃ Y : D → Ω → ℝ, (∀ x, X x =ᵐ[μ] Y x) ∧
      ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, dist x y ≤ 1 → dist (Y x ω) (Y y ω) ≤ C * dist x y ^ α := by
  let Y (x : D) (ω : Ω) := limUnder atTop (fun n ↦ F n x ω)
  refine ⟨Y, ?_, ?_⟩
  · intro x
    have hY : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F n x ω) atTop (𝓝 (Y x ω)) := by
      filter_upwards [hpath] with ω hω
      obtain ⟨C,hC,hstep,hclose⟩ := hω
      exact (holder_of_geometric_approximation (fun n y ↦ F n y ω) hr hr₁ hα hC hstep hclose).1 x
    exact tendstoInMeasure_ae_unique (hprob x)
      (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm n x).aestronglyMeasurable) hY)
  · filter_upwards [hpath] with ω hω
    obtain ⟨C,hC,hstep,hclose⟩ := hω
    have hq := Real.rpow_pos_of_pos hr α
    have hq₁ := Real.rpow_lt_one hr.le hr₁ hα
    exact ⟨_, by positivity,
      (holder_of_geometric_approximation (fun n y ↦ F n y ω) hr hr₁ hα hC hstep hclose).2⟩

/-- The event that a pair of grid values, on the same or consecutive grids,
has an increment above the current Hölder threshold. -/
@[expose] def geometricGridBadEvent {D Ω : Type*} [PseudoMetricSpace D]
    {N : ℕ → ℕ} (X : D → Ω → ℝ) (grid : ∀ n, Fin (N n) → D)
    (r α : ℝ) (n : ℕ) : Set Ω :=
  {ω | (∃ i j, dist (grid n i) (grid n j) ≤ 3 * r ^ n ∧
      (r ^ α) ^ n < dist (X (grid n i) ω) (X (grid n j) ω)) ∨
    (∃ i j, dist (grid n i) (grid (n+1) j) ≤ 3 * r ^ n ∧
      (r ^ α) ^ n < dist (X (grid n i) ω) (X (grid (n+1) j) ω))}

private theorem le_sum_grid_pair {J K : Type*} [Fintype J] [Fintype K]
    (f : J → K → ℝ) (hf : ∀ j k, 0 ≤ f j k) (i : J) (j : K) :
    f i j ≤ ∑ a, ∑ b, f a b := by
  refine (Finset.single_le_sum (f := f i) (fun k _ ↦ hf i k) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hf a b) (Finset.mem_univ i)

/-- Summably small exceptional events on finite grids give a Hölder version.
The grid approximations must converge in probability to the prescribed
pointwise random variables. -/
theorem exists_holder_modification_of_geometric_grids
    {D Ω : Type*} [PseudoMetricSpace D] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : D → Ω → ℝ) {N : ℕ → ℕ} (grid : ∀ n, Fin (N n) → D)
    (pick : ∀ n, D → Fin (N n)) {r α : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hα : 0 < α)
    (hm : ∀ x, Measurable (X x))
    (hgrid : ∀ n x, dist (grid n (pick n x)) x ≤ r ^ n)
    (hprob : ∀ x, TendstoInMeasure μ (fun n ↦ X (grid n (pick n x))) atTop (X x))
    (hBad : (∑' n, μ (geometricGridBadEvent X grid r α n)) ≠ ∞) :
    ∃ Y : D → Ω → ℝ, (∀ x, X x =ᵐ[μ] Y x) ∧
      ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, dist x y ≤ 1 → dist (Y x ω) (Y y ω) ≤ C * dist x y ^ α := by
  apply exists_holder_modification_of_geometric_approximation X (fun n x ↦ X (grid n (pick n x)))
    hr hr₁ hα (fun _ _ ↦ hm _) hprob
  filter_upwards [ae_eventually_notMem hBad] with ω hω
  obtain ⟨k₀, hk⟩ := eventually_atTop.mp hω
  let q := r ^ α
  let d (n m : ℕ) (i : Fin (N n)) (j : Fin (N m)) :=
    dist (X (grid n i) ω) (X (grid m j) ω) / q ^ n
  let A (n m : ℕ) := ∑ i, ∑ j, d n m i j
  let C := 1 + ∑ n ∈ Finset.range k₀, (A n n + A n (n+1))
  have hq : 0 < q := Real.rpow_pos_of_pos hr _
  have hd (n m i j) : 0 ≤ d n m i j := div_nonneg dist_nonneg (pow_nonneg hq.le _)
  have hA (n m) : 0 ≤ A n m := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hd n m i j
  have hbound (n : ℕ) (hn : n < k₀) :
      A n n + A n (n+1) ≤ C := by
    have hs := Finset.single_le_sum (s := Finset.range k₀) (fun m _ ↦ add_nonneg (hA m m) (hA m (m+1)))
      (Finset.mem_range.mpr hn)
    exact hs.trans (le_add_of_nonneg_left zero_le_one)
  have hnear (n : ℕ) (x y : D) (hn : dist x y ≤ r ^ n) :
      dist (grid n (pick n x)) (grid n (pick n y)) ≤ 3 * r ^ n := by
    have h₁ := dist_triangle (grid n (pick n x)) x (grid n (pick n y))
    have h₂ := dist_triangle x y (grid n (pick n y))
    have hx := hgrid n x
    have hy := hgrid n y
    rw [dist_comm] at hy
    linarith only [h₁,h₂,hx,hy,hn]
  have hnext (n : ℕ) (x : D) :
      dist (grid n (pick n x)) (grid (n+1) (pick (n+1) x)) ≤ 3 * r ^ n := by
    have h₁ := dist_triangle (grid n (pick n x)) x (grid (n+1) (pick (n+1) x))
    have hx := hgrid n x
    have hy := hgrid (n+1) x
    rw [dist_comm] at hy
    have hrn : r ^ (n+1) ≤ r ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr.le _) hr₁.le
    linarith only [h₁,hx,hy,hrn,pow_nonneg hr.le n]
  have hC : 1 ≤ C := by
    dsimp only [C]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦ add_nonneg (hA n n) (hA n (n+1)))
  refine ⟨C, zero_le_one.trans hC, ?_, ?_⟩
  · intro n x
    by_cases hn : k₀ ≤ n
    · have h := le_of_not_gt fun hlt ↦ hk n hn (Or.inr ⟨_, _, hnext n x, hlt⟩)
      exact h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (pow_nonneg hq.le n))
    · apply (div_le_iff₀ (pow_pos hq n)).mp
      exact (le_sum_grid_pair (d n (n+1)) (hd n (n+1)) _ _).trans
        ((le_add_of_nonneg_left (hA n n)).trans (hbound n (lt_of_not_ge hn)))
  · intro n x y hxy
    by_cases hn : k₀ ≤ n
    · have h := le_of_not_gt fun hlt ↦ hk n hn (Or.inl ⟨_, _, hnear n x y hxy, hlt⟩)
      exact h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (pow_nonneg hq.le n))
    · apply (div_le_iff₀ (pow_pos hq n)).mp
      exact (le_sum_grid_pair (d n n) (hd n n) _ _).trans
        ((le_add_of_nonneg_right (hA n (n+1))).trans (hbound n (lt_of_not_ge hn)))

end HalfSpaceKPZ
