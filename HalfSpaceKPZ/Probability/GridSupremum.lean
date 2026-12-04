module

public import HalfSpaceKPZ.Probability.GridMomentRegularity
import Mathlib.Tactic.Positivity

/-! # Supremum estimates on a sequence of spatial shells -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- A countable family of continuous fields has a summable bound on its
shell suprema when both the initial grid values and the finer-grid
increments obey summably small exceptional-event estimates. -/
theorem ae_eventually_forall_norm_le_of_grids
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : ℕ → Type*} [∀ n, PseudoMetricSpace (D n)]
    (X : ∀ n, D n → Ω → ℝ) {N : ℕ → ℕ → ℕ}
    (grid : ∀ n m, Fin (N n m) → D n) (pick : ∀ n m, D n → Fin (N n m))
    {r α : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hα : 0 < α)
    (hgrid : ∀ n m x, dist (grid n m (pick n m x)) x ≤ r^m)
    (hcont : ∀ᵐ ω ∂μ, ∀ n, Continuous (fun x ↦ X n x ω))
    (a : ℕ → ℝ)
    (hval : (∑' n, ∑' j : Fin (N n n), μ {ω | a n < ‖X n (grid n n j) ω‖}) ≠ ∞)
    (hinc : (∑' m, ∑' n : Fin (m+1), μ (geometricGridBadEvent (X n) (grid n) r α m)) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ x : D n, ‖X n x ω‖ ≤ a n + (r^α)^n/(1-r^α) := by
  let A (n : ℕ) := ⋃ j : Fin (N n n), {ω | a n < ‖X n (grid n n j) ω‖}
  let B (m : ℕ) := ⋃ n : Fin (m+1), geometricGridBadEvent (X n) (grid n) r α m
  have hA : (∑' n, μ (A n)) ≠ ∞ :=
    ne_top_of_le_ne_top hval (tsum_le_tsum fun _ ↦ measure_iUnion_le _)
  have hB : (∑' m, μ (B m)) ≠ ∞ :=
    ne_top_of_le_ne_top hinc (tsum_le_tsum fun _ ↦ measure_iUnion_le _)
  filter_upwards [hcont, ae_eventually_notMem hA, ae_eventually_notMem hB] with ω hc hv hi
  obtain ⟨M,hM⟩ := eventually_atTop.mp hi
  filter_upwards [hv,eventually_ge_atTop M] with n hn hnM
  intro x
  let F (m : ℕ) := X n (grid n m (pick n m x)) ω
  let q := r^α
  have hq : 0 < q := Real.rpow_pos_of_pos hr₀ _
  have hq₁ : q < 1 := Real.rpow_lt_one hr₀.le hr₁ hα
  have hvaln : ‖F n‖ ≤ a n := by
    contrapose! hn
    exact mem_iUnion.mpr ⟨pick n n x,hn⟩
  have hlim : Tendsto F atTop (𝓝 (X n x ω)) := by
    apply (hc n).continuousAt.tendsto.comp
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁) (fun _ ↦ dist_nonneg) (fun m ↦ hgrid n m x)
  have hstep (m : ℕ) (hm : n ≤ m) : dist (F m) (F (m+1)) ≤ q^m := by
    by_contra! hh
    have hDist : dist (grid n m (pick n m x)) (grid n (m+1) (pick n (m+1) x)) ≤ 3*r^m := by
      have hd := dist_triangle (grid n m (pick n m x)) x (grid n (m+1) (pick n (m+1) x))
      rw [dist_comm x] at hd
      have h₁ := hgrid n m x
      have h₂ := hgrid n (m+1) x
      rw [pow_succ] at h₂
      have h₃ := mul_le_of_le_one_right (pow_nonneg hr₀.le m) hr₁.le
      linarith only [hd,h₁,h₂,h₃,pow_nonneg hr₀.le m]
    apply hM m (hnM.trans hm)
    exact mem_iUnion.mpr ⟨⟨n,Nat.lt_succ_of_le hm⟩,Or.inr ⟨_,_,hDist,hh⟩⟩
  have hShift : Tendsto (fun m ↦ F (m+n)) atTop (𝓝 (X n x ω)) :=
    hlim.comp (tendsto_add_atTop_nat n)
  have hFar := dist_le_of_le_geometric_of_tendsto q (q^n) hq₁
    (f := fun m ↦ F (m+n)) (a := X n x ω)
    (fun m ↦ by
      have h := hstep (m+n) (Nat.le_add_left n m)
      rw [pow_add, mul_comm] at h
      simpa only [Nat.add_right_comm m 1 n] using h) hShift 0
  have hFar' : dist (X n x ω) (F n) ≤ q^n/(1-q) := by
    simpa only [dist_comm,zero_add,pow_zero,mul_one] using hFar
  have hnorm := norm_add_le (X n x ω - F n) (F n)
  rw [sub_add_cancel, ← dist_eq_norm] at hnorm
  exact hnorm.trans (by linarith only [hFar',hvaln])

end HalfSpaceKPZ
