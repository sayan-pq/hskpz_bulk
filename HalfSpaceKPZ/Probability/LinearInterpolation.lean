module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear interpolation on the integer grid -/

public section

open Filter Set
open scoped Topology

namespace HalfSpaceKPZ

/-- The affine interpolation of a sequence indexed by the integers. -/
@[expose] noncomputable def linearInterpolate (f : ℤ → ℝ) (x : ℝ) : ℝ :=
  f ⌊x⌋ + (x - (⌊x⌋ : ℝ)) * (f (⌊x⌋ + 1) - f ⌊x⌋)

theorem linearInterpolate_of_mem (f : ℤ → ℝ) (k : ℤ) {x : ℝ}
    (hx : x ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    linearInterpolate f x = f k + (x - (k : ℝ)) * (f (k + 1) - f k) := by
  rcases hx.2.lt_or_eq with h | rfl
  · rw [linearInterpolate, Int.floor_eq_iff.mpr ⟨hx.1, h⟩]
  · have hfloor : ⌊(k : ℝ) + 1⌋ = k + 1 := by exact_mod_cast Int.floor_intCast (k + 1)
    rw [linearInterpolate, hfloor, Int.cast_add, Int.cast_one, sub_self, zero_mul, add_zero]
    ring

theorem continuous_linearInterpolate (f : ℤ → ℝ) : Continuous (linearInterpolate f) := by
  have hcover : (⋃ k : ℤ, Icc (k : ℝ) ((k : ℝ) + 1)) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hl : Tendsto (fun k : ℤ ↦ (k : ℝ)) atTop atTop := tendsto_intCast_atTop_atTop
  have hr : Tendsto (fun k : ℤ ↦ (k : ℝ) + 1) atBot atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.mpr tendsto_id)
  refine (locallyFinite_Icc_of_tendsto hl hr).continuous hcover (fun _ ↦ isClosed_Icc) ?_
  intro k
  refine ContinuousOn.congr ?_ (fun x hx ↦ linearInterpolate_of_mem f k hx)
  fun_prop

/-- Interpolation preserves a common distance bound on the two vertices. -/
theorem abs_linearInterpolate_sub_le (f : ℤ → ℝ) {k : ℤ} {x y D : ℝ}
    (hx : x ∈ Icc (k : ℝ) ((k : ℝ) + 1)) (h₁ : |f k - y| ≤ D)
    (h₂ : |f (k + 1) - y| ≤ D) : |linearInterpolate f x - y| ≤ D := by
  let θ := x - (k : ℝ)
  have hθ : 0 ≤ θ := sub_nonneg.mpr hx.1
  have hθ' : 0 ≤ 1 - θ := by dsimp [θ]; linarith [hx.2]
  rw [linearInterpolate_of_mem f k hx]
  change |f k + θ * (f (k + 1) - f k) - y| ≤ D
  calc
    _ = |(1 - θ) * (f k - y) + θ * (f (k + 1) - y)| := by congr 1; ring
    _ ≤ (1 - θ) * |f k - y| + θ * |f (k + 1) - y| := by
      simpa only [abs_mul, abs_of_nonneg hθ, abs_of_nonneg hθ'] using
        (abs_add_le ((1 - θ) * (f k - y)) (θ * (f (k + 1) - y)))
    _ ≤ (1 - θ) * D + θ * D := add_le_add
      (mul_le_mul_of_nonneg_left h₁ hθ') (mul_le_mul_of_nonneg_left h₂ hθ)
    _ = _ := by ring

/-- Coarse and fine linear interpolants differ by at most four times the edge bound
on the two halves of a coarse cell. -/
theorem abs_linearInterpolate_double_sub_le (f : ℤ → ℝ) {k : ℤ} {x D : ℝ} (hD : 0 ≤ D)
    (hx : x ∈ Icc (k : ℝ) ((k : ℝ) + 1))
    (h₁ : |f (2 * k + 1) - f (2 * k)| ≤ D)
    (h₂ : |f (2 * k + 2) - f (2 * k + 1)| ≤ D) :
    |linearInterpolate f (2 * x) - linearInterpolate (fun j ↦ f (2 * j)) x| ≤ 4 * D := by
  have hends : |f (2 * k + 2) - f (2 * k)| ≤ 2 * D := by
    have h := (abs_add_le (f (2 * k + 2) - f (2 * k + 1))
      (f (2 * k + 1) - f (2 * k))).trans (add_le_add h₂ h₁)
    simpa only [sub_add_sub_cancel, two_mul] using h
  have hcoarse : |linearInterpolate (fun j ↦ f (2 * j)) x - f (2 * k)| ≤ 2 * D := by
    apply abs_linearInterpolate_sub_le _ hx
    · simpa only [sub_self, abs_zero] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD)
    · rw [mul_add, mul_one]
      exact hends
  have hfine : |linearInterpolate f (2 * x) - f (2 * k)| ≤ 2 * D := by
    by_cases h : 2 * x ≤ 2 * (k : ℝ) + 1
    · apply abs_linearInterpolate_sub_le f (k := 2 * k) (D := 2 * D)
      · push_cast
        exact ⟨by linarith [hx.1], h⟩
      · rw [sub_self, abs_zero]; positivity
      · exact h₁.trans (by linarith)
    · apply abs_linearInterpolate_sub_le f (k := 2 * k + 1) (D := 2 * D)
      · push_cast
        exact ⟨le_of_not_ge h, by linarith [hx.2]⟩
      · exact h₁.trans (by linarith)
      · have he : 2 * k + 1 + 1 = 2 * k + 2 := by ring
        rw [he]
        exact hends
  have h := (abs_sub_le (linearInterpolate f (2 * x)) (f (2 * k))
    (linearInterpolate (fun j ↦ f (2 * j)) x)).trans
      (add_le_add hfine (by rw [abs_sub_comm]))
  linarith

end HalfSpaceKPZ
