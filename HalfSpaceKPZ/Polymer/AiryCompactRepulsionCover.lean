module

public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Short-window covering bounds for close pairs on a spatial compact -/

noncomputable section
public section

open Finset MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- A fourth-order bound for both observations lying in an open window
implies a cubic bound for the observations being close in a fixed compact
interval. The overlapping cover includes the spatial grid boundaries. -/
theorem real_measure_close_pair_le_of_short_window {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → ℝ) {L H C δ : ℝ}
    (hLH : L ≤ H) (hC : 0 ≤ C)
    (hWindow : ∀ a b : ℝ, L-1 ≤ a → a < b → b-a ≤ δ →
      μ.real {ω | X ω ∈ Ioo a b ∧ Y ω ∈ Ioo a b} ≤ C*(b-a)^4)
    {r : ℝ} (hr : 0 < r) (hr' : 3*r ≤ 1) (hrδ : 3*r ≤ δ) :
    μ.real {ω | X ω ∈ Icc L H ∧ Y ω ∈ Icc L H ∧ |X ω-Y ω| < r} ≤
      81*C*(H-L+1)*r^3 := by
  let N := ⌊(H-L)/r⌋₊+1
  let a (j : Fin N) := L+((j.val:ℝ)-1)*r
  let b (j : Fin N) := L+((j.val:ℝ)+2)*r
  let A (j : Fin N) : Set Ω := {ω | X ω ∈ Ioo (a j) (b j) ∧ Y ω ∈ Ioo (a j) (b j)}
  have hCover : {ω | X ω ∈ Icc L H ∧ Y ω ∈ Icc L H ∧ |X ω-Y ω| < r} ⊆ ⋃ j, A j := by
    intro ω hω
    obtain ⟨hx,_,hd⟩ := hω
    let k := ⌊(X ω-L)/r⌋₊
    have hk : k < N := Nat.lt_succ_of_le (Nat.floor_mono (by
      exact div_le_div_of_nonneg_right (sub_le_sub_right hx.2 L) hr.le))
    let j : Fin N := ⟨k,hk⟩
    have hLo : (j.val:ℝ) ≤ (X ω-L)/r := Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hr.le)
    have hHi : (X ω-L)/r < (j.val:ℝ)+1 := Nat.lt_floor_add_one _
    have h₀ := (le_div_iff₀ hr).mp hLo
    have h₁ := (div_lt_iff₀ hr).mp hHi
    obtain ⟨h₂,h₃⟩ := abs_lt.mp hd
    refine mem_iUnion.mpr ⟨j,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩ <;> dsimp only [a,b] <;>
      linarith [show ((j.val:ℝ)-1)*r = (j.val:ℝ)*r-r by ring,
        show ((j.val:ℝ)+1)*r = (j.val:ℝ)*r+r by ring,
        show ((j.val:ℝ)+2)*r = (j.val:ℝ)*r+2*r by ring]
  have hLen (j : Fin N) : b j-a j = 3*r := by unfold a b; ring
  have hBound (j : Fin N) : μ.real (A j) ≤ C*(3*r)^4 := by
    have hLow : L-1 ≤ a j := by
      unfold a
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hr.le
      nlinarith
    have hOrd : a j < b j := sub_pos.mp (by rw [hLen]; positivity)
    have h := hWindow (a j) (b j) hLow hOrd (by rwa [hLen])
    rw [hLen] at h
    exact h
  have hSum := (measureReal_mono (μ := μ) hCover).trans (measureReal_iUnion_fintype_le _)
  refine hSum.trans ?_
  calc
    _ ≤ ∑ _j : Fin N, C*(3*r)^4 := Finset.sum_le_sum (fun j _ ↦ hBound j)
    _ = (N:ℝ)*(C*(3*r)^4) := by simp
    _ ≤ ((H-L)/r+1)*(C*(3*r)^4) := by
      have hN : (N:ℝ) ≤ (H-L)/r+1 := by
        dsimp only [N]
        push_cast
        linarith [Nat.floor_le (div_nonneg (sub_nonneg.mpr hLH) hr.le)]
      exact mul_le_mul_of_nonneg_right hN (by positivity)
    _ = 81*C*(H-L+r)*r^3 := by field_simp [hr.ne']; ring
    _ ≤ _ := by
      rw [mul_assoc (81*C),mul_assoc (81*C)]
      gcongr
      linarith

end HalfSpaceKPZ.Polymer
