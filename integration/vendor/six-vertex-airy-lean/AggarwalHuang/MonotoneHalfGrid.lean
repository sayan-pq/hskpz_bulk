import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Uniform error from a monotone half-integer grid -/
namespace AggarwalHuang
open Set

theorem abs_sub_le_of_monotone_halfGrid {N : ℕ} {f g : ℝ → ℝ} {E : ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hfRange : ∀ s,f s ∈ Icc 0 (N:ℝ)) (hgRange : ∀ s,g s ∈ Icc 0 (N:ℝ))
    (hE : 0 ≤ E)
    (hGrid : ∀ i : Fin N,∃ q : ℝ,g q=(i.val:ℝ)+1/2 ∧ |f q-g q| ≤ E) (s : ℝ) :
    |f s-g s| ≤ E+1 := by
  apply abs_le.mpr
  constructor
  · by_cases hLow : g s ≤ 1/2
    · linarith only [(hfRange s).1,hLow,hE]
    · have hB : 0 < g s-1/2 := by linarith only [hLow]
      have hCeil : 0 < Nat.ceil (g s-1/2) := by
        exact Nat.one_le_ceil_iff.mpr hB
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hCeil.ne'
      have hjN : j < N := by
        have hCeilN : Nat.ceil (g s-1/2) ≤ N :=
          Nat.ceil_le.mpr (by linarith only [(hgRange s).2])
        omega
      obtain ⟨q,hq,hError⟩ := hGrid ⟨j,hjN⟩
      have hBelow : (j:ℝ)+1/2 < g s := by
        have h := Nat.ceil_lt_add_one hB.le
        rw [hj,Nat.cast_succ] at h
        linarith only [h]
      have hDepth : g s-1 ≤ (j:ℝ)+1/2 := by
        have h := Nat.le_ceil (g s-1/2)
        rw [hj,Nat.cast_succ] at h
        linarith only [h]
      have hsQ : s ≤ q := by
        by_contra! hBad
        have h := hg hBad.le
        rw [hq] at h
        exact hBelow.not_ge h
      have hMono := hf hsQ
      have hLower := (abs_le.mp hError).1
      rw [hq] at hLower
      linarith only [hMono,hLower,hDepth]
  · by_cases hHigh : (N:ℝ)-1/2 ≤ g s
    · linarith only [(hfRange s).2,hHigh,hE]
    · let j := Nat.floor (g s+1/2)
      have hNonneg : 0 ≤ g s+1/2 := by linarith only [(hgRange s).1]
      have hjN : j < N := (Nat.floor_lt hNonneg).mpr (by linarith only [hHigh])
      obtain ⟨q,hq,hError⟩ := hGrid ⟨j,hjN⟩
      have hAbove : g s < (j:ℝ)+1/2 := by
        have h := Nat.sub_one_lt_floor (g s+1/2)
        change g s+1/2-1 < (j:ℝ) at h
        linarith only [h]
      have hDepth : (j:ℝ)+1/2 ≤ g s+1 := by
        have h := Nat.floor_le hNonneg
        change (j:ℝ) ≤ g s+1/2 at h
        linarith only [h]
      have hQS : q ≤ s := by
        by_contra! hBad
        have h := hg hBad.le
        rw [hq] at h
        exact hAbove.not_ge h
      have hMono := hf hQS
      have hUpper := (abs_le.mp hError).2
      rw [hq] at hUpper
      linarith only [hMono,hUpper,hDepth]

end AggarwalHuang
