module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsTopResampling
public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaSoftOrder
import Mathlib.Algebra.BigOperators.Intervals

/-! # Localizing the actual top-line density to any interior interval -/

public section

open Real MeasureTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

@[expose] noncomputable def halfSpaceTopNeighborCoefficient (T : ℕ)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) (j : ℕ) : ℝ :=
  if j%2 = 0 then 0 else exp (triangularLogLineValue T x (j-1) 1)+
    (if j+1 < 2*T then exp (triangularLogLineValue T x (j+1) 1) else 0)

theorem halfSpaceTopNeighborCoefficient_nonneg (T : ℕ) (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) (j : ℕ) :
    0 ≤ halfSpaceTopNeighborCoefficient T x j := by
  unfold halfSpaceTopNeighborCoefficient
  split_ifs <;> positivity

theorem halfSpaceTopNeighborEnergyAt_eq_coefficient (T : ℕ) (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) (j : ℕ) :
    halfSpaceTopNeighborEnergyAt T x j = halfSpaceTopNeighborCoefficient T x j * exp (-triangularLogLineValue T x j 0) := by
  unfold halfSpaceTopNeighborEnergyAt halfSpaceTopNeighborCoefficient
  split_ifs <;> simp [sub_eq_add_neg,exp_add,add_mul]

@[expose] noncomputable def halfSpaceTopIntervalPath (T a m : ℕ) (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) : Fin m → ℝ :=
  fun j ↦ triangularLogLineValue T x (a+j.val+1) 0

@[expose] noncomputable def halfSpaceTopIntervalDensity (T a m : ℕ) (θ : ℝ)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) : ℝ≥0∞ :=
  let u (j : ℕ) := triangularLogLineValue T x j 0
  let w := zigzagLowerTilt (fun j : Fin m ↦ halfSpaceTopNeighborCoefficient T x (a+j.val+1))
    (fun _ ↦ halfSpaceTopNeighborCoefficient_nonneg T x _)
  zigzagPinnedEdgeDensity θ (u a) (u (a+m+1)) a m (halfSpaceTopIntervalPath T a m x) *
    ENNReal.ofReal (w (halfSpaceTopIntervalPath T a m x))

private theorem halfSpaceTopIntervalPath_read (T a m : ℕ) (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (j : ℕ) (hj : j ≤ m+1) :
    zigzagPinnedHeights (triangularLogLineValue T x a 0) (triangularLogLineValue T x (a+m+1) 0)
      m (halfSpaceTopIntervalPath T a m x) j = triangularLogLineValue T x (a+j) 0 := by
  cases j with
  | zero => simp [zigzagPinnedHeights_zero]
  | succ j =>
    by_cases h : j < m
    · have he := zigzagPinnedHeights_at (triangularLogLineValue T x a 0) (triangularLogLineValue T x (a+m+1) 0)
        m (halfSpaceTopIntervalPath T a m x) ⟨j,h⟩
      simpa only [halfSpaceTopIntervalPath,Nat.add_assoc] using he
    · have hjm : j = m := by omega
      subst j
      rw [zigzagPinnedHeights_last,Nat.add_assoc]

/-- The density on the full top curve is the pinned soft density on the
interval times a common positive finite factor on every exterior fiber. -/
theorem halfSpaceTopSoftDensity_factors_interval {T a m : ℕ} (hT : a+m+1 ≤ 2*T) {θ : ℝ} (hθ : 0 < θ)
    (x y : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (hLower : ∀ d, triangularLogLineValue T x d 1 = triangularLogLineValue T y d 1)
    (hExterior : ∀ d, d ≤ a ∨ a+m+1 ≤ d →
      triangularLogLineValue T x d 0 = triangularLogLineValue T y d 0) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧
      halfSpaceTopSoftDensity T θ x = C*halfSpaceTopIntervalDensity T a m θ x ∧
      halfSpaceTopSoftDensity T θ y = C*halfSpaceTopIntervalDensity T a m θ y := by
  let b := a+m+1
  let A := Finset.Ico a b
  let S := Finset.Ico (a+1) b
  let E (z : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) (j : ℕ) :=
    logInverseGammaDensity θ 1 (-zigzagIncrement (fun d ↦ triangularLogLineValue T z d 0) j)
  let Q := halfSpaceTopNeighborEnergyAt T
  let C (z : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) :=
    (∏ j ∈ Finset.range (2*T) \ A, E z j)*ENNReal.ofReal (exp (-∑ j ∈ Finset.range (2*T+1) \ S, Q z j))
  have hA : A ⊆ Finset.range (2*T) := fun j hj ↦ Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le hT)
  have hS : S ⊆ Finset.range (2*T+1) := fun j hj ↦ Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le (hT.trans (Nat.le_succ _)))
  have hE (z : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) : (∏ j ∈ A, E z j) =
      zigzagPinnedEdgeDensity θ (triangularLogLineValue T z a 0) (triangularLogLineValue T z b 0)
        a m (halfSpaceTopIntervalPath T a m z) := by
    rw [Finset.prod_Ico_eq_prod_range,show b-a = m+1 by dsimp only [b]; omega,zigzagPinnedEdgeDensity]
    apply Finset.prod_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [halfSpaceTopIntervalPath_read T a m z j (by omega),halfSpaceTopIntervalPath_read T a m z (j+1) (by omega)]
    simp only [E,zigzagIncrement,Nat.add_assoc]
  have hQ (z : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) :
      (∑ j ∈ S, Q z j) = ∑ j : Fin m, halfSpaceTopNeighborCoefficient T z (a+j.val+1)*
        exp (-halfSpaceTopIntervalPath T a m z j) := by
    rw [Finset.sum_Ico_eq_sum_range,show b-(a+1) = m by dsimp only [b]; omega]
    simp only [halfSpaceTopIntervalPath]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ halfSpaceTopNeighborCoefficient T z (a+j+1)*
      exp (-triangularLogLineValue T z (a+j+1) 0))]
    apply Finset.sum_congr rfl
    intro j _
    rw [show a+1+j = a+j+1 by omega]
    exact halfSpaceTopNeighborEnergyAt_eq_coefficient T z _
  have hFactor (z : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) :
      halfSpaceTopSoftDensity T θ z = C z*halfSpaceTopIntervalDensity T a m θ z := by
    change (∏ j ∈ Finset.range (2*T), E z j)*ENNReal.ofReal (exp (-∑ j ∈ Finset.range (2*T+1), Q z j)) = _
    rw [← Finset.prod_sdiff (f := E z) hA,← Finset.sum_sdiff (f := Q z) hS,neg_add,exp_add,
      ENNReal.ofReal_mul (exp_nonneg _),hE,hQ]
    change _ = (∏ j ∈ Finset.range (2*T) \ A, E z j) * ENNReal.ofReal (exp (-∑ j ∈ Finset.range (2*T+1) \ S, Q z j)) *
      (zigzagPinnedEdgeDensity θ (triangularLogLineValue T z a 0) (triangularLogLineValue T z b 0) a m (halfSpaceTopIntervalPath T a m z)*
        ENNReal.ofReal (exp (-∑ j : Fin m, halfSpaceTopNeighborCoefficient T z (a+j.val+1)*
          exp (-halfSpaceTopIntervalPath T a m z j))))
    ac_rfl
  have hEdgeOut : (∏ j ∈ Finset.range (2*T) \ A, E x j) = ∏ j ∈ Finset.range (2*T) \ A, E y j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : ¬ (a ≤ j ∧ j < b) := by simpa only [A,Finset.mem_Ico] using (Finset.mem_sdiff.mp hj).2
    have h₁ : triangularLogLineValue T x j 0 = triangularLogLineValue T y j 0 := hExterior _ (by dsimp only [b] at hj'; omega)
    have h₂ : triangularLogLineValue T x (j+1) 0 = triangularLogLineValue T y (j+1) 0 := hExterior _ (by dsimp only [b] at hj'; omega)
    simp only [E,zigzagIncrement,h₁,h₂]
  have hSoftOut : (∑ j ∈ Finset.range (2*T+1) \ S, Q x j) = ∑ j ∈ Finset.range (2*T+1) \ S, Q y j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : ¬ (a+1 ≤ j ∧ j < b) := by simpa only [S,Finset.mem_Ico] using (Finset.mem_sdiff.mp hj).2
    change halfSpaceTopNeighborEnergyAt T x j = halfSpaceTopNeighborEnergyAt T y j
    rw [halfSpaceTopNeighborEnergyAt_eq_coefficient,halfSpaceTopNeighborEnergyAt_eq_coefficient,
      hExterior j (by dsimp only [b] at hj'; omega)]
    simp only [halfSpaceTopNeighborCoefficient,hLower]
  have hC : C x = C y := by unfold C; rw [hEdgeOut,hSoftOut]
  have hFin : (∏ j ∈ Finset.range (2*T) \ A, E x j) ≠ ∞ := ENNReal.prod_ne_top fun j _ ↦ ENNReal.ofReal_ne_top
  have hPos : (∏ j ∈ Finset.range (2*T) \ A, E x j) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun j _ ↦ (logInverseGammaDensity_pos hθ zero_lt_one _).ne')
  refine ⟨C x,?_,ENNReal.mul_ne_top hFin ENNReal.ofReal_ne_top,hFactor x,?_⟩
  · exact pos_iff_ne_zero.mpr (mul_ne_zero hPos (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
  · rw [hC]
    exact hFactor y

end HalfSpaceKPZ.Polymer
