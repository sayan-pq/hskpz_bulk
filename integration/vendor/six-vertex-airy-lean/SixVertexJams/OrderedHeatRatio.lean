import SixVertexJams.KarlinMcGregorKernel
import SixVertexJams.PositiveMinorsDiagonal
import Mathlib.Algebra.Order.Rearrangement

/-!
# A short-time bound on the ordered heat determinant ratio
-/

namespace SixVertexJams.Dyson

open Matrix Finset Equiv
open scoped BigOperators

noncomputable section

theorem det_vandermonde_pos {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

theorem det_heatMatrix_pos {n : ℕ} {t : ℝ} (ht : 0 < t) {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) : 0 < (heatMatrix t x y).det := by
  rw [det_heatMatrix_eq_vandermonde ht.ne']
  exact mul_pos (mul_pos (det_vandermonde_pos hx) (det_vandermonde_pos hy))
    (normalizedHeatKernel_pos_of_strictMono ht x y hx hy)

theorem hasPositiveMinors_heatMatrix {n : ℕ} {t : ℝ} (ht : 0 < t) {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) : HasPositiveMinors (heatMatrix t x y) := by
  intro k r c hr hc
  exact det_heatMatrix_pos ht (hx.comp hr) (hy.comp hc)

/-- The scalar heat density is strictly positive at positive time. -/
theorem heatDensity_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < heatDensity t x := by
  apply mul_pos _ (Real.exp_pos _)
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- Ratio of the ordered heat determinant to the diagonal density. -/
def orderedHeatRatio {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (heatMatrix t x y).det / ∏ i, heatDensity t (y i - x i)

theorem orderedHeatRatio_mem_unit {n : ℕ} {t : ℝ} (ht : 0 < t) {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) : orderedHeatRatio t x y ∈ Set.Icc 0 1 := by
  have hP : 0 < ∏ i, heatDensity t (y i - x i) := Finset.prod_pos (fun _ _ => heatDensity_pos ht _)
  exact ⟨div_nonneg (det_heatMatrix_pos ht hx hy).le hP.le,
    (div_le_one hP).mpr (det_le_diag_prod_of_hasPositiveMinors (hasPositiveMinors_heatMatrix ht hx hy))⟩

def rearrangementLoss {n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : Fin n → ℝ) : ℝ :=
  (∑ i, u i * v i) - ∑ i, u i * v (σ i)

private theorem rearrangementLoss_nonneg {n : ℕ} {σ : Equiv.Perm (Fin n)} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) : 0 ≤ rearrangementLoss σ u v :=
  sub_nonneg.mpr ((hu.monovary hv).sum_mul_comp_perm_le_sum_mul)

private theorem rearrangementLoss_add_left {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u v w : Fin n → ℝ) : rearrangementLoss σ (fun i => u i + v i) w =
      rearrangementLoss σ u w + rearrangementLoss σ v w := by
  simp only [rearrangementLoss, add_mul, Finset.sum_add_distrib]
  ring

private theorem rearrangementLoss_add_right {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u v w : Fin n → ℝ) : rearrangementLoss σ u (fun i => v i + w i) =
      rearrangementLoss σ u v + rearrangementLoss σ u w := by
  simp only [rearrangementLoss, mul_add, Finset.sum_add_distrib]
  ring

private theorem rearrangementLoss_mul_left {n : ℕ} (σ : Equiv.Perm (Fin n))
    (c : ℝ) (u v : Fin n → ℝ) : rearrangementLoss σ (fun i => c * u i) v =
      c * rearrangementLoss σ u v := by
  simp only [rearrangementLoss, mul_assoc, ← Finset.mul_sum, mul_sub]

private theorem rearrangementLoss_mul_right {n : ℕ} (σ : Equiv.Perm (Fin n))
    (c : ℝ) (u v : Fin n → ℝ) : rearrangementLoss σ u (fun i => c * v i) =
      c * rearrangementLoss σ u v := by
  have he (a b : ℝ) : a * (c * b) = c * (a * b) := by ring
  simp only [rearrangementLoss, he, ← Finset.mul_sum, mul_sub]

private theorem rearrangementLoss_index {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ≠ 1) :
    1 / 2 ≤ rearrangementLoss σ (fun i => (i.val : ℝ)) (fun i => (i.val : ℝ)) := by
  let a (i : Fin n) := (i.val : ℝ)
  have hE : 2 * rearrangementLoss σ a a = ∑ i, (a i - a (σ i)) ^ 2 := by
    have hS : (∑ i, a (σ i) ^ 2) = ∑ i, a i ^ 2 := Fintype.sum_equiv σ _ _ (fun _ => rfl)
    unfold rearrangementLoss
    have he (i : Fin n) : (a i - a (σ i)) ^ 2 = a i ^ 2 - 2 * (a i * a (σ i)) + a (σ i) ^ 2 := by ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← pow_two, hS]
    ring
  have hM : ∃ i, σ i ≠ i := by
    by_contra! h
    apply hσ
    exact Equiv.ext h
  obtain ⟨j, hj⟩ := hM
  have hJ : 1 ≤ |a j - a (σ j)| := by
    rcases lt_or_gt_of_ne hj with h | h
    · have h₀ : a (σ j) + 1 ≤ a j := by
        unfold a
        exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonneg (by linarith only [h₀])]
      linarith only [h₀]
    · have h₀ : a j + 1 ≤ a (σ j) := by
        unfold a
        exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonpos (by linarith only [h₀])]
      linarith only [h₀]
  have hJ' : 1 ≤ (a j - a (σ j)) ^ 2 := by
    have h := pow_le_pow_left₀ zero_le_one hJ 2
    simpa only [one_pow, sq_abs] using h
  have hS := hJ'.trans (Finset.single_le_sum (fun i _ => sq_nonneg (a i - a (σ i))) (Finset.mem_univ j))
  change 1 / 2 ≤ rearrangementLoss σ a a
  linarith only [hE, hS]

/-- The diagonal pairing beats every other pairing by a uniform
quantity when both vectors have an affine lower bound on their gaps. -/
theorem rearrangementLoss_ge {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1)
    {g : ℝ} (hg : 0 ≤ g) (x y : Fin n → ℝ)
    (hx : ∀ i j : Fin n, i ≤ j → g * ((j.val : ℝ) - i.val) ≤ x j - x i)
    (hy : ∀ i j : Fin n, i ≤ j → g * ((j.val : ℝ) - i.val) ≤ y j - y i) :
    g ^ 2 / 2 ≤ rearrangementLoss σ x y := by
  let a (i : Fin n) := (i.val : ℝ)
  let X (i : Fin n) := x i - g * a i
  let Y (i : Fin n) := y i - g * a i
  have ha : Monotone a := fun i j h => by unfold a; exact_mod_cast (Fin.le_iff_val_le_val.mp h)
  have hX : Monotone X := by
    intro i j h; unfold X; nlinarith only [hx i j h]
  have hY : Monotone Y := by
    intro i j h; unfold Y; nlinarith only [hy i j h]
  have heX : x = fun i => X i + g * a i := by funext i; unfold X; ring
  have heY : y = fun i => Y i + g * a i := by funext i; unfold Y; ring
  have he : rearrangementLoss σ x y =
      rearrangementLoss σ X Y + g * rearrangementLoss σ X a +
        g * rearrangementLoss σ a Y + g ^ 2 * rearrangementLoss σ a a := by
    conv_lhs => rw [heX, heY]
    simp only [rearrangementLoss_add_left, rearrangementLoss_add_right,
      rearrangementLoss_mul_left, rearrangementLoss_mul_right]
    ring
  rw [he]
  have hL := mul_le_mul_of_nonneg_left (rearrangementLoss_index hσ) (sq_nonneg g)
  have h₁ := rearrangementLoss_nonneg (σ := σ) hX hY
  have h₂ := mul_nonneg hg (rearrangementLoss_nonneg (σ := σ) hX ha)
  have h₃ := mul_nonneg hg (rearrangementLoss_nonneg (σ := σ) ha hY)
  linarith only [hL, h₁, h₂, h₃]

private theorem heat_permutation_prod_eq {n : ℕ} {t : ℝ} (ht : t ≠ 0)
    (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∏ i, heatMatrix t x y (σ i) i) =
      ((∏ i, heatCommon t * heatGauge t (x i)) * (∏ i, heatGauge t (y i))) *
        Real.exp (t⁻¹ * ∑ i, y i * x (σ i)) := by
  rw [heatMatrix_factor ht]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Finset.prod_mul_distrib]
  have hX : (∏ i, heatGauge t (x (σ i))) =
      ∏ i, heatGauge t (x i) := Fintype.prod_equiv σ _ _ (fun _ => rfl)
  rw [hX, ← Real.exp_sum]
  have hE : (∑ i, t⁻¹ * x (σ i) * y i) = t⁻¹ * ∑ i, y i * x (σ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hE]
  ring

theorem heat_permutation_ratio {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∏ i, heatMatrix t x y (σ i) i) / (∏ i, heatDensity t (y i - x i)) =
      Real.exp (-(rearrangementLoss σ y x) / t) := by
  let A := ((∏ i, heatCommon t * heatGauge t (x i)) * (∏ i, heatGauge t (y i)))
  have hA : 0 < A := by
    unfold A
    have hp : 0 < heatCommon t := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    exact mul_pos (Finset.prod_pos (fun _ _ => mul_pos hp (Real.exp_pos _)))
      (Finset.prod_pos (fun _ _ => Real.exp_pos _))
  have hD : (∏ i, heatDensity t (y i - x i)) =
      A * Real.exp (t⁻¹ * ∑ i, y i * x i) := heat_permutation_prod_eq ht.ne' x y 1
  rw [heat_permutation_prod_eq ht.ne', hD, mul_div_mul_left _ _ hA.ne', ← Real.exp_sub]
  congr 1
  unfold rearrangementLoss
  ring

theorem orderedHeatRatio_eq_sum {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    orderedHeatRatio t x y =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        Real.exp (-(rearrangementLoss σ y x) / t) := by
  unfold orderedHeatRatio
  rw [Matrix.det_apply', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_div_assoc, heat_permutation_ratio ht]

/-- Away from the chamber boundary, the heat determinant loses at most
an exponentially small amount relative to the diagonal term. -/
theorem abs_orderedHeatRatio_sub_one_le {n : ℕ} {t g : ℝ} (ht : 0 < t) (hg : 0 ≤ g)
    (x y : Fin n → ℝ)
    (hx : ∀ i j : Fin n, i ≤ j → g * ((j.val : ℝ) - i.val) ≤ x j - x i)
    (hy : ∀ i j : Fin n, i ≤ j → g * ((j.val : ℝ) - i.val) ≤ y j - y i) :
    |orderedHeatRatio t x y - 1| ≤ (n.factorial : ℝ) * Real.exp (-(g ^ 2 / 2) / t) := by
  classical
  let A (σ : Equiv.Perm (Fin n)) := ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    Real.exp (-(rearrangementLoss σ y x) / t)
  let S := (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1
  have hA : A 1 = 1 := by simp [A, rearrangementLoss]
  have hE : orderedHeatRatio t x y - 1 = ∑ σ ∈ S, A σ := by
    rw [orderedHeatRatio_eq_sum ht]
    change (∑ σ, A σ) - 1 = _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n))), hA, add_sub_cancel_right]
  rw [hE]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, Real.exp (-(g ^ 2 / 2) / t) := by
      apply Finset.sum_le_sum
      intro σ hσ
      have hNe : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      have hL := rearrangementLoss_ge hNe hg y x hy hx
      unfold A
      rw [abs_mul, abs_unit_intCast, one_mul, Real.abs_exp]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hL) ht.le)
    _ = (S.card : ℝ) * Real.exp (-(g ^ 2 / 2) / t) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      have h : S.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
        Finset.card_le_card (Finset.subset_univ S)
      simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
      exact_mod_cast h

end

end SixVertexJams.Dyson
