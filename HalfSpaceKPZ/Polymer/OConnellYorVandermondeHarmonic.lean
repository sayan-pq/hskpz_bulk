module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonNonintersecting
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Choose.Sum

/-! # Vandermonde harmonics for the O'Connell–Yor Poisson walk -/

noncomputable section

public section

open Finset
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private theorem sum_det_replace_row_eq_sum_det_replace_col {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) :
    (∑ i, (A.updateRow i (B i)).det) =
      ∑ i, (A.updateCol i (fun j ↦ B j i)).det := by
  simp only [Matrix.det_apply]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (Fin m)))]
  apply sum_congr rfl
  intro σ _
  simp only [← smul_sum]
  congr 1
  rw [← Equiv.sum_comp σ]
  apply sum_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    rw [Matrix.updateRow_self, Matrix.updateCol_self]
  · rw [Matrix.updateRow_ne (σ.injective.ne h), Matrix.updateCol_ne h]

/-- The sum of Vandermonde determinants after every possible single-coordinate
unit increment equals the rank times the original determinant. -/
theorem sum_det_vandermonde_update_add_one {m : ℕ} (x : Fin m → ℝ) :
    (∑ i, (Matrix.vandermonde (Function.update x i (x i+1))).det) =
      (m:ℝ)*(Matrix.vandermonde x).det := by
  classical
  let A := Matrix.vandermonde x
  let B := Matrix.vandermonde (fun i ↦ x i+1)
  have hRow (i : Fin m) : Matrix.vandermonde (Function.update x i (x i+1)) = A.updateRow i (B i) := by
    ext j k
    by_cases h : j = i
    · subst j
      simp [A,B,Matrix.vandermonde_apply,Matrix.updateRow_self]
    · simp [A,Matrix.vandermonde_apply,Matrix.updateRow_ne h,Function.update_of_ne h]
  have hCol (i : Fin m) : (A.updateCol i (fun j ↦ B j i)).det = A.det := by
    let c : Fin m → ℝ := fun k ↦ (i.val.choose k.val:ℝ)
    have hB : (fun j ↦ B j i) = fun j ↦ ∑ k, c k • A j k := by
      funext j
      simp only [A,B,c,Matrix.vandermonde_apply,smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (i.val.choose k:ℝ)*x j^k), add_pow]
      simp only [one_pow,one_mul,mul_comm (x j ^ _) _]
      apply sum_subset (range_mono (Nat.succ_le_of_lt i.isLt))
      intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (fun h ↦ hk (mem_range.mpr h)))),Nat.cast_zero,zero_mul]
    rw [hB, Matrix.det_updateCol_sum]
    simp [c]
  simp only [hRow]
  rw [sum_det_replace_row_eq_sum_det_replace_col]
  simp only [hCol, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,A]

/-- The positive Vandermonde weight of a strictly ordered configuration. -/
@[expose] def oyParticleVandermonde {m : ℕ} (a : OYParticleConfiguration m) : ℝ :=
  (Matrix.vandermonde fun i ↦ (a.level i:ℝ)).det

theorem oyParticleVandermonde_pos {m : ℕ} (a : OYParticleConfiguration m) :
    0 < oyParticleVandermonde a := by
  rw [oyParticleVandermonde, Matrix.det_vandermonde]
  exact prod_pos fun i _ ↦ prod_pos fun j hj ↦ sub_pos.mpr (Nat.cast_lt.mpr (a.strictMono (mem_Ioi.mp hj)))

/-- An attempted forward Poisson jump of one particle. -/
@[expose] def oySuccessorLevels {m : ℕ} (a : OYParticleConfiguration m) (i : Fin m) : Fin m → ℕ :=
  Function.update a.level i (a.level i+1)

theorem monotone_oySuccessorLevels {m : ℕ} (a : OYParticleConfiguration m) (i : Fin m) :
    Monotone (oySuccessorLevels a i) := by
  intro j k hjk
  rcases hjk.eq_or_lt with rfl | hjk
  · exact le_rfl
  unfold oySuccessorLevels
  by_cases hj : j = i
  · subst j
    rw [Function.update_self,Function.update_of_ne hjk.ne']
    exact a.strictMono hjk
  · rw [Function.update_of_ne hj]
    by_cases hk : k = i
    · subst k
      rw [Function.update_self]
      exact (a.strictMono hjk).le.trans (Nat.le_succ _)
    · rw [Function.update_of_ne hk]
      exact (a.strictMono hjk).le

/-- Killed jumps have zero Vandermonde weight. -/
theorem det_vandermonde_oySuccessorLevels_eq_zero {m : ℕ}
    (a : OYParticleConfiguration m) (i : Fin m) (hi : ¬ StrictMono (oySuccessorLevels a i)) :
    (Matrix.vandermonde fun j ↦ (oySuccessorLevels a i j:ℝ)).det = 0 := by
  apply Matrix.det_vandermonde_eq_zero_iff.mpr
  unfold StrictMono at hi
  push Not at hi
  obtain ⟨j,k,hjk,hkj⟩ := hi
  refine ⟨j,k,?_ ,hjk.ne⟩
  exact_mod_cast le_antisymm (monotone_oySuccessorLevels a i hjk.le) hkj

/-- The sum of the surviving unit-jump Vandermonde weights. -/
theorem sum_det_vandermonde_oySuccessorLevels {m : ℕ} (a : OYParticleConfiguration m) :
    (∑ i, (Matrix.vandermonde fun j ↦ (oySuccessorLevels a i j:ℝ)).det) =
      (m:ℝ)*oyParticleVandermonde a := by
  classical
  unfold oyParticleVandermonde
  rw [← sum_det_vandermonde_update_add_one]
  apply sum_congr rfl
  intro i _
  congr 2 with j
  by_cases h : j = i
  · subst j; simp [oySuccessorLevels]
  · simp [oySuccessorLevels, Function.update_of_ne h]

/-- The Doob transform of the killed nonintersecting Poisson transition. -/
@[expose] def oyPoissonDysonTransition {m : ℕ} (rate : ℝ≥0) (d : ℝ)
    (a b : OYParticleConfiguration m) : ℝ :=
  oyPoissonNonintersectingTransition rate d a b * (oyParticleVandermonde b/oyParticleVandermonde a)

theorem oyPoissonDysonTransition_nonneg {m : ℕ} (rate : ℝ≥0) {d : ℝ} (hd : 0 ≤ d)
    (a b : OYParticleConfiguration m) : 0 ≤ oyPoissonDysonTransition rate d a b := by
  unfold oyPoissonDysonTransition
  exact mul_nonneg (by simpa only [sub_zero] using oyPoissonNonintersectingTransition_nonneg rate hd a b)
    (div_nonneg (oyParticleVandermonde_pos b).le (oyParticleVandermonde_pos a).le)

end HalfSpaceKPZ.Polymer
