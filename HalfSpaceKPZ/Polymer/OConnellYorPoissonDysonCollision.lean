module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonDysonBounds
public import HalfSpaceKPZ.Polymer.OConnellYorHistoryCutOccupation

/-! # Uniform one-step collision bounds for two Poisson Dyson replicas -/

noncomputable section

public section

open Finset Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The collision expectation of one unpinned Dyson chain against any fixed
configuration, uniformly over the initial state and finite cutoff. -/
theorem exists_sum_oyPoissonDysonTransition_collision_le_inv_sqrt {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (rate : ℝ≥0), 0 < rate → ∀ {d : ℝ}, 0 < d →
      ∀ (a c : OYParticleConfiguration m) (S : Finset (OYParticleConfiguration m)),
        (∑ b ∈ S, oyPoissonDysonTransition rate d a b * oyParticleCollisionMultiplicity b c) ≤
          C/√((rate:ℝ)*d) := by
  obtain ⟨C,hC,hOcc⟩ := exists_sum_oyPoissonDysonTransition_atLevel_le_inv_sqrt hm
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine ⟨(m:ℝ)*(m:ℝ)*C,by positivity,?_⟩
  intro rate hr d hd a c S
  calc
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ b ∈ S,
        oyPoissonDysonTransition rate d a b * oyDysonAtLevel i (c.level j) b := by
      simp only [oyParticleCollisionMultiplicity,oyDysonAtLevel,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ ∑ _ : Fin m, ∑ _ : Fin m, C/√((rate:ℝ)*d) :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hOcc rate hr hd a S i (c.level j)
    _ = _ := by simp [nsmul_eq_mul,mul_div_assoc,mul_assoc]

/-- One-step product-chain collision envelope for two arbitrary initial
configurations of the same rank. -/
theorem exists_sum_oyPoissonDysonTransition_pair_collision_le_inv_sqrt {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (rate : ℝ≥0), 0 < rate → ∀ {d : ℝ}, 0 < d →
      ∀ (a a' : OYParticleConfiguration m) (S S' : Finset (OYParticleConfiguration m)),
        (∑ b ∈ S, ∑ c ∈ S',
          (oyPoissonDysonTransition rate d a b * oyPoissonDysonTransition rate d a' c) *
            oyParticleCollisionMultiplicity b c) ≤ C/√((rate:ℝ)*d) := by
  obtain ⟨C,hC,hOcc⟩ := exists_sum_oyPoissonDysonTransition_collision_le_inv_sqrt hm
  refine ⟨C,hC,?_⟩
  intro rate hr d hd a a' S S'
  rw [sum_comm]
  calc
    _ = ∑ c ∈ S', oyPoissonDysonTransition rate d a' c *
        (∑ b ∈ S, oyPoissonDysonTransition rate d a b * oyParticleCollisionMultiplicity b c) := by
      simp only [mul_sum]
      exact sum_congr rfl fun c _ ↦ sum_congr rfl fun b _ ↦ by ring
    _ ≤ ∑ c ∈ S', oyPoissonDysonTransition rate d a' c * (C/√((rate:ℝ)*d)) := by
      exact sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hOcc rate hr hd a c S)
        (oyPoissonDysonTransition_nonneg rate hd.le _ _)
    _ ≤ 1*(C/√((rate:ℝ)*d)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_oyPoissonDysonTransition_le_one hm rate hd.le a' S') (by positivity)
    _ = _ := one_mul _

end HalfSpaceKPZ.Polymer
