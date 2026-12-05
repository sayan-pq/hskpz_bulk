module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryNoise

/-! # Ordered multipath overlap in the common white-noise coupling -/

noncomputable section

public section

open Real Set
open scoped InnerProductSpace

namespace HalfSpaceKPZ.Polymer

/-- The overlap of two multipath histories counts the time they each
occupy the same strip, with the multiplicity of contributing intervals. -/
@[expose] def oyHistoryOverlap {m₁ m₂ k₁ k₂ : ℕ}
    (p : Fin (k₁+1) → Fin m₁ → ℕ) (q : Fin (k₂+1) → Fin m₂ → ℕ)
    (τ : Fin (k₁+2) → ℝ) (σ : Fin (k₂+2) → ℝ) : ℝ :=
  ∑ i : Fin (k₁+1) × Fin m₁, ∑ j : Fin (k₂+1) × Fin m₂,
    if p i.1 i.2 = q j.1 j.2 then
      max 0 (min (τ i.1.succ) (σ j.1.succ)-max (τ i.1.castSucc) (σ j.1.castSucc))
    else 0

theorem oyHistoryOverlap_nonneg {m₁ m₂ k₁ k₂ : ℕ}
    (p : Fin (k₁+1) → Fin m₁ → ℕ) (q : Fin (k₂+1) → Fin m₂ → ℕ)
    (τ : Fin (k₁+2) → ℝ) (σ : Fin (k₂+2) → ℝ) : 0 ≤ oyHistoryOverlap p q τ σ := by
  unfold oyHistoryOverlap
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    ite_nonneg (le_max_left _ _) le_rfl

/-- The inner product of the exact multipath noise tests is their
occupied-strip overlap times the two inverse temperatures. -/
theorem inner_oyHistoryNoiseTest_eq_overlap {m₁ m₂ k₁ k₂ : ℕ} (β γ : ℝ)
    (p : Fin (k₁+1) → Fin m₁ → ℕ) (q : Fin (k₂+1) → Fin m₂ → ℕ)
    {s t a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) {τ : Fin (k₁+2) → ℝ} {σ : Fin (k₂+2) → ℝ}
    (hτ : τ ∈ lineEnsembleJumpTimes k₁ s t) (hσ : σ ∈ lineEnsembleJumpTimes k₂ a b) :
    ⟪oyHistoryNoiseTest β p τ,oyHistoryNoiseTest γ q σ⟫_ℝ = β*γ*oyHistoryOverlap p q τ σ := by
  have hτ₀ (i : Fin (k₁+2)) : 0 ≤ τ i := hs.trans (hτ.2.1 ▸ hτ.1 (Fin.zero_le _))
  have hσ₀ (j : Fin (k₂+2)) : 0 ≤ σ j := ha.trans (hσ.2.1 ▸ hσ.1 (Fin.zero_le _))
  let A (i : Fin (k₁+1) × Fin m₁) := oyStripIncrementTest (p i.1 i.2) (τ i.1.castSucc) (τ i.1.succ)
  let B (j : Fin (k₂+1) × Fin m₂) := oyStripIncrementTest (q j.1 j.2) (σ j.1.castSucc) (σ j.1.succ)
  have hA (i : Fin (k₁+1) × Fin m₁) : oyStripIncrementTest (p i.1 i.2) 0 (τ i.1.succ)-
      oyStripIncrementTest (p i.1 i.2) 0 (τ i.1.castSucc) = A i :=
    oyStripIncrementTest_sub _ (hτ₀ _) (hτ.1 i.1.castSucc_le_succ)
  have hB (j : Fin (k₂+1) × Fin m₂) : oyStripIncrementTest (q j.1 j.2) 0 (σ j.1.succ)-
      oyStripIncrementTest (q j.1 j.2) 0 (σ j.1.castSucc) = B j :=
    oyStripIncrementTest_sub _ (hσ₀ _) (hσ.1 j.1.castSucc_le_succ)
  have hI : ⟪∑ i, A i,∑ j, B j⟫_ℝ = oyHistoryOverlap p q τ σ := by
    rw [sum_inner,oyHistoryOverlap]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : p i.1 i.2 = q j.1 j.2
    · dsimp only [A,B]
      rw [ite_eq_left h,← h,inner_oyStripIncrementTest_same]
    · exact (inner_oyStripIncrementTest_of_ne h _ _ _ _).trans (ite_eq_right h).symm
  unfold oyHistoryNoiseTest
  simp_rw [hA,hB]
  rw [real_inner_smul_left,real_inner_smul_right,hI,mul_assoc]

end HalfSpaceKPZ.Polymer
