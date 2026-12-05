module

public import HalfSpaceKPZ.Polymer.OConnellYorOccupationNormalization
import Mathlib.MeasureTheory.Integral.Pi

/-! # Spatial square of the exact pinned occupation coefficient -/

noncomputable section

public section

open Finset MeasureTheory Real Set
open scoped NNReal Classical

namespace HalfSpaceKPZ.Polymer

private theorem diffusiveCell_indicator_mul (N i j : ℕ) (q z : ℝ) :
    (oyDiffusiveSpatialCell N i q).indicator (1 : ℝ → ℝ) z *
      (oyDiffusiveSpatialCell N j q).indicator (1 : ℝ → ℝ) z =
      if i = j then (oyDiffusiveSpatialCell N i q).indicator 1 z else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    simp only [indicator_apply, Pi.one_apply]
    split <;> norm_num
  · rw [ite_eq_right h]
    by_cases hi : z ∈ oyDiffusiveSpatialCell N i q
    · have hj : z ∉ oyDiffusiveSpatialCell N j q := by
        intro hj
        change oyDiffusiveRank N z q = (i:ℤ) at hi
        change oyDiffusiveRank N z q = (j:ℤ) at hj
        exact h (by exact_mod_cast hi.symm.trans hj)
      rw [indicator_of_notMem hj,mul_zero]
    · rw [indicator_of_notMem hi,zero_mul]

private theorem mul_stripOccupation_diffusive_eq_sum_cells {m L : ℕ} (N ℓ : ℕ) (hℓ : L ≤ ℓ)
    (a b : ↥(oyBoundedConfigurations m L)) (q z : ℝ) :
    oyConfigurationStripOccupation ℓ a.val (oyDiffusivePoint N (z,q)).1 *
      oyConfigurationStripOccupation ℓ b.val (oyDiffusivePoint N (z,q)).1 =
      ∑ i : Fin m, ∑ j : Fin m, if a.val.level i = b.val.level j then
        (oyDiffusiveSpatialCell N (ℓ-a.val.level i) q).indicator 1 z else 0 := by
  simp only [stripOccupation_diffusive_eq_sum_cells]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have ha := (mem_oyBoundedConfigurations.mp a.property i).trans hℓ
  have hb := (mem_oyBoundedConfigurations.mp b.property j).trans hℓ
  rw [diffusiveCell_indicator_mul]
  exact if_congr (show ℓ-a.val.level i = ℓ-b.val.level j ↔ a.val.level i = b.val.level j by omega) rfl rfl

private theorem integrable_pair_cell {m L : ℕ} (N ℓ : ℕ) (hN : 0 < N)
    (a b : ↥(oyBoundedConfigurations m L)) (q : ℝ) (i j : Fin m) :
    Integrable (fun z : ℝ ↦ if a.val.level i = b.val.level j then
      (oyDiffusiveSpatialCell N (ℓ-a.val.level i) q).indicator (1 : ℝ → ℝ) z else 0) := by
  by_cases h : a.val.level i = b.val.level j
  · simpa only [ite_eq_left h] using integrable_diffusiveSpatialCell_one N (ℓ-a.val.level i) hN q
  · simpa only [ite_eq_right h,Pi.zero_def] using (integrable_zero ℝ ℝ volume)

theorem integrable_mul_oyConfigurationStripOccupation_diffusive {m L : ℕ} (N ℓ : ℕ)
    (hN : 0 < N) (hℓ : L ≤ ℓ) (a b : ↥(oyBoundedConfigurations m L)) (q : ℝ) :
    Integrable (fun z : ℝ ↦ oyConfigurationStripOccupation ℓ a.val (oyDiffusivePoint N (z,q)).1 *
      oyConfigurationStripOccupation ℓ b.val (oyDiffusivePoint N (z,q)).1) := by
  simp_rw [mul_stripOccupation_diffusive_eq_sum_cells N ℓ hℓ]
  exact integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _
    (fun j _ ↦ integrable_pair_cell N ℓ hN a b q i j))

/-- Two particles' strips overlap precisely when their levels agree.
Each shared strip contributes the diffusive cell length. -/
theorem integral_mul_oyConfigurationStripOccupation_diffusive {m L : ℕ} (N ℓ : ℕ)
    (hN : 0 < N) (hℓ : L ≤ ℓ) (a b : ↥(oyBoundedConfigurations m L)) (q : ℝ) :
    (∫ z : ℝ, oyConfigurationStripOccupation ℓ a.val (oyDiffusivePoint N (z,q)).1 *
      oyConfigurationStripOccupation ℓ b.val (oyDiffusivePoint N (z,q)).1) =
      oyParticleCollisionMultiplicity a.val b.val*(√(N:ℝ))⁻¹ := by
  simp_rw [mul_stripOccupation_diffusive_eq_sum_cells N ℓ hℓ]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _
    (fun j _ ↦ integrable_pair_cell N ℓ hN a b q i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ integrable_pair_cell N ℓ hN a b q _ j)]
  unfold oyParticleCollisionMultiplicity
  simp only [sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : a.val.level i = b.val.level j
  · simp only [ite_eq_left h,integral_diffusiveSpatialCell_one N _ hN,one_mul]
  · simp only [ite_eq_right h,integral_zero,zero_mul]

/-- The spatial integral of the squared diffusive occupation density at
fixed cuts is the exact finite two-replica collision cylinder. -/
theorem integral_sq_oyDiffusivePinnedOccupation_eq_collisionCylinderSum {m r L N : ℕ}
    (hN : 0 < N) (t : ℝ) (q : Fin (r+1) → ℝ) (a b : ↥(oyBoundedConfigurations m L))
    (ℓ : ℕ) (hℓ : L ≤ ℓ) :
    (∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2) =
      (√(N:ℝ))^(r+1)*oyPoissonBridgeCollisionCylinderSum (N:ℝ≥0) t q a b := by
  let S := Fin (r+1) → ↥(oyBoundedConfigurations m L)
  let T (c : S) (j : Fin (r+1)) (z : ℝ) :=
    oyConfigurationStripOccupation ℓ (c j).val (oyDiffusivePoint N (z,q j)).1
  let P (c : S) := oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t a.val b.val (fun j ↦ (c j).val)
  let G (c d : S) (z : Fin (r+1) → ℝ) := ∏ j, T c j (z j)*T d j (z j)
  let R (c d : S) := ∏ j, oyParticleCollisionMultiplicity (c j).val (d j).val
  have hG (c d : S) : Integrable (G c d) := Integrable.fintype_prod (fun j ↦
    integrable_mul_oyConfigurationStripOccupation_diffusive N ℓ hN hℓ (c j) (d j) (q j))
  have hGI (c d : S) : (∫ z, G c d z) = R c d*((√(N:ℝ))⁻¹)^(r+1) := by
    unfold G
    rw [integral_fintype_prod_volume_eq_prod (fun j z ↦ T c j z*T d j z)]
    simp only [T,R,integral_mul_oyConfigurationStripOccupation_diffusive N ℓ hN hℓ,prod_mul_distrib,Fin.prod_const]
  have hExp (z : Fin (r+1) → ℝ) : (oyDiffusivePinnedOccupation N t q a b ℓ z)^2 =
      ((√(N:ℝ))^(r+1))^2*∑ c : S, ∑ d : S, (P c*P d)*G c d z := by
    change ((√(N:ℝ))^(r+1)*∑ c : S, P c * ∏ j, T c j (z j))^2 = _
    rw [mul_pow]
    congr 1
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro d _
    dsimp only [G]
    rw [prod_mul_distrib]
    ring
  simp_rw [hExp]
  rw [integral_const_mul,integral_finsetSum _ (fun c _ ↦ integrable_finsetSum _
    (fun d _ ↦ (hG c d).const_mul (P c*P d)))]
  simp_rw [integral_finsetSum _ (fun d _ ↦ (hG _ d).const_mul _),integral_const_mul,hGI]
  unfold oyPoissonBridgeCollisionCylinderSum
  change ((√(N:ℝ))^(r+1))^2*∑ c : S, ∑ d : S, (P c*P d)*(R c d*((√(N:ℝ))⁻¹)^(r+1)) =
    (√(N:ℝ))^(r+1)*∑ c : S, ∑ d : S, (P c*P d)*R c d
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  rw [inv_pow]
  field_simp [(sqrt_pos.mpr (Nat.cast_pos.mpr hN : 0 < (N:ℝ))).ne']

end HalfSpaceKPZ.Polymer
