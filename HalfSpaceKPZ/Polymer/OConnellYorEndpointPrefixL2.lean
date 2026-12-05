module

public import HalfSpaceKPZ.Polymer.OConnellYorConsecutiveCompactPin
public import HalfSpaceKPZ.Polymer.OConnellYorWeightedOccupationSquare
public import HalfSpaceKPZ.Polymer.OConnellYorPinnedCollisionBound

/-! # Endpoint increments of the early pinned occupation coefficients -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem scaledDysonCollisionGaps {N : ℕ} (hN : 0 < N) (D : ℝ)
    {r : ℕ} (q : Fin (r+1) → ℝ) :
    (√(N:ℝ))^(r+1) * ((D/√((N:ℝ)*q 0)) *
      ∏ j : Fin r, D/√((N:ℝ)*(q j.succ-q j.castSucc))) =
        (D/√(q 0)) * ∏ j : Fin r, D/√(q j.succ-q j.castSucc) := by
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hRoot := (sqrt_pos.mpr hN').ne'
  have hG (d : ℝ) : D/√((N:ℝ)*d) = (D/√d)*(√(N:ℝ))⁻¹ := by
    rw [sqrt_mul hN'.le,div_eq_mul_inv,mul_inv]
    ring
  simp_rw [hG]
  rw [prod_mul_distrib,Fin.prod_const,inv_pow,pow_succ (√(N:ℝ))]
  field_simp [hRoot, pow_ne_zero _ hRoot]

/-- Compact-uniform spatial squared norm for the difference of two actual
pinned occupation coefficients before the terminal strip. The bound is a
diffusive Lipschitz increment squared times the unpinned collision envelope. -/
theorem exists_eventually_integral_sq_oyDiffusivePinnedOccupation_sub_le_dyson
    {m : ℕ} (hm : 0 < m) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {k l L ℓ : ℕ}, L ≤ ℓ →
        |oyConsecutivePinCenter N t k| ≤ R → |oyConsecutivePinCenter N t l| ≤ R →
        ∀ (a b b' : ↥(oyBoundedConfigurations m L)),
          a.val = oyConsecutiveParticleConfiguration m 0 →
          b.val = oyConsecutiveParticleConfiguration m k →
          b'.val = oyConsecutiveParticleConfiguration m l →
          ∀ {r : ℕ} (q : Fin (r+1) → ℝ), StrictMono q → 0 < q 0 → q (Fin.last r) ≤ t-δ →
            Integrable (fun z ↦ (oyDiffusivePinnedOccupation N t q a b ℓ z-
              oyDiffusivePinnedOccupation N t q a b' ℓ z)^2) ∧
            (∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z-oyDiffusivePinnedOccupation N t q a b' ℓ z)^2) ≤
                ((C/δ^(oyConsecutiveExitExponent m+1))*(|(k:ℝ)-(l:ℝ)|/√(N:ℝ)))^2 *
                  ((D/√(q 0))*∏ j : Fin r, D/√(q j.succ-q j.castSucc)) := by
  obtain ⟨C,hC,hIncrement⟩ := exists_eventually_oyPoissonBridgeCylinderMass_terminal_sub_le_dyson
    (m := m) ht hR
  obtain ⟨E,hE,hSite⟩ := exists_sum_attach_oyPoissonDysonTransition_occupation_le hm
  let D : ℝ := (m:ℝ)*((m:ℝ)*E)
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr hm) (mul_pos (Nat.cast_pos.mpr hm) hE)
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hIncrement,eventually_gt_atTop (0:ℕ)] with N hInc hN
  intro δ hδ hδ₁ k l L ℓ hℓ hk hl a b b' ha hb hb' r q hq h₀ hT
  let S := Fin (r+1) → ↥(oyBoundedConfigurations m L)
  let P (c : S) :=
    oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t a.val b.val (fun j ↦ (c j).val)-
    oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t a.val b'.val (fun j ↦ (c j).val)
  let Q (c : S) := oyPoissonDysonCylinderMass (N:ℝ≥0) q a.val (fun j ↦ (c j).val)
  let W (c d : S) := ∏ j, oyParticleCollisionMultiplicity (c j).val (d j).val
  let A := (C/δ^(oyConsecutiveExitExponent m+1))*(|(k:ℝ)-(l:ℝ)|/√(N:ℝ))
  let B (d : ℝ) := if 0 < d then (m:ℝ)*E/√((N:ℝ)*d) else (m:ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB (d : ℝ) : 0 ≤ B d := by unfold B; split <;> positivity
  have hRate : 0 < (N:ℝ≥0) := Nat.cast_pos.mpr hN
  have hMass (d : ℝ) (hd : 0 ≤ d) (c : ↥(oyBoundedConfigurations m L)) :
      (∑ z : ↥(oyBoundedConfigurations m L), oyPoissonDysonTransition (N:ℝ≥0) d c.val z.val) ≤ 1 := by
    simpa only [← Finset.sum_attach (oyBoundedConfigurations m L),Finset.attach_eq_univ] using
      sum_oyPoissonDysonTransition_le_one hm (N:ℝ≥0) hd c.val (oyBoundedConfigurations m L)
  have hSite' (d : ℝ) (hd : 0 ≤ d) (c : ↥(oyBoundedConfigurations m L)) (i : ℕ) :
      (∑ z : ↥(oyBoundedConfigurations m L), oyPoissonDysonTransition (N:ℝ≥0) d c.val z.val *
          (∑ j : Fin m, if i = z.val.level j then 1 else 0)) ≤ B d := by
    simpa only [B,NNReal.coe_natCast] using hSite (N:ℝ≥0) hRate hd c i
  have hQ (c : S) : 0 ≤ Q c := by
    unfold Q oyPoissonDysonCylinderMass
    exact mul_nonneg (oyPoissonDysonTransition_nonneg _ h₀.le _ _)
      (prod_nonneg fun j _ ↦ oyPoissonDysonTransition_nonneg _ (sub_nonneg.mpr (hq.monotone j.castSucc_le_succ)) _ _)
  have hP (c : S) : |P c| ≤ A*Q c := by
    simpa only [P,A,Q,ha,hb,hb'] using hInc hδ hδ₁ k l hk hl q (fun j ↦ (c j).val) hq.monotone h₀.le hT
  have hRead (z : Fin (r+1) → ℝ) : oyDiffusivePinnedOccupation N t q a b ℓ z-
      oyDiffusivePinnedOccupation N t q a b' ℓ z = oyDiffusiveWeightedOccupation N ℓ q P z := by
    simp only [P,oyDiffusivePinnedOccupation,oyPoissonBridgeStripOccupation,
      oyDiffusiveWeightedOccupation,← mul_sub,Finset.sum_sub_distrib, sub_mul]
  have hSq := integral_sq_oyDiffusiveWeightedOccupation_eq hN ℓ hℓ q P
  simp_rw [hRead]
  refine ⟨hSq.1,?_⟩
  rw [hSq.2]
  have hPair : (∑ c : S, ∑ d : S, P c*P d*W c d) ≤ A^2*∑ c : S, ∑ d : S, Q c*Q d*W c d := by
    simp only [mul_sum]
    apply sum_le_sum
    intro c _
    apply sum_le_sum
    intro d _
    have hW : 0 ≤ W c d := prod_nonneg fun j _ ↦ oyParticleCollisionMultiplicity_nonneg _ _
    calc
      _ ≤ |P c*P d| * W c d := mul_le_mul_of_nonneg_right (le_abs_self _) hW
      _ ≤ ((A*Q c)*(A*Q d))*W c d := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hP c) (hP d) (abs_nonneg _) (mul_nonneg hA (hQ c))) hW
      _ = _ := by ring
  change (√(N:ℝ))^(r+1)*(∑ c : S, ∑ d : S, P c*P d*W c d) ≤ _
  have hUnpinned := sum_oyPoissonDysonCylinder_collisionProduct_le (N:ℝ≥0) q hq.monotone h₀.le a B hB hMass hSite'
  have hBScale (d : ℝ) (hd : 0 < d) : (m:ℝ)*B d = D/√((N:ℝ)*d) := by
    unfold B D
    rw [ite_eq_left hd]
    ring
  have hGap (j : Fin r) := hBScale _ (sub_pos.mpr (hq j.castSucc_lt_succ))
  rw [hBScale _ h₀] at hUnpinned
  simp only [hGap] at hUnpinned
  calc
    _ ≤ (√(N:ℝ))^(r+1)*(A^2*∑ c : S, ∑ d : S, Q c*Q d*W c d) :=
      mul_le_mul_of_nonneg_left hPair (by positivity)
    _ ≤ (√(N:ℝ))^(r+1)*(A^2*((D/√((N:ℝ)*q 0))*
        ∏ j : Fin r, D/√((N:ℝ)*(q j.succ-q j.castSucc)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUnpinned (sq_nonneg A)) (by positivity)
    _ = _ := by
      rw [mul_left_comm,← mul_assoc ((√(N:ℝ))^(r+1)),mul_assoc ((√(N:ℝ))^(r+1))]
      rw [scaledDysonCollisionGaps hN D q]

end HalfSpaceKPZ.Polymer
