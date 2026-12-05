module

public import HalfSpaceKPZ.Polymer.OConnellYorOccupationCollisionIdentity

/-! # Exact spatial square of a finite signed occupation mixture -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

/-- A finite signed measure on configuration cylinders read out on the
physical Brownian strips, with one diffusive factor per observed site. -/
@[expose] def oyDiffusiveWeightedOccupation {m r L : ℕ} (N ℓ : ℕ) (q : Fin (r+1) → ℝ)
    (P : (Fin (r+1) → ↥(oyBoundedConfigurations m L)) → ℝ) (z : Fin (r+1) → ℝ) : ℝ :=
  (√(N:ℝ))^(r+1)*∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
    P c * ∏ j, oyConfigurationStripOccupation ℓ (c j).val (oyDiffusivePoint N (z j,q j)).1

/-- The exact spatial square identity holds for arbitrary real signed weights
on the common configuration box, in particular for two pin laws subtracted. -/
theorem integral_sq_oyDiffusiveWeightedOccupation_eq {m r L N : ℕ} (hN : 0 < N)
    (ℓ : ℕ) (hℓ : L ≤ ℓ) (q : Fin (r+1) → ℝ)
    (P : (Fin (r+1) → ↥(oyBoundedConfigurations m L)) → ℝ) :
    Integrable (fun z ↦ (oyDiffusiveWeightedOccupation N ℓ q P z)^2) ∧
    (∫ z, (oyDiffusiveWeightedOccupation N ℓ q P z)^2) =
      (√(N:ℝ))^(r+1)*∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
        ∑ d : Fin (r+1) → ↥(oyBoundedConfigurations m L),
          (P c*P d)*(∏ j, oyParticleCollisionMultiplicity (c j).val (d j).val) := by
  let S := Fin (r+1) → ↥(oyBoundedConfigurations m L)
  let T (c : S) (j : Fin (r+1)) (z : ℝ) :=
    oyConfigurationStripOccupation ℓ (c j).val (oyDiffusivePoint N (z,q j)).1
  let G (c d : S) (z : Fin (r+1) → ℝ) := ∏ j, T c j (z j)*T d j (z j)
  let R (c d : S) := ∏ j, oyParticleCollisionMultiplicity (c j).val (d j).val
  have hG (c d : S) : Integrable (G c d) := Integrable.fintype_prod (fun j ↦
    integrable_mul_oyConfigurationStripOccupation_diffusive N ℓ hN hℓ (c j) (d j) (q j))
  have hGI (c d : S) : (∫ z, G c d z) = R c d*((√(N:ℝ))⁻¹)^(r+1) := by
    unfold G
    rw [integral_fintype_prod_volume_eq_prod (fun j z ↦ T c j z*T d j z)]
    simp only [T,R,integral_mul_oyConfigurationStripOccupation_diffusive N ℓ hN hℓ,prod_mul_distrib,Fin.prod_const]
  have hExp (z : Fin (r+1) → ℝ) : (oyDiffusiveWeightedOccupation N ℓ q P z)^2 =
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
  refine ⟨(integrable_finsetSum _ (fun c _ ↦ integrable_finsetSum _ (fun d _ ↦
    (hG c d).const_mul (P c*P d)))).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun c _ ↦ integrable_finsetSum _
    (fun d _ ↦ (hG c d).const_mul (P c*P d)))]
  simp_rw [integral_finsetSum _ (fun d _ ↦ (hG _ d).const_mul _),integral_const_mul,hGI]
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
