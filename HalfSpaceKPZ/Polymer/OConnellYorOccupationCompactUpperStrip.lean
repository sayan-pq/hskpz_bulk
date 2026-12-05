module

public import HalfSpaceKPZ.Polymer.OConnellYorCompactUpperStripMoment
public import HalfSpaceKPZ.Polymer.OConnellYorOccupationCollisionIdentity

/-! # Geometric late-time spatial L² envelopes for the coalescing coefficients -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The squared diffusive occupation at fixed cuts is an ordered product of
scaled shared occupations of two independent actual history clocks. -/
theorem integral_sq_oyDiffusivePinnedOccupation_eq_clockShared {m n L N ℓ : ℕ}
    (hN : 0 < N) (hℓ : L ≤ ℓ) {t : ℝ} (ht : 0 < t)
    (q : Fin (n+1) → ℝ) (hq : Monotone q) (h₀ : 0 ≤ q 0) (hT : q (Fin.last n) ≤ t)
    (a b : ↥(oyBoundedConfigurations m L)) (hab : ∀ i, a.val.level i ≤ b.val.level i) :
    let μ := oyHistoryClockLaw a.val b.val 0 t
    (∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2) =
      ∫ p, ∏ j : Fin (n+1), √(N:ℝ)*oyHistoryClockSharedOccupation (p,q j) ∂μ.prod μ := by
  intro μ
  rw [integral_sq_oyDiffusivePinnedOccupation_eq_collisionCylinderSum hN t q a b ℓ hℓ]
  simp only [prod_mul_distrib,Fin.prod_const,integral_const_mul]
  rw [integral_prod_oyHistoryClockSharedOccupation_eq_cylinderSum
    (Nat.cast_pos.mpr hN) a b hab q hq ht h₀ hT]

/-- Every fixed rank has simultaneous geometric (L^2) tails over the
upper time strip, uniformly for coalescing endpoints on a compact window. -/
theorem exists_eventually_integral_sq_oyDiffusivePinnedOccupation_upperStrip_le_geometric
    {m : ℕ} (hm : 0 < m) {t R : ℝ} (ht : 0 < t) {g : ℝ} (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {k L ℓ : ℕ}, L ≤ ℓ →
      |oyConsecutivePinCenter N t k| ≤ R →
      ∀ a b : ↥(oyBoundedConfigurations m L),
        a.val = oyConsecutiveParticleConfiguration m 0 → b.val = oyConsecutiveParticleConfiguration m k →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ t/2 → ∀ n : ℕ,
          (∫ q in oyJumpSimplex (n+1) 0 t ∩ {q | t-δ < q (Fin.last n)},
            (∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2)) ≤ C*g⁻¹^n*δ^(1/4:ℝ) := by
  obtain ⟨C,hC,hTail⟩ := exists_eventually_integral_oyConsecutiveClockOverlap_upperStrip_le_geometric
    (R := R) hm ht hg
  refine ⟨C,hC,?_⟩
  filter_upwards [hTail,eventually_gt_atTop (0:ℕ)] with N hTailN hN
  intro k L ℓ hℓ hk a b ha hb δ hδ hδT n
  let A := oyConsecutiveParticleConfiguration m 0
  let B := oyConsecutiveParticleConfiguration m k
  let μ := oyHistoryClockLaw A B 0 t
  let S := oyJumpSimplex (n+1) 0 t ∩ {q | t-δ < q (Fin.last n)}
  have hab (i : Fin m) : a.val.level i ≤ b.val.level i := by
    simp [ha,hb,oyConsecutiveParticleConfiguration]
  have hA : A ∈ oyBoundedConfigurations m L := by simpa only [← ha,A] using a.property
  have hB : B ∈ oyBoundedConfigurations m L := by simpa only [← hb,B] using b.property
  let aa : ↥(oyBoundedConfigurations m L) := ⟨A,hA⟩
  let bb : ↥(oyBoundedConfigurations m L) := ⟨B,hB⟩
  have heA : aa = a := Subtype.ext ha.symm
  have heB : bb = b := Subtype.ext hb.symm
  have hSm : MeasurableSet S := (isOpen_oyJumpSimplex _ _ _).measurableSet.inter
    (measurableSet_lt measurable_const (measurable_pi_apply _))
  change (∫ q in S, (∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2)) ≤ _
  have hEq : (∫ q in S, (∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2)) =
      ∫ q in S, (∫ p, ∏ j : Fin (n+1), √(N:ℝ)*oyHistoryClockSharedOccupation (p,q j) ∂μ.prod μ) := by
    apply setIntegral_congr_fun hSm
    intro q hq
    have hab' (i : Fin m) : aa.val.level i ≤ bb.val.level i := by rw [heA,heB]; exact hab i
    have h := integral_sq_oyDiffusivePinnedOccupation_eq_clockShared hN hℓ ht q hq.1.1.monotone
      (hq.1.2 0).1.le (hq.1.2 _).2.le aa bb hab'
    change (∫ z,(oyDiffusivePinnedOccupation N t q aa bb ℓ z)^2) =
      ∫ p, ∏ j : Fin (n+1), √(N:ℝ)*oyHistoryClockSharedOccupation (p,q j) ∂μ.prod μ at h
    rwa [heA,heB] at h
  rw [hEq]
  exact hTailN k hk hδ hδT n

end HalfSpaceKPZ.Polymer
