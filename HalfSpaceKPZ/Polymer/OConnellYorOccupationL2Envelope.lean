module

public import HalfSpaceKPZ.Polymer.OConnellYorOccupationNormalization

/-! # Uniform fixed-time L² domination for the diffusive occupation density -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped NNReal Topology Classical

namespace HalfSpaceKPZ.Polymer

theorem oyDiffusivePinnedOccupation_nonneg {m r L N : ℕ} {t : ℝ}
    (q : Fin (r+1) → ℝ) (hq : Monotone q) (h₀ : 0 ≤ q 0) (hT : q (Fin.last r) ≤ t)
    (a b : ↥(oyBoundedConfigurations m L)) (ℓ : ℕ) (z : Fin (r+1) → ℝ) :
    0 ≤ oyDiffusivePinnedOccupation N t q a b ℓ z := by
  unfold oyDiffusivePinnedOccupation oyPoissonBridgeStripOccupation
  refine mul_nonneg (pow_nonneg (sqrt_nonneg _) _) (sum_nonneg (fun c _ ↦ mul_nonneg ?_ ?_))
  · exact oyPoissonBridgeCylinderMass_nonneg _ q a.val b.val _ hq h₀ hT
  · apply prod_nonneg
    intro j _
    unfold oyConfigurationStripOccupation
    exact sum_nonneg fun _ _ ↦ by split <;> norm_num

/-- A pointwise occupation upper bound controls the entire squared spatial
norm by the exact, fixed-order spatial mass. -/
theorem integral_sq_oyDiffusivePinnedOccupation_le_of_bound {m r L N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (q : Fin (r+1) → ℝ) (hq : Monotone q) (h₀ : 0 ≤ q 0)
    (hT : q (Fin.last r) ≤ t) (a b : ↥(oyBoundedConfigurations m L))
    (hab : ∀ i, a.val.level i ≤ b.val.level i) (ℓ : ℕ) (A : ℝ)
    (hA : ∀ z, oyDiffusivePinnedOccupation N t q a b ℓ z ≤ A) :
    Integrable (fun z ↦ (oyDiffusivePinnedOccupation N t q a b ℓ z)^2) ∧
      (∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2) ≤ A*(m:ℝ)^(r+1) := by
  let f := oyDiffusivePinnedOccupation N t q a b ℓ
  have hf : Integrable f := integrable_oyDiffusivePinnedOccupation hN t q a b ℓ
  have hBound (z : Fin (r+1) → ℝ) : f z^2 ≤ A*f z := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hA z) (oyDiffusivePinnedOccupation_nonneg q hq h₀ hT a b ℓ z)
  have hSq := (hf.const_mul A).mono_nonneg (hf.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun z ↦ sq_nonneg (f z)) (ae_of_all _ hBound)
  refine ⟨hSq,?_⟩
  exact (integral_mono hSq (hf.const_mul A) hBound).trans_eq (by
    rw [integral_const_mul,integral_oyDiffusivePinnedOccupation hN a b hab q hq ht h₀ hT ℓ])

/-- Uniform squared spatial norm of a fixed-order occupation density
on ordered time cuts ending before `t-ε`. -/
theorem eventually_integral_sq_oyDiffusivePinnedOccupation_le
    {m : ℕ} (hm : 0 < m) {t x ε : ℝ} {k : ℕ → ℕ} (ht : 0 < t) (hε : 0 < ε)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let S := ↥(oyBoundedConfigurations m (k N+(m-1)))
      ∀ (a b : S), a.val = oyConsecutiveParticleConfiguration m 0 →
        b.val = oyConsecutiveParticleConfiguration m (k N) →
        ∀ (r : ℕ) (q : Fin (r+1) → ℝ), StrictMono q → 0 < q 0 → q (Fin.last r) ≤ t-ε →
          ∀ (ℓ : ℕ), k N+(m-1) ≤ ℓ →
            Integrable (fun z ↦ (oyDiffusivePinnedOccupation N t q a b ℓ z)^2) ∧
              (∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2) ≤
                C*((D/√(q 0))*∏ j : Fin r, D/√(q j.succ-q j.castSucc))*(m:ℝ)^(r+1) := by
  obtain ⟨C,D,hC,hD,h⟩ := eventually_oyPoissonBridgeStripOccupation_scaled_le hm ht hε hk hx
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with N h hN
  dsimp only
  intro a b ha hb r q hq h₀ hT ℓ hℓ
  have hab (i : Fin m) : a.val.level i ≤ b.val.level i := by
    rw [ha,hb]
    change 0+i.val ≤ k N+i.val
    omega
  have hEnd : q (Fin.last r) ≤ t := hT.trans (by linarith)
  exact integral_sq_oyDiffusivePinnedOccupation_le_of_bound hN ht q hq.monotone h₀.le hEnd a b hab ℓ _
    (fun z ↦ h a b ha hb r q hq h₀ hT ℓ hℓ (fun j ↦ (oyDiffusivePoint N (z j,q j)).1))

end HalfSpaceKPZ.Polymer
