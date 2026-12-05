module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonOccupationMeasurable
import HalfSpaceKPZ.Polymer.WhittakerCappedSlice

/-! # Fixed-time spatial L² convergence of the pinned bridge occupation -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- After summing over all particle ranks and integrating the unused
coordinates, the spatial envelope remains a product exponential in the
queried coordinates. -/
theorem exists_oyPoissonBridgeStripOccupation_scaled_le_exp_abs {m r : ℕ}
    {t x : ℝ} {k L : ℕ → ℕ} (u : Fin (r+1) → ℝ) (hu : StrictMono u) (h₀ : 0 < u 0)
    (hT : u (Fin.last r) < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (hL : ∀ᶠ N in atTop, L N ≤ N^2)
    (a b : ∀ N, ↥(oyBoundedConfigurations (m+1) (L N)))
    (ha : ∀ N, (a N).val = oyConsecutiveParticleConfiguration (m+1) 0)
    (hb : ∀ N, (b N).val = oyConsecutiveParticleConfiguration (m+1) (k N)) :
    ∃ D β : ℝ, 0 < D ∧ 0 < β ∧ ∀ᶠ N : ℕ in atTop, ∀ z : Fin (r+1) → ℝ,
      ‖(√(N:ℝ))^(r+1) * oyPoissonBridgeStripOccupation (N:ℝ≥0) t u
        (a N) (b N) (N^2) (fun j ↦ (oyDiffusivePoint N (z j,u j)).1)‖ ≤
          D*exp (-β*(∑ j, |z j|)) := by
  obtain ⟨C,β,hC,hβ,hEnv⟩ := exists_oyPoissonCylinderStepDensity_le_marginalEnvelope
    (m := m) u hu h₀ hT hk hx
  let E := oyPoissonMultiCutSpatialEnvelope (m := m) (r := r) 1 β
  have hI : Integrable E := integrable_oyPoissonMultiCutSpatialEnvelope m r 1 hβ
  let G := ∫ v, E v
  have hG : 0 ≤ G := integral_nonneg (fun v ↦ mul_nonneg zero_le_one (exp_pos _).le)
  let D := 1 + (Fintype.card (Fin (r+1) → Fin (m+1)):ℝ)*C*G
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,β,hD,hβ,?_⟩
  filter_upwards [hEnv,hL,eventually_gt_atTop (0:ℕ)] with N hE hLN hN z
  rw [oyPoissonBridgeStripOccupation_scaled_eq_integral hN hLN u hu hT (a N) (b N) (ha N) (hb N) z]
  let U := exp (-β * ∑ j, |z j|)
  have hBound (i : Fin (r+1) → Fin (m+1)) :
      ‖∫ v, oyPoissonCylinderStepDensity N (k N) u t (oyInsertCutCoordinates i (fun j ↦ -z j) v)‖ ≤
        (C*U)*G := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hI.const_mul _)
    apply ae_of_all
    intro v
    simpa only [U,E,oyPoissonMultiCutSpatialEnvelope,abs_neg,one_mul] using hE i (fun j ↦ -z j) v
  calc
    _ ≤ ∑ i : Fin (r+1) → Fin (m+1),
        ‖∫ v, oyPoissonCylinderStepDensity N (k N) u t (oyInsertCutCoordinates i (fun j ↦ -z j) v)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin (r+1) → Fin (m+1), (C*U)*G := sum_le_sum (fun i _ ↦ hBound i)
    _ ≤ D * U := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      unfold D
      nlinarith only [show 0 ≤ U from (exp_pos _).le]

/-- For each fixed strictly increasing tuple of interior times, the actual
normalized strip occupation converges in squared spatial L² to the
Gaussian bridge occupation. -/
theorem tendsto_integral_sq_sub_oyPoissonBridgeStripOccupation_scaled {m r : ℕ}
    {t x : ℝ} {k L : ℕ → ℕ} (u : Fin (r+1) → ℝ) (hu : StrictMono u) (h₀ : 0 < u 0)
    (hT : u (Fin.last r) < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (hL : ∀ᶠ N in atTop, L N ≤ N^2)
    (a b : ∀ N, ↥(oyBoundedConfigurations (m+1) (L N)))
    (ha : ∀ N, (a N).val = oyConsecutiveParticleConfiguration (m+1) 0)
    (hb : ∀ N, (b N).val = oyConsecutiveParticleConfiguration (m+1) (k N)) :
    Tendsto (fun N : ℕ ↦ ∫ z : Fin (r+1) → ℝ,
      ((√(N:ℝ))^(r+1) * oyPoissonBridgeStripOccupation (N:ℝ≥0) t u
        (a N) (b N) (N^2) (fun j ↦ (oyDiffusivePoint N (z j,u j)).1) -
        oyGaussianBridgeStripOccupation m u t x z)^2) atTop (𝓝 0) := by
  let F (N : ℕ) (z : Fin (r+1) → ℝ) :=
    (√(N:ℝ))^(r+1) * oyPoissonBridgeStripOccupation (N:ℝ≥0) t u
      (a N) (b N) (N^2) (fun j ↦ (oyDiffusivePoint N (z j,u j)).1)
  let G (z : Fin (r+1) → ℝ) := oyGaussianBridgeStripOccupation m u t x z
  have hTend (z) : Tendsto (fun N ↦ F N z) atTop (𝓝 (G z)) :=
    tendsto_oyPoissonBridgeStripOccupation_scaled u hu h₀ hT hk hx hL a b ha hb z
  have hFm (N : ℕ) : Measurable (F N) := by
    apply measurable_const.mul
    apply measurable_oyPoissonBridgeStripOccupation_comp _ _ _ _ measurable_const
    apply Measurable.of_eval
    intro j
    exact (measurable_oyDiffusivePoint N).fst.comp
      ((measurable_pi_apply j).prodMk measurable_const)
  have hGm : Measurable G := measurable_oyGaussianBridgeStripOccupation_comp measurable_const measurable_id
  obtain ⟨D,β,hD,hβ,hEnv⟩ := exists_oyPoissonBridgeStripOccupation_scaled_le_exp_abs
    u hu h₀ hT hk hx hL a b ha hb
  let J (z : Fin (r+1) → ℝ) := D*exp (-β*(∑ j, |z j|))
  have hG (z) : ‖G z‖ ≤ J z := le_of_tendsto (hTend z).norm (hEnv.mono (fun N hN ↦ hN z))
  let E (z : Fin (r+1) → ℝ) := (2*D)^2 * exp (-(2*β)*(∑ j, |z j|))
  have hI : Integrable E := by
    have h := integrable_prod_exp_neg_mul_abs (ι := Fin (r+1)) (show 0 < 2*β by positivity)
    apply (h.const_mul ((2*D)^2)).congr
    apply ae_of_all
    intro z
    change (2*D)^2 * (∏ j, exp (-(2*β)*|z j|)) = _
    rw [← exp_sum,← mul_sum]
  change Tendsto (fun N ↦ ∫ z, (F N z-G z)^2) atTop (𝓝 0)
  rw [← integral_zero (α := Fin (r+1) → ℝ) (G := ℝ) (μ := volume)]
  apply tendsto_integral_filter_of_dominated_convergence E
  · exact Eventually.of_forall (fun N ↦ (((hFm N).sub hGm).pow_const 2).aestronglyMeasurable)
  · filter_upwards [hEnv] with N hN
    apply ae_of_all
    intro z
    have hDiff : ‖F N z-G z‖ ≤ 2 * J z := by
      calc
        _ ≤ ‖F N z‖+‖G z‖ := norm_sub_le _ _
        _ ≤ J z + J z := add_le_add (hN z) (hG z)
        _ = _ := (two_mul _).symm
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) hDiff 2).trans_eq ?_
    unfold E J
    rw [← mul_assoc, mul_pow, ← exp_natCast_mul]
    push_cast
    ring_nf
  · exact hI
  · apply ae_of_all
    intro z
    simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((hTend z).sub (tendsto_const_nhds (x := G z))).pow 2

end HalfSpaceKPZ.Polymer
