module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryClockOverlap
public import HalfSpaceKPZ.Polymer.OConnellYorPinnedExponentialOverlap
public import HalfSpaceKPZ.Polymer.OConnellYorRescaledNonintersectingWick
public import HalfSpaceKPZ.Polymer.WickReplicaTail

/-! # The actual coalescing multipath Wick chaos has a uniform tail -/

noncomputable section

public section

open Filter Finset MeasureTheory Set Real
open scoped InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

variable {m : ℕ} {a b : OYParticleConfiguration m}

/-- Pull the clock-indexed path-family test back to the diffusive noise. -/
@[expose] def oyRescaledHistoryClockTest (N : ℕ) (β : ℝ) (L : ℕ) (s t : ℝ)
    (x : OYHistoryClock a b) : NoiseTests :=
  oyDiffusiveNoisePullback N (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L x.1) (oyPathTimes s t x.2))

theorem continuous_oyRescaledHistoryClockTest {N : ℕ} (hN : 0 < N) (β : ℝ) (L : ℕ) (s t : ℝ) :
    Continuous (oyRescaledHistoryClockTest (a := a) (b := b) N β L s t) := by
  apply continuous_sigma
  intro p
  change Continuous (fun u : Fin p.length → ℝ ↦ oyDiffusiveNoisePullback N
    (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p) (oyPathTimes s t u)))
  exact (continuous_oyDiffusiveNoisePullback hN).comp
    ((continuous_oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p)).comp (continuous_oyPathTimes s t))

theorem norm_oyRescaledHistoryClockTest {N : ℕ} (hN : 0 < N) (β : ℝ) (L : ℕ) (hL : ∀ i,b.level i ≤ L)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (x : OYHistoryClock a b)
    (hx : x.2 ∈ oyJumpSimplex x.1.length s t) :
    ‖oyRescaledHistoryClockTest N β L s t x‖ = √(β^2*((m:ℝ)*(t-s))) := by
  let F := oyHistoryNoiseTest β (oyJumpHistoryStrips a b L x.1) (oyPathTimes s t x.2)
  let G := oyDiffusiveNoisePullback N F
  change ‖G‖ = √(β^2*((m:ℝ)*(t-s)))
  have hSq : ‖G‖^2 = β^2*((m:ℝ)*(t-s)) := calc
    _ = ⟪G,G⟫_ℝ := (real_inner_self_eq_norm_sq G).symm
    _ = ⟪F,F⟫_ℝ := inner_oyDiffusiveNoisePullback hN F F
    _ = ‖F‖^2 := real_inner_self_eq_norm_sq F
    _ = _ := norm_sq_oyHistoryNoiseTest β (oyJumpHistoryStrips a b L x.1)
      (injective_oyJumpHistoryStrips a b L hL x.1) hs (oyPathTimes_mem_lineEnsembleJumpTimes hst hx)
  rw [← hSq,Real.sqrt_sq (norm_nonneg G)]

theorem integral_oyRescaledHistoryClockWick_eq {N : ℕ} (hN : 0 < N) (β : ℝ) (L : ℕ)
    (hL : ∀ i,b.level i ≤ L) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    (∫ x,whiteNoiseWickExpL2 (oyRescaledHistoryClockTest (a := a) (b := b) N β L s t x)
      ∂oyHistoryClockLaw a b s t) = oyRescaledNonintersectingWickPartitionL2 a b N β L s t := by
  let F := oyRescaledHistoryClockTest (a := a) (b := b) N β L s t
  have hF := continuous_oyRescaledHistoryClockTest (a := a) (b := b) hN β L s t
  unfold oyRescaledNonintersectingWickPartitionL2
  exact integral_oyHistoryClockLaw a b L hst.le (fun x ↦ whiteNoiseWickExpL2 (F x))
    (continuous_whiteNoiseWickExpL2.comp hF).stronglyMeasurable fun p ↦ by
      have := isFiniteMeasure_oyJumpSimplex_restrict p.length s t
      apply integrable_whiteNoiseWickExpL2_comp (hF.comp continuous_sigmaMk).stronglyMeasurable
      filter_upwards [ae_restrict_mem (isOpen_oyJumpSimplex p.length s t).measurableSet] with u hu
      exact (norm_oyRescaledHistoryClockTest hN β L hL hs hst ⟨p,u⟩ hu).le

/-- The actual diffusively coupled normalized multipath partition has an
eventually uniform geometric bound over all Wiener orders. -/
theorem exists_eventually_oyRescaledNonintersectingWick_coeff_norm_le {m : ℕ} (hm : 0 < m)
    {t x : ℝ} {k L : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (hL : ∀ᶠ N : ℕ in atTop, k N+(m-1) ≤ L N) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      let a := oyConsecutiveParticleConfiguration m 0
      let b := oyConsecutiveParticleConfiguration m (k N)
      ‖orderedWienerCoefficient n (oyRescaledNonintersectingWickPartitionL2 a b N
        (oyDiffusiveTemperature N) (L N) 0 t)‖ ≤ K*(1/2:ℝ)^n := by
  obtain ⟨E,hE⟩ := exists_eventually_integral_exp_oyConsecutiveClockOverlap_le hm ht hk hx 4 (by norm_num)
  refine ⟨√E,?_⟩
  filter_upwards [hE,hL,eventually_gt_atTop (0:ℕ)] with N hE hL hN n a b
  let μ := oyHistoryClockLaw a b 0 t
  have hab (i : Fin m) : a.level i ≤ b.level i := by dsimp [a,b,oyConsecutiveParticleConfiguration]; omega
  have hb (i : Fin m) : b.level i ≤ L N := by
    dsimp [b,oyConsecutiveParticleConfiguration]
    have := i.isLt
    omega
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw a b ht hab
  let β := oyDiffusiveTemperature N
  let F := oyRescaledHistoryClockTest (a := a) (b := b) N β (L N) 0 t
  let C := √(β^2*((m:ℝ)*(t-0)))
  have mF : StronglyMeasurable F := (continuous_oyRescaledHistoryClockTest hN β (L N) 0 t).stronglyMeasurable
  have hNorm : ∀ᵐ u ∂μ, ‖F u‖ ≤ C := (ae_oyHistoryClockLaw_mem a b 0 t).mono fun u hu ↦
    (norm_oyRescaledHistoryClockTest hN β (L N) hb le_rfl ht u hu).le
  have hLeg : ∀ᵐ p ∂μ.prod μ,
      p.1.2 ∈ oyJumpSimplex p.1.1.length 0 t ∧ p.2.2 ∈ oyJumpSimplex p.2.1.length 0 t :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (ae_oyHistoryClockLaw_mem a b 0 t)).and
      ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (ae_oyHistoryClockLaw_mem a b 0 t))
  let H (uv : OYHistoryClock a b × OYHistoryClock a b) := exp (4*⟪F uv.1,F uv.2⟫_ℝ)
  have hIH : Integrable H (μ.prod μ) := by
    have cF := continuous_oyRescaledHistoryClockTest (a := a) (b := b) hN β (L N) 0 t
    have cH : Continuous H := continuous_exp.comp (((cF.comp continuous_fst).inner
      (cF.comp continuous_snd)).const_mul 4)
    apply (integrable_const (exp (4*C^2))).mono' cH.stronglyMeasurable.aestronglyMeasurable
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hNorm,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hNorm] with uv h₁ h₂
    change ‖exp (4*⟪F uv.1,F uv.2⟫_ℝ)‖ ≤ _
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((real_inner_le_norm _ _).trans (by rw [pow_two]; exact mul_le_mul h₁ h₂ (norm_nonneg _) (sqrt_nonneg _)))
      (by norm_num))
  have hEq : H =ᵐ[μ.prod μ] fun uv ↦
      exp (4*√(N:ℝ)*(∫ v in Ioo 0 t,oyHistoryClockSharedOccupation (uv,v))) := by
    filter_upwards [hLeg] with uv hu
    change exp (4*⟪F uv.1,F uv.2⟫_ℝ) = _
    simp only [F,oyRescaledHistoryClockTest]
    rw [inner_oyDiffusiveNoisePullback hN,
      inner_oyHistoryNoiseTest_eq_overlap β β _ _ le_rfl le_rfl
        (oyPathTimes_mem_lineEnsembleJumpTimes ht hu.1) (oyPathTimes_mem_lineEnsembleJumpTimes ht hu.2),
      ← integral_oyHistoryClockSharedOccupation_eq_overlap (L N) hb ht uv.1 uv.2 hu.1 hu.2,
      ← pow_two β,sq_oyDiffusiveTemperature]
    congr 1
    ring
  have hR : (∫ u, ∫ v, exp (4*⟪F u,F v⟫_ℝ) ∂μ ∂μ) ≤ E := by
    rw [← integral_prod H hIH,integral_congr_ae hEq]
    exact hE
  rw [← integral_oyRescaledHistoryClockWick_eq hN β (L N) hb le_rfl ht]
  exact norm_orderedWienerCoefficient_wickMixture_le_of_replica μ mF hNorm hR n

end HalfSpaceKPZ.Polymer
