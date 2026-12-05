module

public import HalfSpaceKPZ.Polymer.OConnellYorMultipathChaosTail
public import HalfSpaceKPZ.Probability.WhiteNoiseWickInverseMoment

/-! # Inverse moments and strict positivity for coalescing multipath limits -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

private theorem integrable_exp_scaled_inner {D : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsFiniteMeasure μ] {F : D → NoiseTests} (hF : StronglyMeasurable F)
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ᵐ x ∂μ, ‖F x‖ ≤ K) (c : ℝ) :
    Integrable (fun p : D × D ↦ exp (c^2*⟪F p.1,F p.2⟫_ℝ)) (μ.prod μ) := by
  have hc : Continuous (fun p : NoiseTests × NoiseTests ↦ exp (c^2*⟪p.1,p.2⟫_ℝ)) :=
    continuous_exp.comp ((continuous_fst.inner continuous_snd).const_mul (c^2))
  have hm : StronglyMeasurable (fun p : D × D ↦ exp (c^2*⟪F p.1,F p.2⟫_ℝ)) :=
    hc.comp_stronglyMeasurable
      ((hF.comp_measurable measurable_fst).prodMk (hF.comp_measurable measurable_snd))
  apply (integrable_const (exp (c^2*K^2))).mono' hm.aestronglyMeasurable
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hBound,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hBound] with p h₁ h₂
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((real_inner_le_norm _ _).trans (by rw [pow_two]; exact mul_le_mul h₁ h₂ (norm_nonneg _) hK))
    (sq_nonneg c))

/-- The squared norm of a Wick mixture at a scaled noise strength is the
replica integral of the exponential of the correspondingly scaled covariance. -/
theorem norm_sq_integral_whiteNoiseWickExpL2_smul {D : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsFiniteMeasure μ] {F : D → NoiseTests} (hF : StronglyMeasurable F)
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ᵐ x ∂μ, ‖F x‖ ≤ K) (c : ℝ) :
    ‖∫ u, whiteNoiseWickExpL2 (c • F u) ∂μ‖^2 =
      ∫ p : D × D, exp (c^2*⟪F p.1,F p.2⟫_ℝ) ∂μ.prod μ := by
  have hG := integrable_whiteNoiseWickExpL2_comp
    ((continuous_const_smul c).comp_stronglyMeasurable hF)
    (hBound.mono fun x hx ↦ by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg c))
  rw [← real_inner_self_eq_norm_sq,inner_integral_whiteNoiseWickExpL2 hG hG]
  simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two c]
  exact (integral_prod _ (integrable_exp_scaled_inner hF hK hBound c)).symm

/-- At diffusive temperature the replicated test covariance equals the
diffusive scaling of the shared clock time. -/
theorem inner_oyRescaledHistoryClockTest_eq_sharedTime
    {m N : ℕ} {a b : OYParticleConfiguration m} (hN : 0 < N) (L : ℕ)
    (hL : ∀ i, b.level i ≤ L) {t : ℝ} (ht : 0 < t) (u v : OYHistoryClock a b)
    (hu : u.2 ∈ oyJumpSimplex u.1.length 0 t) (hv : v.2 ∈ oyJumpSimplex v.1.length 0 t) :
    ⟪oyRescaledHistoryClockTest N (oyDiffusiveTemperature N) L 0 t u,
      oyRescaledHistoryClockTest N (oyDiffusiveTemperature N) L 0 t v⟫_ℝ =
      √(N:ℝ)*(∫ q in Ioo 0 t, oyHistoryClockSharedOccupation ((u,v),q)) := by
  simp only [oyRescaledHistoryClockTest]
  rw [inner_oyDiffusiveNoisePullback hN,inner_oyHistoryNoiseTest_eq_overlap _ _ _ _ le_rfl le_rfl
    (oyPathTimes_mem_lineEnsembleJumpTimes ht hu) (oyPathTimes_mem_lineEnsembleJumpTimes ht hv),
    ← integral_oyHistoryClockSharedOccupation_eq_overlap L hL ht u v hu hv,
    ← pow_two, sq_oyDiffusiveTemperature]

private theorem ae_inner_oyRescaledHistoryClockTest_eq_sharedTime
    {m N : ℕ} {a b : OYParticleConfiguration m} (hN : 0 < N) (L : ℕ)
    (hL : ∀ i, b.level i ≤ L) {t : ℝ} (ht : 0 < t)
    [IsProbabilityMeasure (oyHistoryClockLaw a b 0 t)] :
    let μ := oyHistoryClockLaw a b 0 t
    let F := oyRescaledHistoryClockTest (a := a) (b := b) N (oyDiffusiveTemperature N) L 0 t
    ∀ᵐ p ∂μ.prod μ, ⟪F p.1,F p.2⟫_ℝ =
      √(N:ℝ)*(∫ u in Ioo 0 t, oyHistoryClockSharedOccupation (p,u)) := by
  let μ := oyHistoryClockLaw a b 0 t
  have hu := ae_oyHistoryClockLaw_mem a b 0 t
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hu,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hu] with p h₁ h₂
  exact inner_oyRescaledHistoryClockTest_eq_sharedTime hN L hL ht p.1 p.2 h₁ h₂

/-- An exponential overlap bound controls inverse moments for every
temperature whose squared strength is at most half the overlap exponent. -/
theorem inversePowerMoment_oyRescaledHistoryClockWick_temperature_le
    {m N : ℕ} {a b : OYParticleConfiguration m} (hN : 0 < N) (L : ℕ)
    (hL : ∀ i, b.level i ≤ L) (hab : ∀ i, a.level i ≤ b.level i) {t : ℝ} (ht : 0 < t)
    {c : ℝ} (hc : c^2 ≤ 2) {E : ℝ} (hE : 0 ≤ E)
    (hOverlap : ∫ p, exp (4*√(N:ℝ)*(∫ u in Ioo 0 t, oyHistoryClockSharedOccupation (p,u)))
      ∂(oyHistoryClockLaw a b 0 t).prod (oyHistoryClockLaw a b 0 t) ≤ E) (q : ℕ) :
    inversePowerMoment whiteNoiseLaw (q:ℝ)
      (⇑(∫ u, whiteNoiseWickExpL2 (c • oyRescaledHistoryClockTest N (oyDiffusiveTemperature N) L 0 t u)
        ∂oyHistoryClockLaw a b 0 t)) ≤ wickInverseMomentBound (E+1) (E+1) q := by
  let μ := oyHistoryClockLaw a b 0 t
  let β := oyDiffusiveTemperature N
  let F := oyRescaledHistoryClockTest (a := a) (b := b) N β L 0 t
  let K := √(β^2*((m:ℝ)*(t-0)))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw a b ht hab
  have hK : 0 ≤ K := sqrt_nonneg _
  have hF : StronglyMeasurable F := (continuous_oyRescaledHistoryClockTest hN β L 0 t).stronglyMeasurable
  have hNorm : ∀ᵐ u ∂μ, ‖F u‖ ≤ K := (ae_oyHistoryClockLaw_mem a b 0 t).mono fun u hu ↦
    (norm_oyRescaledHistoryClockTest hN β L hL le_rfl ht u hu).le
  have hInner := ae_inner_oyRescaledHistoryClockTest_eq_sharedTime (a := a) hN L hL ht
  have hNonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ ⟪F p.1,F p.2⟫_ℝ :=
    hInner.mono fun p hp ↦ hp ▸ mul_nonneg (sqrt_nonneg _) (integral_nonneg
      (fun u ↦ (oyHistoryClockSharedOccupation_nonneg_le (p,u)).1))
  have hI : Integrable (fun p ↦ exp (4*⟪F p.1,F p.2⟫_ℝ)) (μ.prod μ) := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using integrable_exp_scaled_inner hF hK hNorm 2
  have hIle : ∫ p, exp (4*⟪F p.1,F p.2⟫_ℝ) ∂μ.prod μ ≤ E := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hOverlap
    exact hInner.mono fun p hp ↦ by
      have hp' : ⟪F p.1,F p.2⟫_ℝ = _ := hp
      dsimp only
      rw [hp',mul_assoc]
  have hBound (d : ℝ) (hd : d^2 ≤ 4) : ‖∫ u, whiteNoiseWickExpL2 (d • F u) ∂μ‖^2 ≤ E := by
    rw [norm_sq_integral_whiteNoiseWickExpL2_smul hF hK hNorm d]
    exact (integral_mono_ae (integrable_exp_scaled_inner hF hK hNorm d) hI
      (hNonneg.mono fun p hp ↦ exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd hp))).trans hIle
  have hScaled : ∀ᵐ u ∂μ, ‖c • F u‖ ≤ |c| * K :=
    hNorm.mono fun u hu ↦ by rw [norm_smul,Real.norm_eq_abs]; gcongr
  have hBig : (√(2:ℝ)*c)^2 ≤ 4 := by rw [mul_pow,sq_sqrt (by norm_num)]; linarith
  have hFour : ‖∫ u, whiteNoiseWickExpL2 (√(2:ℝ) • (c • F u)) ∂μ‖^2 ≤ E := by
    simpa only [smul_smul] using hBound (√(2:ℝ)*c) hBig
  exact inversePowerMoment_integral_whiteNoiseWickExpL2_le (hF.const_smul c)
    (mul_nonneg (abs_nonneg _) hK) hScaled hE hE (hBound c (hc.trans (by norm_num))) hFour q

/-- Every inverse moment of the actual normalized coalescing multipath
partition is eventually bounded uniformly in the diffusive discretization. -/
theorem exists_eventually_inversePowerMoment_oyRescaledNonintersectingWickPartitionL2_le
    {m : ℕ} (hm : 0 < m) {t x : ℝ} {k L : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (hL : ∀ᶠ N : ℕ in atTop, k N+(m-1) ≤ L N) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ,
      let a := oyConsecutiveParticleConfiguration m 0
      let b := oyConsecutiveParticleConfiguration m (k N)
      inversePowerMoment whiteNoiseLaw (q:ℝ)
        (⇑(oyRescaledNonintersectingWickPartitionL2 a b N
          (oyDiffusiveTemperature N) (L N) 0 t)) ≤ wickInverseMomentBound (E+1) (E+1) q := by
  obtain ⟨A,hA⟩ := exists_eventually_integral_exp_oyConsecutiveClockOverlap_le hm ht hk hx 2 (by norm_num)
  let E := max A 0
  have hE : 0 ≤ E := le_max_right _ _
  refine ⟨E,hE,?_⟩
  filter_upwards [hA,hL,eventually_gt_atTop (0:ℕ)] with N hA hL hN q a b
  let μ := oyHistoryClockLaw a b 0 t
  have hab (i : Fin m) : a.level i ≤ b.level i := by dsimp [a,b,oyConsecutiveParticleConfiguration]; omega
  have hb (i : Fin m) : b.level i ≤ L N := by dsimp [b,oyConsecutiveParticleConfiguration]; have := i.isLt; omega
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw a b ht hab
  let β := oyDiffusiveTemperature N
  let F := oyRescaledHistoryClockTest (a := a) (b := b) N β (L N) 0 t
  let K := √(β^2*((m:ℝ)*(t-0)))
  have hK : 0 ≤ K := sqrt_nonneg _
  have hF : StronglyMeasurable F := (continuous_oyRescaledHistoryClockTest hN β (L N) 0 t).stronglyMeasurable
  have hNorm : ∀ᵐ u ∂μ, ‖F u‖ ≤ K := (ae_oyHistoryClockLaw_mem a b 0 t).mono fun u hu ↦
    (norm_oyRescaledHistoryClockTest hN β (L N) hb le_rfl ht u hu).le
  have hInner : ∀ᵐ p ∂μ.prod μ, ⟪F p.1,F p.2⟫_ℝ =
      √(N:ℝ)*(∫ u in Ioo 0 t, oyHistoryClockSharedOccupation (p,u)) :=
    ae_inner_oyRescaledHistoryClockTest_eq_sharedTime hN (L N) hb ht
  have hInner₀ : ∀ᵐ p ∂μ.prod μ, 0 ≤ ⟪F p.1,F p.2⟫_ℝ :=
    hInner.mono fun p hp ↦ hp ▸ mul_nonneg (sqrt_nonneg _) (integral_nonneg
      (fun u ↦ (oyHistoryClockSharedOccupation_nonneg_le (p,u)).1))
  let H₂ (p : OYHistoryClock a b × OYHistoryClock a b) := exp (2*⟪F p.1,F p.2⟫_ℝ)
  have hSqrt₂ : √(2:ℝ)^2 = 2 := sq_sqrt (by norm_num)
  have hI₂ : Integrable H₂ (μ.prod μ) := by
    simpa only [H₂,hSqrt₂] using integrable_exp_scaled_inner hF hK hNorm √(2:ℝ)
  have hInt₂ : (∫ p, H₂ p ∂μ.prod μ) ≤ E := calc
    _ = ∫ p, exp (2*√(N:ℝ)*(∫ u in Ioo 0 t, oyHistoryClockSharedOccupation (p,u))) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [hInner] with p hp
      dsimp only [H₂]
      rw [hp,mul_assoc]
    _ ≤ A := hA
    _ ≤ E := le_max_left _ _
  have hBound (c : ℝ) (hc : c^2 ≤ 2) :
      ‖∫ u, whiteNoiseWickExpL2 (c • F u) ∂μ‖^2 ≤ E := by
    rw [norm_sq_integral_whiteNoiseWickExpL2_smul hF hK hNorm c]
    refine (integral_mono_ae (integrable_exp_scaled_inner hF hK hNorm c) hI₂ ?_).trans hInt₂
    filter_upwards [hInner₀] with p hp
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hp)
  rw [← integral_oyRescaledHistoryClockWick_eq hN β (L N) hb le_rfl ht]
  exact inversePowerMoment_integral_whiteNoiseWickExpL2_le hF hK hNorm hE hE
    (by simpa only [one_smul] using hBound 1 (by norm_num))
    (hBound √(2:ℝ) hSqrt₂.le) q

/-- A coalescing multipath limit on the common noise is strictly positive
at the given deterministic spacetime endpoints. -/
theorem ae_pos_of_tendsto_oyRescaledNonintersectingWickPartitionL2
    {m : ℕ} (hm : 0 < m) {t x : ℝ} {k L : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (hL : ∀ᶠ N : ℕ in atTop, k N+(m-1) ≤ L N) (Y : Lp ℝ 2 whiteNoiseLaw)
    (hY : Tendsto (fun N : ℕ ↦ oyRescaledNonintersectingWickPartitionL2
      (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m (k N))
      N (oyDiffusiveTemperature N) (L N) 0 t) atTop (𝓝 Y)) :
    ∀ᵐ ω ∂whiteNoiseLaw, 0 < Y ω := by
  obtain ⟨E,_,hE⟩ := exists_eventually_inversePowerMoment_oyRescaledNonintersectingWickPartitionL2_le
    hm ht hk hx hL
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hE
  let X (N : ℕ) := oyRescaledNonintersectingWickPartitionL2
    (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m (k N))
    N (oyDiffusiveTemperature N) (L N) 0 t
  have hShift : Tendsto (fun n ↦ X (n+N₀)) atTop (𝓝 Y) := hY.comp (tendsto_add_atTop_nat N₀)
  have hBound : inversePowerMoment whiteNoiseLaw 1 Y ≤ wickInverseMomentBound (E+1) (E+1) 1 :=
    inversePowerMoment_le_of_tendstoInMeasure 1
      (X := fun n ↦ ⇑(X (n+N₀))) (fun _ ↦ (Lp.stronglyMeasurable _).measurable.aemeasurable)
      (tendstoInMeasure_of_tendsto_Lp hShift) (fun n ↦ by
        simpa only [Nat.cast_one] using hN₀ (n+N₀) (Nat.le_add_left _ _) 1)
  exact ae_pos_of_inversePowerMoment_ne_top zero_lt_one (Lp.stronglyMeasurable _).measurable.aemeasurable
    (ne_top_of_le_ne_top (by unfold wickInverseMomentBound; exact ENNReal.ofReal_ne_top) hBound)

end HalfSpaceKPZ.Polymer
