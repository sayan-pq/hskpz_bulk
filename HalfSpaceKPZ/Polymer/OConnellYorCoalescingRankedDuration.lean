module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingDurationLimit
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedQueryLaw
public import HalfSpaceKPZ.Polymer.OConnellYorMovingDurationNormalizer
import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveFullChaos

/-! # Moving-duration finite queries of the actual coalescing ranked log -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Express the moving-duration centering using its value at the reference
time. Both the Poisson waiting term and the Wick term contribute. -/
theorem oyCoalescingRankedLogCenter_duration_add {N : ℕ} (hN : 0 < N)
    (k : ℕ) (t c : ℝ) :
    oyCoalescingRankedLogCenter N k (t+c/√(N:ℝ)) =
      oyCoalescingRankedLogCenter N k t - (√(N:ℝ)+1/2)*c := by
  have hS : √(N:ℝ) ≠ 0 := (sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hSq := sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hD : (N:ℝ)/(√(N:ℝ)) = √(N:ℝ) :=
    (div_eq_iff hS).mpr (hSq.symm.trans (pow_two _))
  have hE : √(N:ℝ)*(c/√(N:ℝ)) = c := by field_simp [hS]
  calc
    _ = oyCoalescingRankedLogCenter N k t - ((N:ℝ)/√(N:ℝ)*c + √(N:ℝ)*(c/√(N:ℝ))/2) := by
      unfold oyCoalescingRankedLogCenter
      rw [sq_oyDiffusiveTemperature]
      ring
    _ = _ := by rw [hD,hE]; ring

private theorem exists_oyPositiveDurationRatio {t : ℝ} (ht : 0 < t) (c : ℝ) :
    ∃ α : ℕ → ℝ, (∀ N, 0 < α N) ∧ Tendsto α atTop (𝓝 1) ∧
      Tendsto (fun N : ℕ ↦ √(N:ℝ)*(α N-1)) atTop (𝓝 (c/t)) ∧
      ∀ᶠ N : ℕ in atTop, α N*t = t+c/√(N:ℝ) := by
  let D (N : ℕ) := 1+(c/t)*(√(N:ℝ))⁻¹
  let α (N : ℕ) := max (1/2:ℝ) (D N)
  have hD : Tendsto D atTop (𝓝 1) := by
    have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hInv := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hN)
    simpa only [D,Function.comp_apply,mul_zero,add_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).add (hInv.const_mul (c/t))
  have hEq : α =ᶠ[atTop] D :=
    (hD.eventually_const_lt (by norm_num : (1/2:ℝ)<1)).mono (fun N h ↦ max_eq_right h.le)
  have hα (N : ℕ) : 0 < α N := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)
  refine ⟨α,hα,hD.congr' hEq.symm,?_,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [hEq,eventually_gt_atTop (0:ℕ)] with N hEqN hN
    have hS : √(N:ℝ) ≠ 0 := (sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
    rw [hEqN]
    unfold D
    field_simp [hS]
    ring
  · filter_upwards [hEq] with N hN
    rw [hN]
    unfold D
    field_simp [ht.ne']

/-- The actual normalized Wick bridge converges when querying the duration
t+c/√N on the same terminal index sequence. -/
theorem tendsto_oyCoalescingWickPartition_duration_add (m : ℕ)
    {t x : ℝ} {k : ℕ → ℕ} (c : ℝ) (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/(N:ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun N ↦ oyCoalescingWickPartition m N (k N) (t+c/√(N:ℝ))) atTop
      (𝓝 (oyGaussianCoalescingWickLimit m t (x-c) ht)) := by
  obtain ⟨α,hα,hA,hC,hD⟩ := exists_oyPositiveDurationRatio ht c
  have h := tendsto_oyCoalescingWickPartition_duration m ht hk hx hα hA hC
  rw [div_mul_cancel₀ c ht.ne'] at h
  apply h.congr'
  filter_upwards [hD] with N hN
  rw [hN]

/-- The deterministic Poisson scale and the positive Wick limit yield the
heat-normalized log at the shifted continuum endpoint. -/
theorem tendstoInMeasure_log_poissonNormalizer_mul_oyCoalescingWickPartition_duration_add
    (m : ℕ) {t x : ℝ} {k : ℕ → ℕ} (c : ℝ) (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/(N:ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    TendstoInMeasure whiteNoiseLaw (fun N ω ↦
      log (oyCoalescingPoissonNormalizer (m+1) N (k N) (t+c/√(N:ℝ)) *
        oyCoalescingWickPartition m N (k N) (t+c/√(N:ℝ)) ω)) atTop
      (fun ω ↦ log (oyGaussianConsecutiveNormalizer (m+1) t (x-c) *
        oyGaussianCoalescingWickLimit m t (x-c) ht ω)) := by
  obtain ⟨_,hRefK,hRefX⟩ := exists_oyGaussianReferencePin ht (x-c)
  exact tendstoInMeasure_log_mul_of_tendsto_Lp
    (tendsto_oyCoalescingPoissonNormalizer_duration_add (m+1) c ht hk hx)
    (oyGaussianConsecutiveNormalizer_pos _ ht _)
    (tendsto_oyCoalescingWickPartition_duration_add m c ht hk hx)
    (ae_pos_oyGaussianCoalescingWickLimit m ht (x-c) hRefK hRefX)

private theorem eventually_oyMovingDuration_pos {t : ℝ} (ht : 0 < t) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 < t+c/√(N:ℝ) := by
  obtain ⟨α,hα,_,_,h⟩ := exists_oyPositiveDurationRatio ht c
  exact h.mono fun N hN ↦ hN ▸ mul_pos (hα N) ht

private theorem tendstoInMeasure_oyRankedLogPartition_duration_succ (m : ℕ)
    {t x : ℝ} {k : ℕ → ℕ} (c : ℝ) (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/(N:ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    TendstoInMeasure whiteNoiseLaw (fun N ω ↦
      oyRankedLogPartition (k N+(m+1)) (oyDiffusiveTemperature N)
        (fun j ↦ oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)) (N^2-(k N+(m+1))+j))
        ⟨m+1,by omega⟩ (t+c/√(N:ℝ)) + oyCoalescingRankedLogCenter N (k N) (t+c/√(N:ℝ))) atTop
      (oyGaussianCoalescingRankedLog (m+1) t (x-c) ht) := by
  obtain ⟨hk',hx'⟩ := tendsto_oyCoalescingTerminal_add 1 hk hx
  have hUpper := tendstoInMeasure_log_poissonNormalizer_mul_oyCoalescingWickPartition_duration_add (m+1) c ht hk hx
  have hLower := tendstoInMeasure_log_poissonNormalizer_mul_oyCoalescingWickPartition_duration_add m c ht hk' hx'
  have hDiff := tendstoInMeasure_sub_real
    (fun _ ↦ Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.mul (Lp.stronglyMeasurable _).measurable.aemeasurable))
    (fun _ ↦ Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.mul (Lp.stronglyMeasurable _).measurable.aemeasurable)) hUpper hLower
  apply hDiff.congr' ?_ (ae_eq_refl _)
  filter_upwards [eventually_oyPoissonTerminalBox_le_sq (m+1) hk,eventually_gt_atTop (0:ℕ),
    eventually_oyMovingDuration_pos ht c] with N hL hN hT
  exact (ae_oyRankedLogPartition_add_coalescingCenter hN hL hT).mono (fun _ hω ↦ hω.symm)

private theorem tendstoInMeasure_oyRankedLogPartition_duration_zero
    {t x : ℝ} {k : ℕ → ℕ} (c : ℝ) (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/(N:ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    TendstoInMeasure whiteNoiseLaw (fun N ω ↦
      oyRankedLogPartition (k N+0) (oyDiffusiveTemperature N)
        (fun j ↦ oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)) (N^2-(k N+0)+j))
        ⟨0,by omega⟩ (t+c/√(N:ℝ)) + oyCoalescingRankedLogCenter N (k N) (t+c/√(N:ℝ))) atTop
      (oyGaussianCoalescingRankedLog 0 t (x-c) ht) := by
  have hUpper := tendstoInMeasure_log_poissonNormalizer_mul_oyCoalescingWickPartition_duration_add 0 c ht hk hx
  apply hUpper.congr' ?_ (ae_eq_refl _)
  filter_upwards [eventually_oyPoissonTerminalBox_le_sq 0 hk,eventually_gt_atTop (0:ℕ),
    eventually_oyMovingDuration_pos ht c] with N hL hN hT
  have hNormalizer : oyCoalescingPoissonNormalizer 0 N (k N+1) (t+c/√(N:ℝ)) = 1 := by
    simp [oyCoalescingPoissonNormalizer,oyPoissonNonintersectingTransition]
  filter_upwards [ae_oyRankedLogPartition_add_coalescingCenter hN hL hT,
    ae_oyRescaledNonintersectingWickPartitionL2_empty hN (k N+1) (N^2) hT] with ω hω hEmpty
  rw [hω,hEmpty,hNormalizer,one_mul,log_one,sub_zero]

/-- One rank at a moving duration, with the actual common ambient width and
the unique underlying shift of the Brownian environment. -/
theorem tendstoInMeasure_oyCenteredCoalescingRankedLog_duration (m : ℕ)
    {t x : ℝ} {n : ℕ → ℕ} (c : ℝ) (ht : 0 < t)
    (hn : Tendsto (fun N : ℕ ↦ (n N:ℝ)/(N:ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((n N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    TendstoInMeasure whiteNoiseLaw
      (fun N ω ↦ oyCenteredCoalescingRankedLog m (n N) N (t+c/√(N:ℝ)) ω)
      atTop (oyGaussianCoalescingRankedLog m t (x-c) ht) := by
  cases m with
  | zero =>
    have h := tendstoInMeasure_oyRankedLogPartition_duration_zero c ht hn hx
    apply h.congr
    · intro N
      exact ae_of_all _ fun ω ↦ by simp [oyCenteredCoalescingRankedLog]
    · exact ae_eq_refl _
  | succ j =>
    let k (N : ℕ) := n N-(j+1)
    obtain ⟨hk,hk'⟩ := tendsto_oyCoalescingTerminal_sub ht hn hx (j+1)
    have h := tendstoInMeasure_oyRankedLogPartition_duration_succ j c ht hk hk'
    apply h.congr' ?_ (ae_eq_refl _)
    filter_upwards [eventually_rank_le_ambient ht hn (j+1)] with N hN
    have he : k N+(j+1) = n N := Nat.sub_add_cancel hN
    apply ae_of_all
    intro ω
    refine Eq.trans ?_ (congrArg (fun v ↦ oyCenteredCoalescingRankedLog (j+1) v N (t+c/√(N:ℝ)) ω) he)
    rw [oyCenteredCoalescingRankedLog,dite_eq_left (Nat.le_add_left (j+1) (k N)),Nat.add_sub_cancel]

/-- Fixed finite queries at different ranked indices and diffusive duration
offsets are jointly coupled by one white noise and one ambient Brownian
family. Each offset becomes its own continuum spatial displacement. -/
theorem tendstoInMeasure_oyCenteredCoalescingRankedLog_duration_finite {r : ℕ}
    (ranks : Fin r → ℕ) (c : Fin r → ℝ) {t x : ℝ} {n : ℕ → ℕ} (ht : 0 < t)
    (hn : Tendsto (fun N : ℕ ↦ (n N:ℝ)/(N:ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((n N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    TendstoInMeasure whiteNoiseLaw (fun N ω j ↦
      oyCenteredCoalescingRankedLog (ranks j) (n N) N (t+c j/√(N:ℝ)) ω)
      atTop (fun ω j ↦ oyGaussianCoalescingRankedLog (ranks j) t (x-c j) ht ω) :=
  tendstoInMeasure_oyFiniteEndpoints (fun j ↦ tendstoInMeasure_oyCenteredCoalescingRankedLog_duration
    (ranks j) (c j) ht hn hx)

/-- For every sufficiently large discretization, the normalized coupled
vector is exactly the finite-query pushforward of the original ranked law. -/
theorem eventually_hasLaw_oyCenteredCoalescingRankedLog_duration_finite {r : ℕ}
    (ranks : Fin r → ℕ) (c : Fin r → ℝ) {t : ℝ} {n : ℕ → ℕ} (ht : 0 < t)
    (hn : Tendsto (fun N : ℕ ↦ (n N:ℝ)/(N:ℝ)) atTop (𝓝 t)) :
    ∀ᶠ N : ℕ in atTop,
      ∃ (hr : ∀ j, ranks j ≤ n N) (hT : ∀ j, 0 < t+c j/√(N:ℝ)),
        HasLaw (fun ω j ↦ oyCenteredCoalescingRankedLog (ranks j) (n N) N (t+c j/√(N:ℝ)) ω)
          ((oyRankedPathLaw (n N) (oyDiffusiveTemperature N)).map
            (fun z j ↦ z ⟨ranks j,Nat.lt_succ_of_le (hr j)⟩ ⟨t+c j/√(N:ℝ),hT j⟩ +
              oyCoalescingRankedLogCenter N (n N-ranks j) (t+c j/√(N:ℝ)))) whiteNoiseLaw := by
  filter_upwards [eventually_all.mpr (fun j ↦ eventually_rank_le_ambient ht hn (ranks j)),
    eventually_all.mpr (fun j ↦ eventually_oyMovingDuration_pos ht (c j)),
    eventually_gt_atTop (0:ℕ)] with N hr hT hN
  exact ⟨hr,hT,hasLaw_oyCenteredCoalescingRankedLog_finite hN ranks (fun j ↦ t+c j/√(N:ℝ)) hr hT⟩

end HalfSpaceKPZ.Polymer
