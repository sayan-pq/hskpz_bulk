module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingUnitTemperature
public import HalfSpaceKPZ.Polymer.OConnellYorRankedAffineGibbs

/-! # Actual centered continuous ranked paths on the diffusive spatial coordinate -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A positive-time chart for all spatial arguments. It agrees with
`t+x/√N` on each compact set once `N` is sufficiently large. -/
@[expose] def oyMovingRankedTime (N : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) : Ioi (0:ℝ) :=
  ⟨max (t/2) (t+x/√(N:ℝ)),(half_pos ht).trans_le (le_max_left _ _)⟩

@[fun_prop] theorem continuous_oyMovingRankedTime (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous (oyMovingRankedTime N ht) := by
  unfold oyMovingRankedTime
  fun_prop

theorem eventually_oyMovingRankedTime_apply {t : ℝ} (ht : 0 < t) (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, |x| ≤ R →
      (oyMovingRankedTime N ht x).val = t+x/√(N:ℝ) := by
  have hN : Tendsto (fun N : ℕ ↦ √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),hN.eventually_ge_atTop (2*R/t)] with N hN₀ hN x hx
  have hRoot : 0 < √(N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN₀)
  have hR : 2*R ≤ √(N:ℝ)*t := (div_le_iff₀ ht).mp hN
  have hx' : -R ≤ x := (abs_le.mp hx).1
  change max (t/2) (t+x/√(N:ℝ)) = _
  apply max_eq_right
  have hSmall : -t/2 ≤ x/√(N:ℝ) := (le_div_iff₀ hRoot).mpr (by nlinarith only [hR,hx'])
  linarith

/-- The actual ranked log on the common white noise, with the same
centering as the established finite-query limit. -/
@[expose] def oyMovingCenteredRankedPath (m n N : ℕ) {t : ℝ} (ht : 0 < t)
    (ω : NoiseTests → ℝ) : C(ℝ,ℝ) :=
  ⟨fun x ↦ oyCenteredCoalescingRankedLog m n N (oyMovingRankedTime N ht x) ω, by
    by_cases h : m ≤ n
    · simp only [oyCenteredCoalescingRankedLog,dite_eq_left h]
      apply Continuous.add
      · exact (oyRankedPath n (oyDiffusiveTemperature N) _ ⟨m,Nat.lt_succ_of_le h⟩).continuous.comp
          (continuous_oyMovingRankedTime N ht)
      · unfold oyCoalescingRankedLogCenter
        fun_prop
    · simp only [oyCenteredCoalescingRankedLog,dite_eq_right h]
      exact continuous_const⟩

theorem measurable_oyMovingCenteredRankedPath (m n N : ℕ) {t : ℝ} (ht : 0 < t) :
    Measurable (oyMovingCenteredRankedPath m n N ht) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  by_cases h : m ≤ n
  · simp only [oyMovingCenteredRankedPath,ContinuousMap.coe_mk,oyCenteredCoalescingRankedLog,dite_eq_left h]
    have hReindex : Measurable (oyDiffusiveNoiseReindex N) :=
      Measurable.of_eval fun f ↦ measurable_pi_apply _
    have hB : Measurable (fun (ω : NoiseTests → ℝ) j ↦
        oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)) (N^2-n+j)) := by
      apply Measurable.of_eval
      intro j
      exact measurable_twoSidedBrownianPath.comp ((measurable_pi_apply _).comp
        (measurable_oyWhiteNoiseSample.comp hReindex))
    let i : Fin (n+1) := ⟨m,Nat.lt_succ_of_le h⟩
    exact (((ContinuousMap.measurable_eval (oyMovingRankedTime N ht x)).comp
      ((measurable_pi_apply i).comp (measurable_oyRankedPath n (oyDiffusiveTemperature N)))).comp hB).add_const _
  · simp only [oyMovingCenteredRankedPath,ContinuousMap.coe_mk,oyCenteredCoalescingRankedLog,dite_eq_right h]
    exact measurable_const

/-- The spatial chart in the unit-temperature clock. Its speed is one
on every fixed compact interval for all sufficiently large `N`. -/
@[expose] def oyMovingUnitTime {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    C(ℝ,Ioi (0:ℝ)) :=
  ⟨fun x ↦ ⟨√(N:ℝ)*(oyMovingRankedTime N ht x).val,
      mul_pos (sqrt_pos.mpr (Nat.cast_pos.mpr hN)) (oyMovingRankedTime N ht x).property⟩,by fun_prop⟩

/-- Read unit-temperature curves on the spatial chart. -/
@[expose] def oyMovingUnitRankedPath {N : ℕ} (hN : 0 < N) (n : ℕ) {t : ℝ} (ht : 0 < t)
    (p : Fin (n+1) → C(Ioi (0:ℝ),ℝ)) : Fin (n+1) → C(ℝ,ℝ) :=
  fun i ↦ (p i).comp (oyMovingUnitTime hN ht)

/-- The entire common-noise finite path law is the original unit-temperature
law with a shared affine centering and translated unit-speed clock. -/
theorem hasLaw_oyMovingCenteredRankedPath_unitTemperature {N : ℕ} (hN : 0 < N) (n : ℕ)
    {t : ℝ} (ht : 0 < t) :
    HasLaw (fun ω (i : Fin (n+1)) ↦ oyMovingCenteredRankedPath i.val n N ht ω)
      (((oyRankedPathLaw n 1).map
        (oyRankedAffineShift n (((n:ℝ)+1)/2*log N) (-(√(N:ℝ)+1/2)))).map
          (oyMovingUnitRankedPath hN n ht)) whiteNoiseLaw := by
  let β := oyDiffusiveTemperature N
  let d : ℝ := ((n:ℝ)+1)/2*log N
  let e : ℝ := -(√(N:ℝ)+1/2)
  let S := oyRankedAffineShift n d e
  let R := oyMovingUnitRankedPath hN n ht
  let Q (p : Fin (n+1) → C(Ioi (0:ℝ),ℝ)) (i : Fin (n+1)) : C(ℝ,ℝ) :=
    ⟨fun x ↦ p i (oyMovingRankedTime N ht x)+
        oyCoalescingRankedLogCenter N (n-i.val) (oyMovingRankedTime N ht x),by
      have hP : Continuous (fun x ↦ p i (oyMovingRankedTime N ht x)) :=
        (p i).continuous.comp (continuous_oyMovingRankedTime N ht)
      unfold oyCoalescingRankedLogCenter
      fun_prop⟩
  have hQ : Measurable Q := Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun x ↦
    ((ContinuousMap.measurable_eval (oyMovingRankedTime N ht x)).comp (measurable_pi_apply i)).add_const _
  have hR : Measurable R := Measurable.of_eval fun i ↦
    (ContinuousMap.continuous_precomp (oyMovingUnitTime hN ht)).measurable.comp (measurable_pi_apply i)
  let μ := oyRankedPathLaw n β
  have hLaw : HasLaw Q (μ.map Q) μ := ⟨hQ.aemeasurable,rfl⟩
  have hAct : HasLaw (fun ω (i : Fin (n+1)) ↦ oyMovingCenteredRankedPath i.val n N ht ω)
      (μ.map Q) whiteNoiseLaw :=
    (hLaw.fun_comp (hasLaw_oyRankedPath_shiftedCommonNoise hN n (N^2-n) β)).congr
      (ae_of_all _ fun ω ↦ funext fun i ↦ ContinuousMap.ext fun x ↦ by
      have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
      simp only [oyMovingCenteredRankedPath,ContinuousMap.coe_mk,oyCenteredCoalescingRankedLog,dite_eq_left hi]
      rfl)
  have hRoot : 0 < √(N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  let D := oyRankedPathDilation n (inv_pos.mpr hRoot)
  have hMap : μ = (oyRankedPathLaw n 1).map D := oyRankedPathLaw_diffusive_eq_map_dilation hN n
  have hEq : Q ∘ D = R ∘ S := by
    funext p i
    apply ContinuousMap.ext
    intro x
    let u := oyMovingRankedTime N ht x
    have hU : (⟨u.val/(√(N:ℝ))⁻¹,div_pos u.property (inv_pos.mpr hRoot)⟩ : Ioi (0:ℝ)) =
        oyMovingUnitTime hN ht x := Subtype.ext (by
      change u.val/(√(N:ℝ))⁻¹ = √(N:ℝ)*u.val
      rw [div_inv_eq_mul,mul_comm])
    change p i ⟨u.val/(√(N:ℝ))⁻¹,div_pos u.property (inv_pos.mpr hRoot)⟩ +
        ((n:ℝ)-2*i.val)*log ((√(N:ℝ))⁻¹) + oyCoalescingRankedLogCenter N (n-i.val) u.val =
      S p i (oyMovingUnitTime hN ht x)
    rw [hU,add_assoc,oyCoalescingRankedLogCenter_add_dilation hN n i u.val,oyRankedAffineShift_apply]
    have hClock : ((oyMovingUnitTime hN ht x : Ioi (0:ℝ)):ℝ) = √(N:ℝ)*u.val := rfl
    rw [hClock]
    unfold oyCoalescingUnitRankedCenter d e
    ring
  rwa [hMap,Measure.map_map hQ (measurable_oyRankedPathDilation n _),hEq,← Measure.map_map hR S.measurable] at hAct

/-- Exact joint continuum queries of the actual continuous centered paths. -/
theorem tendstoInMeasure_oyMovingCenteredRankedPath_finite {r : ℕ} (ranks : Fin r → ℕ)
    (xs : Fin r → ℝ) {t x : ℝ} {n : ℕ → ℕ} (ht : 0 < t)
    (hn : Tendsto (fun N : ℕ ↦ (n N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((n N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    TendstoInMeasure whiteNoiseLaw (fun N ω j ↦ oyMovingCenteredRankedPath (ranks j) (n N) N ht ω (xs j))
      atTop (fun ω j ↦ oyGaussianCoalescingRankedLog (ranks j) t (x-xs j) ht ω) := by
  have htRamp := eventually_oyMovingRankedTime_apply ht (∑ j, |xs j|)
  have h := tendstoInMeasure_oyCenteredCoalescingRankedLog_duration_finite ranks xs ht hn hx
  refine h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [htRamp] with N hN
  exact ae_of_all _ fun ω ↦ funext fun j ↦ by
    change oyCenteredCoalescingRankedLog (ranks j) (n N) N (t+xs j/√(N:ℝ)) ω =
      oyCenteredCoalescingRankedLog (ranks j) (n N) N (oyMovingRankedTime N ht (xs j)) ω
    rw [hN _ (Finset.single_le_sum (fun i _ ↦ abs_nonneg (xs i)) (Finset.mem_univ j))]

end HalfSpaceKPZ.Polymer
