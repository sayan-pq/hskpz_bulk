module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingInverseMoments
public import HalfSpaceKPZ.Polymer.OConnellYorCompactOverlapMoment
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingTemperaturePerturbation
public import HalfSpaceKPZ.Polymer.OConnellYorWickDurationDilation
public import HalfSpaceKPZ.Polymer.OConnellYorGaussianBridgeWick

/-! # Compact-uniform inverse moments at varying durations -/

noncomputable section
public section

open Filter MeasureTheory Real
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- All inverse moments are uniform over compactly centered terminal pins
and over positive changes of duration by a factor at most two. -/
theorem exists_eventually_inversePowerMoment_oyRescaledNonintersectingWickPartitionL2_duration_le
    {m : ℕ} (hm : 0 < m) {t R : ℝ} (ht : 0 < t) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ N : ℕ in atTop, ∀ k L : ℕ, |oyConsecutivePinCenter N t k| ≤ R →
      k+(m-1) ≤ L → ∀ {α : ℝ}, 0 < α → α ≤ 2 → ∀ q : ℕ,
      let a := oyConsecutiveParticleConfiguration m 0
      let b := oyConsecutiveParticleConfiguration m k
      inversePowerMoment whiteNoiseLaw (q:ℝ)
        (⇑(oyRescaledNonintersectingWickPartitionL2 a b N
          (oyDiffusiveTemperature N) L 0 (α*t))) ≤ wickInverseMomentBound (E+1) (E+1) q := by
  obtain ⟨A,hA⟩ := exists_eventually_integral_exp_oyConsecutiveClockOverlap_le_compact hm ht 4 (by norm_num)
  let E := max A 0
  have hE : 0 ≤ E := le_max_right _ _
  refine ⟨E,hE,?_⟩
  filter_upwards [hA,eventually_gt_atTop (0:ℕ)] with N hA hN k L hk hBox α hα hα₂ q a b
  let β := oyDiffusiveTemperature N
  let g := oyDurationNoiseReindex N hα
  let hg := measurePreserving_oyDurationNoiseReindex N hα
  let X := oyRescaledNonintersectingWickPartitionL2 a b N (β*√α) L 0 t
  have hab (i : Fin m) : a.level i ≤ b.level i := by
    dsimp [a,b,oyConsecutiveParticleConfiguration]
    omega
  have hb (i : Fin m) : b.level i ≤ L := by
    dsimp [b,oyConsecutiveParticleConfiguration]
    have := i.isLt
    omega
  rw [oyRescaledNonintersectingWickPartitionL2_duration_dilation hN β L hb hab hα ht]
  have hInv : inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑(Lp.compMeasurePreserving g hg X)) =
      inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑X) := by
    unfold inversePowerMoment
    calc
      _ = ∫⁻ ω, (ENNReal.ofReal (X (g ω)))⁻¹ ^ (q:ℝ) ∂whiteNoiseLaw := by
        apply lintegral_congr_ae
        filter_upwards [Lp.coeFn_compMeasurePreserving X hg] with ω hω
        rw [hω,Function.comp_apply]
      _ = _ := hg.lintegral_comp
        (((Lp.stronglyMeasurable X).measurable.ennreal_ofReal).inv.pow_const _)
  change inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑(Lp.compMeasurePreserving g hg X)) ≤ _
  rw [hInv]
  have hX : X = ∫ u, whiteNoiseWickExpL2 (√α • oyRescaledHistoryClockTest N β L 0 t u)
      ∂oyHistoryClockLaw a b 0 t := by
    unfold X
    rw [← integral_oyRescaledHistoryClockWick_eq hN (β*√α) L hb le_rfl ht]
    simp only [oyRescaledHistoryClockTest_temperature_smul hN β (√α) L]
  rw [hX]
  exact inversePowerMoment_oyRescaledHistoryClockWick_temperature_le hN L hb hab ht
    (by rwa [sq_sqrt hα.le]) hE ((hA k hk).trans (le_max_left _ _)) q

/-- The canonical positive Gaussian bridge limit has uniformly bounded
inverse moments over every compact spatial window at a fixed duration. -/
theorem exists_uniform_inversePowerMoment_oyGaussianCoalescingWickLimit_le
    (m : ℕ) {t R : ℝ} (ht : 0 < t) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ x : ℝ, |x| ≤ R → ∀ q : ℕ,
      inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑(oyGaussianCoalescingWickLimit m t x ht)) ≤
        wickInverseMomentBound (E+1) (E+1) q := by
  obtain ⟨E,hE,hUniform⟩ :=
    exists_eventually_inversePowerMoment_oyRescaledNonintersectingWickPartitionL2_duration_le
      (m := m+1) (by omega) (R := R+1) ht
  refine ⟨E,hE,?_⟩
  intro x hx q
  obtain ⟨k,hk,hkcenter⟩ := exists_oyGaussianReferencePin ht x
  have hPin : ∀ᶠ N : ℕ in atTop, |oyConsecutivePinCenter N t (k N)| ≤ R+1 := by
    exact (continuous_abs.continuousAt.tendsto.comp hkcenter).eventually_le_const (by linarith)
  have hBox := eventually_oyPoissonTerminalBox_le_sq m hk
  let X (N : ℕ) := oyCoalescingWickPartition m N (k N) t
  have hMoment : ∀ᶠ N : ℕ in atTop, inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑(X N)) ≤
      wickInverseMomentBound (E+1) (E+1) q := by
    filter_upwards [hUniform,hPin,hBox] with N hU hP hB
    simpa [X,oyCoalescingWickPartition,oyCoalescingStartPin,oyCoalescingEndPin] using
      hU (k N) (N^2) hP (by omega) (α := 1) (by norm_num) (by norm_num) q
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hMoment
  have hLim : Tendsto X atTop (𝓝 (oyGaussianCoalescingWickLimit m t x ht)) :=
    tendsto_oyCoalescingWickPartition m ht hk hkcenter
  have hShift := hLim.comp (tendsto_add_atTop_nat N₀)
  exact inversePowerMoment_le_of_tendstoInMeasure (q:ℝ)
    (X := fun N ↦ ⇑(X (N+N₀))) (fun _ ↦ (Lp.stronglyMeasurable _).measurable.aemeasurable)
    (tendstoInMeasure_of_tendsto_Lp hShift) (fun N ↦ hN₀ (N+N₀) (Nat.le_add_left _ _))

end HalfSpaceKPZ.Polymer
