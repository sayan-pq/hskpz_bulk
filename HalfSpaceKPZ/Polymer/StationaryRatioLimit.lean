module

public import HalfSpaceKPZ.Polymer.BrownianRatioLimit
public import HalfSpaceKPZ.Polymer.BoundPhaseRatioScale

/-! # Stationary ratio limits in the bound phase -/

public section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem tendstoInMeasure_log_div_of_eventually_hasLaw {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : ℕ → Ω' → ℝ} {d : ℕ → ℝ}
    (mY : ∀ N, Measurable (Y N))
    (hLaw : ∀ᶠ N in atTop, HasLaw (X N) (ν.map (Y N)) μ)
    (h : TendstoInMeasure ν (fun N ω ↦ log (Y N ω)/d N) atTop 0) :
    TendstoInMeasure μ (fun N ω ↦ log (X N ω)/d N) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  have hh := h ε hε
  simp only [Pi.zero_apply,sub_zero] at hh ⊢
  refine hh.congr' ?_
  filter_upwards [hLaw] with N hN
  have hm : MeasurableSet {v : ℝ | ε ≤ ‖log v/d N‖} :=
    measurableSet_le measurable_const (measurable_log.div_const _).norm
  rw [hN.measure_eq hm,Measure.map_apply (mY N) hm]
  rfl

/-- Both normalized log ratios in (3.25) converge to zero in probability
under the moving bound-phase hypotheses of Proposition 3.5. -/
theorem tendstoInMeasure_stationaryRatio_logs (b t : ℕ → ℝ) (x : ℕ → ℝ≥0)
    (ht₀ : ∀ N, 0 < t N) (ht : Tendsto t atTop atTop) (hx : Tendsto x atTop atTop)
    (hb : ∀ᶠ N in atTop, 0 < b N) (hbt : Tendsto (fun N ↦ b N*(t N)^(1/3:ℝ)) atTop atTop)
    {η : ℝ} (hη : 0 < η) (hbound : ∀ᶠ N in atTop, η*(b N*t N) ≤ b N*t N-(x N : ℝ))
    (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (-b N)) (Ici 0))
    (mR : ∀ N, Measurable (Function.uncurry (R N).kernel))
    (cR : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ (R N).kernel e ω)) :
    let d (N : ℕ) := sqrt (b N*t N-(x N : ℝ))
    let P (N : ℕ) := stationarySHEPartition (ht₀ N) (R N)
    let μ := brownianPathLaw.prod whiteNoiseLaw
    TendstoInMeasure μ (fun N z ↦ log (∫ y in Ioi (x N : ℝ), P N y.toNNReal z / P N (x N) z)/d N) atTop 0 ∧
    TendstoInMeasure μ (fun N z ↦ log (∫ y in Ioc ((x N : ℝ)-stationaryRatioWindow (b N)) (x N : ℝ),
      P N y.toNNReal z / P N (x N) z)/d N) atTop 0 := by
  intro d P μ
  obtain ⟨hd,hbD,hℓ,hb'⟩ := movingBoundPhaseRatioScales b t (fun N ↦ (x N : ℝ)) hη ht hb hbt hbound
  obtain ⟨hRight,hLeft⟩ := tendstoInMeasure_brownianRatio_logs b d hb hd hbD hℓ hb'
  let UR (N : ℕ) (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) :=
    ∫ y in Ioi (x N : ℝ), P N y.toNNReal z/P N (x N) z
  let UL (N : ℕ) (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) :=
    ∫ y in Ioc ((x N : ℝ)-stationaryRatioWindow (b N)) (x N : ℝ), P N y.toNNReal z/P N (x N) z
  have hLaw : ∀ᶠ N in atTop,
      HasLaw (UR N) (brownianPathLaw.map (brownianRightRatio (b N))) μ ∧
      HasLaw (UL N) (brownianPathLaw.map (brownianLeftRatio (b N) (stationaryRatioWindow (b N)))) μ := by
    filter_upwards [hb,hx.eventually_ge_atTop 1] with N hbn hxn
    have hx₀ : 1 ≤ (x N : ℝ) := hxn
    exact stationaryRatio_integral_laws (b N) (ht₀ N) (R N) (mR N) (cR N) (x N)
      (stationaryRatioWindow_pos hbn).le ((stationaryRatioWindow_le_one hbn).trans hx₀)
  exact ⟨tendstoInMeasure_log_div_of_eventually_hasLaw (fun N ↦ measurable_brownianRightRatio (b N))
      (hLaw.mono fun _ h ↦ h.1) hRight,
    tendstoInMeasure_log_div_of_eventually_hasLaw (fun N ↦ measurable_brownianLeftRatio (b N) (stationaryRatioWindow (b N)))
      (hLaw.mono fun _ h ↦ h.2) hLeft⟩

end HalfSpaceKPZ.Polymer
