module

public import HalfSpaceKPZ.Polymer.LandscapeBrownianRewardTilt
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetColumnEnvelope
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.Compact

/-! # Localization of every Brownian-reward maximizer around the tilted vertex -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Some reward beyond radius `R` lies within one unit of the reward at zero. -/
@[expose] def rewardAboveOutside (R : ℝ) : Set C(ℝ, ℝ) :=
  {f | ∃ x, R < |x| ∧ f 0 - 1 < f x}

theorem isOpen_rewardAboveOutside (R : ℝ) : IsOpen (rewardAboveOutside R) := by
  have he : rewardAboveOutside R = ⋃ x : {x : ℝ // R < |x|}, {f : C(ℝ,ℝ) | f 0 - 1 < f x} := by
    ext f
    rw [mem_iUnion]
    exact ⟨fun ⟨x, hx, hf⟩ ↦ ⟨⟨x, hx⟩, hf⟩, fun ⟨x, hf⟩ ↦ ⟨x, x.2, hf⟩⟩
  rw [he]
  exact isOpen_iUnion fun x ↦ isOpen_lt ((continuous_eval_const (0:ℝ)).sub continuous_const)
    (continuous_eval_const (x:ℝ))

/-- On the complement of this event, a global maximizer exists, and every
global maximizer lies in the closed radius-`R` window. -/
theorem exists_reward_maximizer_and_mem_of_notMem_rewardAboveOutside
    {R : ℝ} (hR : 0 ≤ R) (f : C(ℝ,ℝ)) (hf : f ∉ rewardAboveOutside R) :
    (∃ x, ∀ z, f z ≤ f x) ∧ ∀ x, (∀ z, f z ≤ f x) → |x| ≤ R := by
  have hOut (x : ℝ) (hx : R < |x|) : f x ≤ f 0 - 1 := le_of_not_gt (fun he ↦ hf ⟨x, hx, he⟩)
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr hR, hR⟩
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ f.continuous.continuousOn
  refine ⟨⟨x, fun z ↦ ?_⟩, fun z hz ↦ le_of_not_gt (fun h ↦ ?_)⟩
  · by_cases hz : |z| ≤ R
    · exact hx (abs_le.mp hz)
    · exact ((hOut z (lt_of_not_ge hz)).trans (sub_le_self _ zero_le_one)).trans (hx h0)
  · linarith only [hz 0, hOut z h]

/-- A single quadratic bound at the zero-target column gives an optimizer
tail radius uniform in the drift and target once the corrected sheet law
is translation invariant. -/
theorem exists_measure_recenteredLandscapeBrownianReward_outside_lt
    (μ : Measure C(ℝ × ℝ, ℝ)) [IsProbabilityMeasure μ]
    (hShift : ∀ a b, (μ.map correctedLandscapeUnitSheet).map (shiftedLandscapeUnitSheet a b) =
      μ.map correctedLandscapeUnitSheet)
    (hColumn : ∀ᵐ f ∂μ, ∃ K : ℝ, ∀ x, f (x,0) ≤ K-x^2/4)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R ≥ (0:ℝ), ∀ d y,
      ((brownianPathPairLaw.prod μ).map (recenteredLandscapeBrownianReward d y))
        (rewardAboveOutside R) < ε := by
  let ρ := brownianPathPairLaw.prod μ
  let W := recenteredLandscapeBrownianReward 0 0
  have mW : Measurable W := measurable_recenteredLandscapeBrownianReward 0 0
  have hB : ∀ᵐ p ∂ρ, ∃ K : ℝ, ∀ x, landscapeBrownianStart 0 p.1 x ≤ K+(1/8:ℝ)*x^2 :=
    (Measure.quasiMeasurePreserving_fst (μ := brownianPathPairLaw) (ν := μ)).ae
      (ae_landscapeBrownianStart_bddAbove_quadratic 0 (by norm_num))
  have hC : ∀ᵐ p ∂ρ, ∃ K : ℝ, ∀ x, p.2 (x,0) ≤ K-x^2/4 :=
    (Measure.quasiMeasurePreserving_snd (μ := brownianPathPairLaw) (ν := μ)).ae hColumn
  have hU : ∀ᵐ p ∂ρ, ∃ U : ℝ, ∀ x, W p x ≤ U-x^2/8 := by
    filter_upwards [hB, hC] with p hp hq
    obtain ⟨B, hB⟩ := hp
    obtain ⟨C, hC⟩ := hq
    let f := landscapeInitialRewardSlice (0:ℝ) (landscapeBrownianStartPath 0 p.1, p.2)
    refine ⟨B+C-f 0, fun x ↦ ?_⟩
    have hW : W p x = f x-f 0 := by
      change f ((0:ℝ)+0/2+x) - f (0+0/2) = _
      simp
    rw [hW]
    change landscapeBrownianStart 0 p.1 x + p.2 (x,0) - f 0 ≤ _
    linarith only [hB x, hC x]
  let D (n : ℕ) := rewardAboveOutside (n:ℝ)
  have mD (n : ℕ) : MeasurableSet (D n) := (isOpen_rewardAboveOutside n).measurableSet
  have hD : Antitone D := by
    intro n m hnm f ⟨x,hx,hf⟩
    exact ⟨x,(Nat.cast_le.mpr hnm).trans_lt hx,hf⟩
  have hZero : (ρ.map W) (⋂ n, D n) = 0 := by
    rw [Measure.map_apply mW (MeasurableSet.iInter mD)]
    have hNone : ∀ᵐ p ∂ρ, W p ∉ ⋂ n, D n := by
      filter_upwards [hU] with p hU hp
      obtain ⟨U, hU⟩ := hU
      obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (8*(U-W p 0+1)))
      obtain ⟨x, hx, hValue⟩ := mem_iInter.mp hp n
      have h1 : 1 ≤ |x| := (le_max_left _ _).trans (hn.trans hx.le)
      have h2 : 8*(U-W p 0+1) ≤ |x| := (le_max_right _ _).trans (hn.trans hx.le)
      have h3 : |x| ≤ x^2 := by nlinarith only [sq_abs x, mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg x)]
      have h4 := h2.trans h3
      linarith only [hU x, h4, hValue]
    have hPre : W ⁻¹' (⋂ n, D n) = {p | W p ∈ ⋂ n, D n} := by
      ext p
      simp only [mem_preimage, mem_ofPred_eq]
    rw [hPre]
    simpa only [not_not] using ae_iff.mp hNone
  have hLim := tendsto_measure_iInter_atTop (μ := ρ.map W)
    (fun n ↦ (mD n).nullMeasurableSet) hD ⟨0, measure_ne_top _ _⟩
  rw [hZero] at hLim
  obtain ⟨n, hn⟩ := (hLim.eventually_lt_const hε).exists
  refine ⟨n, Nat.cast_nonneg n, fun d y ↦ ?_⟩
  rw [map_recenteredLandscapeBrownianReward_eq μ d y (hShift _ _)]
  exact hn

/-- Every actual compact-open unit-sheet cluster has a tight window around
the tilted vertex for all maximizing sources, uniformly over drift and target. -/
theorem exists_measure_recenteredLandscapeBrownianReward_outside_lt_of_actualUnitSheetCluster
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight F (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (μ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hμ : TendstoInDistribution Y atTop id (fun _ ↦ whiteNoiseLaw) μ.toMeasure)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R ≥ (0:ℝ), ∀ d y,
      ((brownianPathPairLaw.prod μ.toMeasure).map (recenteredLandscapeBrownianReward d y))
        (rewardAboveOutside R) < ε := by
  have hμ' : Tendsto (fun n ↦ (whiteNoiseLaw.map (Y n)).toProbabilityMeasure) atTop (𝓝 μ) := by
    have hId : (μ.toMeasure.map id).toProbabilityMeasure = μ :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    simpa only [hId] using hμ.tendsto
  apply exists_measure_recenteredLandscapeBrownianReward_outside_lt μ.toMeasure _
    (ae_landscapeUnitSheetColumn_quadratic_of_tendsto F mF hLaw T hT hScale Y mY hY μ hμ' 0) hε
  intro a b
  rw [Measure.map_map (continuous_shiftedLandscapeUnitSheet a b).measurable
    continuous_correctedLandscapeUnitSheet.measurable]
  simpa only [Function.comp_id] using
    map_correctedLandscapeUnitSheet_shift_eq_of_tendstoInDistribution F T hT Y mY hY id hμ a b

end HalfSpaceKPZ.Polymer
