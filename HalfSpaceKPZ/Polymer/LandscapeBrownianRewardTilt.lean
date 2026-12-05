module

public import HalfSpaceKPZ.Polymer.LandscapeBrownianStationaryScaling
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetSpatialShift
public import HalfSpaceKPZ.Polymer.LandscapeCompactInitialRewards
public import HalfSpaceKPZ.Probability.TwoSidedBrownianRecentering
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Exact recentering of the whole Brownian reward path under a tilt -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Center a target's Brownian reward relative to the source at the
vertex of its drift-tilted parabola. -/
@[expose] def recenteredLandscapeBrownianReward (d y : ℝ)
    (p : BrownianPathPair × C(ℝ × ℝ, ℝ)) : C(ℝ, ℝ) :=
  recenteredRealPath (y + d/2) (landscapeInitialRewardSlice y (landscapeBrownianStartPath d p.1, p.2))

theorem measurable_recenteredLandscapeBrownianReward (d y : ℝ) :
    Measurable (recenteredLandscapeBrownianReward d y) :=
  (measurable_recenteredRealPath _).comp ((continuous_landscapeInitialRewardSlice y).measurable.comp
    (((measurable_landscapeBrownianStartPath d).comp measurable_fst).prodMk measurable_snd))

private def centeredRewardOfCorrectedColumn (p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ)) : C(ℝ, ℝ) where
  toFun x := √2 * p.1 x + p.2 (x, 0) - p.2 (0, 0) - x^2
  continuous_toFun := (((p.1.continuous.const_mul _).add
    (p.2.continuous.comp (continuous_id.prodMk continuous_const))).sub continuous_const).sub
    (continuous_id.pow 2)

private theorem measurable_centeredRewardOfCorrectedColumn : Measurable centeredRewardOfCorrectedColumn :=
  ContinuousMap.measurable_iff_eval.mpr fun x ↦
    ((((ContinuousMap.measurable_eval x).comp measurable_fst).const_mul _).add
      ((ContinuousMap.measurable_eval (x, 0)).comp measurable_snd)).sub
      ((ContinuousMap.measurable_eval (0, 0)).comp measurable_snd) |>.sub_const (x^2)

private theorem recenteredLandscapeBrownianReward_eq (d y : ℝ)
    (p : BrownianPathPair × C(ℝ × ℝ, ℝ)) :
    recenteredLandscapeBrownianReward d y p = centeredRewardOfCorrectedColumn
      (recenteredRealPath (y+d/2) (twoSidedBrownianPath p.1),
        shiftedLandscapeUnitSheet (y+d/2) y (correctedLandscapeUnitSheet p.2)) := by
  ext x
  let c := y+d/2
  have hY : y+0 = y := add_zero y
  have hC : c+0 = c := add_zero c
  change (√2*twoSidedBrownianPath p.1 (c+x)+d*(c+x)+p.2 (c+x,y)) -
      (√2*twoSidedBrownianPath p.1 c+d*c+p.2 (c,y)) =
    √2*(twoSidedBrownianPath p.1 (c+x)-twoSidedBrownianPath p.1 c) +
      (p.2 (c+x,y+0)+((y+0)-(c+x))^2) -
      (p.2 (c+0,y+0)+((y+0)-(c+0))^2) - x^2
  rw [hY, hC]
  dsimp only [c]
  ring

/-- For a shift-invariant corrected sheet independent of the Brownian
start, the whole recentered reward path has the same law at each tilt and
target. The original source coordinates are shifted by `y + d/2`. -/
theorem map_recenteredLandscapeBrownianReward_eq
    (μ : Measure C(ℝ × ℝ, ℝ)) [IsProbabilityMeasure μ] (d y : ℝ)
    (hShift : (μ.map correctedLandscapeUnitSheet).map (shiftedLandscapeUnitSheet (y+d/2) y) =
      μ.map correctedLandscapeUnitSheet) :
    (brownianPathPairLaw.prod μ).map (recenteredLandscapeBrownianReward d y) =
      (brownianPathPairLaw.prod μ).map (recenteredLandscapeBrownianReward 0 0) := by
  let B (c : ℝ) := recenteredRealPath c ∘ twoSidedBrownianPath
  let S (a b : ℝ) := shiftedLandscapeUnitSheet a b ∘ correctedLandscapeUnitSheet
  let μB := brownianPathPairLaw.map twoSidedBrownianPath
  let μS := μ.map correctedLandscapeUnitSheet
  have mB c : Measurable (B c) := (measurable_recenteredRealPath c).comp measurable_twoSidedBrownianPath
  have mS a b : Measurable (S a b) := (continuous_shiftedLandscapeUnitSheet a b).measurable.comp
    continuous_correctedLandscapeUnitSheet.measurable
  have hB c : brownianPathPairLaw.map (B c) = μB := by
    change brownianPathPairLaw.map (recenteredRealPath c ∘ twoSidedBrownianPath) = μB
    rw [← Measure.map_map (measurable_recenteredRealPath c) measurable_twoSidedBrownianPath]
    exact map_recenteredRealPath_twoSidedBrownian c
  have hS : μ.map (S (y+d/2) y) = μS := by
    change μ.map (shiftedLandscapeUnitSheet (y+d/2) y ∘ correctedLandscapeUnitSheet) = μS
    rw [← Measure.map_map (continuous_shiftedLandscapeUnitSheet _ _).measurable
      continuous_correctedLandscapeUnitSheet.measurable, hShift]
  have hS₀ : μ.map (S (0+0/2) 0) = μS := by
    have he : S (0+0/2) 0 = correctedLandscapeUnitSheet := by
      funext p
      ext z
      change correctedLandscapeUnitSheet p ((0:ℝ)+0/2+z.1,0+z.2) = correctedLandscapeUnitSheet p z
      simp
    rw [he]
  have hMap (d y : ℝ) (hSY : μ.map (S (y+d/2) y) = μS) :
      (brownianPathPairLaw.prod μ).map (recenteredLandscapeBrownianReward d y) =
        (μB.prod μS).map centeredRewardOfCorrectedColumn := by
    have he : recenteredLandscapeBrownianReward d y =
        centeredRewardOfCorrectedColumn ∘ Prod.map (B (y+d/2)) (S (y+d/2) y) := by
      funext p
      exact recenteredLandscapeBrownianReward_eq d y p
    rw [he, ← Measure.map_map measurable_centeredRewardOfCorrectedColumn ((mB _).prodMap (mS _ _)),
      ← Measure.map_prod_map _ _ (mB _) (mS _ _), hB, hSY]
  exact (hMap d y hS).trans (hMap 0 0 hS₀).symm

/-- The exact centered reward law holds at every positive duration for the
actual unit-scaled SHE, before passing to the variational limit. -/
theorem map_recenteredLandscapeBrownianReward_eq_of_actualUnitSheet
    (F : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T)
    (Y : (NoiseTests → ℝ) → C(ℝ × ℝ, ℝ)) (mY : Measurable Y)
    (hY : ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y ω w =
      landscapeSHEHeight F hT ⟨((w.1, 0), (w.2, 1)), mem_univ _, mem_univ _, zero_lt_one⟩ ω)
    (d y : ℝ) :
    (brownianPathPairLaw.prod (whiteNoiseLaw.map Y)).map (recenteredLandscapeBrownianReward d y) =
      (brownianPathPairLaw.prod (whiteNoiseLaw.map Y)).map (recenteredLandscapeBrownianReward 0 0) := by
  have : IsProbabilityMeasure (whiteNoiseLaw.map Y) :=
    (Measure.isProbabilityMeasure_map_iff mY.aemeasurable).mpr inferInstance
  apply map_recenteredLandscapeBrownianReward_eq
  rw [Measure.map_map continuous_correctedLandscapeUnitSheet.measurable mY,
    Measure.map_map (continuous_shiftedLandscapeUnitSheet _ _).measurable
      (continuous_correctedLandscapeUnitSheet.measurable.comp mY)]
  exact map_correctedLandscapeUnitSheet_shift_eq F hT Y mY hY _ _

/-- The same equality holds on every compact-open actual unit-sheet cluster. -/
theorem map_recenteredLandscapeBrownianReward_eq_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ, ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight F (hT n) ⟨((w.1, 0), (w.2, 1)), mem_univ _, mem_univ _, zero_lt_one⟩ ω)
    (L : Ω → C(ℝ × ℝ, ℝ)) (hL : TendstoInDistribution Y atTop L (fun _ ↦ whiteNoiseLaw) ν) (d y : ℝ) :
    (brownianPathPairLaw.prod (ν.map L)).map (recenteredLandscapeBrownianReward d y) =
      (brownianPathPairLaw.prod (ν.map L)).map (recenteredLandscapeBrownianReward 0 0) := by
  have : IsProbabilityMeasure (ν.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable_limit).mpr inferInstance
  apply map_recenteredLandscapeBrownianReward_eq
  have mP := continuous_correctedLandscapeUnitSheet.measurable
  rw [mP.aemeasurable.map_map_of_aemeasurable hL.aemeasurable_limit,
    (continuous_shiftedLandscapeUnitSheet _ _).measurable.aemeasurable.map_map_of_aemeasurable
      (mP.comp_aemeasurable hL.aemeasurable_limit)]
  exact map_correctedLandscapeUnitSheet_shift_eq_of_tendstoInDistribution F T hT Y mY hY L hL _ _

end HalfSpaceKPZ.Polymer
