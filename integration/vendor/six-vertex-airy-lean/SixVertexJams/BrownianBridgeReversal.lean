import SixVertexJams.BrownianPrefixBridge

/-!
# Time reversal for a Brownian bridge

Reflection of the time parameter swaps the two means and preserves the
centered bridge covariance. The equality holds on the continuous path
space.
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory

noncomputable section

def reverseUnitTime : C(UnitTime, UnitTime) :=
  ⟨fun s => ⟨1 - (s : ℝ), sub_nonneg.mpr s.property.2, sub_le_self _ s.property.1⟩,
    (continuous_const.sub continuous_subtype_val).subtype_mk _⟩

def reverseUnitPath (f : UnitPath) : UnitPath := f.comp reverseUnitTime

theorem continuous_reverseUnitPath : Continuous reverseUnitPath :=
  ContinuousMap.continuous_precomp _

theorem reverseUnitPath_apply (f : UnitPath) (s : UnitTime) :
    reverseUnitPath f s = f (reverseUnitTime s) := rfl

theorem reverseUnitPath_involutive : Function.Involutive reverseUnitPath := by
  intro f
  ext s
  rw [reverseUnitPath_apply, reverseUnitPath_apply]
  congr 1
  apply Subtype.ext
  change 1 - (1 - (s : ℝ)) = (s : ℝ)
  ring

private theorem reverseUnitTime_bridgeCovariance (s t : UnitTime) :
    min (reverseUnitTime s : ℝ) (reverseUnitTime t : ℝ) -
        (reverseUnitTime s : ℝ) * (reverseUnitTime t : ℝ) =
      min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) := by
  change min (1 - (s : ℝ)) (1 - (t : ℝ)) -
      (1 - (s : ℝ)) * (1 - (t : ℝ)) = _
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · rw [min_eq_left h, min_eq_right (sub_le_sub_left h 1)]
    ring
  · rw [min_eq_right h, min_eq_left (sub_le_sub_left h 1)]
    ring

theorem brownianUnitBridgeFromTo_reverse (x y : ℝ) :
    (brownianUnitBridgeFromTo x y).map reverseUnitPath = brownianUnitBridgeFromTo y x := by
  apply unitPathMeasure_ext_of_linear_evaluations
  intro ι _ t a
  have h : Measurable (fun f : UnitPath => ∑ i, a i * f (t i)) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_eval_const (x := t i))).measurable
  rw [Measure.map_map h continuous_reverseUnitPath.measurable]
  change (brownianUnitBridgeFromTo x y).map (fun f => ∑ i, a i * f (reverseUnitTime (t i))) = _
  rw [brownianUnitBridgeFromTo_linearCombination_gaussian, brownianUnitBridgeFromTo_linearCombination_gaussian]
  have hMean : (∑ i, a i * unitChord x y (reverseUnitTime (t i))) = ∑ i, a i * unitChord y x (t i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [unitChord_apply, unitChord_apply]
    change a i * (x + (y - x) * (1 - (t i : ℝ))) = _
    ring
  rw [hMean]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [reverseUnitTime_bridgeCovariance]


/-- Translate every spatial value of a unit path by the same constant. -/
def translateUnitPath (x : ℝ) (f : UnitPath) : UnitPath :=
  f + ContinuousMap.const UnitTime x

theorem continuous_translateUnitPath (x : ℝ) : Continuous (translateUnitPath x) :=
  continuous_id.add continuous_const

theorem brownianUnitBridgeFromTo_translate (x y : ℝ) :
    (brownianUnitBridgeFromTo 0 (y - x)).map (translateUnitPath x) = brownianUnitBridgeFromTo x y := by
  have hM (u v : ℝ) : Measurable (fun f : UnitPath => f + unitChord u v) :=
    (continuous_id.add continuous_const).measurable
  rw [brownianUnitBridgeFromTo, Measure.map_map (continuous_translateUnitPath x).measurable (hM _ _),
    brownianUnitBridgeFromTo]
  have hChord : unitChord 0 (y - x) + ContinuousMap.const UnitTime x = unitChord x y := by
    ext s
    rw [ContinuousMap.add_apply, unitChord_apply, unitChord_apply]
    change 0 + ((y - x) - 0) * (s : ℝ) + x = x + (y - x) * (s : ℝ)
    ring
  congr 1
  funext f
  change (f + unitChord 0 (y - x)) + ContinuousMap.const UnitTime x = f + unitChord x y
  rw [add_assoc, hChord]

/-- The prefix likelihood with general endpoints, obtained by translating
the centered-start identity. -/
theorem brownianUnitBridgeFromTo_prefix_law_translated {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) (x y : ℝ) :
    (brownianUnitBridgeFromTo x y).map (brownianPrefixPath t ht₀ ht₁.le) =
      (weightedBrownianPrefixLaw t (y - x)).map (translateUnitPath x) := by
  let P := brownianPrefixPath t ht₀ ht₁.le
  let T := translateUnitPath x
  have hp : Measurable P := (continuous_brownianPrefixPath t ht₀ ht₁.le).measurable
  have ht : Measurable T := (continuous_translateUnitPath x).measurable
  have hcomm : P ∘ T = T ∘ P := by
    funext f
    ext s
    rfl
  change (brownianUnitBridgeFromTo x y).map P = (weightedBrownianPrefixLaw t (y - x)).map T
  rw [← brownianUnitBridgeFromTo_translate x y, Measure.map_map hp ht, hcomm,
    ← Measure.map_map ht hp]
  exact congrArg (fun μ : Measure UnitPath => μ.map T) (brownianUnitBridgeFromTo_prefix_law ht₀ ht₁ (y - x))

end

end SixVertexJams.Brownian
