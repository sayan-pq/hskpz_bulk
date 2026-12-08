import SixVertexJams.BrownianBridge

/-!
# Brownian motion and bridge on a compact time interval

Affine time change and multiplication by the square root of the interval
length give continuous sample paths on any nondegenerate compact interval.
The laws are computed against the already constructed unit path measures.
-/

namespace SixVertexJams.Brownian

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

abbrev CompactTime (a b : ℝ) := Icc a b
abbrev CompactPath (a b : ℝ) := C(CompactTime a b, ℝ)

def compactTimeLeft (a b : ℝ) (hab : a < b) : CompactTime a b := ⟨a, le_rfl, hab.le⟩
def compactTimeRight (a b : ℝ) (hab : a < b) : CompactTime a b := ⟨b, hab.le, le_rfl⟩

def unitTimeOfInterval (a b : ℝ) (hab : a < b) : C(CompactTime a b, UnitTime) :=
  ⟨fun t => ⟨((t : ℝ) - a) / (b - a),
    div_nonneg (sub_nonneg.mpr t.property.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).2 (sub_le_sub_right t.property.2 _)⟩,
    ((continuous_subtype_val.sub continuous_const).div_const _).subtype_mk _⟩

theorem unitTimeOfInterval_val (a b : ℝ) (hab : a < b) (t : CompactTime a b) :
    (unitTimeOfInterval a b hab t : ℝ) = ((t : ℝ) - a) / (b - a) := rfl

/-- The Brownian scaling operation on paths. -/
def brownianIntervalPath (a b : ℝ) (hab : a < b) (f : UnitPath) : CompactPath a b :=
  Real.sqrt (b - a) • f.comp (unitTimeOfInterval a b hab)

theorem brownianIntervalPath_apply (a b : ℝ) (hab : a < b) (f : UnitPath) (t : CompactTime a b) :
    brownianIntervalPath a b hab f t = Real.sqrt (b - a) * f (unitTimeOfInterval a b hab t) :=
  rfl

theorem continuous_brownianIntervalPath (a b : ℝ) (hab : a < b) :
    Continuous (brownianIntervalPath a b hab) := by
  change Continuous ((fun _ : UnitPath => Real.sqrt (b-a)) •
    (fun f : UnitPath => f.comp (unitTimeOfInterval a b hab)))
  exact continuous_const.smul (ContinuousMap.continuous_precomp _)

theorem brownianIntervalPath_zero_ae (a b : ℝ) (hab : a < b) :
    ∀ᵐ f ∂brownianUnitMeasure, brownianIntervalPath a b hab f (compactTimeLeft a b hab) = 0 := by
  have ht : unitTimeOfInterval a b hab (compactTimeLeft a b hab) = unitTimeZero := by
    apply Subtype.ext
    change (a - a) / (b - a) = 0
    simp
  filter_upwards [brownianUnitMeasure_zero_ae] with f hf
  rw [brownianIntervalPath_apply, ht, hf, mul_zero]

/-- The continuous process on `[a,b]` has the Brownian finite-dimensional covariance. -/
theorem brownianIntervalPath_linearCombination_gaussian {ι : Type*} [Fintype ι]
    (a b : ℝ) (hab : a < b) (t : ι → CompactTime a b) (u : ι → ℝ) :
    brownianUnitMeasure.map (fun f => ∑ i, u i * brownianIntervalPath a b hab f (t i)) =
      gaussianReal 0 (∑ i, ∑ j, (u i * u j) * min ((t i : ℝ) - a) ((t j : ℝ) - a)).toNNReal := by
  let r := Real.sqrt (b - a)
  let v := fun i => unitTimeOfInterval a b hab (t i)
  let c := fun i => u i * r
  have hEval : (fun f => ∑ i, u i * brownianIntervalPath a b hab f (t i)) =
      (fun f : UnitPath => ∑ i, c i * f (v i)) := by
    funext f
    apply Finset.sum_congr rfl
    intro i _
    rw [brownianIntervalPath_apply]
    exact (mul_assoc _ _ _).symm
  rw [hEval, brownianUnitMeasure_linearCombination_gaussian]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hT : 0 < b - a := sub_pos.mpr hab
  have hr : r ^ 2 = b - a := Real.sq_sqrt hT.le
  change (u i * r * (u j * r)) * min (((t i : ℝ) - a) / (b - a)) (((t j : ℝ) - a) / (b - a)) = _
  rw [min_div_div_right hT.le, show u i * r * (u j * r) = (u i * u j) * r ^ 2 by ring, hr]
  field_simp [hT.ne']

/-- The centered bridge on `[a,b]` has the corresponding bridge covariance. -/
theorem brownianIntervalBridge_linearCombination_gaussian {ι : Type*} [Fintype ι]
    (a b : ℝ) (hab : a < b) (t : ι → CompactTime a b) (u : ι → ℝ) :
    brownianUnitBridgeMeasure.map (fun f => ∑ i, u i * brownianIntervalPath a b hab f (t i)) =
      gaussianReal 0 (∑ i, ∑ j, (u i * u j) *
        (min ((t i : ℝ) - a) ((t j : ℝ) - a) -
          ((t i : ℝ) - a) * ((t j : ℝ) - a) / (b - a))).toNNReal := by
  let r := Real.sqrt (b - a)
  let v := fun i => unitTimeOfInterval a b hab (t i)
  let c := fun i => u i * r
  have hEval : (fun f => ∑ i, u i * brownianIntervalPath a b hab f (t i)) =
      (fun f : UnitPath => ∑ i, c i * f (v i)) := by
    funext f
    apply Finset.sum_congr rfl
    intro i _
    rw [brownianIntervalPath_apply]
    exact (mul_assoc _ _ _).symm
  rw [hEval, brownianUnitBridgeMeasure_linearCombination_gaussian]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hT : 0 < b - a := sub_pos.mpr hab
  have hr : r ^ 2 = b - a := Real.sq_sqrt hT.le
  change (u i * r * (u j * r)) *
      (min (((t i : ℝ) - a) / (b - a)) (((t j : ℝ) - a) / (b - a)) -
        (((t i : ℝ) - a) / (b - a)) * (((t j : ℝ) - a) / (b - a))) = _
  rw [min_div_div_right hT.le, show u i * r * (u j * r) = (u i * u j) * r ^ 2 by ring, hr]
  field_simp [hT.ne']

theorem brownianIntervalBridge_endpoints_ae (a b : ℝ) (hab : a < b) :
    ∀ᵐ f ∂brownianUnitBridgeMeasure,
      brownianIntervalPath a b hab f (compactTimeLeft a b hab) = 0 ∧
      brownianIntervalPath a b hab f (compactTimeRight a b hab) = 0 := by
  have hT : 0 < b - a := sub_pos.mpr hab
  have hl : unitTimeOfInterval a b hab (compactTimeLeft a b hab) = unitTimeZero := by
    apply Subtype.ext
    change (a - a) / (b - a) = 0
    simp
  have hr : unitTimeOfInterval a b hab (compactTimeRight a b hab) = unitTimeOne := by
    apply Subtype.ext
    change (b - a) / (b - a) = 1
    exact div_self hT.ne'
  filter_upwards [brownianUnitBridgeMeasure_endpoints_ae] with f hf
  simp only [brownianIntervalPath_apply, hl, hr, hf.1, hf.2, mul_zero, and_self]

end

end SixVertexJams.Brownian
