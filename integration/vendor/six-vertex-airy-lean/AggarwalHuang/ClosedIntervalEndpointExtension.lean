import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous extension from actual one-sided endpoint limits

The endpoint values are prescribed by genuine limits. Constant values
outside the closed interval give a globally continuous extension with
compact, hence bounded, range.
-/
namespace AggarwalHuang
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {X : Type*}

def closedIntervalEndpointExtension (f : ℝ → X) (a b : ℝ) (A B : X) (y : ℝ) : X :=
  if y ≤ a then A else if b ≤ y then B else f y

@[simp] theorem closedIntervalEndpointExtension_of_le (f : ℝ → X) (a b : ℝ) (A B : X)
    {y : ℝ} (hy : y ≤ a) : closedIntervalEndpointExtension f a b A B y=A := by
  simp only [closedIntervalEndpointExtension,if_pos hy]

@[simp] theorem closedIntervalEndpointExtension_of_ge (f : ℝ → X) (a b : ℝ) (A B : X)
    (hab : a < b) {y : ℝ} (hy : b ≤ y) : closedIntervalEndpointExtension f a b A B y=B := by
  simp only [closedIntervalEndpointExtension,if_neg (not_le.mpr (hab.trans_le hy)),if_pos hy]

@[simp] theorem closedIntervalEndpointExtension_of_mem (f : ℝ → X) (a b : ℝ) (A B : X)
    {y : ℝ} (hy : y ∈ Ioo a b) : closedIntervalEndpointExtension f a b A B y=f y := by
  simp only [closedIntervalEndpointExtension,if_neg (not_le.mpr hy.1),if_neg (not_le.mpr hy.2)]

@[simp] theorem closedIntervalEndpointExtension_left (f : ℝ → X) (a b : ℝ) (A B : X) :
    closedIntervalEndpointExtension f a b A B a=A :=
  closedIntervalEndpointExtension_of_le f a b A B le_rfl

@[simp] theorem closedIntervalEndpointExtension_right (f : ℝ → X) (a b : ℝ) (A B : X)
    (hab : a < b) : closedIntervalEndpointExtension f a b A B b=B :=
  closedIntervalEndpointExtension_of_ge f a b A B hab le_rfl

section Continuity
variable [TopologicalSpace X]

theorem continuous_closedIntervalEndpointExtension (f : ℝ → X) {a b : ℝ} (hab : a < b) (A B : X)
    (hf : ContinuousOn f (Ioo a b))
    (hA : Tendsto f (𝓝[>] a) (𝓝 A)) (hB : Tendsto f (𝓝[<] b) (𝓝 B)) :
    Continuous (closedIntervalEndpointExtension f a b A B) := by
  let E := closedIntervalEndpointExtension f a b A B
  have hLeft : ContinuousAt E a := by
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · change Tendsto E (𝓝[<] a) (𝓝 (E a))
      rw [show E a=A from closedIntervalEndpointExtension_left f a b A B]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (closedIntervalEndpointExtension_of_le f a b A B (show y < a from hy).le).symm
    · change Tendsto E (𝓝[>] a) (𝓝 (E a))
      rw [show E a=A from closedIntervalEndpointExtension_left f a b A B]
      apply hA.congr'
      filter_upwards [Ioo_mem_nhdsGT hab] with y hy
      exact (closedIntervalEndpointExtension_of_mem f a b A B hy).symm
  have hRight : ContinuousAt E b := by
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · change Tendsto E (𝓝[<] b) (𝓝 (E b))
      rw [show E b=B from closedIntervalEndpointExtension_right f a b A B hab]
      apply hB.congr'
      filter_upwards [Ioo_mem_nhdsLT hab] with y hy
      exact (closedIntervalEndpointExtension_of_mem f a b A B hy).symm
    · change Tendsto E (𝓝[>] b) (𝓝 (E b))
      rw [show E b=B from closedIntervalEndpointExtension_right f a b A B hab]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (closedIntervalEndpointExtension_of_ge f a b A B hab (show b < y from hy).le).symm
  apply continuous_iff_continuousAt.2
  intro y
  by_cases hya : y ≤ a
  · rcases hya.eq_or_lt with he | he
    · simpa only [he] using hLeft
    · apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds he] with z hz
      exact closedIntervalEndpointExtension_of_le f a b A B (show z < a from hz).le
  · have hay : a < y := lt_of_not_ge hya
    by_cases hby : b ≤ y
    · rcases hby.eq_or_lt with he | he
      · simpa only [←he] using hRight
      · apply continuousAt_const.congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds he] with z hz
        exact closedIntervalEndpointExtension_of_ge f a b A B hab (show b < z from hz).le
    · have hyb : y < b := lt_of_not_ge hby
      apply (hf.continuousAt (isOpen_Ioo.mem_nhds ⟨hay,hyb⟩)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hay,hyb⟩] with z hz
      exact closedIntervalEndpointExtension_of_mem f a b A B hz

theorem continuousOn_closedIntervalEndpointExtension (f : ℝ → X) {a b : ℝ} (hab : a < b) (A B : X)
    (hf : ContinuousOn f (Ioo a b))
    (hA : Tendsto f (𝓝[>] a) (𝓝 A)) (hB : Tendsto f (𝓝[<] b) (𝓝 B)) :
    ContinuousOn (closedIntervalEndpointExtension f a b A B) (Icc a b) :=
  (continuous_closedIntervalEndpointExtension f hab A B hf hA hB).continuousOn

omit [TopologicalSpace X] in
theorem range_closedIntervalEndpointExtension (f : ℝ → X) {a b : ℝ} (hab : a < b) (A B : X) :
    range (closedIntervalEndpointExtension f a b A B)=
      closedIntervalEndpointExtension f a b A B '' Icc a b := by
  apply Subset.antisymm
  · rintro z ⟨y,rfl⟩
    by_cases hya : y ≤ a
    · refine ⟨a,⟨le_rfl,hab.le⟩,?_⟩
      rw [closedIntervalEndpointExtension_left,closedIntervalEndpointExtension_of_le f a b A B hya]
    · by_cases hby : b ≤ y
      · refine ⟨b,⟨hab.le,le_rfl⟩,?_⟩
        rw [closedIntervalEndpointExtension_right f a b A B hab,
          closedIntervalEndpointExtension_of_ge f a b A B hab hby]
      · exact ⟨y,⟨(lt_of_not_ge hya).le,(lt_of_not_ge hby).le⟩,rfl⟩
  · exact image_subset_range _ _

theorem isCompact_range_closedIntervalEndpointExtension (f : ℝ → X) {a b : ℝ} (hab : a < b) (A B : X)
    (hf : ContinuousOn f (Ioo a b))
    (hA : Tendsto f (𝓝[>] a) (𝓝 A)) (hB : Tendsto f (𝓝[<] b) (𝓝 B)) :
    IsCompact (range (closedIntervalEndpointExtension f a b A B)) := by
  rw [range_closedIntervalEndpointExtension f hab A B]
  exact isCompact_Icc.image (continuous_closedIntervalEndpointExtension f hab A B hf hA hB)
end Continuity

section NormBounds
variable [NormedAddCommGroup X]

theorem exists_norm_bound_closedIntervalEndpointExtension (f : ℝ → X) {a b : ℝ} (hab : a < b) (A B : X)
    (hf : ContinuousOn f (Ioo a b))
    (hA : Tendsto f (𝓝[>] a) (𝓝 A)) (hB : Tendsto f (𝓝[<] b) (𝓝 B)) :
    ∃ M : ℝ,0 < M ∧ ∀ y,‖closedIntervalEndpointExtension f a b A B y‖ ≤ M := by
  obtain ⟨M,hM,hBound⟩ := (isCompact_range_closedIntervalEndpointExtension f hab A B hf hA hB).isBounded.exists_pos_norm_le
  exact ⟨M,hM,fun y => hBound _ (mem_range_self y)⟩
end NormBounds

section IntervalIntegrability
variable [NormedAddCommGroup X]

theorem intervalIntegrable_closedIntervalEndpointExtension (f : ℝ → X) {a b : ℝ} (hab : a < b) (A B : X)
    (hf : ContinuousOn f (Ioo a b))
    (hA : Tendsto f (𝓝[>] a) (𝓝 A)) (hB : Tendsto f (𝓝[<] b) (𝓝 B)) (c d : ℝ) :
    IntervalIntegrable (closedIntervalEndpointExtension f a b A B) volume c d :=
  (continuous_closedIntervalEndpointExtension f hab A B hf hA hB).intervalIntegrable c d
end IntervalIntegrability

/-- Constant continuation to the left of a half-line endpoint. -/
def halfLineEndpointExtension (f : ℝ → X) (a : ℝ) (A : X) (y : ℝ) : X :=
  if y ≤ a then A else f y

@[simp] theorem halfLineEndpointExtension_of_le (f : ℝ → X) (a : ℝ) (A : X)
    {y : ℝ} (hy : y ≤ a) : halfLineEndpointExtension f a A y=A := by
  simp only [halfLineEndpointExtension,if_pos hy]

@[simp] theorem halfLineEndpointExtension_of_gt (f : ℝ → X) (a : ℝ) (A : X)
    {y : ℝ} (hy : a < y) : halfLineEndpointExtension f a A y=f y := by
  simp only [halfLineEndpointExtension,if_neg (not_le.mpr hy)]

section HalfLineContinuity
variable [TopologicalSpace X]

theorem continuous_halfLineEndpointExtension (f : ℝ → X) (a : ℝ) (A : X)
    (hf : ContinuousOn f (Ioi a)) (hA : Tendsto f (𝓝[>] a) (𝓝 A)) :
    Continuous (halfLineEndpointExtension f a A) := by
  let E := halfLineEndpointExtension f a A
  have hAt : ContinuousAt E a := by
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · change Tendsto E (𝓝[<] a) (𝓝 (E a))
      rw [show E a=A from halfLineEndpointExtension_of_le f a A le_rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (halfLineEndpointExtension_of_le f a A (show y < a from hy).le).symm
    · change Tendsto E (𝓝[>] a) (𝓝 (E a))
      rw [show E a=A from halfLineEndpointExtension_of_le f a A le_rfl]
      apply hA.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (halfLineEndpointExtension_of_gt f a A hy).symm
  apply continuous_iff_continuousAt.2
  intro y
  rcases lt_trichotomy y a with hy | rfl | hy
  · apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hy] with z hz
    exact halfLineEndpointExtension_of_le f a A (show z < a from hz).le
  · exact hAt
  · apply (hf.continuousAt (isOpen_Ioi.mem_nhds hy)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact halfLineEndpointExtension_of_gt f a A hz

theorem continuousOn_halfLineEndpointExtension (f : ℝ → X) (a : ℝ) (A : X)
    (hf : ContinuousOn f (Ioi a)) (hA : Tendsto f (𝓝[>] a) (𝓝 A)) :
    ContinuousOn (halfLineEndpointExtension f a A) (Ici a) :=
  (continuous_halfLineEndpointExtension f a A hf hA).continuousOn
end HalfLineContinuity

end
end AggarwalHuang
