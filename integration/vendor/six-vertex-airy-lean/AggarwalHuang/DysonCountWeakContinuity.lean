import AggarwalHuang.GibbsWeakLimit
import AggarwalHuang.DeformedDysonCountReflection
import SixVertexJams.DysonZeroBridgeDensity

/-!
# Actual Dyson count moments at coincident starting sources

The fixed-threshold count is locally constant off the coordinate
hyperplanes. These hyperplanes are null for every actual Dyson
transition. The Feller property therefore passes every function of the
bounded count, including its first two moments and exponential moments,
through a weak limit of starting configurations.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped Topology

noncomputable section

theorem eventually_gueCountAbove_eq_of_eval_ne {n : ℕ} (s : ℝ) {y : Fin n → ℝ}
    (hy : ∀ i,y i ≠ s) : ∀ᶠ z in 𝓝 y,gueCountAbove s z=gueCountAbove s y := by
  have hSigns : ∀ i : Fin n,∀ᶠ z in 𝓝 y,(s < z i ↔ s < y i) := by
    intro i
    by_cases hi : s < y i
    · have hOpen : {z : Fin n → ℝ | s < z i} ∈ 𝓝 y :=
        (isOpen_lt continuous_const (continuous_apply i)).mem_nhds hi
      filter_upwards [hOpen] with z hz
      exact iff_of_true hz hi
    · have hi' : y i < s := lt_of_le_of_ne (le_of_not_gt hi) (hy i)
      have hOpen : {z : Fin n → ℝ | z i < s} ∈ 𝓝 y :=
        (isOpen_lt (continuous_apply i) continuous_const).mem_nhds hi'
      filter_upwards [hOpen] with z hz
      exact iff_of_false (not_lt.mpr hz.le) hi
  filter_upwards [eventually_all.mpr hSigns] with z hz
  unfold gueCountAbove
  apply Finset.sum_congr rfl
  intro i _
  simp only [hz i]

theorem continuousAt_function_gueCountAbove_of_eval_ne {n : ℕ} (s : ℝ) (F : ℕ → ℝ)
    {y : Fin n → ℝ} (hy : ∀ i,y i ≠ s) :
    ContinuousAt (fun z => F (gueCountAbove s z)) y := by
  apply continuousAt_const.congr_of_eventuallyEq
  exact (eventually_gueCountAbove_eq_of_eval_ne s hy).mono fun z hz => congrArg F hz

theorem ae_continuousAt_function_gueCountAbove {n : ℕ} (t : ℝ) (x : closedChamber n)
    (s : ℝ) (F : ℕ → ℝ) :
    ∀ᵐ y ∂dysonMotionMeasure t x,ContinuousAt (fun z => F (gueCountAbove s z)) y :=
  (ae_eval_ne_dysonMotionMeasure t x s).mono fun _ hy =>
    continuousAt_function_gueCountAbove_of_eval_ne s F hy

theorem tendsto_integral_function_gueCountAbove_of_bound {n : ℕ} {t : ℝ} (ht : 0 < t)
    (X : ℕ → closedChamber n) {x : closedChamber n} (hX : Tendsto X atTop (𝓝 x))
    (s : ℝ) (F : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ k : ℕ,k ≤ n → ‖F k‖ ≤ C) :
    Tendsto (fun j => ∫ y,F (gueCountAbove s y) ∂dysonMotionMeasure t (X j)) atTop
      (𝓝 (∫ y,F (gueCountAbove s y) ∂dysonMotionMeasure t x)) := by
  have hLaw := (continuous_dysonMotionLaw ht).continuousAt.tendsto.comp hX
  apply tendsto_integral_of_bounded_aeContinuous hLaw
    ((Measurable.of_discrete (f:=F)).comp (measurable_gueCountAbove s)) hC
  · intro y
    apply hBound
    simpa only [Fintype.card_fin] using gueCountAbove_le_card s y
  · exact ae_continuousAt_function_gueCountAbove t x s F

theorem tendsto_integral_function_gueCountAbove {n : ℕ} {t : ℝ} (ht : 0 < t)
    (X : ℕ → closedChamber n) {x : closedChamber n} (hX : Tendsto X atTop (𝓝 x))
    (s : ℝ) (F : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ k : ℕ,k ≤ n → ‖F k‖ ≤ C) :
    Tendsto (fun j => ∫ y,F (gueCountAbove s y) ∂dysonMotionMeasure t (X j)) atTop
      (𝓝 (∫ y,F (gueCountAbove s y) ∂dysonMotionMeasure t x)) :=
  tendsto_integral_function_gueCountAbove_of_bound ht X hX s F hC hBound

/-- Every function of this finite count is bounded automatically; no
uniform bound outside the attainable count values is required. -/
theorem tendsto_integral_function_gueCountAbove_finite {n : ℕ} {t : ℝ} (ht : 0 < t)
    (X : ℕ → closedChamber n) {x : closedChamber n} (hX : Tendsto X atTop (𝓝 x))
    (s : ℝ) (F : ℕ → ℝ) :
    Tendsto (fun j => ∫ y,F (gueCountAbove s y) ∂dysonMotionMeasure t (X j)) atTop
      (𝓝 (∫ y,F (gueCountAbove s y) ∂dysonMotionMeasure t x)) := by
  let C := ∑ k ∈ Finset.range (n+1),‖F k‖
  apply tendsto_integral_function_gueCountAbove_of_bound ht X hX s F
    (C:=C) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro k hk
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))

def closedDysonCountMean {n : ℕ} (t : ℝ) (x : closedChamber n) (s : ℝ) : ℝ :=
  ∫ y,(gueCountAbove s y:ℝ) ∂dysonMotionMeasure t x

def closedDysonCountVariance {n : ℕ} (t : ℝ) (x : closedChamber n) (s : ℝ) : ℝ :=
  variance (fun y => (gueCountAbove s y:ℝ)) (dysonMotionMeasure t x)

theorem closedDysonCountVariance_eq_sub {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (s : ℝ) :
    closedDysonCountVariance t x s=
      (∫ y,(gueCountAbove s y:ℝ)^2 ∂dysonMotionMeasure t x)-(closedDysonCountMean t x s)^2 := by
  haveI : IsProbabilityMeasure (dysonMotionMeasure t x) := dysonMotionMeasure_isProbability ht x
  have hLp : MemLp (fun y : Fin n → ℝ => (gueCountAbove s y:ℝ)) 2 (dysonMotionMeasure t x) := by
    simpa only [dysonCountIn_Ioi] using
      (memLp_real_dysonCountIn (dysonMotionMeasure t x) (measurableSet_Ioi (a:=s)))
  exact variance_eq_sub hLp

theorem tendsto_closedDysonCountMean {n : ℕ} {t : ℝ} (ht : 0 < t)
    (X : ℕ → closedChamber n) {x : closedChamber n} (hX : Tendsto X atTop (𝓝 x)) (s : ℝ) :
    Tendsto (fun j => closedDysonCountMean t (X j) s) atTop (𝓝 (closedDysonCountMean t x s)) :=
  tendsto_integral_function_gueCountAbove_finite ht X hX s (fun k => (k:ℝ))

theorem tendsto_closedDysonCountVariance {n : ℕ} {t : ℝ} (ht : 0 < t)
    (X : ℕ → closedChamber n) {x : closedChamber n} (hX : Tendsto X atTop (𝓝 x)) (s : ℝ) :
    Tendsto (fun j => closedDysonCountVariance t (X j) s) atTop (𝓝 (closedDysonCountVariance t x s)) := by
  simp_rw [closedDysonCountVariance_eq_sub ht]
  exact (tendsto_integral_function_gueCountAbove_finite ht X hX s (fun k => (k:ℝ)^2)).sub
    ((tendsto_closedDysonCountMean ht X hX s).pow 2)

theorem closedDysonCountMean_eq_deformed {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s : ℝ) :
    closedDysonCountMean t (⟨x.val,x.property.monotone⟩ : closedChamber n) s=
      deformedDysonCountMean t x.val s :=
  integral_gueCountAbove_eq_deformedDysonCountMean hn ht x s

theorem closedDysonCountVariance_eq_deformed {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s : ℝ) :
    closedDysonCountVariance t (⟨x.val,x.property.monotone⟩ : closedChamber n) s=
      deformedDysonCountVariance t x.val s :=
  variance_gueCountAbove_deformed_trace hn ht x s

theorem closedDysonCountMean_strict {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s : ℝ) :
    closedDysonCountMean t (⟨x.val,x.property.monotone⟩ : closedChamber n) s=
      deformedDysonCountMean t x.val s :=
  closedDysonCountMean_eq_deformed hn ht x s

theorem closedDysonCountVariance_strict {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s : ℝ) :
    closedDysonCountVariance t (⟨x.val,x.property.monotone⟩ : closedChamber n) s=
      deformedDysonCountVariance t x.val s :=
  closedDysonCountVariance_eq_deformed hn ht x s

end
end AggarwalHuang
