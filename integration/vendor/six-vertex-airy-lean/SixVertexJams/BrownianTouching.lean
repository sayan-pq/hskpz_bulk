import SixVertexJams.BrownianBridge
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- Paths above a fixed wall with at least one contact. -/
def touchesAbove (wall : UnitPath) : Set UnitPath :=
  {f | (∀ t : UnitTime, wall t ≤ f t) ∧ ∃ t : UnitTime, f t = wall t}

private theorem isOpen_strictlyAbove (wall : UnitPath) :
    IsOpen {f : UnitPath | ∀ t : UnitTime, wall t < f t} := by
  apply Metric.isOpen_iff.mpr
  intro f hf
  haveI : Nonempty UnitTime := ⟨unitTimeZero⟩
  obtain ⟨t₀, h₀, hMin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (f.continuous.sub wall.continuous).continuousOn
  let δ := f t₀ - wall t₀
  have hδ : 0 < δ := sub_pos.mpr (hf t₀)
  refine ⟨δ, hδ, ?_⟩
  intro g hg t
  have hd := (ContinuousMap.dist_apply_le_dist (f := g) (g := f) t).trans_lt
    (Metric.mem_ball.mp hg)
  rw [Real.dist_eq] at hd
  have hmin : δ ≤ f t - wall t := hMin (mem_univ t)
  linarith only [(abs_lt.mp hd).1, hmin]

theorem measurableSet_touchesAbove (wall : UnitPath) : MeasurableSet (touchesAbove wall) := by
  have hClosed : IsClosed {f : UnitPath | ∀ t : UnitTime, wall t ≤ f t} := by
    rw [show {f : UnitPath | ∀ t : UnitTime, wall t ≤ f t} =
      ⋂ t : UnitTime, {f : UnitPath | wall t ≤ f t} by ext f; simp]
    exact isClosed_iInter (fun t => isClosed_le continuous_const (continuous_eval_const (x := t)))
  have hEq : touchesAbove wall = {f : UnitPath | ∀ t : UnitTime, wall t ≤ f t} \
      {f : UnitPath | ∀ t : UnitTime, wall t < f t} := by
    ext f
    simp only [touchesAbove, mem_setOf_eq, mem_diff, not_forall, not_lt]
    refine and_congr_right fun h => ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, ht.le⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, le_antisymm ht (h t)⟩
  rw [hEq]
  exact hClosed.measurableSet.diff (isOpen_strictlyAbove wall).measurableSet

private theorem touching_coefficients_subsingleton (f g wall : UnitPath)
    (hG₀ : g unitTimeZero = 0) (hG₁ : g unitTimeOne = 0)
    (hGpos : ∀ t : UnitTime, t ≠ unitTimeZero → t ≠ unitTimeOne → 0 < g t)
    (hF₀ : wall unitTimeZero < f unitTimeZero) (hF₁ : wall unitTimeOne < f unitTimeOne) :
    {z : ℝ | f + z • g ∈ touchesAbove wall}.Subsingleton := by
  intro x hx y hy
  have hNo (a b : ℝ) (ha : f + a • g ∈ touchesAbove wall)
      (hb : f + b • g ∈ touchesAbove wall) : ¬a < b := by
    intro hab
    obtain ⟨t, hEq⟩ := hb.2
    change f t + b * g t = wall t at hEq
    have h₀ : t ≠ unitTimeZero := by
      intro h
      subst t
      rw [hG₀, mul_zero, add_zero] at hEq
      exact (ne_of_gt hF₀) hEq
    have h₁ : t ≠ unitTimeOne := by
      intro h
      subst t
      rw [hG₁, mul_zero, add_zero] at hEq
      exact (ne_of_gt hF₁) hEq
    have hWa : wall t ≤ f t + a * g t := ha.1 t
    have hMult := mul_lt_mul_of_pos_right hab (hGpos t h₀ h₁)
    linarith only [hWa, hEq, hMult]
  exact le_antisymm (le_of_not_gt (hNo y x hy hx)) (le_of_not_gt (hNo x y hx hy))

/-- An independent atomless scalar multiplying a positive interior
perturbation makes touching a zero-probability event. -/
theorem prod_measure_zero_touching {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (ν : Measure ℝ) [SFinite ν] [NullSingletonClass ν] (f : Y → UnitPath) (hf : Measurable f) (g wall : UnitPath)
    (hG₀ : g unitTimeZero = 0) (hG₁ : g unitTimeOne = 0)
    (hGpos : ∀ t : UnitTime, t ≠ unitTimeZero → t ≠ unitTimeOne → 0 < g t)
    (hF : ∀ᵐ y ∂μ, wall unitTimeZero < f y unitTimeZero ∧ wall unitTimeOne < f y unitTimeOne) :
    (μ.prod ν) {p : Y × ℝ | f p.1 + p.2 • g ∈ touchesAbove wall} = 0 := by
  let E := {p : Y × ℝ | f p.1 + p.2 • g ∈ touchesAbove wall}
  have hMeas : Measurable (fun p : Y × ℝ => f p.1 + p.2 • g) :=
    (hf.comp measurable_fst).add (measurable_snd.smul measurable_const)
  have hE : MeasurableSet E := hMeas (measurableSet_touchesAbove wall)
  change (μ.prod ν) E = 0
  rw [Measure.prod_apply hE]
  have h0 : (fun y => ν (Prod.mk y ⁻¹' E)) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hF] with y hy
    exact (touching_coefficients_subsingleton (f y) g wall hG₀ hG₁ hGpos hy.1 hy.2).measure_zero ν
  rw [lintegral_congr_ae h0, lintegral_zero]

end

end SixVertexJams.Brownian
