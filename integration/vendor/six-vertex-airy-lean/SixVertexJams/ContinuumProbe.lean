import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The continuum probe functional

The functional in (6.4) is an extended nonnegative integral. Its
measurability, shift covariance, and exhaustion by compact windows hold
for any measure on the continuous noise paths.
-/

namespace SixVertexJams.Probe

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

abbrev ContinuousPath := C(ℝ, ℝ)

instance : MeasurableSpace ContinuousPath := borel ContinuousPath
instance : BorelSpace ContinuousPath := ⟨rfl⟩

def continuumProbeAt (r : ℝ) (f B : ContinuousPath) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (r * (f t + Real.sqrt 2 * B t - 2 * r * max (-t) 0)))

theorem continuous_continuumProbeAt (r : ℝ) (f B : ContinuousPath) :
    Continuous (continuumProbeAt r f B) := by
  unfold continuumProbeAt
  apply ENNReal.continuous_ofReal.comp
  fun_prop

theorem measurable_continuumProbeAt (r t : ℝ) :
    Measurable (fun z : ContinuousPath × ContinuousPath => continuumProbeAt r z.1 z.2 t) := by
  have hf := (continuous_eval_const t : Continuous (fun f : ContinuousPath => f t))
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.mul ((hf.measurable.comp measurable_fst).add
      (measurable_const.mul (hf.measurable.comp measurable_snd)) |>.sub measurable_const)).exp

private theorem iSup_continuous_eq_rat {h : ℝ → ℝ≥0∞} (hc : Continuous h) :
    (⨆ t : ℝ, h t) = ⨆ q : ℚ, h q := by
  apply le_antisymm _ (iSup_le fun q : ℚ => le_iSup h (q : ℝ))
  apply iSup_le
  intro t
  refine Rat.denseRange_cast.induction_on t (isClosed_le hc continuous_const) ?_
  exact fun q => le_iSup (fun q : ℚ => h q) q

/-- The untruncated integrand, allowing an infinite supremum. -/
def continuumProbeSup (r : ℝ) (f B : ContinuousPath) : ℝ≥0∞ := ⨆ t : ℝ, continuumProbeAt r f B t

theorem measurable_continuumProbeSup (r : ℝ) :
    Measurable (fun z : ContinuousPath × ContinuousPath => continuumProbeSup r z.1 z.2) := by
  have h (z : ContinuousPath × ContinuousPath) : continuumProbeSup r z.1 z.2 =
      ⨆ q : ℚ, continuumProbeAt r z.1 z.2 q :=
    iSup_continuous_eq_rat (continuous_continuumProbeAt r z.1 z.2)
  simp only [h]
  exact Measurable.iSup (fun q : ℚ => measurable_continuumProbeAt r q)

/-- Equation (6.4), with the noise law supplied as a measure on paths. -/
def continuumProbe (μ : Measure ContinuousPath) (r : ℝ) (f : ContinuousPath) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-r ^ 3 / 3)) * ∫⁻ B, continuumProbeSup r f B ∂μ

theorem measurable_continuumProbe (μ : Measure ContinuousPath) [SFinite μ] (r : ℝ) :
    Measurable (continuumProbe μ r) :=
  measurable_const.mul ((measurable_continuumProbeSup r).lintegral_prod_right (ν := μ))

set_option maxHeartbeats 2000000 in
theorem continuumProbe_shift (μ : Measure ContinuousPath) (r u : ℝ) (f : ContinuousPath) :
    continuumProbe μ r (f + ContinuousMap.const ℝ u) =
      ENNReal.ofReal (Real.exp (r * u)) * continuumProbe μ r f := by
  have hAt (B : ContinuousPath) (t : ℝ) :
      continuumProbeAt r (f + ContinuousMap.const ℝ u) B t =
        ENNReal.ofReal (Real.exp (r * u)) * continuumProbeAt r f B t := by
    unfold continuumProbeAt
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  have hSup (B : ContinuousPath) : continuumProbeSup r (f + ContinuousMap.const ℝ u) B =
      ENNReal.ofReal (Real.exp (r * u)) * continuumProbeSup r f B := by
    unfold continuumProbeSup
    rw [ENNReal.mul_iSup]
    exact congrArg iSup (funext (hAt B))
  have hMeas : Measurable (continuumProbeSup r f) :=
    Measurable.of_uncurry_left (f := continuumProbeSup r) (measurable_continuumProbeSup r)
  unfold continuumProbe
  rw [show continuumProbeSup r (f + ContinuousMap.const ℝ u) =
      fun B => ENNReal.ofReal (Real.exp (r * u)) * continuumProbeSup r f B from funext hSup,
    lintegral_const_mul _ hMeas]
  ac_rfl

private def probeWindow (T t : ℝ) : ℝ := max (-T) (min T t)

private theorem continuous_probeWindow (T : ℝ) : Continuous (probeWindow T) := by
  unfold probeWindow
  fun_prop

private theorem probeWindow_mem (T : ℝ) (hT : 0 ≤ T) (t : ℝ) : probeWindow T t ∈ Icc (-T) T :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem probeWindow_eq {T t : ℝ} (ht : t ∈ Icc (-T) T) : probeWindow T t = t := by
  rw [probeWindow, min_eq_right ht.2, max_eq_right ht.1]

def truncatedContinuumProbeSup (r T : ℝ) (f B : ContinuousPath) : ℝ≥0∞ :=
  ⨆ t : ℝ, continuumProbeAt r f B (probeWindow T t)

theorem truncatedContinuumProbeSup_eq (r : ℝ) {T : ℝ} (hT : 0 ≤ T) (f B : ContinuousPath) :
    truncatedContinuumProbeSup r T f B = ⨆ t : Icc (-T) T, continuumProbeAt r f B t := by
  apply le_antisymm
  · exact iSup_le fun t => le_iSup (fun s : Icc (-T) T => continuumProbeAt r f B s)
      ⟨probeWindow T t, probeWindow_mem T hT t⟩
  · refine iSup_le fun t => ?_
    rw [← probeWindow_eq t.prop]
    exact le_iSup (fun s : ℝ => continuumProbeAt r f B (probeWindow T s)) t.val

theorem measurable_truncatedContinuumProbeSup (r T : ℝ) :
    Measurable (fun z : ContinuousPath × ContinuousPath => truncatedContinuumProbeSup r T z.1 z.2) := by
  have h (z : ContinuousPath × ContinuousPath) : truncatedContinuumProbeSup r T z.1 z.2 =
      ⨆ q : ℚ, continuumProbeAt r z.1 z.2 (probeWindow T q) :=
    iSup_continuous_eq_rat ((continuous_continuumProbeAt r z.1 z.2).comp (continuous_probeWindow T))
  simp only [h]
  exact Measurable.iSup (fun q : ℚ => measurable_continuumProbeAt r (probeWindow T q))

def truncatedContinuumProbe (μ : Measure ContinuousPath) (r T : ℝ) (f : ContinuousPath) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-r ^ 3 / 3)) * ∫⁻ B, truncatedContinuumProbeSup r T f B ∂μ

set_option maxHeartbeats 2500000 in
theorem truncatedContinuumProbe_iSup (μ : Measure ContinuousPath) (r : ℝ) (f : ContinuousPath) :
    (⨆ n : ℕ, truncatedContinuumProbe μ r n f) = continuumProbe μ r f := by
  have hMono : Monotone (fun (n : ℕ) B => truncatedContinuumProbeSup r n f B) := by
    intro m n h B
    change truncatedContinuumProbeSup r m f B ≤ truncatedContinuumProbeSup r n f B
    rw [truncatedContinuumProbeSup_eq r (Nat.cast_nonneg m), truncatedContinuumProbeSup_eq r (Nat.cast_nonneg n)]
    exact iSup_le fun t => le_iSup (fun s : Icc (-(n : ℝ)) n => continuumProbeAt r f B s)
      ⟨t.val, ⟨(neg_le_neg (Nat.cast_le.mpr h)).trans t.prop.1, t.prop.2.trans (Nat.cast_le.mpr h)⟩⟩
  have hMeas (n : ℕ) : Measurable (truncatedContinuumProbeSup r n f) :=
    Measurable.of_uncurry_left (f := truncatedContinuumProbeSup r n) (measurable_truncatedContinuumProbeSup r n)
  have hSup (B : ContinuousPath) : (⨆ n : ℕ, truncatedContinuumProbeSup r n f B) = continuumProbeSup r f B := by
    apply le_antisymm
    · exact iSup_le fun _ => iSup_le fun t => le_iSup (continuumProbeAt r f B) _
    · unfold continuumProbeSup
      apply iSup_le
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge |t|
      have htn : t ∈ Icc (-(n : ℝ)) n := abs_le.mp (hn : |t| ≤ n)
      have h := le_iSup (fun s : ℝ => continuumProbeAt r f B (probeWindow n s)) t
      rw [probeWindow_eq htn] at h
      exact h.trans (le_iSup (fun m : ℕ => truncatedContinuumProbeSup r m f B) n)
  change (⨆ n : ℕ, ENNReal.ofReal (Real.exp (-r ^ 3 / 3)) *
    ∫⁻ B, truncatedContinuumProbeSup r n f B ∂μ) = _
  rw [← ENNReal.mul_iSup, ← lintegral_iSup hMeas hMono, continuumProbe]
  exact congrArg (fun e => ENNReal.ofReal (Real.exp (-r ^ 3 / 3)) * lintegral μ e) (funext hSup)

end

end SixVertexJams.Probe
