import AHMeasureCompat
import AggarwalHuang.DeformedDysonReflection
import AggarwalHuang.DeformedDysonCountCovariance

/-!
# Reflected deformed Dyson count means and variances

The strict upper-tail count of a reflected configuration is the
complementary strict count away from the threshold.  Every fixed
coordinate hyperplane is null for the actual Dyson transition.
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000

theorem ae_eval_ne_dysonMotionMeasure {n : ℕ} (t : ℝ) (x : closedChamber n) (s : ℝ) :
    ∀ᵐ y ∂dysonMotionMeasure t x, ∀ i, y i ≠ s := by
  have hAC : dysonMotionMeasure t x ≪ (volume : Measure (Fin n → ℝ)) :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  simp only [not_not]
  apply hAC
  exact Measure.pi_eval_preimage_null (fun _ : Fin n => (volume : Measure ℝ)) (measure_singleton s)

theorem gueCountAbove_reflectDysonSource_add {n : ℕ} (y : Fin n → ℝ) (s : ℝ)
    (hy : ∀ i, y i ≠ s) :
    gueCountAbove (-s) (reflectDysonSource y)+gueCountAbove s y=n := by
  classical
  have hReindex : gueCountAbove (-s) (reflectDysonSource y)=gueCountAbove (-s) (fun i => -y i) := by
    exact gueCountAbove_reindex Fin.revPerm (-s) (fun i => -y i)
  rw [hReindex]
  unfold gueCountAbove
  simp only [neg_lt_neg_iff]
  rw [←Finset.sum_add_distrib]
  have hTerm (i : Fin n) : (if y i < s then (1:ℕ) else 0)+(if s < y i then 1 else 0)=1 := by
    rcases lt_or_gt_of_ne (hy i) with hi|hi
    · simp only [if_pos hi,if_neg (not_lt.mpr hi.le),add_zero]
    · simp only [if_pos hi,if_neg (not_lt.mpr hi.le),zero_add]
  simp_rw [hTerm]
  simp

theorem ae_real_gueCountAbove_reflectDysonSource {n : ℕ} (t : ℝ) (x : closedChamber n) (s : ℝ) :
    (fun y => (gueCountAbove (-s) (reflectDysonSource y):ℝ)) =ᵐ[dysonMotionMeasure t x]
      (fun y => (n:ℝ)-(gueCountAbove s y:ℝ)) := by
  filter_upwards [ae_eval_ne_dysonMotionMeasure t x s] with y hy
  have h : (gueCountAbove (-s) (reflectDysonSource y):ℝ)+(gueCountAbove s y:ℝ)=n := by
    exact_mod_cast gueCountAbove_reflectDysonSource_add y s hy
  linarith only [h]

theorem deformedDysonCountMean_reflectDysonSource {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) (x : strictChamber n) (s : ℝ) :
    deformedDysonCountMean t (reflectDysonSource x.val) s=
      (n:ℝ)-deformedDysonCountMean t x.val (-s) := by
  let X : closedChamber n := ⟨x.val,x.property.monotone⟩
  let Y : strictChamber n := ⟨reflectDysonSource x.val,strictMono_reflectDysonSource x.property⟩
  let μ := dysonMotionMeasure t X
  haveI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  have hN : Measurable (fun y : Fin n → ℝ => (gueCountAbove s y:ℝ)) :=
    (Measurable.of_discrete (f:=fun j : ℕ => (j:ℝ))).comp (measurable_gueCountAbove s)
  have hI : Integrable (fun y : Fin n → ℝ => (gueCountAbove (-s) y:ℝ)) μ := by
    simpa only [dysonCountIn_Ioi] using
      (memLp_real_dysonCountIn μ (measurableSet_Ioi (a:= -s))).integrable (by norm_num)
  rw [←integral_gueCountAbove_eq_deformedDysonCountMean hn ht Y s,
    ←dysonMotionMeasure_map_reflectDysonSource ht x,
    integral_map (measurable_reflectDysonSource n).aemeasurable hN.aestronglyMeasurable]
  have hAE := ae_real_gueCountAbove_reflectDysonSource t X (-s)
  simp only [neg_neg] at hAE
  rw [integral_congr_ae hAE,integral_sub (integrable_const _) hI,integral_const,
    integral_gueCountAbove_eq_deformedDysonCountMean hn ht x (-s)]
  simp only [measureReal_univ_eq_one,smul_eq_mul,one_mul]

theorem deformedDysonCountVariance_reflectDysonSource {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : 0 < t) (x : strictChamber n) (s : ℝ) :
    deformedDysonCountVariance t (reflectDysonSource x.val) s=
      deformedDysonCountVariance t x.val (-s) := by
  let X : closedChamber n := ⟨x.val,x.property.monotone⟩
  let Y : strictChamber n := ⟨reflectDysonSource x.val,strictMono_reflectDysonSource x.property⟩
  let μ := dysonMotionMeasure t X
  haveI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  have hN (b : ℝ) : Measurable (fun y : Fin n → ℝ => (gueCountAbove b y:ℝ)) :=
    (Measurable.of_discrete (f:=fun j : ℕ => (j:ℝ))).comp (measurable_gueCountAbove b)
  change (dysonCountCompression t Y.val s).trace-
    (dysonCountCompression t Y.val s*dysonCountCompression t Y.val s).trace = _
  rw [←variance_gueCountAbove_deformed_trace hn ht Y s,
    ←dysonMotionMeasure_map_reflectDysonSource ht x,
    variance_map (hN s).aemeasurable (measurable_reflectDysonSource n).aemeasurable]
  have hAE := ae_real_gueCountAbove_reflectDysonSource t X (-s)
  simp only [neg_neg] at hAE
  change variance (fun y => (gueCountAbove s (reflectDysonSource y):ℝ)) μ = _
  rw [variance_congr hAE,variance_const_sub (hN (-s)).aestronglyMeasurable,
    variance_gueCountAbove_deformed_trace hn ht x (-s)]
  rfl

end
end AggarwalHuang
