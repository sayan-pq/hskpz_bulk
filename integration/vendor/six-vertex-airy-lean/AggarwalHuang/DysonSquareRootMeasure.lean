import AHPortCompat
import AggarwalHuang.DysonEmpiricalIntervals

/-!
# The probability measure at the critical Dyson edge

The density is written in the positive depth variable. Reflection
sends it to the interval [-C,0] in (19.7).
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped ENNReal Interval Topology

noncomputable section

def squareRootDepthDensity (s : ℝ) : ℝ :=
  (Ioc (0:ℝ) dysonSquareRootCutoff).indicator
    (fun t => dysonSquareRootPrefactor*Real.sqrt t) s

def squareRootDepthMeasure : Measure ℝ :=
  volume.withDensity (fun s => ENNReal.ofReal (squareRootDepthDensity s))

def squareRootEdgeMeasure : Measure ℝ :=
  squareRootDepthMeasure.map (fun s : ℝ => -s)

theorem measurable_squareRootDepthDensity : Measurable squareRootDepthDensity :=
  (measurable_const.mul Real.continuous_sqrt.measurable).indicator measurableSet_Ioc

theorem squareRootDepthDensity_nonneg (s : ℝ) : 0 ≤ squareRootDepthDensity s :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg dysonSquareRootPrefactor_pos.le (Real.sqrt_nonneg _)) _

theorem squareRootDepthMeasure_Iic (x : ℝ) :
    squareRootDepthMeasure (Iic x) = ENNReal.ofReal (squareRootEdgeSurvival (-x)) := by
  let C := dysonSquareRootCutoff
  let b := min C (max 0 x)
  let f (s : ℝ) := dysonSquareRootPrefactor*Real.sqrt s
  have hb : 0 ≤ b := le_min dysonSquareRootCutoff_pos.le (le_max_left _ _)
  have hB : Iic x ∩ Ioc 0 C = Ioc 0 b := by
    ext s
    simp only [b,mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]
    constructor
    · rintro ⟨hx,hp,hC⟩
      exact ⟨hp,hC,hx.trans (le_max_right _ _)⟩
    · rintro ⟨hp,hC,hx⟩
      have hs : s ≤ x := by
        have := le_max_iff.mp hx
        rcases this with hh | hh
        · exact (hp.not_ge hh).elim
        · exact hh
      exact ⟨hs,hp,hC⟩
  rw [squareRootDepthMeasure,withDensity_apply _ measurableSet_Iic]
  have hz : ∀ s : ℝ, ENNReal.ofReal (squareRootDepthDensity s) =
      (Ioc 0 C).indicator (fun u => ENNReal.ofReal (f u)) s := by
    intro s
    by_cases hs : s ∈ Ioc 0 C <;>
      simp [squareRootDepthDensity,f,C,hs]
  simp_rw [hz]
  rw [lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_comm (Ioc 0 C) (Iic x),hB]
  have hIntegrable : Integrable f (volume.restrict (Ioc 0 b)) :=
    ((continuous_const.mul Real.continuous_sqrt).intervalIntegrable 0 b).1
  rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable (ae_of_all _ fun _ =>
    mul_nonneg dysonSquareRootPrefactor_pos.le (Real.sqrt_nonneg _))]
  congr 1
  rw [squareRootEdgeSurvival_integral,neg_neg,intervalIntegral.integral_of_le hb,
    ← integral_const_mul]

theorem squareRootDepthMeasure_support_bound :
    squareRootDepthMeasure (Ioc 0 dysonSquareRootCutoff)ᶜ = 0 := by
  rw [squareRootDepthMeasure,withDensity_apply _ measurableSet_Ioc.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc.compl] with s hs
  have hx : s ∉ Ioc (0:ℝ) dysonSquareRootCutoff := hs
  simp [squareRootDepthDensity,hx]

instance : IsProbabilityMeasure squareRootDepthMeasure := by
  constructor
  have hNull : squareRootDepthMeasure (Iic dysonSquareRootCutoff)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (show Ioc 0 dysonSquareRootCutoff ⊆ Iic dysonSquareRootCutoff from fun _ h => h.2)) squareRootDepthMeasure_support_bound
  have h := measure_add_measure_compl (μ := squareRootDepthMeasure)
    (measurableSet_Iic (a := dysonSquareRootCutoff))
  rw [hNull,add_zero,squareRootDepthMeasure_Iic] at h
  have hSur : squareRootEdgeSurvival (-dysonSquareRootCutoff) = 1 := by
    simp [squareRootEdgeSurvival,dysonSquareRootCutoff_pos.ne']
  simpa only [hSur,ENNReal.ofReal_one] using h.symm

instance : IsProbabilityMeasure squareRootEdgeMeasure :=
  Measure.isProbabilityMeasure_map measurable_id.neg.aemeasurable

theorem squareRootEdgeMeasure_Ici (x : ℝ) :
    squareRootEdgeMeasure (Ici x) = ENNReal.ofReal (squareRootEdgeSurvival x) := by
  rw [squareRootEdgeMeasure, Measure.map_apply (show Measurable (fun s : ℝ => -s) from measurable_id.neg) measurableSet_Ici]
  have he : (fun s : ℝ => -s) ⁻¹' Ici x = Iic (-x) := by
    ext s
    simp only [mem_preimage,mem_Ici,mem_Iic]
    constructor <;> intro h <;> linarith
  rw [he,squareRootDepthMeasure_Iic,neg_neg]

private theorem squareRootEdgeSurvival_antitone : Antitone squareRootEdgeSurvival := by
  intro x y hxy
  unfold squareRootEdgeSurvival
  apply Real.rpow_le_rpow (le_min zero_le_one (le_max_left _ _)) _ (by norm_num)
  exact min_le_min_left _ (max_le_max_left _
    (div_le_div_of_nonneg_right (neg_le_neg hxy) dysonSquareRootCutoff_pos.le))

theorem squareRootEdgeMeasure_Icc {x y : ℝ} (hxy : x ≤ y) :
    squareRootEdgeMeasure (Icc x y) = ENNReal.ofReal
      (squareRootEdgeSurvival x-squareRootEdgeSurvival y) := by
  have hNoAtom : squareRootEdgeMeasure {y} = 0 := by
    rw [squareRootEdgeMeasure, Measure.map_apply (show Measurable (fun s : ℝ => -s) from measurable_id.neg)
      (measurableSet_singleton _)]
    have h : (fun s : ℝ => -s) ⁻¹' {y} = {-y} := by ext s; simp
    rw [h,squareRootDepthMeasure,withDensity_apply _ (measurableSet_singleton _)]
    simp
  have hEq : Ici y = Ioi y ∪ {y} := by ext p; simp [le_iff_lt_or_eq,or_comm]
  have hT : squareRootEdgeMeasure (Ioi y) = squareRootEdgeMeasure (Ici y) := by
    refine (measure_mono Ioi_subset_Ici_self).antisymm ?_
    rw [hEq]
    simpa only [hNoAtom,add_zero] using measure_union_le (μ := squareRootEdgeMeasure) (Ioi y) {y}
  have hSub : Ioi y ⊆ Ici x := fun _ h => hxy.trans h.le
  have hDiff : Ici x \ Ioi y = Icc x y := by
    ext p
    simp only [mem_diff,mem_Ici,mem_Ioi,mem_Icc,not_lt]
  rw [← hDiff,measure_diff hSub measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _),
    hT,squareRootEdgeMeasure_Ici,squareRootEdgeMeasure_Ici,
    ← ENNReal.ofReal_sub _]
  unfold squareRootEdgeSurvival
  positivity

/-- The reciprocal moments at an exterior point agree with the
one-dimensional moments used to compute the small-time scale. -/
theorem squareRootEdgeMeasure_reciprocalMoment (z : ℝ) (k : ℕ) :
    (∫ y, ((z-y)^k)⁻¹ ∂squareRootEdgeMeasure) =
      dysonSquareRootPrefactor * squareRootEdgeIntegral dysonSquareRootCutoff z k := by
  let g (y : ℝ) := ((z-y)^k)⁻¹
  have hm : Measurable (fun y : ℝ => -y) := measurable_id.neg
  have hg : Measurable g := by dsimp only [g]; fun_prop
  change (∫ y, g y ∂squareRootEdgeMeasure) = _
  rw [squareRootEdgeMeasure, integral_map hm.aemeasurable hg.aestronglyMeasurable,
    squareRootDepthMeasure, integral_withDensity_eq_integral_toReal_smul
      measurable_squareRootDepthDensity.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (squareRootDepthDensity_nonneg _), smul_eq_mul]
  have heq (s : ℝ) : squareRootDepthDensity s * g (-s) =
      (Ioc (0:ℝ) dysonSquareRootCutoff).indicator
        (fun u => dysonSquareRootPrefactor*(Real.sqrt u/(z+u)^k)) s := by
    by_cases hs : s ∈ Ioc (0:ℝ) dysonSquareRootCutoff
    · rw [squareRootDepthDensity, indicator_of_mem hs, indicator_of_mem hs]
      dsimp [g]
      rw [sub_neg_eq_add, div_eq_mul_inv, mul_assoc]
    · simp [squareRootDepthDensity, hs]
  simp_rw [heq]
  rw [integral_indicator measurableSet_Ioc, integral_const_mul,
    squareRootEdgeIntegral, intervalIntegral.integral_of_le dysonSquareRootCutoff_pos.le]

/-- Assumption (4.19) follows from uniform proximity to the reference
profile, with a quantitative bound for every closed interval. -/
theorem criticalProfile_dyson_empirical_error {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {v : Fin (m+1) → ℝ} {t c : ℝ}
    (hV : ∀ j, |v j-(c+airyReferenceHeight j.val t)| ≤ δ*criticalTimeScale m^2) :
    let N := criticalCount m
    let w (j : Fin (m+1)) := (v j-v (Fin.last m))/N^(2/3:ℝ)-dysonSquareRootCutoff
    (∀ j, ∃ x ∈ Icc (-dysonSquareRootCutoff) 0, |w j-x| ≤ 2*δ) ∧
      ∀ a b : ℝ, a ≤ b →
        |((Finset.univ.filter fun j => w j ∈ Icc a b).card:ℝ)/N -
          squareRootEdgeMeasure.real (Icc a b)| ≤
          2*((3/(2*dysonSquareRootCutoff))*(2*δ)+1/N) := by
  intro N w
  have hv (j : Fin (m+1)) : |w j-squareRootEdgeQuantile m j| ≤ 2*δ := by
    have h := criticalProfile_to_dyson_quantiles hV j
    convert h using 2
    dsimp only [w,N]
    ring
  refine ⟨fun j => ⟨_,squareRootEdgeQuantile_mem m j,hv j⟩,?_⟩
  intro a b hab
  rw [measureReal_def,squareRootEdgeMeasure_Icc hab,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (squareRootEdgeSurvival_antitone hab))]
  exact displacedProfile_closed_interval_uniform_error (mul_nonneg (by norm_num) hδ) hv hab

end

end AggarwalHuang
