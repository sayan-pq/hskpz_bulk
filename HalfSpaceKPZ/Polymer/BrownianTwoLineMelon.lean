module

public import HalfSpaceKPZ.Polymer.LineEnsembleTropicalMelon
public import HalfSpaceKPZ.Polymer.BrownianPitmanCenterGap
public import HalfSpaceKPZ.Polymer.BrownianPitmanIntertwining

/-! # The actual two-line Brownian tropical melon -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private def extendNonnegativePath (p : C(ℝ≥0,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun x ↦ p x.toNNReal,p.continuous.comp continuous_real_toNNReal⟩

private def twoLineMelonInput (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) (n : ℕ) : C(ℝ,ℝ) :=
  extendNonnegativePath (if n = 0 then p.1 else p.2)

/-- The ordered pair obtained from the actual tropical melon at rank two,
written in ascending rather than top-first order. -/
def brownianTwoLineMelonConfig (T : ℝ≥0) (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) : Fin 2 → ℝ :=
  ![lineEnsembleTropicalMelon (twoLineMelonInput p) 0 1 0 1 T,
    lineEnsembleTropicalMelon (twoLineMelonInput p) 0 1 0 0 T]

private theorem twoLineMelonInput_diff_maximum (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) (T : ℝ≥0) :
    pitmanRunningMaximum (twoLineMelonInput p 1-twoLineMelonInput p 0) 0 (T:ℝ) =
      √2*brownianRunningMaximum T (normalizedBrownianDifference p) := by
  let d := twoLineMelonInput p 1-twoLineMelonInput p 0
  let g := normalizedBrownianDifference p
  have hs : (0:ℝ) < √2 := sqrt_pos.mpr (by norm_num)
  have he (x : ℝ) : d x = √2*g x.toNNReal := by
    simp only [d,twoLineMelonInput,one_ne_zero,ite_false,ite_true,extendNonnegativePath,ContinuousMap.coe_mk,
      sub_apply,g,normalizedBrownianDifference,smul_apply,smul_eq_mul]
    rw [← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  change pitmanRunningMaximum d 0 (T:ℝ) = √2*brownianRunningMaximum T g
  apply le_antisymm
  · obtain ⟨x,hx,h⟩ := (exists_pitmanRunningMaximum_eq d (NNReal.coe_nonneg T)).1
    rw [← h,he]
    apply mul_le_mul_of_nonneg_left _ hs.le
    apply (brownianRunningMaximum_le_iff T g _).mp le_rfl
    exact_mod_cast (show (x.toNNReal:ℝ) ≤ (T:ℝ) by rw [Real.coe_toNNReal _ hx.1]; exact hx.2)
  · have hbound : brownianRunningMaximum T g ≤ pitmanRunningMaximum d 0 (T:ℝ)/√2 := by
      apply (brownianRunningMaximum_le_iff T g _).2
      intro x hx
      have h := (exists_pitmanRunningMaximum_eq d (NNReal.coe_nonneg T)).2 (x:ℝ)
        ⟨NNReal.coe_nonneg x,mod_cast hx⟩
      rw [he,Real.toNNReal_coe] at h
      rw [le_div_iff₀ hs,mul_comm]
      exact h
    rw [mul_comm]
    exact (le_div_iff₀ hs).mp hbound

/-- The two-line melon is the orthogonal inverse of its Brownian center
and normalized Pitman gap. -/
theorem brownianTwoLineMelonConfig_eq_center_gap (T : ℝ≥0) (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) :
    brownianTwoLineMelonConfig T p = brownianCenterGapConfig
      (normalizedBrownianCenter p T) (brownianPitmanGap T (normalizedBrownianDifference p)) := by
  let f := twoLineMelonInput p
  have hMelon : lineEnsembleTropicalMelon f 0 1 0 = lineEnsembleTropicalPitmanPair f 0 0 := by
    rfl
  have h0 : f 0 (T:ℝ) = p.1 T := by simp [f,twoLineMelonInput,extendNonnegativePath,Real.toNNReal_coe]
  have h1 : f 1 (T:ℝ) = p.2 T := by simp [f,twoLineMelonInput,extendNonnegativePath,Real.toNNReal_coe]
  have hs : (0:ℝ) < √2 := sqrt_pos.mpr (by norm_num)
  have hs2 : (√(2:ℝ))^2 = 2 := sq_sqrt (by norm_num)
  change ![lineEnsembleTropicalMelon f 0 1 0 1 T,lineEnsembleTropicalMelon f 0 1 0 0 T] = _
  rw [hMelon]
  have hm : pitmanRunningMaximum (f 1-f 0) 0 (T:ℝ) =
      √2*brownianRunningMaximum T (normalizedBrownianDifference p) :=
    twoLineMelonInput_diff_maximum p T
  apply funext
  refine Fin.forall_fin_two.2 ⟨?_,?_⟩
  all_goals
    unfold brownianCenterGapConfig
    first | rw [Matrix.cons_val_zero,Matrix.cons_val_zero] | rw [Matrix.cons_val_one,Matrix.cons_val_one]
    simp only [lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,Nat.zero_add,one_ne_zero,
      ite_false,ite_true,h0,h1,hm,
      brownianPitmanGap,normalizedBrownianCenter,smul_apply,add_apply,smul_eq_mul]
    rw [show normalizedBrownianDifference p T = (√2)⁻¹*(p.2 T-p.1 T) by rfl]
    field_simp [hs.ne']
    rw [hs2]
    ring_nf

end HalfSpaceKPZ.Polymer
