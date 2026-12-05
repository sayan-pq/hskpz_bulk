module

public import HalfSpaceKPZ.Polymer.BrownianMelonTerminalReflection
public import HalfSpaceKPZ.Polymer.BrownianMelonDeletionTail
public import HalfSpaceKPZ.Polymer.PolymerPhaseProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Diameter control in the actual Airy edge time chart -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The standard Airy edge chart on the original Brownian driver array. -/
@[expose] def standardAiryEdgeBrownianMelonPaths (n : ℕ) :=
  let N : ℝ := (n:ℝ)+1
  brownianMelonRescaledPaths n N (2*N^(2/3:ℝ)) (N^(-(1/3):ℝ)) (-2*N^(1/3:ℝ)) (-2*N^(2/3:ℝ))

theorem measurable_standardAiryEdgeBrownianMelonPaths (n : ℕ) :
    Measurable (standardAiryEdgeBrownianMelonPaths n) := measurable_brownianMelonRescaledPaths ..

theorem eventually_standardBrownianEdgeTime_pos (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < standardBrownianEdgeTime n x := by
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)^(-(1/3):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp hN
  have h := (hL.const_mul (2*x)).eventually_const_lt (show (-1:ℝ) < (2*x)*0 by norm_num)
  filter_upwards [h] with n hn
  let N : ℝ := (n:ℝ)+1
  have hN' : 0 < N := by dsimp [N]; positivity
  have hh : N*N^(-(1/3):ℝ) = N^(2/3:ℝ) := calc
    _ = N^(1:ℝ)*N^(-(1/3):ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hN']; congr 1; ring
  change (0:ℝ) < N+2*N^(2/3:ℝ)*x
  rw [← hh]
  have hu : 0 < 1+2*x*N^(-(1/3):ℝ) := by
    change (-1:ℝ) < 2*x*N^(-(1/3):ℝ) at hn
    linarith only [hn]
  nlinarith only [mul_pos hN' hu]

/-- A native top coordinate divided by its width tends to the deterministic
value two at every fixed time in the Airy edge chart. -/
theorem tendstoInMeasure_brownianMelonDriver_top_div_width (x : ℝ) :
    TendstoInMeasure brownianMelonDriverLaw (fun (n : ℕ) w ↦
      lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 n 0 0 (standardBrownianEdgeTime n x) /
        ((n:ℝ)+1)) atTop (fun _ ↦ 2) := by
  let V (f : ℕ → C(ℝ,ℝ)) := f 0 x
  let N (n : ℕ) := (n:ℝ)+1
  let X (n : ℕ) (w : ℕ → C(ℝ≥0,ℝ)) := V (standardAiryEdgeBrownianMelonPaths n w)
  let Z (n : ℕ) (w : ℕ → C(ℝ≥0,ℝ)) :=
    lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 n 0 0 (standardBrownianEdgeTime n x)
  have cV : Continuous V := (continuous_eval_const x).comp (continuous_apply 0)
  let ν := parabolicAiryRankedPathLaw
  have hX : TendstoInDistribution X atTop V (fun _ ↦ brownianMelonDriverLaw) ν := by
    refine ⟨fun n ↦ (cV.measurable.comp (measurable_standardAiryEdgeBrownianMelonPaths n)).aemeasurable,
      cV.measurable.aemeasurable,?_⟩
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      tendsto_standardAiryEdgeBrownianMelonLaw cV
    have hEq (n : ℕ) :
        (brownianMelonDriverLaw.map (X n)).toProbabilityMeasure = (standardAiryEdgeBrownianMelonLaw n).map V := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change (brownianMelonDriverLaw.map (X n)).toProbabilityMeasure.toMeasure =
        (brownianMelonDriverLaw.map (standardAiryEdgeBrownianMelonPaths n)).map V
      rw [Measure.coe_toProbabilityMeasure,
        Measure.map_map cV.measurable (measurable_standardAiryEdgeBrownianMelonPaths n)]
      rfl
    simpa only [hEq,Measure.toProbabilityMeasure_map,ν] using h
  have hN : Tendsto N atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun n ↦ (N n)^(-(2/3):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp hN
  have hB : Tendsto (fun n ↦ 2*(N n)^(-(1/3):ℝ)*x+2) atTop (𝓝 2) := by
    simpa only [mul_zero,zero_mul,zero_add,Function.comp_apply] using
      ((((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp hN).const_mul 2).mul_const x).add_const 2
  have hLaw := tendstoInDistribution_affine_deterministic hX hA hB
  have hEq (n : ℕ) (w : ℕ → C(ℝ≥0,ℝ)) :
      X n w*(N n)^(-(2/3):ℝ)+(2*(N n)^(-(1/3):ℝ)*x+2) = Z n w/N n := by
    let u := N n
    have hu : 0 < u := by dsimp [u,N]; positivity
    have C (a b : ℝ) : u^a*u^b = u^(a+b) := (Real.rpow_add hu a b).symm
    have C₁ : u^(-(1/3):ℝ)*u^(-(2/3):ℝ) = u⁻¹ := by
      rw [C,show -(1/3:ℝ)+(-(2/3)) = -1 by norm_num,Real.rpow_neg_one]
    have C₂ : u^(1/3:ℝ)*u^(-(2/3):ℝ) = u^(-(1/3):ℝ) := by
      rw [C]
      congr 1
      ring
    have C₃ : u^(2/3:ℝ)*u^(-(2/3):ℝ) = 1 := by
      rw [C,add_neg_cancel,Real.rpow_zero]
    change ((u^(-(1/3):ℝ))*Z n w+(-2*u^(1/3:ℝ))*x+(-2*u^(2/3:ℝ)))*
      u^(-(2/3):ℝ)+(2*u^(-(1/3):ℝ)*x+2) = Z n w/u
    rw [show ((u^(-(1/3):ℝ))*Z n w+(-2*u^(1/3:ℝ))*x+(-2*u^(2/3:ℝ)))*
        u^(-(2/3):ℝ) = (u^(-(1/3):ℝ)*u^(-(2/3):ℝ))*Z n w+
        (-2)*(u^(1/3:ℝ)*u^(-(2/3):ℝ))*x+(-2)*(u^(2/3:ℝ)*u^(-(2/3):ℝ)) by ring,
      C₁,C₂,C₃,div_eq_mul_inv]
    ring
  simp_rw [hEq,mul_zero,zero_add] at hLaw
  exact tendstoInMeasure_of_tendstoInDistribution_real_const hLaw

/-- The full terminal row fits in a linear width cap with probability
tending to one at any fixed Airy edge time. -/
theorem tendsto_measure_brownianMelonDriverTerminalDiameter_gt (x : ℝ) :
    Tendsto (fun d : ℕ ↦ brownianMelonDriverLaw {w | 6*((d:ℝ)+2) <
      brownianMelonDriverTerminalDiameter d (standardBrownianEdgeTime (d+1) x).toNNReal w})
      atTop (𝓝 0) := by
  let H (d : ℕ) := standardBrownianEdgeTime (d+1) x
  let N (d : ℕ) := (d:ℝ)+2
  let X (d : ℕ) (w : ℕ → C(ℝ≥0,ℝ)) :=
    lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 (d+1) 0 0 (H d)
  let Y (d : ℕ) (w : ℕ → C(ℝ≥0,ℝ)) :=
    -lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 (d+1) 0 (d+1) (H d)
  have hShift : Tendsto (fun d : ℕ ↦ d+1) atTop atTop := tendsto_add_atTop_nat 1
  have hH : ∀ᶠ d in atTop, 0 < H d := hShift.eventually (eventually_standardBrownianEdgeTime_pos x)
  have hNorm := (tendstoInMeasure_iff_norm.mp (tendstoInMeasure_brownianMelonDriver_top_div_width x))
    1 (by norm_num)
  have hTail : Tendsto (fun d ↦ brownianMelonDriverLaw {w | 3*N d < X d w}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hNorm.comp hShift)
      (fun _ ↦ zero_le) ?_
    intro d
    apply measure_mono
    intro w hw
    have hN : 0 < N d := by dsimp [N]; positivity
    have h := (lt_div_iff₀ hN).mpr (show 3*N d < X d w from hw)
    change 1 ≤ ‖X d w/(((d+1:ℕ):ℝ)+1)-2‖
    norm_num only [Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
    exact (by linarith only [h] : 1 ≤ X d w/N d-2).trans (le_abs_self _)
  have hBoth := hTail.add hTail
  rw [zero_add] at hBoth
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBoth
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hH] with d hd
  have hTime := Real.coe_toNNReal (H d) hd.le
  have hTop : Measurable (X d) := ((((continuous_eval_const (H d)).comp (continuous_apply 0)).comp
    (continuous_lineEnsembleTropicalMelon 0 0 (d+1))).measurable).comp measurable_brownianMelonDriverLines
  have hBottom : Measurable (Y d) := (((((continuous_eval_const (H d)).comp (continuous_apply (d+1))).comp
    (continuous_lineEnsembleTropicalMelon 0 0 (d+1))).measurable).comp measurable_brownianMelonDriverLines).neg
  have hReflect := map_brownianMelonDriverLaw_top_eq_neg_bottom (d+1) (Real.toNNReal_pos.mpr hd)
  rw [hTime] at hReflect
  have hTailEq : brownianMelonDriverLaw {w | 3*N d < X d w} =
      brownianMelonDriverLaw {w | 3*N d < Y d w} := by
    change brownianMelonDriverLaw (X d ⁻¹' Ioi (3*N d)) =
      brownianMelonDriverLaw (Y d ⁻¹' Ioi (3*N d))
    rw [← Measure.map_apply hTop (measurableSet_Ioi (a := 3*N d)),
      ← Measure.map_apply hBottom (measurableSet_Ioi (a := 3*N d))]
    rw [show brownianMelonDriverLaw.map (X d) = brownianMelonDriverLaw.map (Y d) from hReflect]
  have hDiam (w : ℕ → C(ℝ≥0,ℝ)) :
      brownianMelonDriverTerminalDiameter d (H d).toNNReal w = X d w+Y d w := by
    unfold brownianMelonDriverTerminalDiameter tropicalBrownianVisibleTerminalRow
    simp only [brownianMelonDriverCompactVisible,ContinuousMap.coe_mk,Fin.rev_last,Fin.val_zero,
      Fin.rev_zero,Fin.val_last,hTime]
    rfl
  refine (measure_mono (t := {w | 3*N d < X d w} ∪ {w | 3*N d < Y d w}) ?_).trans ?_
  · intro w hw
    change 6*N d < brownianMelonDriverTerminalDiameter d (H d).toNNReal w at hw
    rw [hDiam] at hw
    by_contra hn
    have hne : ¬ 3*N d < X d w ∧ ¬ 3*N d < Y d w := not_or.mp hn
    linarith only [hw,le_of_not_gt hne.1,le_of_not_gt hne.2]
  · exact (measure_union_le _ _).trans (add_le_add le_rfl hTailEq.ge)

end HalfSpaceKPZ.Polymer
