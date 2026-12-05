module

public import HalfSpaceKPZ.Polymer.AiryTopLineGapLimits
public import HalfSpaceKPZ.Polymer.NoncollidingOUPathMarkov
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A fixed positive lower probability at the Hermite maximum scale -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- At large rank the stationary Hermite maximum exceeds `√(n+1)`
with probability at least one half. -/
theorem eventually_noncollidingOUStationaryLaw_maximum_ge_sqrt_rank :
    ∀ᶠ n : ℕ in atTop,
      (1/2:ℝ≥0∞) ≤ noncollidingOUStationaryLaw (n+1)
        {x | √((n:ℝ)+1) ≤ configurationMaximum x} := by
  let t : Fin 1 → ℝ := fun _ ↦ 0
  have ht : StrictMono t := fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim
  obtain ⟨b,hb⟩ := (tendsto_airyFredholmFunction_atBot.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)).exists
  let B : Fin 1 → ℝ := fun _ ↦ b
  have hConv := tendsto_hermiteSoftEdgeMaximaLaw_real_Iic t ht B
  change Tendsto _ atTop (𝓝 (extendedAiryGapFunction (fun _ : Fin 1 ↦ 0) (fun _ ↦ b))) at hConv
  rw [extendedAiryGapFunction_one_eq_cdf,cdf_gueTracyWidomMeasure] at hConv
  have hB : ∀ᶠ n : ℕ in atTop, (hermiteSoftEdgeMaximaLaw n t ht).real (Iic B) < 1/2 :=
    hConv.eventually_lt_const (hb.trans (by norm_num))
  have hScale : Tendsto (fun n : ℕ ↦ √((n:ℝ)+1)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [hB,hScale.eventually_ge_atTop |b|] with n hn hBig
  let ν := noncollidingOUStationaryLaw (n+1)
  let f (x : Fin (n+1) → ℝ) : Fin 1 → ℝ := fun _ ↦
    (hermiteSoftEdgeSpatialMesh (n+1))⁻¹*(configurationMaximum x-2*√((n:ℝ)+1))
  have mf : Measurable f := Measurable.of_eval fun _ ↦
    ((measurable_configurationMaximum n).sub_const _).const_mul _
  have hMap : hermiteSoftEdgeMaximaLaw n t ht = ν.map f := by
    unfold hermiteSoftEdgeMaximaLaw noncollidingOUMaximaLaw
    let J (ω : ℕ → Fin (n+1) → ℝ) := ω 0
    have h : (fun (ω : ℕ → Fin (n+1) → ℝ) (i : Fin 1) ↦
        (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ * (configurationMaximum (ω i.val)-2*√((n+1:ℕ):ℝ))) =
        f ∘ J := by
      funext ω i
      rw [Subsingleton.elim i 0]
      simp only [f,J,Function.comp_apply,Nat.cast_add,Nat.cast_one]
      rfl
    rw [h,← Measure.map_map mf (measurable_pi_apply 0),noncollidingOUChain_map_eval]
  have hMesh : 0 < hermiteSoftEdgeSpatialMesh (n+1) := by unfold hermiteSoftEdgeSpatialMesh; positivity
  have hMesh₁ : hermiteSoftEdgeSpatialMesh (n+1) ≤ 1 := by
    unfold hermiteSoftEdgeSpatialMesh
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) (by norm_num)
  have hAbs : -|b| ≤ hermiteSoftEdgeSpatialMesh (n+1)*b := by
    calc
      _ ≤ -(hermiteSoftEdgeSpatialMesh (n+1)*|b|) :=
        neg_le_neg (mul_le_of_le_one_left (abs_nonneg b) hMesh₁)
      _ = hermiteSoftEdgeSpatialMesh (n+1)*(-|b|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (neg_abs_le b) hMesh.le
  have hBound : √((n:ℝ)+1) ≤ 2*√((n:ℝ)+1)+hermiteSoftEdgeSpatialMesh (n+1)*b := by
    linarith only [hBig,hAbs]
  let A := {x : Fin (n+1) → ℝ | √((n:ℝ)+1) ≤ configurationMaximum x}
  have mA : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_configurationMaximum n)
  have hSub : Aᶜ ⊆ f ⁻¹' Iic B := by
    intro x hx i
    change ¬ √((n:ℝ)+1) ≤ configurationMaximum x at hx
    change (hermiteSoftEdgeSpatialMesh (n+1))⁻¹*(configurationMaximum x-2*√((n:ℝ)+1)) ≤ b
    rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ hMesh]
    linarith only [(lt_of_not_ge hx).le,hBound]
  let _ : IsProbabilityMeasure (hermiteSoftEdgeMaximaLaw n t ht) := isProbabilityMeasure_hermiteSoftEdgeMaximaLaw n t ht
  have hAC : ν Aᶜ ≤ 1/2 := by
    refine (measure_mono hSub).trans ?_
    rw [← Measure.map_apply mf measurableSet_Iic,← hMap]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by simp)).mp (by
      change (hermiteSoftEdgeMaximaLaw n t ht).real (Iic B) ≤ ((1/2:ℝ≥0∞)).toReal
      norm_num
      exact hn.le)
  have hSum : ν A + ν Aᶜ = 1 := by
    rw [← measure_union (disjoint_compl_right) mA.compl,union_compl_self,measure_univ]
  have hAdd : (1/2:ℝ≥0∞)+1/2 ≤ ν A+1/2 := by
    calc
      _ = 1 := ENNReal.add_halves 1
      _ = ν A+ν Aᶜ := hSum.symm
      _ ≤ _ := add_le_add le_rfl hAC
  exact ENNReal.le_of_add_le_add_right (by norm_num : (1/2:ℝ≥0∞) ≠ ∞) hAdd

end HalfSpaceKPZ.Polymer
