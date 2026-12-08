import AggarwalHuang.RightDerivativeLipschitz
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Measurable velocities from actual right derivatives

On an interval the selected right derivative is the pointwise limit of
measurable positive finite differences of the continuous clamped path.
Thus selection introduces no separate velocity-measurability premise.
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

noncomputable section

theorem exists_measurable_right_velocity {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hContinuous : ContinuousOn f (Icc a b)) (B : ℝ → ℝ)
    (hRight : ∀ q ∈ Ioo a b,∃ e : ℂ,HasDerivWithinAt f e (Ioi q) q ∧ ‖e‖ ≤ B q) :
    ∃ v : ℝ → ℂ,Measurable v ∧
      (∀ q ∈ Ioo a b,HasDerivWithinAt f (v q) (Ioi q) q ∧ ‖v q‖ ≤ B q) ∧
      ∀ q ∉ Ioo a b,v q=0 := by
  classical
  let v (q : ℝ) := if hq : q ∈ Ioo a b then (hRight q hq).choose else 0
  have hv (q : ℝ) (hq : q ∈ Ioo a b) : HasDerivWithinAt f (v q) (Ioi q) q ∧ ‖v q‖ ≤ B q := by
    dsimp only [v]
    rw [dif_pos hq]
    exact (hRight q hq).choose_spec
  have hvOut (q : ℝ) (hq : q ∉ Ioo a b) : v q=0 := by simp only [v,dif_neg hq]
  let fE (q : ℝ) := f (Set.projIcc a b hab q)
  have hFE : Continuous fE := (continuousOn_iff_continuous_restrict.mp hContinuous).comp continuous_projIcc
  have hFEeq (q : ℝ) (hq : q ∈ Icc a b) : fE q=f q := by
    dsimp only [fE]
    rw [Set.projIcc_of_mem hab hq]
  let δ (j : ℕ) := 1/((j:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδPos (j : ℕ) : 0 < δ j := by dsimp only [δ]; positivity
  let σ (j : ℕ) (q : ℝ) := if q ∈ Ioo a b then (δ j)⁻¹ • (fE (q+δ j)-fE q) else 0
  have hMeas (j : ℕ) : Measurable (σ j) := by
    apply Measurable.ite measurableSet_Ioo
    · exact (continuous_const.smul ((hFE.comp (continuous_id.add continuous_const)).sub hFE)).measurable
    · exact measurable_const
  have hLimit : Tendsto σ atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro q
    by_cases hq : q ∈ Ioo a b
    · have hOpenNear : ∀ᶠ r in 𝓝 q,r ∈ Ioo a b := isOpen_Ioo.mem_nhds hq
      have hNear : ∀ᶠ r in 𝓝[Ioi q] q,r ∈ Ioo a b :=
        hOpenNear.filter_mono nhdsWithin_le_nhds
      have hDerivative : HasDerivWithinAt fE (v q) (Ioi q) q := (hv q hq).1.congr_of_eventuallyEq
        (hNear.mono fun r hr => hFEeq r ⟨hr.1.le,hr.2.le⟩) (hFEeq q ⟨hq.1.le,hq.2.le⟩)
      have hSamples : Tendsto (fun j => q+δ j) atTop (𝓝[Ioi q] q) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨by simpa only [add_zero] using hδ.const_add q,Eventually.of_forall fun j => ?_⟩
        change q < q+δ j
        linarith only [hδPos j]
      have hSlope := ((hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).mp hDerivative).comp hSamples
      convert hSlope using 1
      funext j
      simp only [σ,if_pos hq,Function.comp_apply,slope_def_module,add_sub_cancel_left]
    · simpa only [σ,if_neg hq,hvOut q hq] using (tendsto_const_nhds (x:=(0:ℂ)))
  exact ⟨v,measurable_of_tendsto_metrizable hMeas hLimit,hv,hvOut⟩

end
end AggarwalHuang
