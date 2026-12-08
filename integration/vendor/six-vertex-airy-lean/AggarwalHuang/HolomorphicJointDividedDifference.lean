import AggarwalHuang.DysonArcHolomorphicDividedDifference
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Joint continuity of the actual holomorphic divided difference -/
namespace AggarwalHuang
open Complex Set Filter
noncomputable section
set_option maxHeartbeats 1800000

theorem continuousAt_joint_dslope_of_analyticAt {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hDeriv : ContinuousAt (deriv f) a) :
    ContinuousAt (fun p : ℂ × ℂ => dslope f p.1 p.2) (a,a) := by
  have hSL : (fun p : ℂ × ℂ => f p.1-f p.2-(p.1-p.2)*deriv f a)
      =o[nhds (a,a)] (fun p : ℂ × ℂ => p.1-p.2) := by
    simpa only [fderiv_eq_smul_deriv,smul_eq_mul] using hf.hasStrictFDerivAt.isLittleO
  have hZero := hSL.tendsto_div_nhds_zero
  have hD : Tendsto (fun p : ℂ × ℂ => deriv f p.1) (nhds (a,a)) (nhds (deriv f a)) :=
    hDeriv.tendsto.comp continuous_fst.continuousAt.tendsto
  have hR : Tendsto (fun p : ℂ × ℂ =>
      (f p.1-f p.2-(p.1-p.2)*deriv f a)/(p.1-p.2)+deriv f a)
      (nhds (a,a)) (nhds (deriv f a)) := by simpa only [zero_add] using hZero.add_const (deriv f a)
  have hIf := Filter.Tendsto.if (p:=fun p : ℂ × ℂ => p.1=p.2)
    (hD.mono_left inf_le_left) (hR.mono_left inf_le_left)
  change Tendsto _ _ (nhds (dslope f a a))
  rw [dslope_same]
  apply hIf.congr'
  exact Eventually.of_forall fun p => by
    dsimp only
    by_cases hp : p.1=p.2
    · simp only [hp,if_true,dslope_same]
    · rw [if_neg hp,dslope_of_ne _ (Ne.symm hp),slope_def_field]
      field_simp [sub_ne_zero.mpr hp,sub_ne_zero.mpr (Ne.symm hp)]
      ring

theorem continuousOn_joint_dslope_of_differentiableOn {f : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) :
    ContinuousOn (fun p : ℂ × ℂ => dslope f p.1 p.2) (S ×ˢ S) := by
  intro p hp
  by_cases he : p.1=p.2
  · have hA : AnalyticAt ℂ f p.1 := hf.analyticAt (hS.mem_nhds hp.1)
    have hDC : ContinuousAt (deriv f) p.1 := (hf.deriv hS).continuousOn.continuousAt (hS.mem_nhds hp.1)
    have h := continuousAt_joint_dslope_of_analyticAt hA hDC
    have hPair : p=(p.1,p.1) := Prod.ext rfl he.symm
    rw [hPair]
    exact h.continuousWithinAt
  · have hC₁ : ContinuousAt (fun q : ℂ × ℂ => f q.1) p :=
      (hf.continuousOn.continuousAt (hS.mem_nhds hp.1)).comp continuous_fst.continuousAt
    have hC₂ : ContinuousAt (fun q : ℂ × ℂ => f q.2) p :=
      (hf.continuousOn.continuousAt (hS.mem_nhds hp.2)).comp continuous_snd.continuousAt
    have hQ : ContinuousAt (fun q : ℂ × ℂ => (f q.2-f q.1)/(q.2-q.1)) p :=
      (hC₂.sub hC₁).div (continuous_snd.continuousAt.sub continuous_fst.continuousAt)
        (sub_ne_zero.mpr (Ne.symm he))
    apply hQ.continuousWithinAt.congr_of_eventuallyEq
    · have hEv : ∀ᶠ q : ℂ × ℂ in nhds p,q.2 ≠ q.1 :=
        (isClosed_eq continuous_snd continuous_fst).isOpen_compl.mem_nhds (Ne.symm he)
      filter_upwards [hEv.filter_mono nhdsWithin_le_nhds] with q hq
      rw [dslope_of_ne _ hq,slope_def_field]
    · rw [dslope_of_ne _ (Ne.symm he),slope_def_field]

end
end AggarwalHuang
