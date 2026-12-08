import AggarwalHuang.HermiteEdgePaths
import AggarwalHuang.AffineMixture
import Mathlib.Analysis.Calculus.DSlope

/-!
# From a stationary Hermite edge to the physical bridge scale

The rescaled log-odds change of time and the rationalized parabolic
centering extend continuously to zero mesh size. Clipping the time
argument gives a globally defined path and is inactive on every fixed
window once the mesh is small.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Brownian Dyson LineEnsemble
open scoped Topology

noncomputable section

def physicalClip (h t : ℝ) : ℝ :=
  t / max 1 (2*|h*t|)

def physicalEdgeLogOdds (x : ℝ) : ℝ :=
  (Real.log (1+x) - Real.log (1-x))/2

def physicalEdgeTime (h t : ℝ) : ℝ :=
  physicalClip h t * dslope physicalEdgeLogOdds 0 (h*physicalClip h t)

def physicalEdgeWeight (h t : ℝ) : ℝ :=
  Real.sqrt (1-(h*physicalClip h t)^2)

def physicalEdgeDrift (h t : ℝ) : ℝ :=
  -2*(physicalClip h t)^2 / (1+physicalEdgeWeight h t)

theorem continuous_physicalClip : Continuous (fun z : ℝ × ℝ => physicalClip z.1 z.2) := by
  unfold physicalClip
  have hDen : Continuous (fun z : ℝ × ℝ => max 1 (2*|z.1*z.2|)) := by fun_prop
  apply continuous_snd.div hDen
  intro z
  exact (zero_lt_one.trans_le (le_max_left _ _)).ne'

theorem abs_mul_physicalClip_le (h t : ℝ) : |h*physicalClip h t| ≤ 1/2 := by
  have hd : 0 < max 1 (2*|h*t|) := zero_lt_one.trans_le (le_max_left _ _)
  unfold physicalClip
  rw [← mul_div_assoc,abs_div,abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  linarith only [le_max_right (1:ℝ) (2*|h*t|)]

theorem physicalClip_eq_self {h t : ℝ} (hht : |h*t| ≤ 1/2) :
    physicalClip h t = t := by
  rw [physicalClip,max_eq_left (by linarith only [hht]),div_one]

private theorem hasDerivAt_physicalEdgeLogOdds_zero : HasDerivAt physicalEdgeLogOdds 1 0 := by
  have hp : HasDerivAt (fun x : ℝ => 1+x) 1 0 := (hasDerivAt_id 0).const_add 1
  have hm : HasDerivAt (fun x : ℝ => 1-x) (-1) 0 := (hasDerivAt_id 0).const_sub 1
  have h := ((hp.log (by norm_num)).sub (hm.log (by norm_num))).div_const 2
  norm_num at h
  exact h

private theorem continuousOn_physicalEdgeLogOdds_dslope :
    ContinuousOn (dslope physicalEdgeLogOdds 0) (Icc (-1/2:ℝ) (1/2)) := by
  rw [continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))]
  refine ⟨fun x hx => ?_,hasDerivAt_physicalEdgeLogOdds_zero.differentiableAt⟩
  have hp : 1+x ≠ 0 := (show 0 < 1+x by linarith only [hx.1]).ne'
  have hm : 1-x ≠ 0 := (show 0 < 1-x by linarith only [hx.2]).ne'
  exact (((continuous_const.add continuous_id).continuousAt.log hp).sub
    ((continuous_const.sub continuous_id).continuousAt.log hm)).div_const 2 |>.continuousWithinAt

theorem continuous_physicalEdgeTime : Continuous (fun z : ℝ × ℝ => physicalEdgeTime z.1 z.2) := by
  unfold physicalEdgeTime
  apply continuous_physicalClip.mul
  exact continuousOn_physicalEdgeLogOdds_dslope.comp_continuous
    (continuous_fst.mul continuous_physicalClip) (fun z => by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (abs_mul_physicalClip_le z.1 z.2)
      exact ⟨by linarith only [h₁],h₂⟩)

theorem continuous_physicalEdgeWeight : Continuous (fun z : ℝ × ℝ => physicalEdgeWeight z.1 z.2) := by
  unfold physicalEdgeWeight
  exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_fst.mul continuous_physicalClip).pow 2))

theorem continuous_physicalEdgeDrift : Continuous (fun z : ℝ × ℝ => physicalEdgeDrift z.1 z.2) := by
  unfold physicalEdgeDrift
  exact (continuous_const.mul (continuous_physicalClip.pow 2)).div
    (continuous_const.add continuous_physicalEdgeWeight)
    (fun z => (show 0 < 1+physicalEdgeWeight z.1 z.2 from by unfold physicalEdgeWeight; positivity).ne')

theorem physicalEdgeTime_zero (t : ℝ) : physicalEdgeTime 0 t = t := by
  simp [physicalEdgeTime,physicalClip,dslope_same,hasDerivAt_physicalEdgeLogOdds_zero.deriv]

theorem physicalEdgeWeight_zero (t : ℝ) : physicalEdgeWeight 0 t = 1 := by simp [physicalEdgeWeight]

theorem physicalEdgeDrift_zero (t : ℝ) : physicalEdgeDrift 0 t = -t^2 := by
  rw [physicalEdgeDrift,physicalEdgeWeight_zero]
  simp [physicalClip]
  ring

def physicalBridgeTime (h t : ℝ) : UnitTime :=
  ⟨(1+h*physicalClip h t)/2, by
    have hx := abs_le.mp (abs_mul_physicalClip_le h t)
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩⟩

theorem physicalBridgeTime_interior (h t : ℝ) :
    (physicalBridgeTime h t : ℝ) ∈ Ioo (0:ℝ) 1 := by
  have hx := abs_le.mp (abs_mul_physicalClip_le h t)
  exact ⟨by change 0 < (1+h*physicalClip h t)/2; linarith only [hx.1],
    by change (1+h*physicalClip h t)/2 < 1; linarith only [hx.2]⟩

theorem physicalEdgeTime_mul (h t : ℝ) :
    physicalEdgeTime h t * h = bridgeStationaryTime (physicalBridgeTime h t) := by
  let x := h*physicalClip h t
  let u := physicalBridgeTime h t
  have hx := abs_le.mp (abs_mul_physicalClip_le h t)
  have hp : 0 < 1+x := by linarith only [hx.1]
  have hm : 0 < 1-x := by linarith only [hx.2]
  have hU : ((u:ℝ)/(1-(u:ℝ))) = (1+x)/(1-x) := by
    change ((1+x)/2)/(1-(1+x)/2) = _
    rw [show 1-(1+x)/2 = (1-x)/2 by ring,div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  have he : bridgeStationaryTime u = physicalEdgeLogOdds x := by
    unfold bridgeStationaryTime physicalEdgeLogOdds
    rw [hU,Real.log_div hp.ne' hm.ne']
  rw [he]
  unfold physicalEdgeTime
  change physicalClip h t * dslope physicalEdgeLogOdds 0 x * h = physicalEdgeLogOdds x
  rw [mul_right_comm,show physicalClip h t*h = x by exact mul_comm _ _]
  simpa only [smul_eq_mul,sub_zero,physicalEdgeLogOdds,add_zero,Real.log_one,sub_self,zero_div] using
    sub_smul_dslope physicalEdgeLogOdds 0 x

theorem physicalEdgeWeight_eq_stationaryScale (h t : ℝ) :
    physicalEdgeWeight h t = 2*bridgeStationaryScale (physicalBridgeTime h t) := by
  let x := h*physicalClip h t
  let u := physicalBridgeTime h t
  have hu := physicalBridgeTime_interior h t
  have hE : 1-x^2 = 4*((u:ℝ)*(1-(u:ℝ))) := by
    change 1-x^2 = 4*((1+x)/2*(1-(1+x)/2))
    ring
  unfold physicalEdgeWeight bridgeStationaryScale
  change Real.sqrt (1-x^2) = 2*Real.sqrt ((u:ℝ)*(1-(u:ℝ)))
  rw [hE,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]

set_option maxHeartbeats 1000000 in
private theorem continuous_physicalEdgeValue (j : ℕ) :
    Continuous (fun z : (ℝ × Ensemble) × ℝ =>
      (Real.sqrt 2)⁻¹ * (physicalEdgeWeight z.1.1 z.2 *
        z.1.2 j (physicalEdgeTime z.1.1 z.2) + physicalEdgeDrift z.1.1 z.2)) := by
  have hP : Continuous (fun z : (ℝ × Ensemble) × ℝ => (z.1.1,z.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hEnsemble : Continuous (fun z : (ℝ × Ensemble) × ℝ => z.1.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have hTime := continuous_physicalEdgeTime.comp hP
  have hEval := (continuous_eval :
      Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2)).comp (hEnsemble.prodMk hTime)
  have hWeight := continuous_physicalEdgeWeight.comp hP
  have hDrift := continuous_physicalEdgeDrift.comp hP
  have hFactor : Continuous (fun _ : (ℝ × Ensemble) × ℝ => (Real.sqrt 2)⁻¹) :=
    continuous_const
  exact hFactor.mul ((hWeight.mul hEval).add hDrift)

def physicalEdgeTransform (z : ℝ × Ensemble) : Ensemble := fun j => by
  let F (w : (ℝ × Ensemble) × ℝ) :=
    (Real.sqrt 2)⁻¹ * (physicalEdgeWeight w.1.1 w.2 * w.1.2 j (physicalEdgeTime w.1.1 w.2) +
      physicalEdgeDrift w.1.1 w.2)
  have hF : Continuous F := continuous_physicalEdgeValue j
  exact ⟨F ∘ fun t => (z,t), hF.comp (continuous_const.prodMk continuous_id)⟩

theorem continuous_physicalEdgeTransform : Continuous physicalEdgeTransform := by
  apply continuous_pi
  intro j
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_physicalEdgeValue j

theorem physicalEdgeTransform_zero (L : Ensemble) :
    physicalEdgeTransform (0,L) = scaledParabolicAiry L := by
  funext j
  ext t
  change (Real.sqrt 2)⁻¹ * (physicalEdgeWeight 0 t * L j (physicalEdgeTime 0 t) +
      physicalEdgeDrift 0 t) =
    (Real.sqrt 2)⁻¹ * (L j t - t^2) + 0*t + 0
  rw [physicalEdgeTime_zero,physicalEdgeWeight_zero,physicalEdgeDrift_zero]
  ring

end

end AggarwalHuang
