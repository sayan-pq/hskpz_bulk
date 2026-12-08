import AggarwalHuang.DysonCappedFarRectangleBounds

/-! # A genuine full native arc with the retained capped far arms as its outer blocks -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

private def nativeArcResetStartVelocity {a b : ℝ} (γ : DysonContourArc a b) (v : ℂ) : DysonContourArc a b where
  path := γ.path
  velocity := fun q => if q=a then v else γ.velocity q
  continuousOn_path := γ.continuousOn_path
  hasDerivWithinAt_path := fun q hq => by
    rw [if_neg hq.1.ne']
    exact γ.hasDerivWithinAt_path q hq
  intervalIntegrable_velocity := γ.intervalIntegrable_velocity.congr_ae (by
    have h : ∀ᵐ q : ℝ ∂volume,q ≠ a := by
      simpa only [Set.mem_singleton_iff] using (Set.countable_singleton a).ae_notMem (volume : Measure ℝ)
    filter_upwards [ae_restrict_of_ae h] with q hq
    exact (if_neg hq).symm)

theorem DysonRealCappedFarArcPair.exists_full_native_arc
    (S : ℝ → ℂ) (GA GB : VerticalGraph) {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T)
    (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S)) (hr : 0 ≤ r) (hT : r < T) :
    ∃ U : DysonContourArc (-T-1) (T+1),
      EqOn C.leftArc.path U.path (Icc (-T-1) (-r)) ∧
      EqOn S U.path (Icc (-r) r) ∧
      EqOn C.rightArc.path U.path (Icc r (T+1)) ∧
      U.path (-T-1)=((S (-T)).re:ℂ) ∧ U.path (T+1)=((S T).re:ℂ) ∧
      (∀ q ∈ Icc (-T-1) (-T),U.path q=
        verticalLinePoint (S (-T)).re (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q)) ∧
      (∀ q ∈ Icc (-T) T,U.path q=S q) ∧
      (∀ q ∈ Icc T (T+1),U.path q=
        verticalLinePoint (S T).re (affineIntervalParameter (S T).im 0 T (T+1) q)) := by
  have hL : -T-1 ≤ -r := by linarith only [hT]
  have hMid : -r ≤ r := by linarith only [hr]
  have hR : r ≤ T+1 := by linarith only [hT]
  let M := c1DysonContourArc S hDiff hVel (-r) r
  have hJoinL : C.leftArc.path (-r)=M.path (-r) := C.left_end
  have hMStart : HasDerivWithinAt M.path (M.velocity (-r)) (Ioi (-r)) (-r) :=
    (hDiff (-r)).hasDerivAt.hasDerivWithinAt
  let J := C.leftArc.concatenate hL hMid M hJoinL hMStart
  have hNear : ∀ᶠ q in 𝓝 r,q < T := Iio_mem_nhds hT
  have hNearWithin : ∀ᶠ q in 𝓝[>] r,q < T := hNear.filter_mono nhdsWithin_le_nhds
  have hRightEq : C.rightArc.path =ᶠ[𝓝[>] r] S := by
    filter_upwards [self_mem_nhdsWithin,hNearWithin] with q hq hqT
    exact C.right_radial q ⟨hq.le,hqT.le⟩
  have hRightD : HasDerivWithinAt C.rightArc.path (deriv S r) (Ioi r) r :=
    (hDiff r).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq hRightEq C.right_start
  let R := nativeArcResetStartVelocity C.rightArc (deriv S r)
  have hRStart : HasDerivWithinAt R.path (R.velocity r) (Ioi r) r := by
    simpa only [R,nativeArcResetStartVelocity,if_pos rfl,ite_true] using hRightD
  have hJoinR : J.path r=R.path r := by
    rw [show J.path r=M.path r from C.leftArc.concatenate_path_right hL hMid M hJoinL hMStart hMid]
    exact C.right_start.symm
  let U := J.concatenate (hL.trans hMid) hR R hJoinR hRStart
  have hLeft : EqOn C.leftArc.path U.path (Icc (-T-1) (-r)) := by
    intro q hq
    rw [show U.path q=J.path q from J.concatenate_path_left (hL.trans hMid) hR R hJoinR hRStart (hq.2.trans hMid)]
    exact (C.leftArc.concatenate_path_left hL hMid M hJoinL hMStart hq.2).symm
  have hMiddle : EqOn S U.path (Icc (-r) r) := by
    intro q hq
    rw [show U.path q=J.path q from J.concatenate_path_left (hL.trans hMid) hR R hJoinR hRStart hq.2]
    exact (C.leftArc.concatenate_path_right hL hMid M hJoinL hMStart hq.1).symm
  have hRight : EqOn C.rightArc.path U.path (Icc r (T+1)) := by
    intro q hq
    exact (J.concatenate_path_right (hL.trans hMid) hR R hJoinR hRStart hq.1).symm
  refine ⟨U,hLeft,hMiddle,hRight,?_,?_,?_,?_,?_⟩
  · rw [←hLeft ⟨le_rfl,hL⟩]
    exact C.left_start
  · rw [←hRight ⟨hR,le_rfl⟩]
    exact C.right_end
  · intro q hq
    rw [←hLeft ⟨hq.1,hq.2.trans (neg_le_neg hT.le)⟩]
    exact C.left_cap q hq
  · intro q hq
    by_cases hqL : q ≤ -r
    · rw [←hLeft ⟨by linarith only [hq.1],hqL⟩]
      exact C.left_radial q ⟨hq.1,hqL⟩
    by_cases hqR : q ≤ r
    · exact (hMiddle ⟨le_of_not_ge hqL,hqR⟩).symm
    · rw [←hRight ⟨le_of_not_ge hqR,by linarith only [hq.2]⟩]
      exact C.right_radial q ⟨le_of_not_ge hqR,hq.2⟩
  · intro q hq
    rw [←hRight ⟨hT.le.trans hq.1,hq.2⟩]
    exact C.right_cap q hq

end
end AggarwalHuang
