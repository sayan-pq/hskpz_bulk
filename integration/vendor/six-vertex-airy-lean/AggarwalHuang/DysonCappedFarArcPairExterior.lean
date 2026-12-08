import AggarwalHuang.DysonCappedFarRectangleBounds

/-! # Actual capped far arcs inherit compact real bounds and avoid the real source nodes -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 800000

theorem DysonRealCappedFarArcPair.real_bound {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T B : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (hr : 0 < r)
    (hS : ∀ q ∈ Icc (-T) T,|(S q).re| ≤ B) :
    (∀ q ∈ Icc (-T-1) (-r),|(C.leftArc.path q).re| ≤ B) ∧
      (∀ q ∈ Icc r (T+1),|(C.rightArc.path q).re| ≤ B) := by
  have hT : 0 < T := hr.trans_le C.order
  constructor
  · intro q hq
    by_cases hqT : q ≤ -T
    · rw [C.left_cap q ⟨hq.1,hqT⟩,verticalLinePoint_re]
      exact hS (-T) ⟨le_rfl,by linarith only [hT]⟩
    · rw [C.left_radial q ⟨le_of_not_ge hqT,hq.2⟩]
      exact hS q ⟨le_of_not_ge hqT,by linarith only [hq.2,hr,hT]⟩
  · intro q hq
    by_cases hqT : q ≤ T
    · rw [C.right_radial q ⟨hq.1,hqT⟩]
      exact hS q ⟨by linarith only [hq.1,hr,hT],hqT⟩
    · rw [C.right_cap q ⟨le_of_not_ge hqT,hq.2⟩,verticalLinePoint_re]
      exact hS T ⟨by linarith only [hT],le_rfl⟩

theorem DysonRealCappedFarArcPair.avoid_real_source {n : ℕ} (x : Fin n → ℝ)
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T A : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (hUpper : ∀ q,0 < (S q).im)
    (hSource : ∀ i,|x i| ≤ A)
    (hLeft : A < |(S (-T)).re|) (hRight : A < |(S T).re|) :
    (∀ q ∈ Icc (-T-1) (-r),∀ i,C.leftArc.path q ≠ (x i:ℂ)) ∧
      (∀ q ∈ Icc r (T+1),∀ i,C.rightArc.path q ≠ (x i:ℂ)) := by
  constructor
  · intro q hq i he
    by_cases hqT : q ≤ -T
    · have hRe := congrArg Complex.re he
      rw [C.left_cap q ⟨hq.1,hqT⟩,verticalLinePoint_re,Complex.ofReal_re] at hRe
      have h := hSource i
      rw [←hRe] at h
      exact (not_le_of_gt hLeft) h
    · have hIm := congrArg Complex.im he
      rw [C.left_radial q ⟨le_of_not_ge hqT,hq.2⟩,Complex.ofReal_im] at hIm
      exact (ne_of_gt (hUpper q)) hIm
  · intro q hq i he
    by_cases hqT : q ≤ T
    · have hIm := congrArg Complex.im he
      rw [C.right_radial q ⟨hq.1,hqT⟩,Complex.ofReal_im] at hIm
      exact (ne_of_gt (hUpper q)) hIm
    · have hRe := congrArg Complex.re he
      rw [C.right_cap q ⟨le_of_not_ge hqT,hq.2⟩,verticalLinePoint_re,Complex.ofReal_re] at hRe
      have h := hSource i
      rw [←hRe] at h
      exact (not_le_of_gt hRight) h

end
end AggarwalHuang
