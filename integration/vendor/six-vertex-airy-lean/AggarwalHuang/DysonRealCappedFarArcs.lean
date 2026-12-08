import AggarwalHuang.DysonNativeArcConcatenation
import AggarwalHuang.DysonAffineVerticalArc

/-! # Genuine radial far arms closed by vertical caps on the real axis -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem exists_right_real_capped_far_arc
    (G : VerticalGraph) {B : ℝ} (hBound : ∀ y,|(G.path y).re| ≤ B)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S))
    (hUpper : ∀ r,0 < (S r).im) (rCut T : ℝ) (hOrder : rCut ≤ T)
    (hFar : B < (S T).re)
    (hSide : ∀ r,rCut ≤ r → (G.path (S r).im).re < (S r).re) :
    ∃ γ : DysonContourArc rCut (T+1),
      γ.path rCut=S rCut ∧ γ.path (T+1)=((S T).re:ℂ) ∧
      (∀ q ∈ Icc rCut (T+1),0 ≤ (γ.path q).im ∧ (G.path (γ.path q).im).re < (γ.path q).re) ∧
      (∀ q ∈ Icc rCut T,γ.path q=S q) ∧
      (∀ q ∈ Icc T (T+1),γ.path q=
        verticalLinePoint (S T).re (affineIntervalParameter (S T).im 0 T (T+1) q)) := by
  have hT : T < T+1 := by linarith
  let L := c1DysonContourArc S hDiff hVel rCut T
  let R := affineVerticalDysonContourArc (S T).re (S T).im 0 T (T+1) hT
  have hJoin : L.path T=R.path T := by
    simp only [L,R,affineVerticalDysonContourArc_path,affineIntervalParameter_left]
    change S T=verticalLinePoint (S T).re (S T).im
    exact Complex.ext (by simp [verticalLinePoint]) (by simp [verticalLinePoint])
  have hRight : HasDerivWithinAt R.path (R.velocity T) (Ioi T) T :=
    (hasDerivAt_affineVerticalDysonContourArc (S T).re (S T).im 0 T (T+1) hT ⟨le_rfl,hT.le⟩).hasDerivWithinAt
  let γ := L.concatenate hOrder hT.le R hJoin hRight
  have hLeft (q : ℝ) (hq : q ≤ T) : γ.path q=S q := L.concatenate_path_left hOrder hT.le R hJoin hRight hq
  have hCap (q : ℝ) (hq : T ≤ q) : γ.path q=
      verticalLinePoint (S T).re (affineIntervalParameter (S T).im 0 T (T+1) q) :=
    L.concatenate_path_right hOrder hT.le R hJoin hRight hq
  refine ⟨γ,hLeft rCut hOrder,?_,?_,fun q hq => hLeft q hq.2,fun q hq => hCap q hq.1⟩
  · rw [hCap (T+1) hT.le,affineIntervalParameter_right _ _ _ _ hT.ne]
    simp [verticalLinePoint]
  · intro q hq
    by_cases hqT : q ≤ T
    · rw [hLeft q hqT]
      exact ⟨(hUpper q).le,hSide q hq.1⟩
    · rw [hCap q (le_of_not_ge hqT)]
      have hRange := affineIntervalParameter_mapsTo_uIcc (a:=(S T).im) (b:=0) hT ⟨le_of_not_ge hqT,hq.2⟩
      rw [uIcc_of_ge (hUpper T).le] at hRange
      constructor
      · simpa only [verticalLinePoint,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
          Complex.I_re,Complex.I_im,Complex.ofReal_re,mul_one,mul_zero,zero_add,add_zero] using hRange.1
      · have hB := (abs_le.mp (hBound (affineIntervalParameter (S T).im 0 T (T+1) q))).2
        simpa only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
          Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,Complex.add_im,
          Complex.mul_im,mul_one,zero_add] using hB.trans_lt hFar

theorem exists_left_real_capped_far_arc
    (G : VerticalGraph) {B : ℝ} (hBound : ∀ y,|(G.path y).re| ≤ B)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S))
    (hUpper : ∀ r,0 < (S r).im) (rCut T : ℝ) (hOrder : rCut ≤ T)
    (hFar : (S (-T)).re < -B)
    (hSide : ∀ r,r ≤ -rCut → (S r).re < (G.path (S r).im).re) :
    ∃ γ : DysonContourArc (-T-1) (-rCut),
      γ.path (-T-1)=((S (-T)).re:ℂ) ∧ γ.path (-rCut)=S (-rCut) ∧
      (∀ q ∈ Icc (-T-1) (-rCut),0 ≤ (γ.path q).im ∧ (γ.path q).re < (G.path (γ.path q).im).re) ∧
      (∀ q ∈ Icc (-T-1) (-T),γ.path q=
        verticalLinePoint (S (-T)).re (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q)) ∧
      (∀ q ∈ Icc (-T) (-rCut),γ.path q=S q) := by
  have hT : -T-1 < -T := by linarith
  have hOrd : -T ≤ -rCut := neg_le_neg hOrder
  let L := affineVerticalDysonContourArc (S (-T)).re 0 (S (-T)).im (-T-1) (-T) hT
  let R := c1DysonContourArc S hDiff hVel (-T) (-rCut)
  have hJoin : L.path (-T)=R.path (-T) := by
    simp only [L,R,affineVerticalDysonContourArc_path,affineIntervalParameter_right _ _ _ _ hT.ne]
    change verticalLinePoint (S (-T)).re (S (-T)).im=S (-T)
    exact Complex.ext (by simp [verticalLinePoint]) (by simp [verticalLinePoint])
  have hRight : HasDerivWithinAt R.path (R.velocity (-T)) (Ioi (-T)) (-T) :=
    (hDiff (-T)).hasDerivAt.hasDerivWithinAt
  let γ := L.concatenate hT.le hOrd R hJoin hRight
  have hCap (q : ℝ) (hq : q ≤ -T) : γ.path q=
      verticalLinePoint (S (-T)).re (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q) :=
    L.concatenate_path_left hT.le hOrd R hJoin hRight hq
  have hRightPath (q : ℝ) (hq : -T ≤ q) : γ.path q=S q :=
    L.concatenate_path_right hT.le hOrd R hJoin hRight hq
  refine ⟨γ,?_,hRightPath (-rCut) hOrd,?_,fun q hq => hCap q hq.2,fun q hq => hRightPath q hq.1⟩
  · rw [hCap (-T-1) hT.le,affineIntervalParameter_left]
    simp [verticalLinePoint]
  · intro q hq
    by_cases hqT : q ≤ -T
    · rw [hCap q hqT]
      have hRange := affineIntervalParameter_mapsTo_uIcc (a:=0) (b:=(S (-T)).im) hT ⟨hq.1,hqT⟩
      rw [uIcc_of_le (hUpper (-T)).le] at hRange
      constructor
      · simpa only [verticalLinePoint,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
          Complex.I_re,Complex.I_im,Complex.ofReal_re,mul_one,mul_zero,zero_add,add_zero] using hRange.1
      · have hB := (abs_le.mp (hBound (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q))).1
        simpa only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
          Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,Complex.add_im,
          Complex.mul_im,mul_one,zero_add] using hFar.trans_le hB
    · rw [hRightPath q (le_of_not_ge hqT)]
      exact ⟨(hUpper q).le,hSide q hq.2⟩

theorem right_real_capped_far_arc_strict_side_of_pieces
    (G : VerticalGraph) {B : ℝ} (hBound : ∀ y,|(G.path y).re| ≤ B)
    (S : ℝ → ℂ) (rCut T : ℝ) (γ : DysonContourArc rCut (T+1))
    (hFar : B < (S T).re)
    (hSide : ∀ r,rCut ≤ r → (G.path (S r).im).re < (S r).re)
    (hRadial : ∀ q ∈ Icc rCut T,γ.path q=S q)
    (hCap : ∀ q ∈ Icc T (T+1),γ.path q=
      verticalLinePoint (S T).re (affineIntervalParameter (S T).im 0 T (T+1) q)) :
    ∀ q ∈ Icc rCut (T+1),(G.path (γ.path q).im).re < (γ.path q).re := by
  intro q hq
  by_cases hqT : q ≤ T
  · rw [hRadial q ⟨hq.1,hqT⟩]
    exact hSide q hq.1
  · rw [hCap q ⟨le_of_not_ge hqT,hq.2⟩]
    have hB := (abs_le.mp (hBound (affineIntervalParameter (S T).im 0 T (T+1) q))).2
    simpa only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,Complex.add_im,
      Complex.mul_im,mul_one,zero_add] using hB.trans_lt hFar

theorem left_real_capped_far_arc_strict_side_of_pieces
    (G : VerticalGraph) {B : ℝ} (hBound : ∀ y,|(G.path y).re| ≤ B)
    (S : ℝ → ℂ) (rCut T : ℝ) (γ : DysonContourArc (-T-1) (-rCut))
    (hFar : (S (-T)).re < -B)
    (hSide : ∀ r,r ≤ -rCut → (S r).re < (G.path (S r).im).re)
    (hCap : ∀ q ∈ Icc (-T-1) (-T),γ.path q=
      verticalLinePoint (S (-T)).re (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q))
    (hRadial : ∀ q ∈ Icc (-T) (-rCut),γ.path q=S q) :
    ∀ q ∈ Icc (-T-1) (-rCut),(γ.path q).re < (G.path (γ.path q).im).re := by
  intro q hq
  by_cases hqT : q ≤ -T
  · rw [hCap q ⟨hq.1,hqT⟩]
    have hB := (abs_le.mp (hBound (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q))).1
    simpa only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,Complex.add_im,
      Complex.mul_im,mul_one,zero_add] using hFar.trans_le hB
  · rw [hRadial q ⟨le_of_not_ge hqT,hq.2⟩]
    exact hSide q hq.2

end
end AggarwalHuang
