import AggarwalHuang.DysonLeftGraphResidueKernels
import AggarwalHuang.DysonCommonCappedResidueWindow

/-! # Exact original GR masks on the same four finite capped arm rectangles -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_capped_graph_residue_cross_eq_masked_left_kernels {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ)
    {S₁ S₂ : ℝ → ℂ} (GA GB : VerticalGraph) {r₁ r₂ T P cL cR : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (hWindow : DysonCommonCappedResidueWindow x S₁ S₂ GA GB r₁ r₂ T P cL cR C₁ C₂)
    (hReflectB : ∀ y,GB.path (-y)=conj (GB.path y))
    (left₁ left₂ e₁ e₂ : Bool) (q r : ℝ)
    (hq : q ∈ Icc (if left₁ then -T-1 else r₂) (if left₁ then -r₂ else T+1))
    (hr : r ∈ Icc (if left₂ then -T-1 else r₁) (if left₂ then -r₁ else T+1)) :
    let z := dysonConjugateIf e₁ ((C₂.selectArc left₁).path q)
    let v := dysonConjugateIf e₂ ((C₁.selectArc left₂).path r)
    dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL z v=
      -(2*Real.pi*I:ℂ)*(t:ℂ)^2*
        ((if left₁ then dysonRationalGraphCrossKernel x t a GA z v else 0)+
          (if left₂ then dysonExponentialGraphCrossKernel x t a b GA v z else 0)) := by
  intro z v
  have hNodeReflection (w : ℂ) (e : Bool) (h : ∀ i,w ≠ (x i:ℂ)) :
      ∀ i,dysonConjugateIf e w ≠ (x i:ℂ) := by
    intro i
    cases e
    · simpa only [dysonConjugateIf,Bool.false_eq_true,if_false] using h i
    · intro hEq
      apply h i
      have hConj := congrArg (fun z : ℂ => conj z) hEq
      simpa only [dysonConjugateIf,if_true,Complex.conj_conj,Complex.conj_ofReal] using hConj
  have hz : ∀ i,z ≠ (x i:ℂ) := hNodeReflection _ e₁ (hWindow.nodes₂ left₁ q hq)
  have hv : ∀ i,v ≠ (x i:ℂ) := hNodeReflection _ e₂ (hWindow.nodes₁ left₂ r hr)
  have hzL : cL < z.re := by
    cases e₁ <;> simpa only [z,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_re]
      using (hWindow.far₂ left₁ q hq).1
  have hvL : cL < v.re := by
    cases e₂ <;> simpa only [v,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_re]
      using (hWindow.far₁ left₂ r hr).1
  have hCutOrd₁ : (GB.path ((C₂.selectArc left₁).path q).im).re < ((C₂.selectArc left₁).path q).re ↔ left₁=false := by
    cases left₁
    · simp only [DysonRealCappedFarArcPair.selectArc,iff_true]
      exact (C₂.right_data q hq).2.2
    · simp only [DysonRealCappedFarArcPair.selectArc,Bool.true_eq_false,iff_false]
      exact not_lt_of_ge (C₂.left_data q hq).2.2.le
  have hCutOrd₂ : (GB.path ((C₁.selectArc left₂).path r).im).re < ((C₁.selectArc left₂).path r).re ↔ left₂=false := by
    cases left₂
    · simp only [DysonRealCappedFarArcPair.selectArc,iff_true]
      exact (C₁.right_data r hr).2.1
    · simp only [DysonRealCappedFarArcPair.selectArc,Bool.true_eq_false,iff_false]
      exact not_lt_of_ge (C₁.left_data r hr).2.1.le
  have hCut₁ : (GB.path z.im).re < z.re ↔ left₁=false := by
    cases e₁ <;> simpa only [z,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,
      Complex.conj_im,hReflectB,Complex.conj_re] using hCutOrd₁
  have hCut₂ : (GB.path v.im).re < v.re ↔ left₂=false := by
    cases e₂ <;> simpa only [v,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,
      Complex.conj_im,hReflectB,Complex.conj_re] using hCutOrd₂
  rw [dysonCovarianceGraphResidueCrossOuterKernel_eq_cut_rational_exponential x GA GB ht a b cL z v hz hv hzL hvL]
  simp only [hCut₁,hCut₂]
  cases left₁ <;> cases left₂ <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,mul_zero,mul_one]

end
end AggarwalHuang
