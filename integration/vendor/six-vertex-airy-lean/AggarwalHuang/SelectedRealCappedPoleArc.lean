import AggarwalHuang.RealCappedReflectedPoleArc
import AggarwalHuang.VerticalGraphCutSideSeparation
import AggarwalHuang.DysonNormalizedResidueExpansion

/-! # Graph-side selection of finite real-capped reflected arcs -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

private theorem selected_capped_arc_slit
    {a b : ℝ} (G : VerticalGraph) (γ : DysonContourArc a b)
    (left : Bool) (w v : ℂ) (hw : 0 < w.im)
    (hNonneg : ∀ r ∈ Icc a b,0 ≤ (γ.path r).im)
    (hSide : ∀ r ∈ Icc a b,if left then
      (γ.path r).re ≤ (G.path (γ.path r).im).re else
      (G.path (γ.path r).im).re < (γ.path r).re)
    (hC : (if left then verticalGraphCutValue G w else 1-verticalGraphCutValue G w)*v ≠ 0) :
    ∀ r ∈ Icc a b,
      (if left then w-γ.path r else γ.path r-w) ∈ Complex.slitPlane ∧
      (if left then conj w-γ.path r else γ.path r-conj w) ∈ Complex.slitPlane := by
  have hτ : (if left then verticalGraphCutValue G w else 1-verticalGraphCutValue G w) ≠ 0 :=
    left_ne_zero_of_mul hC
  intro r hr
  cases left
  · have hCore : w.re ≤ (G.path w.im).re := by
      by_contra! h
      apply hτ
      simp only [Bool.false_eq_true,↓reduceIte,verticalGraphCutValue,if_pos h,sub_self]
    refine ⟨sub_mem_slitPlane_of_graph_strict_right_weak_left G (hSide r hr) hCore,?_⟩
    apply Complex.mem_slitPlane_iff.mpr
    right
    have h : 0 < (γ.path r-conj w).im := by
      simp only [Complex.sub_im,Complex.conj_im]
      linarith only [hNonneg r hr,hw]
    exact h.ne'
  · have hCore : (G.path w.im).re < w.re := by
      by_contra h
      apply hτ
      simp only [↓reduceIte,verticalGraphCutValue,if_neg h]
    refine ⟨sub_mem_slitPlane_of_graph_strict_right_weak_left G hCore (hSide r hr),?_⟩
    apply Complex.mem_slitPlane_iff.mpr
    right
    have h : (conj w-γ.path r).im < 0 := by
      simp only [Complex.sub_im,Complex.conj_im]
      linarith only [hNonneg r hr,hw]
    exact h.ne

theorem selected_real_capped_plain_arc_eq_endpoint
    {a b : ℝ} (hab : a ≤ b) (G : VerticalGraph) (γ : DysonContourArc a b)
    (left : Bool) (w v zCut : ℂ) (hw : 0 < w.im)
    (hNonneg : ∀ r ∈ Icc a b,0 ≤ (γ.path r).im)
    (hEnds : if left then γ.path b=zCut ∧ (γ.path a).im=0
      else γ.path a=zCut ∧ (γ.path b).im=0)
    (hSide : ∀ r ∈ Icc a b,if left then
      (γ.path r).re ≤ (G.path (γ.path r).im).re else
      (G.path (γ.path r).im).re < (γ.path r).re) :
    let η : ℝ := if left then -1 else 1
    let c := (if left then verticalGraphCutValue G w else 1-verticalGraphCutValue G w)*v
    (c*γ.integral (fun z => (w-z)⁻¹^2)-
      conj c*γ.integral (fun z => (conj w-z)⁻¹^2)).re=
      (c*((η:ℂ)*(zCut-w))⁻¹-conj c*((η:ℂ)*(zCut-conj w))⁻¹).re := by
  intro η c
  by_cases hC : c=0
  · simp only [hC,map_zero,zero_mul,Complex.zero_re,sub_self]
  · have hSlit := selected_capped_arc_slit G γ left w v hw hNonneg hSide hC
    have hNo : ∀ r ∈ Icc a b,γ.path r ≠ w := by
      intro r hr he
      have h := Complex.slitPlane_ne_zero (hSlit r hr).1
      cases left <;> simp [he] at h
    have hNoStar : ∀ r ∈ Icc a b,γ.path r ≠ conj w := by
      intro r hr he
      have h := Complex.slitPlane_ne_zero (hSlit r hr).2
      cases left <;> simp [he] at h
    cases left
    · have h := γ.re_weighted_reflected_plain_right_cap_eq hab w c hEnds.2 hNo hNoStar
      simpa only [η,Bool.false_eq_true,↓reduceIte,Complex.ofReal_one,one_mul,hEnds.1] using h
    · have h := γ.re_weighted_reflected_plain_left_cap_eq hab w c hEnds.2 hNo hNoStar
      simpa only [η,↓reduceIte,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,neg_sub,hEnds.1] using h

theorem selected_real_capped_exponential_arc_eq_endpoint
    {a b : ℝ} (hab : a ≤ b) (G : VerticalGraph) (γ : DysonContourArc a b)
    {δ : ℝ} (hδ : 0 < δ) (left : Bool) (w v zCut : ℂ) (hw : 0 < w.im)
    (hNonneg : ∀ r ∈ Icc a b,0 ≤ (γ.path r).im)
    (hEnds : if left then γ.path b=zCut ∧ (γ.path a).im=0
      else γ.path a=zCut ∧ (γ.path b).im=0)
    (hSide : ∀ r ∈ Icc a b,if left then
      (γ.path r).re ≤ (G.path (γ.path r).im).re else
      (G.path (γ.path r).im).re < (γ.path r).re) :
    let η : ℝ := if left then -1 else 1
    let c := (if left then verticalGraphCutValue G w else 1-verticalGraphCutValue G w)*v
    let K := fun w z => if left then Complex.exp (-(δ:ℂ)*(w-z))/(w-z)^2
      else Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2
    (c*γ.integral (K w)-conj c*γ.integral (K (conj w))).re=
      -(c*scaledExponentialDoublePolePrimitiveDeriv δ ((η:ℂ)*(zCut-w))-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ ((η:ℂ)*(zCut-conj w))).re := by
  intro η c K
  by_cases hC : c=0
  · simp only [hC,map_zero,zero_mul,Complex.zero_re,sub_self,neg_zero]
  · have hSlit := selected_capped_arc_slit G γ left w v hw hNonneg hSide hC
    cases left
    · have h := γ.re_weighted_reflected_exponential_right_cap_eq hab hδ w c hEnds.2
        (fun r hr => (hSlit r hr).1) (fun r hr => (hSlit r hr).2)
      simpa only [K,η,Bool.false_eq_true,↓reduceIte,Complex.ofReal_one,one_mul,hEnds.1] using h
    · have h := γ.re_weighted_reflected_exponential_left_cap_eq hab hδ w c hEnds.2
        (fun r hr => (hSlit r hr).1) (fun r hr => (hSlit r hr).2)
      simpa only [K,η,↓reduceIte,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,neg_sub,hEnds.1] using h

end
end AggarwalHuang
