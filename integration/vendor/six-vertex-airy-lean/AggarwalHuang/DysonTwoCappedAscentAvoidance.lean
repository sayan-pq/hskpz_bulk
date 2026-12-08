import AggarwalHuang.DysonCappedRadialFibers

/-!
# Actual two-contour avoidance for distinct observations

The enclosing contours are constructed from the genuine radial
ascents. Self-crossing is the saddle only; mixed crossing is finite by
the exact imaginary observation identity. Native pair diagonals are
null because the constructed capped paths have countable fibers.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem exists_two_dyson_capped_ascents_ae_avoid_graphs {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ B₁ B₂ : ℝ} (ht : 0 < t)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (G₁ G₂ : VerticalGraph)
    (hBound₁ : ∀ y, |(G₁.path y).re| ≤ B₁) (hBound₂ : ∀ y, |(G₂.path y).re| ≤ B₂)
    (hSaddle₁ : G₁.path v₁ = stieltjesSpectralPoint u₁ v₁)
    (hSaddle₂ : G₂.path v₂ = stieltjesSpectralPoint u₂ v₂)
    (hGraph₁ : ∀ y, 0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G₁.path y)).im =
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G₁.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hGraph₂ : ∀ y, 0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G₂.path y)).im =
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G₂.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    (hReflect₁ : ∀ y, G₁.path (-y) = conj (G₁.path y))
    (hReflect₂ : ∀ y, G₂.path (-y) = conj (G₂.path y))
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hDeriv₁ : Continuous (deriv S₁)) (hDeriv₂ : Continuous (deriv S₂))
    (hZero₁ : S₁ 0 = stieltjesSpectralPoint u₁ v₁)
    (hZero₂ : S₂ 0 = stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ r, 0 < (S₁ r).im) (hUpper₂ : ∀ r, 0 < (S₂ r).im)
    (hPhase₁ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < 0) (hb₁ : 0 < b₁) (ha₂ : a₂ < 0) (hb₂ : 0 < b₂)
    (hLeft₁ : (S₁ a₁).re < -max B₁ B₂-1) (hRight₁ : max B₁ B₂+1 < (S₁ b₁).re)
    (hLeft₂ : (S₂ a₂).re < -max B₁ B₂-1) (hRight₂ : max B₁ B₂+1 < (S₂ b₂).re)
    (hCore₁ : ∀ r ∈ Icc a₁ b₁, (S₁ r).re ≤ (S₁ b₁).re)
    (hCore₂ : ∀ r ∈ Icc a₂ b₂, (S₂ r).re ≤ (S₂ b₂).re) :
    ∃ (Γ₁ : DysonEnclosingContour (S₁ a₁).re (S₁ b₁).re)
      (Γ₂ : DysonEnclosingContour (S₂ a₂).re (S₂ b₂).re),
      Γ₁.lower = Γ₁.upper.conjugate ∧ Γ₂.lower = Γ₂.upper.conjugate ∧
      Γ₁.upper.AEAvoidsTwoGraphs Γ₂.upper G₁ G₂ ∧
      Γ₁.upper.AEAvoidsTwoGraphs Γ₂.lower G₁ G₂ ∧
      (∀ f : ℂ → ℂ, ContinuousOn f
        (verticalLinePoint (S₁ a₁).re '' Icc 0 (S₁ a₁).im ∪ S₁ '' Icc a₁ b₁ ∪
          verticalLinePoint (S₁ b₁).re '' Icc 0 (S₁ b₁).im) →
        Γ₁.upper.integral f = ((VerticalGraph.vertical (S₁ a₁).re).arc 0 (S₁ a₁).im).integral f+
          (c1DysonContourArc S₁ hDiff₁ hDeriv₁ a₁ b₁).integral f-
            ((VerticalGraph.vertical (S₁ b₁).re).arc 0 (S₁ b₁).im).integral f) ∧
      (∀ f : ℂ → ℂ, ContinuousOn f
        (verticalLinePoint (S₂ a₂).re '' Icc 0 (S₂ a₂).im ∪ S₂ '' Icc a₂ b₂ ∪
          verticalLinePoint (S₂ b₂).re '' Icc 0 (S₂ b₂).im) →
        Γ₂.upper.integral f = ((VerticalGraph.vertical (S₂ a₂).re).arc 0 (S₂ a₂).im).integral f+
          (c1DysonContourArc S₂ hDiff₂ hDeriv₂ a₂ b₂).integral f-
            ((VerticalGraph.vertical (S₂ b₂).re).arc 0 (S₂ b₂).im).integral f) := by
  have hMax₁ : B₁ ≤ max B₁ B₂ := le_max_left _ _
  have hMax₂ : B₂ ≤ max B₁ B₂ := le_max_right _ _
  have hM0 : 0 ≤ max B₁ B₂ := (abs_nonneg _).trans ((hBound₁ 0).trans hMax₁)
  have hEnds₁ : (S₁ a₁).re < (S₁ b₁).re := by linarith only [hLeft₁,hRight₁,hM0]
  have hEnds₂ : (S₂ a₂).re < (S₂ b₂).re := by linarith only [hLeft₂,hRight₂,hM0]
  obtain ⟨Γ₁,hLower₁,c₁,d₁,hAc₁,hcd₁,hdB₁,hL₁,hM₁,hR₁,hI₁⟩ :=
    exists_dyson_enclosing_from_c1_upper_core_with_paths S₁ hDiff₁ hDeriv₁ hUpper₁
      (ha₁.le.trans hb₁.le) hEnds₁ hCore₁
  obtain ⟨Γ₂,hLower₂,c₂,d₂,hAc₂,hcd₂,hdB₂,hL₂,hM₂,hR₂,hI₂⟩ :=
    exists_dyson_enclosing_from_c1_upper_core_with_paths S₂ hDiff₂ hDeriv₂ hUpper₂
      (ha₂.le.trans hb₂.le) hEnds₂ hCore₂
  have hK₁ : ‖dysonSaddleHessian x u₁ v₁‖/2 ≠ 0 := div_ne_zero
    (norm_ne_zero_iff.mpr ((dysonSaddleHessian_re_pos x u₁ hv₁).ne' ∘ congrArg Complex.re)) (by norm_num)
  have hK₂ : ‖dysonSaddleHessian x u₂ v₂‖/2 ≠ 0 := div_ne_zero
    (norm_ne_zero_iff.mpr ((dysonSaddleHessian_re_pos x u₂ hv₂).ne' ∘ congrArg Complex.re)) (by norm_num)
  have hSelf₁ := dyson_capped_ascent_crossings_ae x hv₁ G₁ hBound₁ hSaddle₁
    (fun y hy => (hGraph₁ y hy).2) hReflect₁ S₁ hZero₁ hUpper₁ hPhase₁ ha₁ hb₁ hcd₁
    (by linarith only [hLeft₁,hMax₁]) (by linarith only [hRight₁,hMax₁]) Γ₁ hLower₁ hL₁ hM₁ hR₁
  have hSelf₂ := dyson_capped_ascent_crossings_ae x hv₂ G₂ hBound₂ hSaddle₂
    (fun y hy => (hGraph₂ y hy).2) hReflect₂ S₂ hZero₂ hUpper₂ hPhase₂ ha₂ hb₂ hcd₂
    (by linarith only [hLeft₂,hMax₂]) (by linarith only [hRight₂,hMax₂]) Γ₂ hLower₂ hL₂ hM₂ hR₂
  have hMixed₁₂ := dyson_mixed_capped_ascent_crossings_ae x ht hObs hK₂ G₁ hBound₁
    (fun y hy => (hGraph₁ y hy).1) hReflect₁ S₂ hUpper₂ _
    (by intro r; simpa only [div_mul_eq_mul_div] using hPhase₂ r)
    (ha₂.trans hb₂) hcd₂ (by linarith only [hLeft₂,hMax₁])
    (by linarith only [hRight₂,hMax₁]) Γ₂ hLower₂ hL₂ hM₂ hR₂
  have hMixed₂₁ := dyson_mixed_capped_ascent_crossings_ae x ht hObs.symm hK₁ G₂ hBound₂
    (fun y hy => (hGraph₂ y hy).1) hReflect₂ S₁ hUpper₁ _
    (by intro r; simpa only [div_mul_eq_mul_div] using hPhase₁ r)
    (ha₁.trans hb₁) hcd₁ (by linarith only [hLeft₁,hMax₂])
    (by linarith only [hRight₁,hMax₂]) Γ₁ hLower₁ hL₁ hM₁ hR₁
  have hFib₂ := countable_fibers_capped_quadratic_phase_arc hAc₂ hcd₂ hdB₂ (ha₂.trans hb₂)
    S₂ (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) _ hK₂
    (by intro r; simpa only [div_mul_eq_mul_div] using hPhase₂ r)
    (hUpper₂ a₂) (hUpper₂ b₂) Γ₂.upper hL₂ hM₂ hR₂
  have hFib₂L : ∀ z : ℂ, {r : ℝ | r ∈ Icc (S₂ a₂).re (S₂ b₂).re ∧ Γ₂.lower.path r = z}.Countable := by
    rw [hLower₂]
    exact Γ₂.upper.countable_fibers_conjugate hFib₂
  have hAvoidUU := DysonContourArc.AEAvoidsTwoGraphs.of_ae Γ₁.upper Γ₂.upper G₁ G₂
    (Γ₁.upper.ae_pair_ne_of_countable_fibers Γ₂.upper hFib₂)
    hSelf₁.1 hMixed₁₂.1 hMixed₂₁.1 hSelf₂.1
  have hAvoidUL := DysonContourArc.AEAvoidsTwoGraphs.of_ae Γ₁.upper Γ₂.lower G₁ G₂
    (Γ₁.upper.ae_pair_ne_of_countable_fibers Γ₂.lower hFib₂L)
    hSelf₁.1 hMixed₁₂.2 hMixed₂₁.1 hSelf₂.2
  exact ⟨Γ₁,Γ₂,hLower₁,hLower₂,hAvoidUU,hAvoidUL,hI₁,hI₂⟩

end
end AggarwalHuang
