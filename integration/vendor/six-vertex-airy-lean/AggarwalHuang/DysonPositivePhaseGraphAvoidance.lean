import AggarwalHuang.DysonMixedAscentGraphCrossings
import AggarwalHuang.DysonPhaseCycleConjugationTransfer
import AggarwalHuang.DysonDescentGraphPhaseAvoidance

/-! # Actual affine-phase ascent branches avoid descent graphs almost everywhere -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem subsingleton_mixed_positive_phase_graph_crossings {n : ℕ} (x : Fin n → ℝ)
    {t a b θ : ℝ} (ht : 0 < t) (hab : a ≠ b) (G : VerticalGraph)
    (hGraph : ∀ y,0 < y → (finiteDysonPhase t a x (G.path y)).im=θ)
    (Z : C(Ioi (0:ℝ),ℂ)) (c : ℂ) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t b x (Z q)=c+(q.val:ℂ)) (s : ℂ) :
    Set.Subsingleton {q : ℝ | 0 < q ∧
      (G.path (positiveCurveExtension Z s q).im).re=(positiveCurveExtension Z s q).re} := by
  intro q hq r hr
  let q' : Ioi (0:ℝ) := ⟨q,hq.1⟩
  let r' : Ioi (0:ℝ) := ⟨r,hr.1⟩
  have hQ : G.path (Z q').im=Z q' := by
    apply Complex.ext
    · simpa only [positiveCurveExtension_of_pos Z s hq.1] using hq.2
    · exact G.im_path _
  have hR : G.path (Z r').im=Z r' := by
    apply Complex.ext
    · simpa only [positiveCurveExtension_of_pos Z s hr.1] using hr.2
    · exact G.im_path _
  have hA : (finiteDysonPhase t a x (Z q')).im=(finiteDysonPhase t a x (Z r')).im := by
    rw [←hQ,←hR]
    exact (hGraph _ (hUpper q')).trans (hGraph _ (hUpper r')).symm
  have hB : (finiteDysonPhase t b x (Z q')).im=(finiteDysonPhase t b x (Z r')).im := by
    rw [hPhase,hPhase]
    simp only [Complex.add_im,Complex.ofReal_im,add_zero]
  have hHeight := eq_im_of_two_dyson_phase_levels x ht hab hA hB
  have hPoints : Z q'=Z r' := hQ.symm.trans ((congrArg G.path hHeight).trans hR)
  have h := congrArg (finiteDysonPhase t b x) hPoints
  rw [hPhase,hPhase] at h
  exact Complex.ofReal_injective (add_left_cancel h)

theorem ae_mixed_positive_phase_graph_avoidance {n : ℕ} (x : Fin n → ℝ)
    {t a b θ : ℝ} (ht : 0 < t) (hab : a ≠ b) (G : VerticalGraph)
    (hGraph : ∀ y,0 < y → (finiteDysonPhase t a x (G.path y)).im=θ)
    (Z : C(Ioi (0:ℝ),ℂ)) (c : ℂ) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t b x (Z q)=c+(q.val:ℂ)) (s : ℂ) :
    ∀ᵐ q ∂(volume : Measure ℝ).restrict (Ioi 0),
      (G.path (positiveCurveExtension Z s q).im).re ≠ (positiveCurveExtension Z s q).re := by
  have hNull := (subsingleton_mixed_positive_phase_graph_crossings x ht hab G hGraph
    Z c hUpper hPhase s).countable.measure_zero ((volume : Measure ℝ).restrict (Ioi 0))
  have hNot := measure_eq_zero_iff_ae_notMem.mp hNull
  filter_upwards [hNot,ae_restrict_mem measurableSet_Ioi] with q hq hPos
  exact fun hEq => hq ⟨hPos,hEq⟩

theorem positive_phase_avoids_own_graph {n : ℕ} (x : Fin n → ℝ) (t a : ℝ)
    (G : VerticalGraph) (c : ℂ)
    (hGraph : ∀ y,0 < y → (finiteDysonPhase t a x (G.path y)).re ≤ c.re)
    (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t a x (Z q)=c+(q.val:ℂ)) (s : ℂ)
    {q : ℝ} (hq : 0 < q) :
    (G.path (positiveCurveExtension Z s q).im).re ≠ (positiveCurveExtension Z s q).re := by
  rw [positiveCurveExtension_of_pos Z s hq]
  intro hEq
  have hPoints : G.path (Z ⟨q,hq⟩).im=Z ⟨q,hq⟩ := Complex.ext hEq (G.im_path _)
  have hBound := hGraph _ (hUpper ⟨q,hq⟩)
  rw [hPoints,hPhase,Complex.add_re,Complex.ofReal_re] at hBound
  exact (not_le_of_gt (lt_add_of_pos_right c.re hq)) hBound

end
end AggarwalHuang
