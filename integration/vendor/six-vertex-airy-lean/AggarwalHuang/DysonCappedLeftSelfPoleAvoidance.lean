import AggarwalHuang.DysonCappedFarRealPhase
import AggarwalHuang.DysonCappedRadialFibers

/-! # Actual capped left arcs have no poles away from the parameter diagonal -/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem DysonRealCappedFarArcPair.left_off_parameter_diagonal_avoidance {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v r T A : ℝ} (ht : 0 < t) (hv : 0 < v) (hr : 0 < r)
    (hX : ∀ i, |x i| ≤ A) (S : ℝ → ℂ) (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    {GA GB : VerticalGraph} (C : DysonRealCappedFarArcPair S GA GB r T)
    (hFar : A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1 ≤ |(S (-T)).re|) :
    ∀ p ∈ Icc (-T-1) (-r), ∀ q ∈ Icc (-T-1) (-r), p ≠ q →
      C.leftArc.path p ≠ C.leftArc.path q ∧ C.leftArc.path p ≠ C.leftArc.conjugate.path q ∧
        C.leftArc.conjugate.path p ≠ C.leftArc.path q ∧
        C.leftArc.conjugate.path p ≠ C.leftArc.conjugate.path q := by
  let U := C.leftArc
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  have hT : 0 < T := hr.trans_le C.order
  have hκ : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hCapOrder : -T-1 < -T := by linarith
  have hCapIm (p : ℝ) (hp : p ∈ Icc (-T-1) (-T)) :
      (U.path p).im = affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) p := by
    rw [show U.path p = _ from C.left_cap p hp,verticalLinePoint_im]
  have hOnlyReal (p : ℝ) (hp : p ∈ Icc (-T-1) (-r)) (h0 : (U.path p).im = 0) : p = -T-1 := by
    by_cases hpt : p ≤ -T
    · rw [hCapIm p ⟨hp.1,hpt⟩] at h0
      have hStart : affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) (-T-1)=0 := by
        simp [affineIntervalParameter]
      exact injective_affineIntervalParameter (hUpper (-T)).ne hCapOrder.ne (h0.trans hStart.symm)
    · rw [show U.path p=S p from C.left_radial p ⟨(lt_of_not_ge hpt).le,hp.2⟩] at h0
      exact ((hUpper p).ne' h0).elim
  have hPhaseCap (p : ℝ) (hp : p ∈ Icc (-T-1) (-T)) : (Φ (S (-T))).re ≤ (Φ (U.path p)).re := by
    rw [show U.path p = _ from C.left_cap p hp]
    have hHeight := affineIntervalParameter_mapsTo (hUpper (-T)).le hCapOrder hp
    have h := re_finiteDysonPhase_vertical_cap_far_ge x ht (dysonGraphEdge t x u v)
      (S (-T)).re A hX hFar hHeight.1 hHeight.2 (hUpper (-T))
    rwa [show verticalLinePoint (S (-T)).re (S (-T)).im = S (-T) from Complex.re_add_im _] at h
  have hPhaseRad (p : ℝ) (hp₁ : -T < p) (hp₂ : p ≤ -r) : (Φ (S p)).re < (Φ (S (-T))).re := by
    have hSq : p^2 < (-T)^2 := by
      rw [neg_sq,←neg_sq p]
      exact pow_lt_pow_left₀ (by linarith only [hp₁]) (by linarith only [hp₂,hr]) (by decide)
    change ∀ p,Φ (S p)=Φ (stieltjesSpectralPoint u v)+((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ) at hPhase
    rw [hPhase,hPhase]
    simp only [Complex.add_re,Complex.ofReal_re]
    nlinarith only [mul_lt_mul_of_pos_left hSq hκ]
  have hInj : InjOn U.path (Icc (-T-1) (-r)) := by
    intro p hp q hq he
    by_cases hpt : p ≤ -T <;> by_cases hqt : q ≤ -T
    · have h := congrArg Complex.im he
      rw [hCapIm p ⟨hp.1,hpt⟩,hCapIm q ⟨hq.1,hqt⟩] at h
      exact injective_affineIntervalParameter (hUpper (-T)).ne hCapOrder.ne h
    · have h := (hPhaseRad q (lt_of_not_ge hqt) hq.2).trans_le (hPhaseCap p ⟨hp.1,hpt⟩)
      rw [he,show U.path q=S q from C.left_radial q ⟨(lt_of_not_ge hqt).le,hq.2⟩] at h
      exact (lt_irrefl _ h).elim
    · have h := (hPhaseRad p (lt_of_not_ge hpt) hp.2).trans_le (hPhaseCap q ⟨hq.1,hqt⟩)
      rw [←he,show U.path p=S p from C.left_radial p ⟨(lt_of_not_ge hpt).le,hp.2⟩] at h
      exact (lt_irrefl _ h).elim
    · rw [show U.path p=S p from C.left_radial p ⟨(lt_of_not_ge hpt).le,hp.2⟩,
        show U.path q=S q from C.left_radial q ⟨(lt_of_not_ge hqt).le,hq.2⟩] at he
      have h := congrArg (fun z => (Φ z).re) he
      change (Φ (S p)).re=(Φ (S q)).re at h
      change ∀ p,Φ (S p)=Φ (stieltjesSpectralPoint u v)+((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ) at hPhase
      rw [hPhase,hPhase] at h
      simp only [Complex.add_re,Complex.ofReal_re] at h
      have hEq : p^2=q^2 := by nlinarith only [h,hκ]
      have hEq' : -p = -q := (sq_eq_sq₀ (by linarith only [hp.2,hr]) (by linarith only [hq.2,hr])).mp
        (by simpa only [neg_sq] using hEq)
      linarith only [hEq']
  have hCross (p : ℝ) (hp : p ∈ Icc (-T-1) (-r)) (q : ℝ) (hq : q ∈ Icc (-T-1) (-r))
      (hne : p ≠ q) : U.path p ≠ U.conjugate.path q := by
    intro he
    have hi := congrArg Complex.im he
    change (U.path p).im=-(U.path q).im at hi
    have h₁ := (C.left_data p hp).1
    have h₂ := (C.left_data q hq).1
    exact hne ((hOnlyReal p hp (by linarith only [hi,h₁,h₂])).trans
      (hOnlyReal q hq (by linarith only [hi,h₁,h₂])).symm)
  intro p hp q hq hne
  refine ⟨fun h => hne (hInj hp hq h),hCross p hp q hq hne,
    (hCross q hq p hp hne.symm).symm,?_⟩
  intro he
  exact hne (hInj hp hq (by simpa only [DysonContourArc.conjugate,Complex.conj_conj] using congrArg conj he))

end

end AggarwalHuang
