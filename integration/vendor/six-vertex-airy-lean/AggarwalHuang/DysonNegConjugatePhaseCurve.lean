import AggarwalHuang.DysonNegConjugateSaddleData
import AggarwalHuang.DysonCriticalPhaseRange
import AggarwalHuang.DysonGlobalSteepArcs

/-! # Actual steep phase curves and radial ends under upper source reflection -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def negConjugatePhaseCurve (W : C(Ioi (0:ℝ),ℂ)) : C(Ioi (0:ℝ),ℂ) where
  toFun q := -conj (W q)
  continuous_toFun := (Complex.continuous_conj.comp W.continuous).neg

theorem negConjugatePhaseCurve_upper (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im) : ∀ q,0 < (negConjugatePhaseCurve W q).im := by
  intro q
  change 0 < (-conj (W q)).im
  simpa only [Complex.neg_im,Complex.conj_im,neg_neg] using hUpper q

theorem negConjugatePhaseCurve_phase {n : ℕ} (x : Fin n → ℝ) (t E σ : ℝ)
    {s : ℂ} (hs : 0 < s.im) (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=finiteDysonPhase t E x s+((σ*q.val:ℝ):ℂ)) :
    ∀ q,finiteDysonPhase t (-E) (fun i => -x i) (negConjugatePhaseCurve W q)=
      finiteDysonPhase t (-E) (fun i => -x i) (-conj s)+((σ*q.val:ℝ):ℂ) := by
  intro q
  change finiteDysonPhase t (-E) (fun i => -x i) (-conj (W q))=_
  rw [finiteDysonPhase_neg_conj_source x t E (hUpper q),finiteDysonPhase_neg_conj_source x t E hs,hPhase]
  simp only [map_add,Complex.conj_ofReal]
  ring

theorem negConjugatePhaseCurve_endpoint (W : C(Ioi (0:ℝ),ℂ)) {s : ℂ}
    (hEnd : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s)) :
    Tendsto (negConjugatePhaseCurve W)
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (-conj s)) := by
  exact ((continuous_neg.comp Complex.continuous_conj).tendsto s).comp hEnd

theorem dyson_saddle_quarter_band_neg_source {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v A : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (hSource : ∀ i,|x i| ≤ A) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) :
    |(finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u) v) (fun i => -x i)
      (stieltjesSpectralPoint (-u) v)).im-Real.pi*((((m+1)-(k+1):ℕ):ℝ)+1/2)| ≤ 1/4 := by
  have hs : 0 < (stieltjesSpectralPoint u v).im := by simpa only [stieltjesSpectralPoint_im] using hv
  have hPoint : stieltjesSpectralPoint (-u) v= -conj (stieltjesSpectralPoint u v) := by
    simp only [stieltjesSpectralPoint,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have hRange := im_finiteDysonPhase_at_saddle_mem_count_interval x ht hv hSource hMass
  have h := (phase_quarter_band_reflection hRange.2 hBand).2
  rw [dysonGraphEdge_neg_source,hPoint,finiteDysonPhase_neg_conj_source x t _ hs]
  simpa only [Complex.add_im,Complex.conj_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,add_zero,mul_one,sub_eq_add_neg,neg_zero,zero_add,
    add_comm,add_left_comm,add_assoc] using h

theorem dyson_neg_conjugate_radial_phase_and_ends {n : ℕ} (x : Fin n → ℝ) {t u v : ℝ}
    (hv : 0 < v) (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) :
    let R := fun r => -conj (S (-r))
    Continuous R ∧ (∀ r,0 < (R r).im) ∧
      (∀ r,finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u) v) (fun i => -x i) (R r)=
        finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u) v) (fun i => -x i)
          (stieltjesSpectralPoint (-u) v)+((‖dysonSaddleHessian (fun i => -x i) (-u) v‖*r^2/2:ℝ):ℂ)) ∧
      Tendsto (fun r => (R r).re) atTop atTop ∧ Tendsto (fun r => (R r).re) atBot atBot := by
  intro R
  have hs : 0 < (stieltjesSpectralPoint u v).im := by simpa only [stieltjesSpectralPoint_im] using hv
  have hPoint : stieltjesSpectralPoint (-u) v= -conj (stieltjesSpectralPoint u v) := by
    simp only [stieltjesSpectralPoint,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  refine ⟨(Complex.continuous_conj.comp (hS.comp continuous_neg)).neg,?_,?_,?_,?_⟩
  · intro r
    simpa only [R,Complex.neg_im,Complex.conj_im,neg_neg] using hUpper (-r)
  · intro r
    dsimp only [R]
    rw [dysonGraphEdge_neg_source,hPoint,finiteDysonPhase_neg_conj_source x t _ (hUpper (-r)),
      finiteDysonPhase_neg_conj_source x t _ hs,hPhase,dysonSaddleHessian_neg_source,Complex.norm_conj]
    simp only [map_add,Complex.conj_ofReal,neg_sq]
    ring
  · have h := tendsto_neg_atBot_atTop.comp (hLeft.comp tendsto_neg_atTop_atBot)
    simpa only [Function.comp_def,R,Complex.neg_re,Complex.conj_re] using h
  · have h := tendsto_neg_atTop_atBot.comp (hRight.comp tendsto_neg_atBot_atTop)
    simpa only [Function.comp_def,R,Complex.neg_re,Complex.conj_re] using h

end
end AggarwalHuang
