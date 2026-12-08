import AggarwalHuang.DysonMorsePatchedGaussian
import AggarwalHuang.DysonMorseActualCoreTransfer
import AggarwalHuang.DysonMorseRawKernelBound

/-!
# Pole avoidance for the actual globally patched count contours
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem stieltjesSubordination_dysonEmpirical_ne_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) (i : Fin (m+1)) :
    stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (y:ℂ) ≠ (x i:ℂ) := by
  let μ : Measure ℝ := dysonEmpiricalLaw x
  let w := stieltjesSubordination μ (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) (y:ℂ)
  have hAE := (admissible_stieltjesSubordination μ (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) (y:ℂ)).1
  intro he
  have hAE' : ∀ᵐ a : ℝ ∂μ,a ≠ x i := by
    filter_upwards [hAE] with a ha
    intro h
    exact ha (by rw [h]; exact sub_eq_zero.mpr he.symm)
  have hZero : μ {x i}=0 := by simpa only [ae_iff,not_not,setOf_eq_eq_singleton] using hAE'
  have hPositive : 0 < μ.real {x i} := by
    rw [show μ.real {x i} =
      ((Finset.univ.filter fun j => x j ∈ ({x i}:Set ℝ)).card:ℝ)/(m+1) from
      dysonEmpiricalLaw_real x (measurableSet_singleton _)]
    apply div_pos
    · exact_mod_cast Finset.card_pos.mpr ⟨i,by simp⟩
    · positivity
  rw [measureReal_def,hZero,ENNReal.toReal_zero] at hPositive
  exact (lt_irrefl 0) hPositive

theorem dysonGlobalMorseHomotopy_actual_contours_ne_of_pair_ne
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v q y : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1)
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {α β : ℝ} (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1)
    (hq : 0 < q) (hne : (q,y) ≠ (v,dysonGraphEdge t x u v)) :
    let D := dysonGlobalMorseHomotopy x t u v G c quadraticDescentCompression α
    let A := dysonGlobalMorseHomotopy x t u v G c quadraticAscentCompression β
    D (stieltjesSpectralPoint u q) ≠ A
      (stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
        (mul_pos ht (criticalCount_pos m)) (y:ℂ)) := by
  intro D A he
  let E := dysonGraphEdge t x u v
  have hBound := norm_exp_finiteDysonPhase_morsePatched_sub_le_gaussian x ht hv hMass G hG hSrc hTarget
    c hc hAsc hα hβ hq y
  dsimp only at hBound
  change D (stieltjesSpectralPoint u q)=A _ at he
  change ‖Complex.exp (finiteDysonPhase t E x (D (stieltjesSpectralPoint u q))-
    finiteDysonPhase t E x (A _))‖ ≤ _ at hBound
  rw [he,sub_self,Complex.exp_zero,norm_one] at hBound
  have hQ : 0 < v^2*dysonHeightMassSq x u v/64 := by
    have hJ := dysonHeightMassSq_pos x u hv
    positivity
  have hNegative : -(v^2*dysonHeightMassSq x u v/64)*(q-v)^2-(y-E)^2/(4*t) < 0 := by
    by_cases hQV : q=v
    · have hYE : y ≠ E := by intro h; apply hne; exact Prod.ext hQV h
      have hY : 0 < (y-E)^2/(4*t) := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hYE)) (by positivity)
      rw [hQV,sub_self,zero_pow (by decide),mul_zero,zero_sub]
      exact neg_neg_of_pos hY
    · have hV := mul_pos hQ (sq_pos_of_ne_zero (sub_ne_zero.mpr hQV))
      have hY : 0 ≤ (y-E)^2/(4*t) := by positivity
      nlinarith only [hV,hY]
  have hExp : Real.exp (-(v^2*dysonHeightMassSq x u v/64)*(q-v)^2-(y-E)^2/(4*t)) < 1 :=
    Real.exp_lt_one_iff.mpr hNegative
  exact (not_lt_of_ge hBound) hExp

theorem dysonGlobalMorsePatch_ne_source {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    {w : ℂ} (hNode : ∀ i,w ≠ (x i:ℂ)) (i : Fin n) :
    dysonGlobalMorsePatch x t u v G c p w ≠ (x i:ℂ) := by
  rcases dysonGlobalMorsePatch_eq_or_image_near_saddle x ht hv hMass G hG hSrc hTarget c hc p hNorm w
    with hFix|hImg
  · rw [hFix]
    exact hNode i
  · intro he
    have h := Complex.abs_im_le_norm
      (dysonGlobalMorsePatch x t u v G c p w-((u:ℂ)+(v:ℂ)*I))
    rw [he] at h hImg
    simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,add_zero,zero_sub,
      abs_neg,abs_of_pos hv] at h
    linarith only [h,hImg,hv]

end
end AggarwalHuang
