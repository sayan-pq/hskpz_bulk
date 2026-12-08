import AggarwalHuang.DysonMorseForwardProjection
import AggarwalHuang.DysonGlobalMorseHomotopy

/-!
# The actual vertical core in forward Morse coordinates

The imaginary forward Morse coordinate of the original vertical
contour is a continuously differentiable real parameter.  On the
explicit core interval it has a positive derivative, remains in the
inverse chart, and parametrizes the actual descent patch exactly.
-/

namespace AggarwalHuang

open Complex Set Metric

noncomputable section

def dysonMorseVerticalCoreParameter {n : ℕ} (x : Fin n → ℝ)
    (t u v : ℝ) (c : ℂ) (q : ℝ) : ℝ :=
  (dysonSaddleMorseCoordinate x t u v (stieltjesSpectralPoint u q)/c).im

def dysonMorseVerticalCoreParameterDeriv {n : ℕ} (x : Fin n → ℝ)
    (t u v : ℝ) (c : ℂ) (q : ℝ) : ℝ :=
  (deriv (dysonSaddleMorseCoordinate x t u v) (stieltjesSpectralPoint u q)/c).re

theorem norm_vertical_core_point_sub_saddle_le {u v q : ℝ}
    (hq : q ∈ Icc (v-v/16000) (v+v/16000)) :
    ‖stieltjesSpectralPoint u q-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/16000 := by
  have hEq : stieltjesSpectralPoint u q-((u:ℂ)+(v:ℂ)*I)=((q-v:ℝ):ℂ)*I := by
    dsimp only [stieltjesSpectralPoint]
    push_cast
    ring
  rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  exact abs_le.mpr ⟨by linarith only [hq.1],by linarith only [hq.2]⟩

theorem dysonMorse_vertical_core_parameter_properties {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re) :
    let J := Icc (v-v/16000) (v+v/16000)
    let ρ := dysonMorseVerticalCoreParameter x t u v c
    let ρ' := dysonMorseVerticalCoreParameterDeriv x t u v c
    ContinuousOn ρ J ∧ ContinuousOn ρ' J ∧
      (∀ q ∈ J,HasDerivAt ρ (ρ' q) q) ∧
      MapsTo ρ J (Icc (-v/1600) (v/1600)) ∧
      (∀ q ∈ J,(1/4:ℝ) ≤ ρ' q) ∧
      (∀ q ∈ J,dysonGlobalMorsePatch x t u v G c quadraticDescentCompression
        (stieltjesSpectralPoint u q)=G.symm ((ρ q:ℂ)*(I*c))) ∧
      ∀ q ∈ J,(ρ q:ℂ)*(I*c) ∈ G.target := by
  intro J ρ ρ'
  let C := dysonSaddleMorseCoordinate x t u v
  let s := (u:ℂ)+(v:ℂ)*I
  let V := stieltjesSpectralPoint u
  have hNorm (q : ℝ) (hq : q ∈ J) : ‖V q-s‖ ≤ v/16000 :=
    norm_vertical_core_point_sub_saddle_le hq
  have hMem400 (q : ℝ) (hq : q ∈ J) : V q ∈ Metric.ball s (v/400) := by
    rw [Metric.mem_ball,dist_eq_norm]
    linarith only [hNorm q hq,hv]
  have hMem100 (q : ℝ) (hq : q ∈ J) : V q ∈ Metric.ball s (v/100) := by
    rw [Metric.mem_ball,dist_eq_norm]
    linarith only [hNorm q hq,hv]
  have hVC : Continuous V := by
    change Continuous (fun q : ℝ => (u:ℂ)+(q:ℂ)*I)
    fun_prop
  have hDiff := (dysonSaddleMorseCoordinate_properties x ht hv hMass).1
  have hCC : ContinuousOn C (Metric.ball s (v/100)) := hDiff.continuousOn
  have hCD : ContinuousOn (deriv C) (Metric.ball s (v/100)) :=
    (hDiff.deriv Metric.isOpen_ball).continuousOn
  have hRho : ContinuousOn ρ J :=
    Complex.continuous_im.comp_continuousOn ((hCC.comp hVC.continuousOn hMem100).div_const c)
  have hRho' : ContinuousOn ρ' J :=
    Complex.continuous_re.comp_continuousOn ((hCD.comp hVC.continuousOn hMem100).div_const c)
  have hDeriv (q : ℝ) (hq : q ∈ J) : HasDerivAt ρ (ρ' q) q := by
    have hC : HasDerivAt C (deriv C (V q)) (V q) :=
      (hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hMem100 q hq))).hasDerivAt
    have hV : HasDerivAt V I q := by
      simpa only [V,stieltjesSpectralPoint,Complex.ofReal_one,one_mul] using
        (((hasDerivAt_id q).ofReal_comp).mul_const I).const_add (u:ℂ)
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt q ((hC.scomp q hV).div_const c)
    convert h using 1
    change (deriv C (V q)/c).re = (I*deriv C (V q)/c).im
    rw [mul_div_assoc,Complex.I_mul_im]
  have hRhoBound (q : ℝ) (hq : q ∈ J) : |ρ q| ≤ v/1600 := by
    have hSmall : ‖V q-s‖ ≤ v/2000 := by linarith only [hNorm q hq,hv]
    have hCore := dysonMorseCoordinate_enlarged_core_bounds x ht hv hMass G hG hSrc hSmall
    have hIm := Complex.abs_im_le_norm (C (V q)/c)
    rw [norm_div,hc,div_one] at hIm
    exact hIm.trans hCore.2.1
  refine ⟨hRho,hRho',hDeriv,?_,?_,?_,?_⟩
  · intro q hq
    simpa only [neg_div] using abs_le.mp (hRhoBound q hq)
  · intro q hq
    exact re_dysonMorse_forward_vertical_projection_ge x ht hv hMass c hc hcRe (hMem400 q hq)
  · intro q hq
    have hSmall : ‖V q-s‖ ≤ v/8000 := by linarith only [hNorm q hq,hv]
    rw [dysonGlobalMorsePatch_eq_axis_on_core x hv G c quadraticDescentCompression hSmall,
      quadraticDescentCompression_zero]
    congr 1
    change c*(((C (V q)/c).im:ℂ)*I) = ((C (V q)/c).im:ℂ)*(I*c)
    ring
  · intro q hq
    apply hTarget
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      norm_mul,Complex.norm_I,hc,one_mul,mul_one]
    exact hRhoBound q hq

end
end AggarwalHuang
