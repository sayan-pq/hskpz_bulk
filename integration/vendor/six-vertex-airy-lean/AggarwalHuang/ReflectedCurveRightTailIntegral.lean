import AggarwalHuang.ReflectedCurveTailIntegral

/-! # Right reflected Cauchy tails by exact conjugate reflection -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

theorem integrable_reflected_curve_resolvent_right_tail_and_integral_norm_le
    {a R : ℝ} (hR : 0 < R) (U V : ℝ → ℂ) (w : ℂ)
    (hUC : ContinuousOn U (Ici a)) (hVC : ContinuousOn V (Ici a))
    (hD : ∀ q : ℝ,a < q → HasDerivAt U (V q) q)
    (hHeight : ∀ q ∈ Ici a,0 ≤ (U q).im)
    (hFar : ∀ q ∈ Ici a,R ≤ (U q).re)
    (hVI : ∀ q ∈ Ici a,(V q).im ≤ 0)
    (hCone : ∀ q ∈ Ici a,‖V q‖ ≤ 2*(V q).re) (hW : |w.re| ≤ R/2) :
    let g := fun q => V q/(w-U q)-conj (V q)/(w-conj (U q))
    IntegrableOn g (Ioi a) volume ∧
      (∫ q in Ioi a,‖g q‖) ≤ 16*((U a).im/(U a).re) := by
  intro g
  let U' := fun q => -conj (U q)
  let V' := fun q => -conj (V q)
  let w' := -conj w
  have hD' (q : ℝ) (hq : a < q) : HasDerivAt U' (V' q) q := by
    have h : HasDerivAt (fun r => conj (U r)) (conj (V q)) q :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt q (hD q hq)
    simpa only [Pi.neg_apply] using h.neg
  have h := integrable_reflected_curve_resolvent_tail_and_integral_norm_le hR U' V' w'
    (Complex.continuous_conj.comp_continuousOn hUC).neg
    (Complex.continuous_conj.comp_continuousOn hVC).neg hD'
    (fun q hq => by simpa only [U',Complex.neg_im,Complex.conj_im,neg_neg] using hHeight q hq)
    (fun q hq => by dsimp only [U',Complex.neg_re,Complex.conj_re];linarith only [hFar q hq])
    (fun q hq => by simpa only [V',Complex.neg_im,Complex.conj_im,neg_neg] using hVI q hq)
    (fun q hq => by simpa only [V',norm_neg,Complex.norm_conj,Complex.neg_re,Complex.conj_re,neg_neg] using hCone q hq)
    (by simpa only [w',Complex.neg_re,Complex.conj_re,abs_neg] using hW)
  have hEq (q : ℝ) :
      V' q/(w'-U' q)-conj (V' q)/(w'-conj (U' q))=conj (g q) := by
    dsimp only [U',V',w',g]
    simp only [map_sub,map_div₀,map_neg,Complex.conj_conj]
    rw [show -conj w- -conj (U q)= -(conj w-conj (U q)) by ring,
      show -conj w- -(U q)= -(conj w-U q) by ring]
    simp only [neg_div_neg_eq]
  have hInt : IntegrableOn (fun q => conj (g q)) (Ioi a) volume :=
    h.1.congr (ae_of_all _ hEq)
  have hGI : IntegrableOn g (Ioi a) volume := by
    have hConj := Complex.conjCLE.toContinuousLinearMap.integrable_comp hInt
    change Integrable (fun q => conj (conj (g q))) (volume.restrict (Ioi a)) at hConj
    simpa only [Complex.conj_conj] using hConj
  refine ⟨hGI,?_⟩
  have hNorm : (fun q => ‖V' q/(w'-U' q)-conj (V' q)/(w'-conj (U' q))‖)=fun q => ‖g q‖ := by
    funext q
    rw [hEq,Complex.norm_conj]
  simpa only [hNorm,U',Complex.neg_im,Complex.neg_re,Complex.conj_im,Complex.conj_re,neg_neg] using h.2

end
end AggarwalHuang
