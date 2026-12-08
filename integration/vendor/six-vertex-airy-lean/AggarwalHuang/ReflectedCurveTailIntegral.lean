import AggarwalHuang.ReflectedResolventPotential
import AggarwalHuang.PotentialDominatedTailIntegral

/-! # A genuine reflected Cauchy tail is controlled by height divided by distance -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem integrable_reflected_curve_resolvent_tail_and_integral_norm_le
    {a R : ℝ} (hR : 0 < R) (U V : ℝ → ℂ) (w : ℂ)
    (hUC : ContinuousOn U (Ici a)) (hVC : ContinuousOn V (Ici a))
    (hD : ∀ q : ℝ,a < q → HasDerivAt U (V q) q)
    (hHeight : ∀ q ∈ Ici a,0 ≤ (U q).im)
    (hFar : ∀ q ∈ Ici a,(U q).re ≤ -R)
    (hVI : ∀ q ∈ Ici a,(V q).im ≤ 0)
    (hCone : ∀ q ∈ Ici a,‖V q‖ ≤ 2*(-(V q).re)) (hW : |w.re| ≤ R/2) :
    let g := fun q => V q/(w-U q)-conj (V q)/(w-conj (U q))
    IntegrableOn g (Ioi a) volume ∧
      (∫ q in Ioi a,‖g q‖) ≤ 16*((U a).im/(-(U a).re)) := by
  intro g
  let u := fun q => -(U q).re
  let f := fun q => (U q).im/u q
  let f' := fun q => -((-(V q).im)/u q+(U q).im*(-(V q).re)/(u q)^2)
  have hPos (q : ℝ) (hq : q ∈ Ici a) : 0 < u q := by
    dsimp only [u]
    linarith only [hFar q hq,hR]
  have hReNeg (q : ℝ) (hq : q ∈ Ici a) : (U q).re < 0 := neg_pos.mp (hPos q hq)
  have huC : ContinuousOn u (Ici a) := (Complex.continuous_re.comp_continuousOn hUC).neg
  have hImC : ContinuousOn (fun q => (U q).im) (Ici a) := Complex.continuous_im.comp_continuousOn hUC
  have hVRe : ContinuousOn (fun q => -(V q).re) (Ici a) := (Complex.continuous_re.comp_continuousOn hVC).neg
  have hVIm : ContinuousOn (fun q => -(V q).im) (Ici a) := (Complex.continuous_im.comp_continuousOn hVC).neg
  have hf : ContinuousOn f (Ici a) := hImC.div huC (fun q hq => (hPos q hq).ne')
  have hf' : ContinuousOn f' (Ici a) :=
    ((hVIm.div huC (fun q hq => (hPos q hq).ne')).add
      ((hImC.mul hVRe).div (huC.pow 2) (fun q hq => pow_ne_zero _ (hPos q hq).ne'))).neg
  have hPole (q : ℝ) (hq : q ∈ Ici a) : w-U q ≠ 0 ∧ w-conj (U q) ≠ 0 := by
    have hLow : -(R/2) ≤ w.re := (abs_le.mp hW).1
    constructor
    · intro he
      have h := congrArg Complex.re he
      simp only [Complex.sub_re,Complex.zero_re] at h
      linarith only [h,hLow,hFar q hq,hR]
    · intro he
      have h := congrArg Complex.re he
      simp only [Complex.sub_re,Complex.conj_re,Complex.zero_re] at h
      linarith only [h,hLow,hFar q hq,hR]
  have hg : ContinuousOn g (Ici a) :=
    (hVC.div (continuousOn_const.sub hUC) (fun q hq => (hPole q hq).1)).sub
      ((Complex.continuous_conj.comp_continuousOn hVC).div
        (continuousOn_const.sub (Complex.continuous_conj.comp_continuousOn hUC)) (fun q hq => (hPole q hq).2))
  have hFD (q : ℝ) (hq : a < q) : HasDerivAt f (f' q) q :=
    hasDerivAt_height_over_negative_re (hD q hq) (hReNeg q hq.le)
  have hNonneg (q : ℝ) (hq : q ∈ Ici a) : 0 ≤ f q := div_nonneg (hHeight q hq) (hPos q hq).le
  have hDom (q : ℝ) (hq : q ∈ Ici a) : ‖g q‖ ≤ 16*(-f' q) := by
    have hWq : |w.re| ≤ (-(U q).re)/2 := by linarith only [hW,hFar q hq]
    have h := norm_weighted_reflected_resolvent_le_height_potential (hReNeg q hq) (hHeight q hq)
      (hVI q hq) (hCone q hq) hWq
    simpa only [g,f',u,neg_neg] using h
  exact integrableOn_Ioi_and_integral_norm_le_of_potential_derivative (by norm_num : (0:ℝ) ≤ 16)
    g f f' hg hf hf' hFD hNonneg hDom

end
end AggarwalHuang
