import AggarwalHuang.LowerHeightSourceExtension
import AggarwalHuang.DysonLowDescentVelocity

/-!
# The actual source endpoint derivative of the lower height graph

True descending phase velocities supply all inverse-height derivative
hypotheses. The verified source velocity limit gives the right derivative
at height zero of the genuine source extension.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dyson_lowHeight_sourceEndpoint_right_derivative {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hJ : ∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im)
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0))
    (i : Fin (m+1)) (hNode : Tendsto W atTop (𝓝 (x i:ℂ))) (L : ℂ)
    (hVelocity : Tendsto (fun q : Ioi (0:ℝ) =>
      let V := -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (W q))⁻¹
      V/(V.im:ℂ)) atTop (𝓝 L)) :
    HasDerivWithinAt (lowerHeightSourceExtension W hStrict hEnd hTop
      (stieltjesSpectralPoint u v) (x i:ℂ)) L (Ioi 0) 0 := by
  let s := stieltjesSpectralPoint u v
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let Z := positiveCurveExtension W s
  let V := fun q : ℝ => -(deriv Φ (Z q))⁻¹
  have hNeg (q : Ioi (0:ℝ)) : Φ (W q)=Φ s+(q.val:ℂ)*((-1:ℝ):ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hPhase q
  have hDeriv (q : ℝ) (hq : 0 < q) : HasDerivAt Z (V q) q := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using
      hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass (σ := -1)
        (by norm_num) W hUpper hNeg hq
  have hVIm (q : ℝ) (hq : 0 < q) : (V q).im < 0 := by
    have h := im_negative_inv_deriv_finiteDysonPhase_neg_of_mass_gt x ht (dysonGraphEdge t x u v)
      (hUpper ⟨q,hq⟩) (hJ ⟨q,hq⟩)
    simpa only [V,Z,positiveCurveExtension_of_pos W s hq] using h
  have hNorm : Tendsto (fun q : Ioi (0:ℝ) => V q.val/((V q.val).im:ℂ)) atTop (𝓝 L) := by
    simpa only [V,Z,positiveCurveExtension_of_pos W s (show 0 < _ from Subtype.property _)] using hVelocity
  exact hasDerivWithinAt_lowerHeightSourceExtension_zero W hStrict hEnd hTop s (x i:ℂ) V L
    hv hNode hDeriv hVIm hNorm

end
end AggarwalHuang
