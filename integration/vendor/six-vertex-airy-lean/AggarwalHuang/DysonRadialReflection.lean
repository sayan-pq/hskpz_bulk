import AggarwalHuang.DysonGlobalRadialAscent

/-! # Orientation under reflection of a radial contour parameter -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem differentiable_negParameter (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) :
    Differentiable ℝ (fun r : ℝ => S (-r)) :=
  hDiff.comp (differentiable_id.neg)

theorem deriv_negParameter (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (r : ℝ) :
    deriv (fun q : ℝ => S (-q)) r= -deriv S (-r) := by
  simpa only [Function.comp_def,neg_one_smul] using
    ((hDiff (-r)).hasDerivAt.scomp r (hasDerivAt_neg r)).deriv

theorem continuous_deriv_negParameter (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) :
    Continuous (deriv (fun r : ℝ => S (-r))) := by
  have hEq : deriv (fun r : ℝ => S (-r))=(fun r => -deriv S (-r)) :=
    funext (deriv_negParameter S hDiff)
  rw [hEq]
  exact (hDeriv.comp continuous_neg).neg

theorem integral_negParameter_eq {S : ℝ → ℂ} (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) (a b : ℝ) (f : ℂ → ℂ) :
    (c1DysonContourArc (fun r : ℝ => S (-r)) (differentiable_negParameter S hDiff)
      (continuous_deriv_negParameter S hDiff hDeriv) a b).integral f=
      -(c1DysonContourArc S hDiff hDeriv (-b) (-a)).integral f := by
  unfold DysonContourArc.integral c1DysonContourArc
  simp only [deriv_negParameter S hDiff,neg_mul]
  rw [intervalIntegral.integral_neg]
  congr 1
  exact intervalIntegral.integral_comp_neg (fun r => deriv S r*f (S r))

end
end AggarwalHuang
