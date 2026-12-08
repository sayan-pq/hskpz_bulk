import AggarwalHuang.DysonCountConjugation
import Mathlib.Analysis.Calculus.LogDeriv

/-! # The Gaussian logarithmic derivative at every point outside the source nodes -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 600000

theorem gaussianInverseHeat_log_derivative_off_nodes {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) {z : ℂ} (hz : ∀ i,z ≠ (x i:ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    (F z)⁻¹*deriv F z=(z-(E:ℂ))/(t:ℂ)+∑ i,(z-(x i:ℂ))⁻¹ := by
  intro F
  let P : ℂ → ℂ := fun w => ∏ i : Fin n,(w-(x i:ℂ))
  let Q : ℂ → ℂ := fun w => (w-(E:ℂ))^2/((2*t:ℝ):ℂ)
  have hF : F=(fun w => P w*Complex.exp (Q w)) := by
    funext w
    simp only [F,P,Q,gaussianInverseHeatIntegrand,dysonStartingPolynomial,Lagrange.eval_nodal]
  have hP : P z ≠ 0 := by
    dsimp only [P]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hz i))
  have hPD : DifferentiableAt ℂ P z := by
    simpa only [P,id_eq] using DifferentiableAt.fun_finsetProd (u:=Finset.univ) (fun (i : Fin n) _ => (differentiableAt_id : DifferentiableAt ℂ (id : ℂ → ℂ) z).sub_const (x i:ℂ))
  have hQD : HasDerivAt Q ((z-(E:ℂ))/(t:ℂ)) z := by
    convert (((hasDerivAt_id z).sub_const (E:ℂ)).pow 2).div_const ((2*t:ℝ):ℂ) using 1
    · rfl
    · simp only [id_eq]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  have hLP : logDeriv P z=∑ i : Fin n,(z-(x i:ℂ))⁻¹ := by
    have h := logDeriv_fun_prod (s := Finset.univ) (f := fun (i : Fin n) (w : ℂ) => w-(x i:ℂ)) (x := z)
      (fun i _ => sub_ne_zero.mpr (hz i)) (fun i _ => differentiableAt_id.sub_const (x i:ℂ))
    simpa only [P,logDeriv_apply,deriv_sub_const,deriv_id'',one_div] using h
  have hLE : logDeriv (fun w => Complex.exp (Q w)) z=(z-(E:ℂ))/(t:ℂ) := by
    rw [logDeriv_apply,hQD.cexp.deriv]
    field_simp [Complex.exp_ne_zero (Q z)]
  rw [mul_comm]
  change logDeriv F z=_
  rw [hF]
  change logDeriv (P * fun w => Complex.exp (Q w)) z = _
  rw [logDeriv_mul z hP (Complex.exp_ne_zero (Q z)) hPD hQD.cexp.differentiableAt,hLP,hLE]
  ring

end
end AggarwalHuang
