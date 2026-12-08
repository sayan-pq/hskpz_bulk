import AggarwalHuang.InverseHeightLinearization
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Affine invariances of the inverse-height equation
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem secondDeriv_affine_change {f : ℝ → ℝ} (a b c q d x : ℝ)
    (hf : ContDiffAt ℝ 2 f (a*x+b)) :
    deriv (deriv (fun t => c*f (a*t+b)+q*t+d)) x =
      c*a^2*deriv (deriv f) (a*x+b) := by
  have hA (t : ℝ) : HasDerivAt (fun t : ℝ => a*t+b) a t := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id t).const_mul a).add_const b
  have hNear : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 f (a*t+b) :=
    (hA x).continuousAt.tendsto.eventually (hf.eventually (by norm_num))
  have hD : deriv (fun t => c*f (a*t+b)+q*t+d) =ᶠ[𝓝 x]
      (fun t => c*a*deriv f (a*t+b)+q) := by
    filter_upwards [hNear] with t ht
    have h := ((((ht.differentiableAt (by norm_num)).hasDerivAt.comp t (hA t)).const_mul c).add
      ((hasDerivAt_id t).const_mul q)).add_const d
    convert h.deriv using 1
    · rfl
    · simp only [id_eq,mul_one]
      ring
  have hD2 := (((contDiffAt_deriv_differentiable hf).hasDerivAt.comp x (hA x)).const_mul (c*a)).add_const q
  rw [hD.deriv_eq]
  convert hD2.deriv using 1
  · rfl
  · ring

def inverseHeightAffineChange (F : ℝ × ℝ → ℝ) (a b c t₀ y₀ q d : ℝ) (p : ℝ × ℝ) : ℝ :=
  c*F (a*p.1+t₀,b*p.2+y₀)+q*p.1+d

theorem inverseHeightPartialY_affineChange {F : ℝ × ℝ → ℝ}
    (a b c t₀ y₀ q d : ℝ) (p : ℝ × ℝ)
    (hF : ContDiffAt ℝ 2 F (a*p.1+t₀,b*p.2+y₀)) :
    inverseHeightPartialY (inverseHeightAffineChange F a b c t₀ y₀ q d) p =
      c*b*inverseHeightPartialY F (a*p.1+t₀,b*p.2+y₀) := by
  have hFy : ContDiffAt ℝ 2 (fun y : ℝ => F (a*p.1+t₀,y)) (b*p.2+y₀) :=
    hF.comp (b*p.2+y₀) (contDiffAt_const.prodMk contDiffAt_id)
  have hA : HasDerivAt (fun y : ℝ => b*y+y₀) b p.2 := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id p.2).const_mul b).add_const y₀
  have h := (((hFy.differentiableAt (by norm_num)).hasDerivAt.comp p.2 hA).const_mul c).add_const (q*p.1+d)
  unfold inverseHeightPartialY inverseHeightAffineChange
  convert h.deriv using 1 <;> simp only [Function.comp_def,add_assoc] <;> ring

set_option maxHeartbeats 700000 in
theorem inverseHeightSecondT_affineChange {F : ℝ × ℝ → ℝ}
    (a b c t₀ y₀ q d : ℝ) (p : ℝ × ℝ)
    (hF : ContDiffAt ℝ 2 F (a*p.1+t₀,b*p.2+y₀)) :
    inverseHeightSecondT (inverseHeightAffineChange F a b c t₀ y₀ q d) p =
      c*a^2*inverseHeightSecondT F (a*p.1+t₀,b*p.2+y₀) := by
  have hPath : ContDiffAt ℝ 2 (fun t : ℝ => (t,b*p.2+y₀)) (a*p.1+t₀) := by fun_prop
  have hFt := hF.comp (a*p.1+t₀) hPath
  have h := secondDeriv_affine_change (f := fun t => F (t,b*p.2+y₀)) a t₀ c q d p.1 hFt
  exact h

theorem inverseHeightSecondY_affineChange {F : ℝ × ℝ → ℝ}
    (a b c t₀ y₀ q d : ℝ) (p : ℝ × ℝ)
    (hF : ContDiffAt ℝ 2 F (a*p.1+t₀,b*p.2+y₀)) :
    inverseHeightSecondY (inverseHeightAffineChange F a b c t₀ y₀ q d) p =
      c*b^2*inverseHeightSecondY F (a*p.1+t₀,b*p.2+y₀) := by
  have h := secondDeriv_affine_change b y₀ c 0 (q*p.1+d) p.2
    (hF.comp (b*p.2+y₀) (contDiffAt_const.prodMk contDiffAt_id))
  simpa only [zero_mul,add_zero,inverseHeightSecondY,inverseHeightAffineChange,add_assoc,Function.comp_def] using h

theorem SatisfiesInverseHeightEquation.affineChange {F : ℝ × ℝ → ℝ}
    (a b c t₀ y₀ q d : ℝ) (p : ℝ × ℝ)
    (hb : b ≠ 0) (hc : c ≠ 0) (hScale : c^4*a^2*b^2 = 1)
    (hF : ContDiffAt ℝ 2 F (a*p.1+t₀,b*p.2+y₀))
    (hEq : SatisfiesInverseHeightEquation F (a*p.1+t₀,b*p.2+y₀)) :
    SatisfiesInverseHeightEquation (inverseHeightAffineChange F a b c t₀ y₀ q d) p := by
  unfold SatisfiesInverseHeightEquation at hEq ⊢
  rw [inverseHeightPartialY_affineChange _ _ _ _ _ _ _ _ hF,
    inverseHeightSecondT_affineChange _ _ _ _ _ _ _ _ hF,
    inverseHeightSecondY_affineChange _ _ _ _ _ _ _ _ hF]
  have hCoeff : (c*b)⁻¹^4*c*b^2 = c*a^2 := by
    field_simp [hc,hb]
    nlinarith only [hScale]
  rw [mul_inv,mul_pow]
  calc
    _ = c*a^2*(inverseHeightSecondT F (a*p.1+t₀,b*p.2+y₀)+
        Real.pi^2*(inverseHeightPartialY F (a*p.1+t₀,b*p.2+y₀))⁻¹^4*
          inverseHeightSecondY F (a*p.1+t₀,b*p.2+y₀)) := by
      rw [mul_inv,mul_pow] at hCoeff
      linear_combination Real.pi^2*(inverseHeightPartialY F (a*p.1+t₀,b*p.2+y₀))⁻¹^4*
        inverseHeightSecondY F (a*p.1+t₀,b*p.2+y₀)*hCoeff
    _ = 0 := by rw [hEq,mul_zero]

theorem SatisfiesInverseHeightEquation.rescale {F : ℝ × ℝ → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t₀ y₀ q d : ℝ) (p : ℝ × ℝ)
    (hF : ContDiffAt ℝ 2 F (a*p.1+t₀,b*p.2+y₀))
    (hEq : SatisfiesInverseHeightEquation F (a*p.1+t₀,b*p.2+y₀)) :
    SatisfiesInverseHeightEquation
      (inverseHeightAffineChange F a b (Real.sqrt (a*b))⁻¹ t₀ y₀ q d) p := by
  have hS : 0 < Real.sqrt (a*b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hSq : (Real.sqrt (a*b))⁻¹^2*(a*b) = 1 := by
    calc
      _ = (Real.sqrt (a*b))⁻¹^2*(Real.sqrt (a*b))^2 :=
        congrArg (fun x => (Real.sqrt (a*b))⁻¹^2*x) (Real.sq_sqrt (mul_pos ha hb).le).symm
      _ = 1 := by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hS.ne')]
  apply hEq.affineChange a b (Real.sqrt (a*b))⁻¹ t₀ y₀ q d p hb.ne'
    (inv_ne_zero hS.ne') _ hF
  calc
    (Real.sqrt (a*b))⁻¹^4*a^2*b^2 = ((Real.sqrt (a*b))⁻¹^2*(a*b))^2 := by ring
    _ = 1 := by rw [hSq]; norm_num

theorem SatisfiesInverseHeightEquation.dilate {F : ℝ × ℝ → ℝ}
    {a : ℝ} (ha : a ≠ 0) (t₀ y₀ q d : ℝ) (p : ℝ × ℝ)
    (hF : ContDiffAt ℝ 2 F (a*p.1+t₀,a*p.2+y₀))
    (hEq : SatisfiesInverseHeightEquation F (a*p.1+t₀,a*p.2+y₀)) :
    SatisfiesInverseHeightEquation (inverseHeightAffineChange F a a a⁻¹ t₀ y₀ q d) p := by
  apply hEq.affineChange a a a⁻¹ t₀ y₀ q d p ha (inv_ne_zero ha) _ hF
  rw [show a⁻¹^4*a^2*a^2 = a⁻¹^4*a^4 by ring,← mul_pow,inv_mul_cancel₀ ha,one_pow]

end

end AggarwalHuang
