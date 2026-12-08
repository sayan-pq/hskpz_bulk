import AggarwalHuang.ContinuumEdgeCharacteristic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Taylor cancellation and edge derivatives in Section 10.4

At the characteristic of the edge, the constant and linear terms of
the spatial expansion cancel. The real edge identities independently
determine the first and second derivatives of the holomorphic
coordinate function along the edge.
-/

namespace AggarwalHuang

open Filter Complex
open scoped Topology

noncomputable section

/-- Differentiating (10.37). The two occurrences of the edge velocity
cancel. -/
theorem characteristicEdge_derivative {γ γ₁ : ℝ → ℝ} {t t₀ g₂ : ℝ}
    (hγ : HasDerivAt γ (γ₁ t) t) (hγ₁ : HasDerivAt γ₁ g₂ t) :
    HasDerivAt (fun u => γ u - (u-t₀)*γ₁ u) (-(t-t₀)*g₂) t := by
  convert hγ.sub (((hasDerivAt_id t).sub_const t₀).mul hγ₁) using 1
  · rfl
  · simp only [id_eq]
    ring

theorem characteristicEdge_firstDerivative {γ γ₁ f : ℝ → ℝ} {t t₀ g₂ f₁ : ℝ}
    (hs : 0 < t-t₀) (hg₂ : g₂ ≠ 0)
    (hγ : HasDerivAt γ (γ₁ t) t) (hγ₁ : HasDerivAt γ₁ g₂ t)
    (hf : HasDerivAt f f₁ (γ t - (t-t₀)*γ₁ t))
    (hEdge : (fun u => f (γ u - (u-t₀)*γ₁ u)) =ᶠ[𝓝 t] γ₁) :
    f₁ = -(t-t₀)⁻¹ := by
  let ξ (u : ℝ) := γ u-(u-t₀)*γ₁ u
  have hξ : HasDerivAt ξ (-(t-t₀)*g₂) t := characteristicEdge_derivative hγ hγ₁
  have hd : HasDerivAt (fun u => f (ξ u)) (f₁*(-(t-t₀)*g₂)) t := hf.comp t hξ
  have hId := (hd.congr_of_eventuallyEq hEdge.symm).unique hγ₁
  have hz : -(t-t₀)*g₂ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs.ne') hg₂
  apply (mul_right_cancel₀ hz)
  rw [hId]
  field_simp

/-- The second derivative identity of (10.41). It follows by
differentiating the first derivative identity along the edge. -/
theorem characteristicEdge_secondDerivative
    {ξ f₁ : ℝ → ℝ} {t t₀ g₂ f₂ : ℝ}
    (hs : 0 < t-t₀) (hg₂ : g₂ ≠ 0)
    (hξ : HasDerivAt ξ (-(t-t₀)*g₂) t)
    (hf₁ : HasDerivAt f₁ f₂ (ξ t))
    (hRel : (fun u => f₁ (ξ u)) =ᶠ[𝓝 t] (fun u => -(u-t₀)⁻¹)) :
    f₂ = -((t-t₀)^3*g₂)⁻¹ := by
  have hd : HasDerivAt (fun u => f₁ (ξ u)) (f₂*(-(t-t₀)*g₂)) t := hf₁.comp t hξ
  have hi : HasDerivAt (fun u : ℝ => -(u-t₀)⁻¹) (((t-t₀)^2)⁻¹) t := by
    convert ((hasDerivAt_inv hs.ne').comp t ((hasDerivAt_id t).sub_const t₀)).neg using 1
    · rfl
    · simp only [id_eq, div_eq_mul_inv, neg_neg, mul_one]
  have hId := (hd.congr_of_eventuallyEq hRel.symm).unique hi
  have hz : -(t-t₀)*g₂ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs.ne') hg₂
  apply (mul_right_cancel₀ hz)
  rw [hId]
  field_simp

/-- Extracting the leading quadratic equation and the density relation
from (10.48) and (10.52), including the cubic error in (10.51). -/
theorem characteristic_quadratic_of_taylor
    {F : ℂ → ℂ} {w : ℂ} {ξ γ x s c ρ M C S : ℝ} (hr : 0 < γ-x)
    (hs : 0 < s) (hc : 0 < c) (hsS : s ≤ S) (hM : 0 ≤ M)
    (hX : (x:ℂ) = (ξ:ℂ)+w+(s:ℂ)*F ((ξ:ℂ)+w))
    (hEdge : (γ:ℂ) = (ξ:ℂ)+(s:ℂ)*F (ξ:ℂ))
    (hρ : ρ = (F ((ξ:ℂ)+w)).im / Real.pi)
    (hW : ‖w‖ ≤ C*Real.sqrt (γ-x))
    (hTaylor : ‖F ((ξ:ℂ)+w) -
      (F (ξ:ℂ) + ((-s⁻¹:ℝ):ℂ)*w + (((4*c*s^3)⁻¹:ℝ):ℂ)*w^2)‖ ≤ M*‖w‖^3) :
    ∃ E : ℂ, ((γ-x:ℝ):ℂ) = -(((4*c*s^2)⁻¹:ℝ):ℂ)*w^2-E ∧
      ‖E‖ ≤ (S*M*C^3)*(γ-x)^(3/2:ℝ) ∧ ρ = -w.im/(Real.pi*s) := by
  let R := F ((ξ:ℂ)+w) -
    (F (ξ:ℂ) + ((-s⁻¹:ℝ):ℂ)*w + (((4*c*s^3)⁻¹:ℝ):ℂ)*w^2)
  let E := (s:ℂ)*R
  have hLin : (s:ℂ)*((-s⁻¹:ℝ):ℂ) = -1 := by
    exact_mod_cast (show s*(-s⁻¹) = -1 by field_simp)
  have hQuad : (s:ℂ)*(((4*c*s^3)⁻¹:ℝ):ℂ) = (((4*c*s^2)⁻¹:ℝ):ℂ) := by
    exact_mod_cast (show s*(4*c*s^3)⁻¹ = (4*c*s^2)⁻¹ by field_simp)
  refine ⟨E,?_,?_,?_⟩
  · rw [Complex.ofReal_sub,hEdge,hX]
    unfold E R
    ring_nf at hLin hQuad ⊢
    linear_combination -w*hLin - w^2*hQuad
  · have hS : ‖E‖ = s*‖R‖ := by
      unfold E
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le]
    have hW' := pow_le_pow_left₀ (norm_nonneg w) hW 3
    have hRpow : (Real.sqrt (γ-x))^3 = (γ-x)^(3/2:ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hr.le]
      norm_num
    rw [mul_pow,hRpow] at hW'
    have hTaylor' : ‖R‖ ≤ M*‖w‖^3 := hTaylor
    calc
      _ = s*‖R‖ := hS
      _ ≤ S*‖R‖ := mul_le_mul_of_nonneg_right hsS (norm_nonneg R)
      _ ≤ S*(M*(C^3*(γ-x)^(3/2:ℝ))) :=
        mul_le_mul_of_nonneg_left
          (hTaylor'.trans (mul_le_mul_of_nonneg_left hW' hM)) (hs.le.trans hsS)
      _ = _ := by ring
  · have hi := congrArg Complex.im hX
    simp only [Complex.ofReal_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      zero_add,zero_mul,add_zero] at hi
    rw [hρ]
    have hi' : (F ((ξ:ℂ)+w)).im = -w.im/s := (eq_div_iff hs.ne').mpr (by linarith only [hi])
    rw [hi']
    ring

end

end AggarwalHuang
