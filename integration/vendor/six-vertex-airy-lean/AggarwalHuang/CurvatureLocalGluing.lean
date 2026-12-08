import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Quantitative gluing of local curvature approximations

This is the deterministic interpolation used in Section 17.1.
-/

namespace AggarwalHuang

open Set

noncomputable section

/-- The first derivatives on an overlap are close by the mean value
theorem and the bound on their second derivatives. -/
theorem localCurvature_derivative_difference_le {f g : ℝ → ℝ} {a b ε θ κ : ℝ}
    (hab : a < b) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hValue : ∀ t ∈ Icc a b, |f t - g t| ≤ ε)
    (hF : ∀ t ∈ Icc a b, |deriv (deriv f) t + κ| ≤ θ)
    (hG : ∀ t ∈ Icc a b, |deriv (deriv g) t + κ| ≤ θ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |deriv f t - deriv g t| ≤ 2*ε/(b-a)+2*θ*(b-a) := by
  let F := fun t => f t-g t
  let D := fun t => deriv f t-deriv g t
  have hDiff (s : ℝ) : HasDerivAt F (D s) s :=
    ((hf.differentiable (by norm_num) s).hasDerivAt).sub
      ((hg.differentiable (by norm_num) s).hasDerivAt)
  have hf' : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hg' : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hDer (s : ℝ) : HasDerivAt D (deriv (deriv f) s-deriv (deriv g) s) s :=
    (hf' s).hasDerivAt.sub (hg' s).hasDerivAt
  obtain ⟨s,hs,hSlope⟩ := exists_hasDerivAt_eq_slope F D hab
    (hf.continuous.sub hg.continuous).continuousOn (fun s _ => hDiff s)
  have hSlopeBound : |D s| ≤ 2*ε/(b-a) := by
    rw [hSlope,abs_div,abs_of_pos (sub_pos.mpr hab)]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hab).le
    simpa only [F,two_mul] using (abs_sub _ _).trans (add_le_add (hValue b ⟨hab.le,le_rfl⟩)
      (hValue a ⟨le_rfl,hab.le⟩))
  have hSecond (u : ℝ) (hu : u ∈ Icc a b) :
      |deriv (deriv f) u-deriv (deriv g) u| ≤ 2*θ := by
    have H := (abs_sub (deriv (deriv f) u+κ) (deriv (deriv g) u+κ)).trans
      (add_le_add (hF u hu) (hG u hu))
    simpa only [add_sub_add_right_eq_sub,two_mul] using H
  have hChange : |D t-D s| ≤ 2*θ*|t-s| := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hDer u).hasDerivWithinAt) (fun u hu => by
        simpa only [Real.norm_eq_abs] using hSecond u hu) (convex_Icc a b)
      (show s ∈ Icc a b from ⟨hs.1.le,hs.2.le⟩) ht
    simpa only [Real.norm_eq_abs] using H
  have hθ : 0 ≤ θ := (abs_nonneg _).trans (hF t ht)
  have hDist : |t-s| ≤ b-a := abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩
  have H := (abs_add_le (D t-D s) (D s)).trans
    (add_le_add (hChange.trans (mul_le_mul_of_nonneg_left hDist (by positivity))) hSlopeBound)
  change |D t| ≤ _
  rw [sub_add_cancel] at H
  linarith only [H]

def localCurvatureBlend (ψ f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ψ t*f t+(1-ψ t)*g t

theorem hasDerivAt_localCurvatureBlend {ψ f g : ℝ → ℝ} {p f₁ g₁ t : ℝ}
    (hψ : HasDerivAt ψ p t) (hf : HasDerivAt f f₁ t) (hg : HasDerivAt g g₁ t) :
    HasDerivAt (localCurvatureBlend ψ f g)
      (p*(f t-g t)+ψ t*f₁+(1-ψ t)*g₁) t := by
  convert (hψ.mul hf).add ((hψ.const_sub 1).mul hg) using 1
  · rfl
  · ring

theorem hasDerivAt_deriv_localCurvatureBlend {ψ f g : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t : ℝ) :
    HasDerivAt (deriv (localCurvatureBlend ψ f g))
      (deriv (deriv ψ) t*(f t-g t)+2*deriv ψ t*(deriv f t-deriv g t)+
        ψ t*deriv (deriv f) t+(1-ψ t)*deriv (deriv g) t) t := by
  have hD (u : ℝ) : deriv (localCurvatureBlend ψ f g) u =
      deriv ψ u*(f u-g u)+ψ u*deriv f u+(1-ψ u)*deriv g u :=
    (hasDerivAt_localCurvatureBlend ((hψ.differentiable (by norm_num) u).hasDerivAt)
      ((hf.differentiable (by norm_num) u).hasDerivAt)
      ((hg.differentiable (by norm_num) u).hasDerivAt)).deriv
  have hψ' : Differentiable ℝ (deriv ψ) :=
    hψ.differentiable_deriv_two
  have hf' : Differentiable ℝ (deriv f) :=
    hf.differentiable_deriv_two
  have hg' : Differentiable ℝ (deriv g) :=
    hg.differentiable_deriv_two
  rw [show deriv (localCurvatureBlend ψ f g) =
    (fun u => deriv ψ u*(f u-g u)+ψ u*deriv f u+(1-ψ u)*deriv g u) from funext hD]
  have H := (((hψ' t).hasDerivAt.mul
    ((hf.differentiable (by norm_num) t).hasDerivAt.sub (hg.differentiable (by norm_num) t).hasDerivAt)).add
    ((hψ.differentiable (by norm_num) t).hasDerivAt.mul (hf' t).hasDerivAt)).add
    (((hψ.differentiable (by norm_num) t).hasDerivAt.const_sub 1).mul (hg' t).hasDerivAt)
  convert H using 1
  simp only [Pi.sub_apply]
  ring

theorem localCurvatureBlend_error {ψ f g X : ℝ → ℝ} {t ε : ℝ}
    (hψ₀ : 0 ≤ ψ t) (hψ₁ : ψ t ≤ 1)
    (hf : |f t-X t| ≤ ε) (hg : |g t-X t| ≤ ε) :
    |localCurvatureBlend ψ f g t-X t| ≤ ε := by
  have hEq : localCurvatureBlend ψ f g t-X t = ψ t*(f t-X t)+(1-ψ t)*(g t-X t) := by
    unfold localCurvatureBlend
    ring
  rw [hEq]
  calc
    _ ≤ ψ t*|f t-X t|+(1-ψ t)*|g t-X t| := by
      simpa only [abs_mul,abs_of_nonneg hψ₀,abs_of_nonneg (sub_nonneg.mpr hψ₁)] using abs_add_le (ψ t*(f t-X t)) ((1-ψ t)*(g t-X t))
    _ ≤ ψ t*ε+(1-ψ t)*ε :=
      add_le_add (mul_le_mul_of_nonneg_left hf hψ₀)
        (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hψ₁))
    _ = ε := by ring

theorem localCurvatureBlend_error_lt {ψ f g X : ℝ → ℝ} {t ε : ℝ}
    (hψ₀ : 0 ≤ ψ t) (hψ₁ : ψ t ≤ 1)
    (hf : |f t-X t| < ε) (hg : |g t-X t| < ε) :
    |localCurvatureBlend ψ f g t-X t| < ε := by
  let ε₀ := max |f t-X t| |g t-X t|
  exact (localCurvatureBlend_error hψ₀ hψ₁ (le_max_left _ _) (le_max_right _ _)).trans_lt
    (max_lt hf hg)

theorem localCurvatureBlend_curvature_error {ψ f g : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {a b ε θ κ D₁ D₂ t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hψ₀ : 0 ≤ ψ t) (hψ₁ : ψ t ≤ 1)
    (hD₁ : |deriv ψ t| ≤ D₁) (hD₂ : |deriv (deriv ψ) t| ≤ D₂)
    (hValue : ∀ s ∈ Icc a b, |f s-g s| ≤ ε)
    (hF : ∀ s ∈ Icc a b, |deriv (deriv f) s+κ| ≤ θ)
    (hG : ∀ s ∈ Icc a b, |deriv (deriv g) s+κ| ≤ θ) :
    |deriv (deriv (localCurvatureBlend ψ f g)) t+κ| ≤
      D₂*ε+2*D₁*(2*ε/(b-a)+2*θ*(b-a))+θ := by
  rw [(hasDerivAt_deriv_localCurvatureBlend hψ hf hg t).deriv]
  have hEq : deriv (deriv ψ) t*(f t-g t)+2*deriv ψ t*(deriv f t-deriv g t)+
      ψ t*deriv (deriv f) t+(1-ψ t)*deriv (deriv g) t+κ =
      deriv (deriv ψ) t*(f t-g t)+2*deriv ψ t*(deriv f t-deriv g t)+
      (ψ t*(deriv (deriv f) t+κ)+(1-ψ t)*(deriv (deriv g) t+κ)) := by ring
  rw [hEq]
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hValue t ht)
  have hD₀ : 0 ≤ D₁ := (abs_nonneg _).trans hD₁
  have hFirst : |deriv (deriv ψ) t*(f t-g t)| ≤ D₂*ε := by
    rw [abs_mul]
    exact mul_le_mul hD₂ (hValue t ht) (abs_nonneg _) ((abs_nonneg _).trans hD₂)
  have hSecond : |2*deriv ψ t*(deriv f t-deriv g t)| ≤
      2*D₁*(2*ε/(b-a)+2*θ*(b-a)) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hD₁ (by norm_num))
      (localCurvature_derivative_difference_le hab hf hg hValue hF hG ht)
      (abs_nonneg _) (by positivity)
  have hThird : |ψ t*(deriv (deriv f) t+κ)+(1-ψ t)*(deriv (deriv g) t+κ)| ≤ θ := by
    calc
      _ ≤ |ψ t*(deriv (deriv f) t+κ)|+|(1-ψ t)*(deriv (deriv g) t+κ)| := abs_add_le _ _
      _ = ψ t*|deriv (deriv f) t+κ|+(1-ψ t)*|deriv (deriv g) t+κ| := by
        rw [abs_mul,abs_mul,abs_of_nonneg hψ₀,abs_of_nonneg (sub_nonneg.mpr hψ₁)]
      _ ≤ ψ t*θ+(1-ψ t)*θ := add_le_add (mul_le_mul_of_nonneg_left (hF t ht) hψ₀)
        (mul_le_mul_of_nonneg_left (hG t ht) (sub_nonneg.mpr hψ₁))
      _ = θ := by ring
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hFirst hSecond) hThird)

end

end AggarwalHuang
