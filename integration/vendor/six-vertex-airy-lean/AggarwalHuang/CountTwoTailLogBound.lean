import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The paired exponential tilts for the count concentration bound
-/

namespace AggarwalHuang

noncomputable section

/-- Paired tilts `log (1-p)` and `log (1+p)` cancel the mean in the
Poisson exponential-moment estimate. This is their quantitative exponent. -/
theorem count_two_tail_log_exponent {a b B : ℝ} (hA : 0 ≤ a) (hAB : a ≤ b)
    (hB : b ≤ B) (hBp : 0 < B) :
    let p := (b-a)/(2*B);
    -a*Real.log (1-p)-b*Real.log (1+p) ≤ -(b-a)^2/(4*B) := by
  intro p
  let g := b-a
  have hG : 0 ≤ g := sub_nonneg.mpr hAB
  have hGB : g ≤ B := by dsimp only [g]; linarith only [hA,hB]
  have hp : 0 ≤ p := div_nonneg hG (by positivity)
  have hp' : p ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*B)).mpr
    dsimp only [g] at hGB
    linarith only [hGB]
  have hm : 0 < 1-p := by linarith only [hp']
  have hplus : 0 < 1+p := by positivity
  have hD : 0 < 1-p^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-p by linarith only [hp']) (show 0 ≤ 1+p by positivity),
      mul_nonneg hp (show 0 ≤ 1/2-p by linarith only [hp'])]
  have hLogProd : Real.log (1-p^2)=Real.log (1-p)+Real.log (1+p) := by
    rw [show 1-p^2=(1-p)*(1+p) by ring,Real.log_mul hm.ne' hplus.ne']
  have hMinus : -Real.log (1-p^2) ≤ p^2/(1-p^2) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hD)
    rw [Real.log_inv] at h
    have hEq : (1-p^2)⁻¹-1=p^2/(1-p^2) := by field_simp; ring
    rwa [hEq] at h
  have hPlus := Real.le_log_one_add_of_nonneg hp
  have hFrac : (1-2*p)/(1-p^2)-4/(p+2) ≤ -1 := by
    have hEq : (1-2*p)/(1-p^2)-4/(p+2)+1 =
        -p*(2+p^2)/((1-p^2)*(p+2)) := by field_simp; ring
    have hNon : -p*(2+p^2)/((1-p^2)*(p+2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (by positivity))
        (mul_nonneg hD.le (by positivity))
    linarith only [hEq,hNon]
  have hScale : g=2*B*p := by dsimp only [p,g]; field_simp
  have hALe : a ≤ B-g := by dsimp only [g]; linarith only [hB]
  have hLogBound := add_le_add (mul_le_mul_of_nonneg_left hMinus hA)
    (neg_le_neg (mul_le_mul_of_nonneg_left hPlus hG))
  have hLeft : -a*Real.log (1-p)-b*Real.log (1+p)=
      a*(-Real.log (1-p^2))-g*Real.log (1+p) := by rw [hLogProd]; dsimp only [g]; ring
  have hPref := mul_le_mul_of_nonneg_right hALe (div_nonneg (sq_nonneg p) hD.le)
  have hNumEq : (B-g)*(p^2/(1-p^2))-g*(2*p/(p+2)) =
      B*p^2*((1-2*p)/(1-p^2)-4/(p+2)) := by rw [hScale]; ring
  have hFinalEq : -(B*p^2)= -(b-a)^2/(4*B) := by
    have hg : b-a=2*B*p := hScale
    rw [hg]
    field_simp
    <;> ring
  rw [hLeft]
  calc
    _ ≤ a*(p^2/(1-p^2))-g*(2*p/(p+2)) := hLogBound
    _ ≤ (B-g)*(p^2/(1-p^2))-g*(2*p/(p+2)) := sub_le_sub_right hPref _
    _ = B*p^2*((1-2*p)/(1-p^2)-4/(p+2)) := hNumEq
    _ ≤ B*p^2*(-1) := mul_le_mul_of_nonneg_left hFrac (by positivity)
    _ = -(b-a)^2/(4*B) := by rw [mul_neg_one,hFinalEq]

end
end AggarwalHuang
