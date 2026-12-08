import AggarwalHuang.GaussianGraphTwoExteriorPoles
import AggarwalHuang.DysonGraphProductCompactVerticalCap
import AggarwalHuang.DysonQuadraticAscentArclength

/-! # A true graph-product cap is dominated along an entire quadratic ascent -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

set_option maxHeartbeats 1000000 in
theorem exists_dysonGraphProduct_cap_global_ascent_bound {n : ℕ}
    (x : Fin n → ℝ) {t κ : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ)
    (a b A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (G₁ G₂ : VerticalGraph) {B₁ M₁ B₂ M₂ : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hVel₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hVel₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂)
    (offset₁ offset₂ : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t b x (Z q)=offset₁+(q.val:ℂ))
    (S : ℝ → ℂ) (hSUpper : ∀ r,0 < (S r).im)
    (hSPhase : ∀ r,finiteDysonPhase t a x (S r)=offset₂+((κ*r^2/2:ℝ):ℂ))
    (e f : Bool) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ q in atTop,∀ r y : ℝ,y ∈ Icc (0:ℝ) (Z q).im →
      (G₁.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re →
      (G₂.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re →
      ‖dysonGraphTwoPoleOuterKernel x t a b G₁ G₂
        (dysonConjugateIf e (verticalLinePoint (Z q).re y)) (dysonConjugateIf f (S r))‖ ≤
      C*‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (S r))⁻¹‖ := by
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let B := max (B₁+1) (B₂+1)
  have hB : 0 ≤ B := by
    have h := hB₁ 0
    have hm := le_max_left (B₁+1) (B₂+1)
    dsimp only [B]
    linarith only [h,abs_nonneg (G₁.path 0).re,hm]
  obtain ⟨R,hR⟩ := (isBounded_upper_finiteDysonPhase_superlevel_vertical_strip x ht a offset₂.re B hB).exists_norm_le
  obtain ⟨C₁,hC₁,hComp₁⟩ := G₁.exists_gaussian_twoPole_exterior_compact_bound (R := R)
    hB₁ hVel₁ hM₁ (dysonStartingPolynomial x) ht a
  obtain ⟨C₂,hC₂,hComp₂⟩ := G₂.exists_gaussian_twoPole_exterior_compact_bound (R := R)
    hB₂ hVel₂ hM₂ (dysonStartingPolynomial x) ht b
  let N₁ := ∫ y,‖G₁.velocity y*Fa (G₁.path y)‖
  let N₂ := ∫ y,‖G₂.velocity y*Fb (G₂.path y)‖
  let D₁ := max C₁ N₁
  let D₂ := max C₂ N₂
  have hD₁ : 0 ≤ D₁ := hC₁.trans (le_max_left _ _)
  have hD₂ : 0 ≤ D₂ := hC₂.trans (le_max_left _ _)
  refine ⟨D₁*D₂,mul_nonneg hD₁ hD₂,?_⟩
  have hReal := tendsto_abs_re_shifted_ascent_atTop x ht b offset₁ Z hUpper hPhase
  have hQ : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop := tendsto_comp_val_Ioi_atTop.mpr tendsto_id
  filter_upwards [hReal.eventually_ge_atTop (max (max (B₁+1) (R+1)) (max (B₂+1) (R+1))),
    hReal.eventually_ge_atTop (A+Real.sqrt ((n:ℝ)*t)+1),hQ.eventually_ge_atTop (-offset₁.re)] with q hExt hFar hLarge
  intro r y hy hOff₁ hOff₂
  let z₁ := dysonConjugateIf e (verticalLinePoint (Z q).re y)
  let z₂ := dysonConjugateIf f (S r)
  have hRe₁ : z₁.re=(Z q).re := by simp only [z₁,re_dysonConjugateIf,verticalLinePoint_re]
  have hRe₂ : z₂.re=(S r).re := re_dysonConjugateIf f (S r)
  have hExt₁ : max (B₁+1) (R+1) ≤ |z₁.re| := by rw [hRe₁];exact (le_max_left _ _).trans hExt
  have hExt₂ : max (B₂+1) (R+1) ≤ |z₁.re| := by rw [hRe₁];exact (le_max_right _ _).trans hExt
  let J₁ := ∫ v,G₁.velocity v*(Fa (G₁.path v)/((G₁.path v-z₁)*(G₁.path v-z₂)))
  let J₂ := ∫ v,G₂.velocity v*(Fb (G₂.path v)/((G₂.path v-z₁)*(G₂.path v-z₂)))
  have hBounds : ‖J₁‖ ≤ D₁ ∧ ‖J₂‖ ≤ D₂ := by
    by_cases hFar₂ : B ≤ |z₂.re|
    · have hEx₂₁ : B₁+1 ≤ |z₂.re| := (le_max_left _ _).trans hFar₂
      have hEx₂₂ : B₂+1 ≤ |z₂.re| := (le_max_right _ _).trans hFar₂
      have h₁ := G₁.gaussian_twoPole_exterior_integrable_integral_norm_le hB₁ hVel₁ hM₁
        (dysonStartingPolynomial x) ht a z₁ z₂ ((le_max_left _ _).trans hExt₁) hEx₂₁
      have h₂ := G₂.gaussian_twoPole_exterior_integrable_integral_norm_le hB₂ hVel₂ hM₂
        (dysonStartingPolynomial x) ht b z₁ z₂ ((le_max_left _ _).trans hExt₂) hEx₂₂
      exact ⟨(norm_integral_le_integral_norm (f := _)).trans (h₁.2.trans (le_max_right _ _)),
        (norm_integral_le_integral_norm (f := _)).trans (h₂.2.trans (le_max_right _ _))⟩
    · have hNorm : ‖z₂‖ ≤ R := by
        rw [norm_dysonConjugateIf]
        apply hR (S r)
        refine ⟨(hSUpper r).le,?_,?_⟩
        · rw [←hRe₂];exact (le_of_not_ge hFar₂)
        · rw [hSPhase r]
          simp only [Complex.add_re,Complex.ofReal_re]
          exact le_add_of_nonneg_right (by positivity)
      exact ⟨(hComp₁ z₁ z₂ hExt₁ hNorm hOff₁).trans (le_max_left _ _),
        (hComp₂ z₁ z₂ hExt₂ hNorm hOff₂).trans (le_max_left _ _)⟩
  have hInv₁ : ‖(Fb z₁)⁻¹‖ ≤ 1 := by
    have h := norm_inv_gaussian_dyson_vertical_cap_far_le x ht b (Z q).re A hSource hFar hy.1 hy.2 (hUpper q)
    have hEnd : verticalLinePoint (Z q).re (Z q).im=Z q := Complex.re_add_im (Z q)
    rw [hEnd,hPhase q] at h
    simp only [Complex.add_re,Complex.ofReal_re] at h
    have hOne : Real.exp (-(offset₁.re+q.val)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hLarge])
    have hEq : ‖(Fb z₁)⁻¹‖=‖(Fb (verticalLinePoint (Z q).re y))⁻¹‖ := by
      cases e <;> simp only [z₁,dysonConjugateIf,Bool.false_eq_true,↓reduceIte,Fb,
        norm_inv,gaussianInverseHeatIntegrand_dyson_conj,Complex.norm_conj]
    rw [hEq]
    exact h.trans hOne
  have hInv₂ : ‖(Fa z₂)⁻¹‖=‖(Fa (S r))⁻¹‖ := by
    cases f <;> simp only [z₂,dysonConjugateIf,Bool.false_eq_true,↓reduceIte,Fa,
      norm_inv,gaussianInverseHeatIntegrand_dyson_conj,Complex.norm_conj]
  change ‖J₁*J₂/(Fb z₁*Fa z₂)‖ ≤ _
  rw [div_eq_mul_inv,mul_inv_rev,norm_mul,norm_mul,norm_mul,hInv₂]
  calc
    ‖J₁‖*‖J₂‖*(‖(Fa (S r))⁻¹‖*‖(Fb z₁)⁻¹‖) ≤
        (D₁*D₂)*(‖(Fa (S r))⁻¹‖*1) :=
      mul_le_mul (mul_le_mul hBounds.1 hBounds.2 (norm_nonneg _) hD₁)
        (mul_le_mul_of_nonneg_left hInv₁ (norm_nonneg _)) (by positivity) (mul_nonneg hD₁ hD₂)
    _ = D₁*D₂*‖(Fa (S r))⁻¹‖ := by ring

end
end AggarwalHuang
