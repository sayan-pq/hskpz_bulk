import AggarwalHuang.DysonGraphProductVerticalCap
import AggarwalHuang.DysonReflectedWeightedVerticalCap

/-! # A true graph-product cap has a uniform height bound on compact outer sets -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem exists_dysonGraphProduct_first_cap_compact_height_bound {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (G₁ G₂ : VerticalGraph) {B₁ M₁ B₂ M₂ R K : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hVel₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hVel₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂)
    (hK : 0 ≤ K) (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t b x (Z q)=offset+(q.val:ℂ)) (e : Bool) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ q in atTop,∀ z₂ : ℂ,
      ‖z₂‖ ≤ R → ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹‖ ≤ K →
      (G₁.path z₂.im).re ≠ z₂.re → (G₂.path z₂.im).re ≠ z₂.re →
      let γ := (VerticalGraph.vertical (Z q).re).arc 0 (Z q).im
      ‖(if e then γ.conjugate else γ).integral (fun z₁ => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂)‖ ≤
        C*(Z q).im := by
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  obtain ⟨C₁,hC₁,hBound₁⟩ := G₁.exists_gaussian_twoPole_exterior_compact_bound (R := R)
    hB₁ hVel₁ hM₁ (dysonStartingPolynomial x) ht a
  obtain ⟨C₂,hC₂,hBound₂⟩ := G₂.exists_gaussian_twoPole_exterior_compact_bound (R := R)
    hB₂ hVel₂ hM₂ (dysonStartingPolynomial x) ht b
  let C := C₁*C₂*K
  have hC : 0 ≤ C := by positivity
  refine ⟨C,hC,?_⟩
  have hReal := tendsto_abs_re_shifted_ascent_atTop x ht b offset Z hUpper hPhase
  have hQ : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.mpr tendsto_id
  filter_upwards [hReal.eventually_ge_atTop (A+Real.sqrt ((n:ℝ)*t)+1),
    hReal.eventually_ge_atTop (max (max (B₁+1) (R+1)) (max (B₂+1) (R+1))),
    hQ.eventually_ge_atTop (-offset.re)] with q hFar hExt hLarge
  intro z₂ hZ₂ hInv hOff₁ hOff₂ γ
  let J₁ := fun z₁ => ∫ y,G₁.velocity y*(Fa (G₁.path y)/((G₁.path y-z₁)*(G₁.path y-z₂)))
  let J₂ := fun z₁ => ∫ y,G₂.velocity y*(Fb (G₂.path y)/((G₂.path y-z₁)*(G₂.path y-z₂)))
  let H := fun z₁ => J₁ z₁*J₂ z₁/Fa z₂
  have hWeight : ∀ y ∈ Icc (0:ℝ) (Z q).im,‖H (dysonConjugateIf e (verticalLinePoint (Z q).re y))‖ ≤ C := by
    intro y _
    let z₁ := dysonConjugateIf e (verticalLinePoint (Z q).re y)
    have hRe : z₁.re=(Z q).re := by simp only [z₁,re_dysonConjugateIf,verticalLinePoint_re]
    have hExt₁ : max (B₁+1) (R+1) ≤ |z₁.re| := by rw [hRe];exact (le_max_left _ _).trans hExt
    have hExt₂ : max (B₂+1) (R+1) ≤ |z₁.re| := by rw [hRe];exact (le_max_right _ _).trans hExt
    have h₁ : ‖J₁ z₁‖ ≤ C₁ := hBound₁ z₁ z₂ hExt₁ hZ₂ hOff₁
    have h₂ : ‖J₂ z₁‖ ≤ C₂ := hBound₂ z₁ z₂ hExt₂ hZ₂ hOff₂
    have hMul := mul_le_mul h₁ h₂ (norm_nonneg _) hC₁
    have hFinal := mul_le_mul hMul hInv (norm_nonneg _) (mul_nonneg hC₁ hC₂)
    simpa only [H,C,div_eq_mul_inv,norm_mul,norm_inv] using hFinal
  have hCap := norm_dyson_native_reflected_vertical_weighted_cap_le x ht b (Z q).re A hSource hFar
    (hUpper q) H e hWeight
  have hEq (z₁ : ℂ) : dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂=(Fb z₁)⁻¹*H z₁ := by
    dsimp only [dysonGraphTwoPoleOuterKernel,H,J₁,J₂,Fa,Fb]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hEnd : verticalLinePoint (Z q).re (Z q).im=Z q := Complex.re_add_im (Z q)
  rw [hEnd,hPhase q] at hCap
  simp only [Complex.add_re,Complex.ofReal_re] at hCap
  have hExp : Real.exp (-(offset.re+q.val)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hLarge])
  have hCap' : ‖(if e then γ.conjugate else γ).integral
      (fun z₁ => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂)‖ ≤
      Real.exp (-(offset.re+q.val))*C*(Z q).im := by simpa only [hEq] using hCap
  exact hCap'.trans (by
    simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hExp (mul_nonneg hC (hUpper q).le))

end
end AggarwalHuang
