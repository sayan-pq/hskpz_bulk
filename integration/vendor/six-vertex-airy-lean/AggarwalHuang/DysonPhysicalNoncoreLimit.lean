import AggarwalHuang.DysonCanonicalCofinalCapBound
import AggarwalHuang.DysonPhysicalContourSigns

/-! # Every genuine noncore graph-product physical piece vanishes along cofinal cap families -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem tendsto_canonical_dyson_noncore_physical_piece_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (hab : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (Z₁ Z₂ : Fin 2 → C(Ioi (0:ℝ),ℂ))
    (hZ₁ : ∀ i q,0 < (Z₁ i q).im) (hZ₂ : ∀ i q,0 < (Z₂ i q).im)
    (hPhase₁ : ∀ i q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₁ i q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hPhase₂ : ∀ i q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z₂ i q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hSPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hSPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ)) (e f : Bool) {α : Type*} (𝓕 : Filter α)
    (Q₁ Q₂ : Fin 2 → α → Ioi (0:ℝ)) (hQ₁ : ∀ i,Tendsto (Q₁ i) 𝓕 atTop) (hQ₂ : ∀ i,Tendsto (Q₂ i) 𝓕 atTop)
    (l₁ r₁ l₂ r₂ : α → ℝ) (hlr₁ : ∀ q,l₁ q ≤ r₁ q) (hlr₂ : ∀ q,l₂ q ≤ r₂ q)
    (i j : Fin 3) (hNe : (i,j) ≠ (1,1)) :
    Tendsto (fun q => dysonPhysicalContourProductTerm S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ (l₁ q) (r₁ q) (l₂ q) (r₂ q)
      (Z₁ 0 (Q₁ 0 q)) (Z₁ 1 (Q₁ 1 q)) (Z₂ 0 (Q₂ 0 q)) (Z₂ 1 (Q₂ 1 q)) e f
      (dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph) i j)
      𝓕 (𝓝 0) := by
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let F := dysonGraphTwoPoleOuterKernel x t a b D₁.graph D₂.graph
  have hRows (s : Fin 2) := tendsto_canonical_dyson_cap_radial_cofinal_cutoffs_zero x ht hv₁ hv₂ hMass₁ hMass₂
    D₁ D₂ hab A hSource (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)) (Z₁ s) (hZ₁ s) (hPhase₁ s)
    S₂ hS₂ hSD₂ hUpper₂ hSPhase₂ e f 𝓕 (Q₁ s) (hQ₁ s) l₂ r₂ hlr₂
  have hCols (s : Fin 2) := tendsto_canonical_dyson_cap_radial_cofinal_cutoffs_zero x ht hv₂ hv₁ hMass₂ hMass₁
    D₂ D₁ hab.symm A hSource (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)) (Z₂ s) (hZ₂ s) (hPhase₂ s)
    S₁ hS₁ hSD₁ hUpper₁ hSPhase₁ f e 𝓕 (Q₂ s) (hQ₂ s) l₁ r₁ hlr₁
  have hColOriginal (s : Fin 2) : Tendsto (fun q =>
      (if e then (c1DysonContourArc S₁ hS₁ hSD₁ (l₁ q) (r₁ q)).conjugate else c1DysonContourArc S₁ hS₁ hSD₁ (l₁ q) (r₁ q)).integral
        (fun z₁ => (if f then ((VerticalGraph.vertical (Z₂ s (Q₂ s q)).re).arc 0 (Z₂ s (Q₂ s q)).im).conjugate
          else (VerticalGraph.vertical (Z₂ s (Q₂ s q)).re).arc 0 (Z₂ s (Q₂ s q)).im).integral (fun z₂ => F z₁ z₂))) 𝓕 (𝓝 0) := by
    simpa only [F,dysonGraphTwoPoleOuterKernel_swap_observations] using (hCols s).2
  have hCorners (s t' : Fin 2) :=
    (tendsto_dysonGraphProduct_double_vertical_ascent_caps_zero x ht a b A hSource D₁.graph D₂.graph
      D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound
      (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)) (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁))
      (Z₁ s) (Z₂ t') (hZ₁ s) (hZ₂ t') (hPhase₁ s) (hPhase₂ t') e f).comp ((hQ₁ s).prodMk (hQ₂ t'))
  have hUp : Tendsto (fun q => dysonUpwardContourProductTerm S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ (l₁ q) (r₁ q) (l₂ q) (r₂ q)
      (Z₁ 0 (Q₁ 0 q)) (Z₁ 1 (Q₁ 1 q)) (Z₂ 0 (Q₂ 0 q)) (Z₂ 1 (Q₂ 1 q)) e f F i j) 𝓕 (𝓝 0) := by
    fin_cases i <;> fin_cases j
    · exact hCorners 0 0
    · exact (hRows 0).1
    · exact hCorners 0 1
    · exact hColOriginal 0
    · exact False.elim (hNe rfl)
    · exact hColOriginal 1
    · exact hCorners 1 0
    · exact (hRows 1).1
    · exact hCorners 1 1
  have hEq : (fun q => dysonPhysicalContourProductTerm S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ (l₁ q) (r₁ q) (l₂ q) (r₂ q)
      (Z₁ 0 (Q₁ 0 q)) (Z₁ 1 (Q₁ 1 q)) (Z₂ 0 (Q₂ 0 q)) (Z₂ 1 (Q₂ 1 q)) e f F i j)=
      (fun q => (dysonPhysicalPieceCoefficient i*dysonPhysicalPieceCoefficient j)*
        dysonUpwardContourProductTerm S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ (l₁ q) (r₁ q) (l₂ q) (r₂ q)
          (Z₁ 0 (Q₁ 0 q)) (Z₁ 1 (Q₁ 1 q)) (Z₂ 0 (Q₂ 0 q)) (Z₂ 1 (Q₂ 1 q)) e f F i j) := by
    funext q
    exact dysonPhysicalPiece_double_integral_eq_coefficients S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ (l₁ q) (r₁ q) (l₂ q) (r₂ q)
      (Z₁ 0 (Q₁ 0 q)) (Z₁ 1 (Q₁ 1 q)) (Z₂ 0 (Q₂ 0 q)) (Z₂ 1 (Q₂ 1 q)) e f F i j
  change Tendsto (fun q => dysonPhysicalContourProductTerm S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ (l₁ q) (r₁ q) (l₂ q) (r₂ q)
    (Z₁ 0 (Q₁ 0 q)) (Z₁ 1 (Q₁ 1 q)) (Z₂ 0 (Q₂ 0 q)) (Z₂ 1 (Q₂ 1 q)) e f F i j) 𝓕 (𝓝 0)
  rw [hEq]
  simpa only [mul_zero] using hUp.const_mul (dysonPhysicalPieceCoefficient i*dysonPhysicalPieceCoefficient j)

end
end AggarwalHuang
