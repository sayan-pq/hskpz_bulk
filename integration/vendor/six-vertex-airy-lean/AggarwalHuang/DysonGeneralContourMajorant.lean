import AggarwalHuang.DysonGlobalVerticalDescent
import AggarwalHuang.DysonHeightContourLocalization

/-!
# Arbitrary-support majorants for the actual Dyson double-contour phase
-/

namespace AggarwalHuang

open Filter Set MeasureTheory

noncomputable section

theorem norm_exp_finiteDysonPhase_vertical_sub_le {n : ℕ} (x : Fin n → ℝ)
    {t E u v q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    (hq : 0 < q) :
    ‖Complex.exp (finiteDysonPhase t E x (stieltjesSpectralPoint u q)-
      finiteDysonPhase t E x (stieltjesSpectralPoint u v))‖ ≤
        Real.exp (-(v^2*dysonHeightMassSq x u v/64)*(q-v)^2) := by
  rw [Complex.norm_exp,Complex.sub_re]
  apply Real.exp_le_exp.mpr
  simpa only [stieltjesSpectralPoint,mul_comm (q:ℂ) Complex.I,mul_comm (v:ℂ) Complex.I] using
    re_finiteDysonPhase_vertical_gaussian_le x ht hv hMass hq

theorem norm_exp_finiteDysonPhase_heightContour_sub_le
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (hq : 0 < q) (s : ℝ) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let τ := t*criticalCount m
    let E := dysonGraphEdge t x u v
    ‖Complex.exp (finiteDysonPhase t E x (stieltjesSpectralPoint u q)-
      finiteDysonPhase t E x (stieltjesBoundaryPoint μ τ s))‖ ≤
        Real.exp (-(v^2*dysonHeightMassSq x u v/64)*(q-v)^2) := by
  intro μ τ E
  rw [Complex.norm_exp,Complex.sub_re]
  apply Real.exp_le_exp.mpr
  have hVert := re_finiteDysonPhase_vertical_gaussian_le x (E := E) ht hv hMass hq
  have hGraph := re_finiteDysonPhase_on_heightGraph_le x ht hv hMass s
  simp only [stieltjesSpectralPoint,mul_comm (q:ℂ) Complex.I,mul_comm (v:ℂ) Complex.I] at hGraph ⊢
  linarith only [hVert,hGraph]

/-- The actual arbitrary-source double-contour exponential has Gaussian vertical and
quartic horizontal decay. All constants are explicit in the finite data. -/
theorem norm_exp_finiteDysonPhase_heightContour_sub_le_gaussian_quartic
    {m : ℕ} (x : Fin (m+1) → ℝ) {t R S u v q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hR : ∀ i, |x i| ≤ R) (hMass : dysonHeightMass x u v = t⁻¹) (hq : 0 < q)
    (s : ℝ) (hE : |dysonGraphEdge t x u v| ≤ S)
    (hy : |stieltjesBoundaryCoordinate (dysonEmpiricalLaw x : Measure ℝ) (t*criticalCount m) s| ≤ S) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let τ := t*criticalCount m
    let L := |R|+S+1+τ*((τ⁻¹+1)/2)
    let E := dysonGraphEdge t x u v
    ‖Complex.exp (finiteDysonPhase t E x (stieltjesSpectralPoint u q)-
      finiteDysonPhase t E x (stieltjesBoundaryPoint μ τ s))‖ ≤
        Real.exp (-(v^2*dysonHeightMassSq x u v/64)*(q-v)^2-
          criticalCount m/(8*L^4)*(s-u)^4) := by
  intro μ τ L E
  rw [Complex.norm_exp,Complex.sub_re]
  apply Real.exp_le_exp.mpr
  have hVert := re_finiteDysonPhase_vertical_gaussian_le x (E := E) ht hv hMass hq
  have hGraph := re_finiteDysonPhase_on_heightGraph_quartic_le x ht hv hR hMass s hE hy
  simp only [stieltjesSpectralPoint,mul_comm (q:ℂ) Complex.I,mul_comm (v:ℂ) Complex.I] at hGraph ⊢
  linarith only [hVert,hGraph]

end
end AggarwalHuang
