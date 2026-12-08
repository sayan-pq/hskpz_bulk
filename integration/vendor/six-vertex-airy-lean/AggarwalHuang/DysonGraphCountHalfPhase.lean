import AggarwalHuang.DeformedDysonGraphCountContour
import AggarwalHuang.DysonGraphCutLogDerivative

/-!
# Transferring the exact saddle residue to the actual count mean
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

theorem deformedDysonCountMean_sub_halfPhase_eq_graphContour_of_cut_residue {m : ℕ}
    (x : Fin (m+1) → ℝ) (hx : StrictMono x) {t u v a b B M : ℝ} (ht : 0 < t)
    (k : ℕ) (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hab : a < b) (Γ : DysonEnclosingContour a b)
    (hInside : ∀ i,x i ∈ Ioo a b) (γ : VerticalGraph)
    (hBound : ∀ y,|(γ.path y).re| ≤ B) (hVel : AEStronglyMeasurable γ.velocity volume)
    (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M)
    (hCrossL : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),
      (γ.path (Γ.lower.path q).im).re ≠ (Γ.lower.path q).re)
    (hCrossU : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),
      (γ.path (Γ.upper.path q).im).re ≠ (Γ.upper.path q).re)
    (hCut : Γ.integral (dysonGraphCutLogDerivative x t (dysonGraphEdge t x u v) γ)=
      ((2*(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im:ℝ):ℂ)*I) :
    let E := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    (deformedDysonCountMean t x E:ℂ)-(((k:ℝ)+1/2:ℝ):ℂ)=
      -((4*Real.pi^2:ℝ):ℂ)⁻¹*Γ.integral (fun z => (F z)⁻¹*
        ∫ y : ℝ,γ.velocity y*(deriv F (γ.path y)/(γ.path y-z))) := by
  intro E F
  let r := (∑ i,|x i|)+1
  have hSum : 0 ≤ ∑ i,|x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr : 0 < r := by dsimp only [r];linarith only [hSum]
  have hR (i : Fin (m+1)) : |x i| < r := by
    have h := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    dsimp only [r]
    linarith only [h]
  let c := max b r+1
  have hc : max b r < c := by dsimp only [c];linarith
  have hMean := deformedDysonCountMean_eq_verticalGraph_contour hab Γ γ hBound hVel hVelocity
    ht hr hc hx hInside hR E hCrossL hCrossU
  change (deformedDysonCountMean t x E:ℂ)=
    (2*Real.pi*I:ℂ)⁻¹*Γ.integral (dysonGraphCutLogDerivative x t E γ)-
      ((4*Real.pi^2:ℝ):ℂ)⁻¹*Γ.integral (fun z => (F z)⁻¹*
        ∫ y : ℝ,γ.velocity y*(deriv F (γ.path y)/(γ.path y-z))) at hMean
  rw [hCut,hHalf] at hMean
  have hScalar : (2*Real.pi*I:ℂ)⁻¹*(((2*(Real.pi*((k:ℝ)+1/2)):ℝ):ℂ)*I)=
      (((k:ℝ)+1/2:ℝ):ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.I_ne_zero]
  rw [hScalar] at hMean
  linear_combination hMean

end

end AggarwalHuang
