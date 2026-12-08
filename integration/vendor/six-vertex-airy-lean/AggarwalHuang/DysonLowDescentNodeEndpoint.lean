import AggarwalHuang.FiniteZeroCurveEndpoint
import AggarwalHuang.DysonMassSupportBound
import AggarwalHuang.DysonDescentMassDefect
import AggarwalHuang.DysonMorseComplementDescentEscape

/-!
# The endpoint of a lower descending sheet

A descending branch on the supercritical-mass side stays in a bounded
source neighborhood. Its entire Gaussian-polynomial value tends to zero.
Continuity and the finite zero set force convergence to one actual source.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dyson_descent_mass_gt_of_seed {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (q₀ : Ioi (0:ℝ)) (hSeed : t⁻¹ < dysonHeightMass x (W q₀).re (W q₀).im) :
    ∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im := by
  letI : PreconnectedSpace (Ioi (0:ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioi (0:ℝ)).isPreconnected
  have hCont : Continuous (fun q => dysonHeightMass x (W q).re (W q).im) := by
    apply continuousOn_univ.mp
    exact (continuousOn_dysonHeightMass_upper (m+1) x).comp W.continuous.continuousOn
      (fun q _ => hUpper q)
  have hAll := continuous_lt_of_ne_of_lt_seed hCont.neg
    (fun q hNeg => dysonHeightMass_ne_inv_time_of_descent_phase x ht hv hMass
      (hUpper q) q.prop (hPhase q) (neg_injective hNeg)) q₀ (neg_lt_neg hSeed)
  exact fun q => neg_lt_neg_iff.mp (hAll q)

theorem dyson_descending_branch_tendsto_source_of_mass_ge {m : ℕ}
    (x : Fin (m+1) → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (s : ℂ)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=finiteDysonPhase t E x s-(q.val:ℂ))
    (hMass : ∀ q,t⁻¹ ≤ dysonHeightMass x (W q).re (W q).im) :
    ∃ i : Fin (m+1),Tendsto W atTop (𝓝 (x i:ℂ)) := by
  let A := ∑ i,|x i|
  have hx (i : Fin (m+1)) : |x i| ≤ A :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  have hBound : Bornology.IsBounded (Set.range W) := by
    apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := A+Real.sqrt (criticalCount m*t))).subset
    rintro w ⟨q,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact norm_le_source_add_sqrt_count_time_of_mass_ge x ht (hUpper q) (hMass q) hx
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have hFinite : {z : ℂ | F z=0}.Finite := (Set.finite_range (fun i : Fin (m+1) => (x i:ℂ))).subset (by
    intro z hz
    obtain ⟨i,hi⟩ := (gaussianInverseHeatIntegrand_eq_zero_iff_exists_start x t E z).mp hz
    exact ⟨i,hi.symm⟩)
  obtain ⟨z,hz,hEnd⟩ := exists_tendsto_zero_of_bounded_curve_image_zero F
    (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous hFinite W hBound
    (tendsto_gaussian_image_on_descending_positive_branch_zero x t E s W hUpper hPhase)
  obtain ⟨i,rfl⟩ := (gaussianInverseHeatIntegrand_eq_zero_iff_exists_start x t E z).mp hz
  exact ⟨i,hEnd⟩

theorem dyson_descending_branch_tendsto_source_of_mass_seed {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (q₀ : Ioi (0:ℝ)) (hSeed : t⁻¹ < dysonHeightMass x (W q₀).re (W q₀).im) :
    ∃ i : Fin (m+1),Tendsto W atTop (𝓝 (x i:ℂ)) :=
  dyson_descending_branch_tendsto_source_of_mass_ge x ht (dysonGraphEdge t x u v)
    (stieltjesSpectralPoint u v) W hUpper hPhase
    (fun q => (dyson_descent_mass_gt_of_seed x ht hv hMass W hUpper hPhase q₀ hSeed q).le)

end
end AggarwalHuang
