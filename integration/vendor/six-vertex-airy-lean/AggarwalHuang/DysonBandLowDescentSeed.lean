import AggarwalHuang.DysonLowDescentSeed
import AggarwalHuang.DysonLowDescentGraphData
import AggarwalHuang.DysonBandSteepMorseEndpoint

/-!
# The actual low descending sheet for a saddle phase in a half-integer band
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_dyson_band_global_low_descent_to_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ W : C(Ioi (0:ℝ),ℂ),(∀ q,0 < (W q).im) ∧
      (∀ q,P (W q)=P s-(q.val:ℂ)) ∧ Function.Injective W ∧
      Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) ∧
      (∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im) ∧
      ∃ i : Fin (m+1),Tendsto W atTop (𝓝 (x i:ℂ)) := by
  intro P s
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨b,c,hb,-,hDes,-,-,hbIm,-⟩ := exists_unit_positive_steep_directions (dysonSaddleHessian x u v)
    (dysonSaddleHessian_re_pos x u hv)
  let d := -b
  have hd : ‖d‖=1 := by simpa only [d,norm_neg] using hb
  have hdIm : d.im ≤ -(1/2:ℝ) := by simpa only [d,Complex.neg_im] using neg_le_neg hbIm
  have hD : dysonSaddleHessian x u v*d^2=-(‖dysonSaddleHessian x u v‖:ℂ) := by
    simpa only [d,neg_sq] using hDes
  let r := v/3200
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrSmall : r ≤ v/1600 := by dsimp only [r]; linarith only [hv]
  let w := G.symm ((r:ℂ)*d)
  let q₀ := ‖dysonSaddleHessian x u v‖*r^2/2
  have hHP : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hq₀ : 0 < q₀ := by dsimp only [q₀]; positivity
  have hDirection : dysonSaddleHessian x u v*d^2=(((-1:ℝ)*‖dysonSaddleHessian x u v‖:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg] using hD
  obtain ⟨W,hUpper,hPhase,hInj,hNear,hEndpoint⟩ := exists_dyson_band_global_steep_branch_from_morse x ht hv hMass k hBand
    (Or.inr (rfl : (-1:ℝ)= -1)) hG hSrc hTarget d hd hDirection
  have hq₀Q : q₀ < ‖dysonSaddleHessian x u v‖*(v/1600)^2/2 := by
    dsimp only [q₀,r]
    nlinarith only [mul_pos hHP (sq_pos_of_pos hv)]
  have hBase : W ⟨q₀,hq₀⟩=w := by
    rw [hNear q₀ ⟨hq₀,hq₀Q⟩]
    unfold dysonPhaseMorseRay
    have hRatio : 2*q₀/‖dysonSaddleHessian x u v‖=r^2 := by
      dsimp only [q₀]
      field_simp [hHP.ne']
    rw [hRatio,Real.sqrt_sq_eq_abs,abs_of_pos hr]
  have hMinus (q : Ioi (0:ℝ)) : P (W q)=P s-(q.val:ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,←sub_eq_add_neg] using hPhase q
  have hSeed : t⁻¹ < dysonHeightMass x (W ⟨q₀,hq₀⟩).re (W ⟨q₀,hq₀⟩).im := by
    rw [hBase]
    exact dysonMorse_negative_ray_mass_gt x ht hv hMass hG hSrc hTarget d hd hdIm hD hr hrSmall
  refine ⟨W,hUpper,hMinus,hInj,?_,
    dyson_descent_mass_gt_of_seed x ht hv hMass W hUpper hMinus ⟨q₀,hq₀⟩ hSeed,?_⟩
  · exact hEndpoint
  · exact dyson_descending_branch_tendsto_source_of_mass_seed x ht hv hMass W hUpper hMinus ⟨q₀,hq₀⟩ hSeed


theorem exists_dyson_band_global_low_descent_graph_to_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ W : C(Ioi (0:ℝ),ℂ),(∀ q,0 < (W q).im) ∧
      (∀ q,P (W q)=P s-(q.val:ℂ)) ∧ Function.Injective W ∧
      Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) ∧
      (∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im) ∧
      StrictAnti (fun q => (W q).im) ∧
      ∃ i : Fin (m+1),Tendsto W atTop (𝓝 (x i:ℂ)) := by
  intro P s
  obtain ⟨W,hUpper,hPhase,hInj,hEnd,hJ,hNode⟩ :=
    exists_dyson_band_global_low_descent_to_source x ht hv hMass k hBand
  exact ⟨W,hUpper,hPhase,hInj,hEnd,hJ,
    strictAnti_dyson_descent_height_of_mass_gt x ht hv hMass W hUpper hPhase hJ,hNode⟩

end
end AggarwalHuang
