import AggarwalHuang.DysonGlobalDescentVerticalGraph
import AggarwalHuang.DysonRadialCountBound
import AggarwalHuang.DysonLogarithmicCountScale

/-!
# A constructed descent graph with a universal radial count estimate

The genuine high and low sheets and all their endpoint and tangent data
are chosen internally. The same graph works for every smooth radial
ascent with the actual quadratic phase identity.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 900000

theorem exists_dyson_descent_graph_with_radial_count_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ (G : VerticalGraph) (B M : ℝ),0 < B ∧ 0 < M ∧
      G.path v=s ∧ (∃ i : Fin (m+1),G.path 0=(x i:ℂ)) ∧
      (∀ y,G.path (-y)=conj (G.path y)) ∧
      (∀ y,0 < y → G.velocity (-y)= -conj (G.velocity y)) ∧
      (∀ y,0 < y → (Φ (G.path y)).im=(Φ s).im ∧ (Φ (G.path y)).re ≤ (Φ s).re) ∧
      (∀ y,|(G.path y).re| ≤ B) ∧ AEStronglyMeasurable G.velocity volume ∧
      (∀ y,‖G.velocity y‖ ≤ M) ∧
      ∀ (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S)),
        S 0=s → (∀ r,0 < (S r).im) →
        (∀ r,Φ (S r)=Φ s+((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) →
        ∀ a b : ℝ,a < 0 → 0 < b →
          |((c1DysonContourArc S hDiff hDeriv a b).integral
            (dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) G)).re| ≤
              24*(Real.log 768+6*Real.log P)+312 := by
  intro Φ s
  obtain ⟨WH,hHU,hHP,-,hHE,hHHeight,-,-⟩ :=
    exists_dyson_global_descent_to_imaginary_infinity x ht hv hMass k hHalf
  obtain ⟨WL,i,ζ,hLU,hLP,-,hLE,hLJ,-,hNode,-,-,hSourceVelocity⟩ :=
    exists_dyson_global_low_descent_with_end_velocity x ht hv hMass k hHalf
  have hLHeight : Tendsto (fun q => (WL q).im) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_im, Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp hNode
  obtain ⟨τ,-,hCommon⟩ := exists_dyson_common_descent_saddle_heightVelocity_limit x ht hv hMass
  obtain ⟨G,hGP,hGV,hZero,hAt,hSym,hImage,B,M,hB,hM,hReal,hMeas,hVel⟩ :=
    exists_dyson_descent_verticalGraph_of_phase_sheets x ht hv hMass WH WL hHU hHP hHE hHHeight
      hLU hLP hLE hLJ hLHeight i hNode (ζ/(ζ.im:ℂ)) τ hSourceVelocity
      (hCommon WH hHP hHE) (hCommon WL hLP hLE)
  let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
  let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
  have hHighPath : EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) := by
    intro y hy
    rw [hGP,reflectedUpperHeightPath_nonneg _ (hv.le.trans hy.le),positiveHeightGluedPath,if_neg (not_le.mpr hy)]
  have hLowPath : EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) := by
    intro y hy
    rw [hGP,reflectedUpperHeightPath_nonneg _ hy.1.le,positiveHeightGluedPath,if_pos hy.2.le]
    exact lowerHeightSourceExtension_of_pos WL DL.1 DL.2.1 hLHeight s (x i:ℂ) hy.1
  have hVelSym (y : ℝ) (hy : 0 < y) : G.velocity (-y)= -conj (G.velocity y) := by
    rw [hGV,reflectedUpperHeightVelocity_neg _ (neg_neg_of_pos hy),neg_neg,
      reflectedUpperHeightVelocity_nonneg _ hy.le]
  refine ⟨G,B,M,hB,hM,hAt,⟨i,hZero⟩,hSym,hVelSym,hImage,hReal,hMeas,hVel,?_⟩
  intro S hDiff hDeriv hSZero hUpper hPhase a b ha hb
  exact abs_re_dyson_radial_count_bound x ht hv hMass k hHalf hA hX hP hN hT hInvT hAP hE
    WH WL hHU hHP hHE hHHeight hLU hLP hLE hLJ hLHeight G hSym hVelSym
    (fun y hy => (hImage y hy).2) hReal hMeas hVel hAt S hDiff hDeriv hSZero hUpper hPhase
    ha hb hHighPath hLowPath

theorem dyson_radial_count_prefactor_le_count {N P D : ℝ}
    (hN : 2 ≤ N) (hP : 0 < P) (hD : 1 ≤ D) (hScale : P ≤ N^D) :
    24*(Real.log 768+6*Real.log P)+312 ≤ 1152*D*Real.log N := by
  have h := dyson_log_rectangle_prefactor_le_count hN hP hD hScale
  linarith only [h]

end
end AggarwalHuang
