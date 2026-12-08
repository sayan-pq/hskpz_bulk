import AggarwalHuang.DysonBandGlobalDescentInfinity
import AggarwalHuang.DysonBandLowDescentVelocity
import AggarwalHuang.DysonGlobalDescentVerticalGraph

/-!
# Constructed bounded native descent graphs throughout a phase band

The actual source endpoint, endpoint velocity, common saddle tangent,
upper infinite sheet and canonical native gluing are all discharged.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

theorem exists_dyson_band_global_descent_verticalGraph {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ (γ : VerticalGraph) (B M : ℝ),0 < B ∧ 0 < M ∧
      γ.path v=s ∧ (∃ i : Fin (m+1),γ.path 0=(x i:ℂ)) ∧
      (∀ y,γ.path (-y)=conj (γ.path y)) ∧
      (∀ y,0 < y → (Φ (γ.path y)).im=(Φ s).im ∧ (Φ (γ.path y)).re ≤ (Φ s).re) ∧
      (∀ y,|(γ.path y).re| ≤ B) ∧ AEStronglyMeasurable γ.velocity volume ∧
      ∀ y,‖γ.velocity y‖ ≤ M := by
  intro Φ s
  obtain ⟨WH,hHU,hHP,-,hHE,hHHeight,-,-⟩ :=
    exists_dyson_band_global_descent_to_imaginary_infinity x ht hv hMass k hBand
  obtain ⟨WL,i,ζ,hLU,hLP,-,hLE,hLJ,-,hNode,-,-,hSourceVelocity⟩ :=
    exists_dyson_band_global_low_descent_with_end_velocity x ht hv hMass k hBand
  have hLHeight : Tendsto (fun q => (WL q).im) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_im, Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp hNode
  obtain ⟨τ,-,hCommon⟩ := exists_dyson_common_descent_saddle_heightVelocity_limit x ht hv hMass
  obtain ⟨γ,-,-,hZero,hAt,hSym,hImage,B,M,hB,hM,hReal,hMeas,hVel⟩ :=
    exists_dyson_descent_verticalGraph_of_phase_sheets x ht hv hMass WH WL hHU hHP hHE hHHeight
      hLU hLP hLE hLJ hLHeight i hNode (ζ/(ζ.im:ℂ)) τ hSourceVelocity
      (hCommon WH hHP hHE) (hCommon WL hLP hLE)
  exact ⟨γ,B,M,hB,hM,hAt,⟨i,hZero⟩,hSym,hImage,hReal,hMeas,hVel⟩

end
end AggarwalHuang
