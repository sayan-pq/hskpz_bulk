import AggarwalHuang.DysonLowDescentGraphData
import AggarwalHuang.DysonSourceNormalizedVelocityLimit

/-!
# A constructed lower descent with its genuine endpoint velocity

All branch, monotonicity, source endpoint and finite normalized-velocity
limit data are derived from the actual half-phase saddle.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_dyson_global_low_descent_with_end_velocity {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ (W : C(Ioi (0:ℝ),ℂ)) (i : Fin (m+1)) (ζ : ℂ),
      (∀ q,0 < (W q).im) ∧ (∀ q,P (W q)=P s-(q.val:ℂ)) ∧
      Function.Injective W ∧
      Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) ∧
      (∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im) ∧
      StrictAnti (fun q => (W q).im) ∧ Tendsto W atTop (𝓝 (x i:ℂ)) ∧
      0 < ζ.im ∧ ‖ζ‖=1 ∧
      Tendsto (fun q => let V := -(deriv P (W q))⁻¹;V/(V.im:ℂ)) atTop
        (𝓝 (ζ/(ζ.im:ℂ))) := by
  intro P s
  obtain ⟨W,hUpper,hPhase,hInj,hSaddle,hJ,hAnti,i,hNode⟩ :=
    exists_dyson_global_low_descent_graph_to_source x ht hv hMass k hHalf
  change ∀ q,P (W q)=P s-(q.val:ℂ) at hPhase
  have hImag (q : Ioi (0:ℝ)) : (P (W q)).im=Real.pi*((k:ℝ)+1/2) := by
    rw [hPhase q,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact hHalf
  obtain ⟨ζ,hζ,hNorm,hVel⟩ := exists_dyson_source_heightNormalizedVelocity_limit x ht
    (dysonGraphEdge t x u v) i k W hUpper hImag hNode
  exact ⟨W,i,ζ,hUpper,hPhase,hInj,hSaddle,hJ,hAnti,hNode,hζ,hNorm,hVel⟩

end
end AggarwalHuang
