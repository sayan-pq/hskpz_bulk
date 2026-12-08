import AggarwalHuang.DysonBandInjectiveRadialAscent

/-! # Left-to-right native radial ascents with proved injectivity -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

theorem exists_dyson_band_global_oriented_radial_ascent_injective {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ S : ℝ → ℂ,Function.Injective S ∧ Differentiable ℝ S ∧ Continuous (deriv S) ∧ S 0=s ∧
      (∀ r,0 < (S r).im) ∧
      (∀ r,Φ (S r)=Φ s+((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) ∧
      Tendsto (fun r => (S r).re) atTop atTop ∧ Tendsto (fun r => (S r).re) atBot atBot ∧
      ∀ a b : ℝ,∃ γ : DysonContourArc a b,γ.path=S ∧ γ.velocity=deriv S := by
  intro Φ s
  obtain ⟨S,hInj,hDiff,hDeriv,hZero,hUpper,hPhase,hEnds,hArc⟩ :=
    exists_dyson_band_global_radial_ascent_injective x ht hv hMass k hBand
  rcases hEnds with ⟨hRight,hLeft⟩|⟨hRight,hLeft⟩
  · exact ⟨S,hInj,hDiff,hDeriv,hZero,hUpper,hPhase,hRight,hLeft,hArc⟩
  · let T : ℝ → ℂ := fun r => S (-r)
    have hDiffT : Differentiable ℝ T := hDiff.comp differentiable_neg
    have hDerivT : Continuous (deriv T) := by
      have hEq : deriv T=(fun r => -deriv S (-r)) := funext fun r => deriv_comp_neg S r
      rw [hEq]
      exact (hDeriv.comp continuous_neg).neg
    have hTZero : T 0=s := by simpa only [T,neg_zero] using hZero
    have hTPhase (r : ℝ) : Φ (T r)=Φ s+((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ) := by
      simpa only [T,neg_sq] using hPhase (-r)
    have hTRight : Tendsto (fun r => (T r).re) atTop atTop :=
      hLeft.comp tendsto_neg_atTop_atBot
    have hTLeft : Tendsto (fun r => (T r).re) atBot atBot :=
      hRight.comp tendsto_neg_atBot_atTop
    refine ⟨T,hInj.comp neg_injective,hDiffT,hDerivT,hTZero,fun r => hUpper (-r),hTPhase,hTRight,hTLeft,?_⟩
    intro a b
    exact ⟨c1DysonContourArc T hDiffT hDerivT a b,rfl,rfl⟩


end
end AggarwalHuang
