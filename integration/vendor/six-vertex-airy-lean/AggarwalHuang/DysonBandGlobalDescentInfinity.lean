import AggarwalHuang.DysonBandGlobalHighDescent
import AggarwalHuang.DysonPhaseHorizontalSublevel
import AggarwalHuang.DysonPhaseHighRealLimit
import AggarwalHuang.DysonMorseComplementDescentEscape

/-!
# A constructed steep descent from the actual saddle to imaginary infinity

The high seed, saddle endpoint, nonreturn barrier and escape argument
are all proved from the finite source. The curve is asymptotic to the
vertical line through the real observation point.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_dyson_band_global_descent_to_imaginary_infinity {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) :
    let E := dysonGraphEdge t x u v
    let Φ := finiteDysonPhase t E x
    let s := stieltjesSpectralPoint u v
    ∃ W : C(Ioi (0:ℝ),ℂ),(∀ q,0 < (W q).im) ∧
      (∀ q,Φ (W q)=Φ s-(q.val:ℂ)) ∧ Function.Injective W ∧
      Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) ∧
      Tendsto (fun q => (W q).im) atTop atTop ∧
      Tendsto (fun q => (W q).re) atTop (𝓝 E) ∧
      Tendsto (fun q => (deriv Φ (W q))⁻¹) atTop (𝓝 0) := by
  intro E Φ s
  obtain ⟨W,hUpper,hPhase,hInj,hEndpoint,q₀,hSeed⟩ :=
    exists_dyson_band_global_descent_with_high_point x ht hv hMass k hBand
      (Real.sqrt (((m+1:ℕ):ℝ)*t))
  change ∀ q,Φ (W q)=Φ s-(q.val:ℂ) at hPhase
  have hNorm := tendsto_norm_dyson_descending_branch_atTop_of_high_seed x ht hv hMass
    W hUpper hPhase q₀ hSeed
  have hLower : ∀ᶠ q in atTop,(W q₀).im ≤ (W q).im := by
    filter_upwards [eventually_ge_atTop q₀] with q hq
    exact dyson_descending_branch_im_ge_of_high_seed x ht hv hMass W hUpper hPhase q₀ hSeed hq
  have hRealPhase : ∀ᶠ q in atTop,(Φ (W q)).re ≤ (Φ s).re := Eventually.of_forall fun q => by
    rw [hPhase q,Complex.sub_re,Complex.ofReal_re]
    exact sub_le_self _ q.prop.le
  have hHeight := tendsto_im_atTop_of_norm_atTop_and_phase_re_upper x ht (hUpper q₀)
    E (Φ s).re W hNorm hLower hRealPhase
  have hImagPhase : ∀ᶠ q in atTop,(Φ (W q)).im=(Φ s).im := Eventually.of_forall fun q => by
    simp only [hPhase q,Complex.sub_im,Complex.ofReal_im,sub_zero]
  exact ⟨W,hUpper,hPhase,hInj,hEndpoint,hHeight,
    tendsto_re_observation_of_fixed_phase_and_im_atTop x ht E _ W hHeight hImagPhase,
    tendsto_inv_deriv_phase_on_descending_positive_branch_zero x ht E s W hUpper hPhase⟩

end
end AggarwalHuang
