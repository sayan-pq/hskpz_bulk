import AggarwalHuang.DysonBandCriticalPhaseFiber
import AggarwalHuang.DysonComplexPhaseCovering
import AggarwalHuang.ProperSingletonFiber
import AggarwalHuang.DysonBandGlobalSteepHeight

/-!
# Saddle endpoints throughout the open half-integer phase band

The phase map is proper over the horizontal line through its actual
critical value. Its singleton upper critical fiber forces every
converging affine phase lift to the saddle.
-/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section

theorem tendsto_dysonSaddle_of_upper_bandPhase_tendsto
    {α : Type*} {l : Filter α} {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    (W : α → ℂ) (hUpper : ∀ q,0 < (W q).im)
    (hImag : ∀ q,(finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hPhase : Tendsto (fun q => finiteDysonPhase t (dysonGraphEdge t x u v) x (W q))
      l (𝓝 (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)))) :
    Tendsto W l (𝓝 (stieltjesSpectralPoint u v)) := by
  let E := dysonGraphEdge t x u v
  let P := finiteDysonPhase t E x
  let s := stieltjesSpectralPoint u v
  let J := {z : ℂ | z.im=(P s).im}
  let f := dysonUpperPhaseMap x t E
  let g := J.restrictPreimage f
  let sJ : J := ⟨P s,rfl⟩
  let sV : f ⁻¹' J := ⟨⟨s,by change 0 < s.im; simpa only [s,stieltjesSpectralPoint_im] using hv⟩,rfl⟩
  let V : α → f ⁻¹' J := fun q => ⟨⟨W q,hUpper q⟩,hImag q⟩
  have hJBand (z : ℂ) (hz : z ∈ J) : |z.im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2 := by
    change z.im=(P s).im at hz
    rw [hz]
    exact hBand.le
  have hFiber (z : f ⁻¹' J) (hz : g z=sJ) : z=sV := by
    apply Subtype.ext
    apply Subtype.ext
    apply eq_dysonSaddle_of_upper_band_criticalPhase x ht hv hMass k hBand z.val.prop
    exact congrArg Subtype.val hz
  have hImage : Tendsto (fun q => g (V q)) l (𝓝 sJ) := tendsto_subtype_rng.mpr hPhase
  have hLimit : Tendsto V l (𝓝 sV) := tendsto_of_isProperMap_of_singleton_fiber
    (isProperMap_dysonUpperPhaseMap_restrict_band x ht E k J hJBand) hFiber V hImage
  exact (continuous_subtype_val.comp continuous_subtype_val).continuousAt.tendsto.comp hLimit

theorem dyson_band_affine_phase_lift_saddle_endpoint {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) (σ : ℝ) (W : Ioi (0:ℝ) → ℂ) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ)) :
    Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)) := by
  apply tendsto_dysonSaddle_of_upper_bandPhase_tendsto x ht hv hMass k hBand W hUpper
  · intro q
    rw [hPhase q]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,add_zero]
  · have hVal : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ)
        (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 0) := tendsto_comap
    have hCast : Tendsto (fun q : Ioi (0:ℝ) => (q.val:ℂ))
        (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 0) := by
      exact_mod_cast Complex.continuous_ofReal.continuousAt.tendsto.comp hVal
    have hConst : Tendsto (fun _ : Ioi (0:ℝ) =>
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v))
        (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
        (𝓝 (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v))) := tendsto_const_nhds
    simpa only [hPhase,zero_mul,add_zero] using hConst.add (hCast.mul_const (σ:ℂ))

theorem dyson_band_global_steep_branch_height_lower_bound_of_phase {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) (hσ : σ=1 ∨ σ= -1)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ))
    (q : Ioi (0:ℝ)) : (Real.sqrt t/4)*Real.exp (-4*q.val) ≤ (W q).im :=
  dyson_band_global_steep_branch_height_lower_bound x ht hv hMass k hBand.le hσ W hUpper hPhase
    (dyson_band_affine_phase_lift_saddle_endpoint x ht hv hMass k hBand σ W hUpper hPhase) q

end
end AggarwalHuang
