import AggarwalHuang.DysonCriticalPhaseFiber
import AggarwalHuang.DysonBoundaryGlobalPhaseProper
import AggarwalHuang.ProperSingletonFiber
import AggarwalHuang.DysonGlobalSteepHeight

/-!
# The actual endpoint of every affine half-phase lift

The proper real phase coordinate has a singleton critical fiber.
Convergence of that coordinate forces the full upper point to the
saddle. Every affine ascent or descent lift consequently has the
actual saddle endpoint, and the quantitative height bound follows.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem tendsto_dysonSaddle_of_upper_halfPhase_real_coordinate_tendsto
    {α : Type*} {l : Filter α} {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (W : α → ℂ) (hUpper : ∀ q,0 < (W q).im)
    (hImag : ∀ q,(finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)).im=Real.pi*((k:ℝ)+1/2))
    (hReal : Tendsto (fun q => (finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)).re)
      l (𝓝 (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)) :
    Tendsto W l (𝓝 (stieltjesSpectralPoint u v)) := by
  let E := dysonGraphEdge t x u v
  let P := finiteDysonPhase t E x
  let s := stieltjesSpectralPoint u v
  let L := dysonHalfPhaseLevel x t E k
  let f := dysonHalfPhaseCoordinate x t E k
  let sL : L := ⟨s,by simpa only [s,stieltjesSpectralPoint_im] using hv,hHalf⟩
  let V : α → L := fun q => ⟨W q,hUpper q,hImag q⟩
  have hFiber (z : L) (hz : f z=(P s).re) : z=sL := by
    have hEq : P z=P s := by
      apply Complex.ext
      · exact hz
      · exact z.prop.2.trans hHalf.symm
    apply Subtype.ext
    exact eq_dysonSaddle_of_upper_criticalPhase x ht hv hMass k hHalf z.prop.1 hEq
  have hLimit : Tendsto V l (𝓝 sL) := tendsto_of_isProperMap_of_singleton_fiber
    (isProperMap_dysonHalfPhaseCoordinate x ht E k) hFiber V hReal
  exact continuous_subtype_val.continuousAt.tendsto.comp hLimit

theorem dyson_affine_phase_lift_saddle_endpoint {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (σ : ℝ) (W : Ioi (0:ℝ) → ℂ) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ)) :
    Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)) := by
  apply tendsto_dysonSaddle_of_upper_halfPhase_real_coordinate_tendsto x ht hv hMass k hHalf W hUpper
  · intro q
    rw [hPhase q]
    simpa only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,add_zero] using hHalf
  · have hVal : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ)
        (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 0) := tendsto_comap
    have hConst : Tendsto (fun _ : Ioi (0:ℝ) =>
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
        (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
        (𝓝 (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re) := tendsto_const_nhds
    have h := hConst.add (hVal.mul_const σ)
    simpa only [hPhase,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,zero_mul,add_zero] using h

theorem dyson_global_steep_branch_height_lower_bound_of_phase {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hσ : σ=1 ∨ σ= -1)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ))
    (q : Ioi (0:ℝ)) : (Real.sqrt t/4)*Real.exp (-4*q.val) ≤ (W q).im :=
  dyson_global_steep_branch_height_lower_bound x ht hv hMass k hHalf hσ W hUpper hPhase
    (dyson_affine_phase_lift_saddle_endpoint x ht hv hMass k hHalf σ W hUpper hPhase) q

end
end AggarwalHuang
