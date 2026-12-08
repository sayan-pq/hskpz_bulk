import AggarwalHuang.DysonPhaseLocalInverse
import AggarwalHuang.DysonContourArcs

/-!
# Native contour arcs from actual continuous phase lifts

The local holomorphic inverse computes the derivative of every
continuous affine-phase lift. On a compact interval the reciprocal
derivative is continuous and integrable, yielding a native contour
arc with its true velocity.
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Topology

noncomputable section

theorem hasDerivAt_finiteDysonPhase_lift {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {W : ℝ → ℂ}
    (hCont : ContinuousAt W r) (hUpper : 0 < (W r).im)
    (hOff : W r ≠ stieltjesSpectralPoint u v) (offset d : ℂ)
    (hPhase : ∀ᶠ q in 𝓝 r,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=offset+(q:ℂ)*d) :
    HasDerivAt W (d*(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (W r))⁻¹) r := by
  let F := finiteDysonPhase t (dysonGraphEdge t x u v) x
  obtain ⟨G,hG,hSource,-,hTarget,hAt,hInv,-⟩ :=
    exists_finiteDysonPhase_localInverse x ht hv hMass hUpper hOff
  have hPhaseAt : F (W r)=offset+(r:ℂ)*d := hPhase.self_of_nhds
  have hDer : HasDerivAt G.symm (deriv F (W r))⁻¹ (offset+(r:ℂ)*d) := by
    have h := hInv (F (W r)) hTarget
    rw [hAt,hPhaseAt] at h
    exact h
  have hLine : HasDerivAt (fun z : ℂ => G.symm (offset+z*d)) ((deriv F (W r))⁻¹*d) (r:ℂ) := by
    convert hDer.comp (r:ℂ) (((hasDerivAt_id (r:ℂ)).mul_const d).const_add offset) using 1 <;> first | rfl | simp [id_eq]
  have hN : ∀ᶠ q in 𝓝 r,W q ∈ G.source :=
    hCont.preimage_mem_nhds (G.open_source.mem_nhds hSource)
  have hEq : W =ᶠ[𝓝 r] (fun q : ℝ => G.symm (offset+(q:ℂ)*d)) := by
    filter_upwards [hN,hPhase] with q hq hP
    rw [←hP,←hG]
    exact (G.left_inv hq).symm
  simpa only [mul_comm] using hLine.comp_ofReal.congr_of_eventuallyEq hEq

theorem continuousOn_finiteDysonPhase_lift_velocity {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v a b : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {W : ℝ → ℂ}
    (hCont : ContinuousOn W (Icc a b))
    (hUpper : ∀ r ∈ Icc a b,0 < (W r).im)
    (hOff : ∀ r ∈ Icc a b,W r ≠ stieltjesSpectralPoint u v) (d : ℂ) :
    ContinuousOn (fun r => d*(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (W r))⁻¹) (Icc a b) := by
  let F := finiteDysonPhase t (dysonGraphEdge t x u v) x
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hDiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} :=
    differentiableOn_finiteDysonPhase_upper x ht _
  have hDF : ContinuousOn (deriv F) {z : ℂ | 0 < z.im} := (hDiff.deriv hH).continuousOn
  exact continuousOn_const.mul ((hDF.comp hCont hUpper).inv₀ fun r hr =>
    deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv hMass (hUpper r hr) (hOff r hr))

def dysonPhaseLiftArc {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v a b : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hab : a ≤ b) (W : ℝ → ℂ)
    (hCont : ContinuousOn W (Icc a b))
    (hUpper : ∀ r ∈ Icc a b,0 < (W r).im)
    (hOff : ∀ r ∈ Icc a b,W r ≠ stieltjesSpectralPoint u v) (offset d : ℂ)
    (hPhase : ∀ r ∈ Icc a b,finiteDysonPhase t (dysonGraphEdge t x u v) x (W r)=offset+(r:ℂ)*d) :
    DysonContourArc a b where
  path := W
  velocity := fun r => d*(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (W r))⁻¹
  continuousOn_path := hCont
  hasDerivWithinAt_path := by
    intro r hr
    have hI : Icc a b ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
    apply (hasDerivAt_finiteDysonPhase_lift x ht hv hMass (hCont.continuousAt hI)
      (hUpper r ⟨hr.1.le,hr.2.le⟩) (hOff r ⟨hr.1.le,hr.2.le⟩) offset d _).hasDerivWithinAt
    exact Filter.Eventually.mono hI fun q hq => hPhase q hq
  intervalIntegrable_velocity := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_finiteDysonPhase_lift_velocity x ht hv hMass hCont hUpper hOff d

end
end AggarwalHuang
