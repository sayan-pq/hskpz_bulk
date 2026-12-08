import AggarwalHuang.DysonPhaseCriticalPoint
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Actual holomorphic inverse phase charts away from the upper saddle

The phase is holomorphic in the upper half-plane, and its only
critical point there is the specified saddle. Every other upper
point has an actual inverse chart whose whole source remains above
the real axis and avoids the saddle. The inverse derivative is the
reciprocal of the true phase derivative throughout the target.
-/

namespace AggarwalHuang

open Set Filter Complex
open scoped Topology

noncomputable section

theorem differentiableOn_finiteDysonPhase_upper {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) :
    DifferentiableOn ℂ (finiteDysonPhase t E x) {w : ℂ | 0 < w.im} := by
  intro w hw
  apply (hasDerivAt_finiteDysonPhase x ht E w _).differentiableAt.differentiableWithinAt
  intro i
  exact Complex.mem_slitPlane_iff.mpr (Or.inr (by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne'))

theorem exists_finiteDysonPhase_localInverse {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {w : ℂ} (hw : 0 < w.im)
    (hws : w ≠ stieltjesSpectralPoint u v) :
    let F := finiteDysonPhase t (dysonGraphEdge t x u v) x
    ∃ G : OpenPartialHomeomorph ℂ ℂ,
      (G : ℂ → ℂ)=F ∧ w ∈ G.source ∧
      G.source ⊆ {z : ℂ | 0 < z.im ∧ z ≠ stieltjesSpectralPoint u v} ∧
      F w ∈ G.target ∧ G.symm (F w)=w ∧
      (∀ z ∈ G.target,HasDerivAt G.symm (deriv F (G.symm z))⁻¹ z) ∧
      (∀ z ∈ G.target,AnalyticAt ℂ G.symm z) := by
  intro F
  let H := {z : ℂ | 0 < z.im}
  let U := {z : ℂ | 0 < z.im ∧ z ≠ stieltjesSpectralPoint u v}
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hU : IsOpen U := hH.inter isClosed_singleton.isOpen_compl
  have hDiff : DifferentiableOn ℂ F H := differentiableOn_finiteDysonPhase_upper x ht _
  have hFD : HasDerivAt F (deriv F w) w := (hDiff.differentiableAt (hH.mem_nhds hw)).hasDerivAt
  have hHol : ContDiffAt ℂ 1 F w := (hDiff.analyticAt (hH.mem_nhds hw)).contDiffAt
  have hNZ : deriv F w ≠ 0 := deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv hMass hw hws
  let G₀ := hHol.toOpenPartialHomeomorph F (hFD.hasFDerivAt_equiv hNZ) one_ne_zero
  let G := G₀.restrOpen U hU
  have hG : (G : ℂ → ℂ)=F := rfl
  have hwG : w ∈ G.source := ⟨hHol.mem_toOpenPartialHomeomorph_source _ one_ne_zero,hw,hws⟩
  have hSource : G.source ⊆ U := fun _ hz => hz.2
  have hFw : F w ∈ G.target := by rw [←hG]; exact G.map_source hwG
  have hInv (z : ℂ) (hz : z ∈ G.target) : HasDerivAt G.symm (deriv F (G.symm z))⁻¹ z := by
    have hPt := hSource (G.map_target hz)
    have hNZPt : deriv F (G.symm z) ≠ 0 :=
      deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv hMass hPt.1 hPt.2
    apply G.hasDerivAt_symm hz hNZPt
    rw [hG]
    exact (hDiff.differentiableAt (hH.mem_nhds hPt.1)).hasDerivAt
  have hInvHol (z : ℂ) (hz : z ∈ G.target) : AnalyticAt ℂ G.symm z := by
    have hInvDiff : DifferentiableOn ℂ G.symm G.target := fun q hq =>
      (hInv q hq).differentiableAt.differentiableWithinAt
    exact hInvDiff.analyticAt (G.open_target.mem_nhds hz)
  refine ⟨G,hG,hwG,hSource,hFw,?_,hInv,hInvHol⟩
  rw [←hG]
  exact G.left_inv hwG

end
end AggarwalHuang
