import AggarwalHuang.DysonContourArcs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Smooth reparametrization of native contour arcs

A continuously differentiable real parameter map may turn or reverse
direction.  Its real derivative multiplies the original contour
velocity, and continuous-integrand substitution preserves the exact
oriented contour integral without a monotonicity assumption.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval

noncomputable section

theorem hasDerivAt_dysonContour_reparametrized_path
    {a b c d : ℝ} (γ : DysonContourArc a b)
    (hPathDeriv : ∀ u ∈ Icc a b, HasDerivAt γ.path (γ.velocity u) u)
    (ρ ρ' : ℝ → ℝ)
    (hDerivρ : ∀ q ∈ Icc c d, HasDerivAt ρ (ρ' q) q)
    (hMaps : MapsTo ρ (Icc c d) (Icc a b))
    {q : ℝ} (hq : q ∈ Icc c d) :
    HasDerivAt (γ.path ∘ ρ) ((ρ' q:ℂ)*γ.velocity (ρ q)) q := by
  simpa only [Function.comp_def,real_smul] using
    (hPathDeriv (ρ q) (hMaps hq)).scomp q (hDerivρ q hq)

def DysonContourArc.reparametrize
    {a b c d : ℝ} (γ : DysonContourArc a b) (hcd : c ≤ d)
    (hVelocity : ContinuousOn γ.velocity (Icc a b))
    (hPathDeriv : ∀ u ∈ Icc a b, HasDerivAt γ.path (γ.velocity u) u)
    (ρ ρ' : ℝ → ℝ)
    (hρ : ContinuousOn ρ (Icc c d)) (hρ' : ContinuousOn ρ' (Icc c d))
    (hDerivρ : ∀ q ∈ Icc c d, HasDerivAt ρ (ρ' q) q)
    (hMaps : MapsTo ρ (Icc c d) (Icc a b)) : DysonContourArc c d where
  path := γ.path ∘ ρ
  velocity := fun q => (ρ' q:ℂ)*γ.velocity (ρ q)
  continuousOn_path := γ.continuousOn_path.comp hρ hMaps
  hasDerivWithinAt_path := fun _ hq =>
    (hasDerivAt_dysonContour_reparametrized_path γ hPathDeriv ρ ρ' hDerivρ hMaps
      ⟨hq.1.le,hq.2.le⟩).hasDerivWithinAt
  intervalIntegrable_velocity :=
    ((Complex.continuous_ofReal.comp_continuousOn hρ').mul
      (hVelocity.comp hρ hMaps)).intervalIntegrable_of_Icc hcd

@[simp] theorem DysonContourArc.reparametrize_path
    {a b c d : ℝ} (γ : DysonContourArc a b) (hcd : c ≤ d)
    (hVelocity : ContinuousOn γ.velocity (Icc a b))
    (hPathDeriv : ∀ u ∈ Icc a b, HasDerivAt γ.path (γ.velocity u) u)
    (ρ ρ' : ℝ → ℝ)
    (hρ : ContinuousOn ρ (Icc c d)) (hρ' : ContinuousOn ρ' (Icc c d))
    (hDerivρ : ∀ q ∈ Icc c d, HasDerivAt ρ (ρ' q) q)
    (hMaps : MapsTo ρ (Icc c d) (Icc a b)) (q : ℝ) :
    (γ.reparametrize hcd hVelocity hPathDeriv ρ ρ' hρ hρ' hDerivρ hMaps).path q = γ.path (ρ q) := rfl

@[simp] theorem DysonContourArc.reparametrize_velocity
    {a b c d : ℝ} (γ : DysonContourArc a b) (hcd : c ≤ d)
    (hVelocity : ContinuousOn γ.velocity (Icc a b))
    (hPathDeriv : ∀ u ∈ Icc a b, HasDerivAt γ.path (γ.velocity u) u)
    (ρ ρ' : ℝ → ℝ)
    (hρ : ContinuousOn ρ (Icc c d)) (hρ' : ContinuousOn ρ' (Icc c d))
    (hDerivρ : ∀ q ∈ Icc c d, HasDerivAt ρ (ρ' q) q)
    (hMaps : MapsTo ρ (Icc c d) (Icc a b)) (q : ℝ) :
    (γ.reparametrize hcd hVelocity hPathDeriv ρ ρ' hρ hρ' hDerivρ hMaps).velocity q =
      (ρ' q:ℂ)*γ.velocity (ρ q) := rfl

/-- Exact continuous-integrand substitution for a native arc.  The
parameter map need not be monotone or one-to-one. -/
theorem DysonContourArc.integral_reparametrize
    {a b c d : ℝ} (γ : DysonContourArc a b) (hcd : c ≤ d)
    (hVelocity : ContinuousOn γ.velocity (Icc a b))
    (hPathDeriv : ∀ u ∈ Icc a b, HasDerivAt γ.path (γ.velocity u) u)
    (ρ ρ' : ℝ → ℝ)
    (hρ : ContinuousOn ρ (Icc c d)) (hρ' : ContinuousOn ρ' (Icc c d))
    (hDerivρ : ∀ q ∈ Icc c d, HasDerivAt ρ (ρ' q) q)
    (hMaps : MapsTo ρ (Icc c d) (Icc a b))
    {f : ℂ → ℂ} (hf : ContinuousOn f (γ.path '' Icc a b)) :
    (γ.reparametrize hcd hVelocity hPathDeriv ρ ρ' hρ hρ' hDerivρ hMaps).integral f =
      ∫ u in ρ c..ρ d, γ.velocity u*f (γ.path u) := by
  let g : ℝ → ℂ := fun u => γ.velocity u*f (γ.path u)
  have hg : ContinuousOn g (Icc a b) :=
    hVelocity.mul (hf.comp γ.continuousOn_path (mapsTo_image _ _))
  have hImage : ρ '' uIcc c d ⊆ Icc a b := by
    rw [uIcc_of_le hcd]
    exact hMaps.image_subset
  have hDerivρ' : ∀ q ∈ uIcc c d, HasDerivAt ρ (ρ' q) q := by
    simpa only [uIcc_of_le hcd] using hDerivρ
  have hContρ' : ContinuousOn ρ' (uIcc c d) := by
    simpa only [uIcc_of_le hcd] using hρ'
  have hSub := intervalIntegral.integral_deriv_smul_comp' hDerivρ' hContρ' (hg.mono hImage)
  simpa only [DysonContourArc.integral,DysonContourArc.reparametrize,
    Function.comp_def,real_smul,mul_assoc,g] using hSub

theorem DysonContourArc.integral_reparametrize_of_endpoints
    {a b c d : ℝ} (γ : DysonContourArc a b) (hcd : c ≤ d)
    (hVelocity : ContinuousOn γ.velocity (Icc a b))
    (hPathDeriv : ∀ u ∈ Icc a b, HasDerivAt γ.path (γ.velocity u) u)
    (ρ ρ' : ℝ → ℝ)
    (hρ : ContinuousOn ρ (Icc c d)) (hρ' : ContinuousOn ρ' (Icc c d))
    (hDerivρ : ∀ q ∈ Icc c d, HasDerivAt ρ (ρ' q) q)
    (hMaps : MapsTo ρ (Icc c d) (Icc a b))
    (hStart : ρ c=a) (hEnd : ρ d=b)
    {f : ℂ → ℂ} (hf : ContinuousOn f (γ.path '' Icc a b)) :
    (γ.reparametrize hcd hVelocity hPathDeriv ρ ρ' hρ hρ' hDerivρ hMaps).integral f = γ.integral f := by
  rw [γ.integral_reparametrize hcd hVelocity hPathDeriv ρ ρ' hρ hρ' hDerivρ hMaps hf,hStart,hEnd]
  rfl

end
end AggarwalHuang
