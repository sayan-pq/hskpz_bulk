import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Restricting holomorphic derivatives to the real axis
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem contDiffAt_im_realTrace {s : Set ℂ} (hs : IsOpen s) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F s) {x : ℝ} (hx : (x:ℂ) ∈ s) (k : WithTop ℕ∞) :
    ContDiffAt ℝ k (fun y : ℝ => (F (y:ℂ)).im) x := by
  have hA : AnalyticAt ℂ F (x:ℂ) := hF.analyticAt (hs.mem_nhds hx)
  have hR : ContDiffAt ℝ k F (x:ℂ) := (hA.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hTrace := hR.comp x Complex.ofRealCLM.contDiff.contDiffAt
  exact Complex.imCLM.contDiff.contDiffAt.comp x hTrace

theorem iteratedDeriv_im_realTrace {s : Set ℂ} (hs : IsOpen s) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F s) (k : ℕ) :
    EqOn (iteratedDeriv k (fun y : ℝ => (F (y:ℂ)).im))
      (fun y => (iteratedDeriv k F (y:ℂ)).im) ((fun y : ℝ => (y:ℂ)) ⁻¹' s) := by
  have hOpen : IsOpen ((fun y : ℝ => (y:ℂ)) ⁻¹' s) := hs.preimage Complex.continuous_ofReal
  have hSmooth (n : ℕ) : ContDiffOn ℂ ((⊤:ℕ∞):WithTop ℕ∞) (iteratedDeriv n F) s := by
    induction n with
    | zero =>
      rw [iteratedDeriv_zero]
      exact fun u hu => (hF.analyticAt (hs.mem_nhds hu)).contDiffAt.contDiffWithinAt
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen hs le_rfl
  induction k with
  | zero => simp only [iteratedDeriv_zero,eqOn_refl]
  | succ k ih =>
    intro x hx
    have hN : ∀ᶠ y : ℝ in 𝓝 x, (y:ℂ) ∈ s := hOpen.mem_nhds hx
    have hEq : iteratedDeriv k (fun y : ℝ => (F (y:ℂ)).im) =ᶠ[𝓝 x]
        (fun y => (iteratedDeriv k F (y:ℂ)).im) := hN.mono fun y hy => ih hy
    have hC := (hSmooth k).contDiffAt (hs.mem_nhds hx)
    have hDeriv := (hC.differentiableAt (by simp)).hasDerivAt.comp_ofReal (z := x)
    have hIm : HasDerivAt (fun y : ℝ => (iteratedDeriv k F (y:ℂ)).im)
        (deriv (iteratedDeriv k F) (x:ℂ)).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hDeriv
    rw [iteratedDeriv_succ,hEq.deriv_eq,hIm.deriv]
    simp only [iteratedDeriv_succ]

theorem iteratedDeriv_eventuallyEq_real {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedDeriv n f =ᶠ[𝓝 x] iteratedDeriv n g := by
  induction n generalizing x with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    exact h.eventuallyEq_nhds.mono fun _ hz => (ih hz).deriv_eq

end

end AggarwalHuang
