import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Quotients at common simple zeros
-/

namespace SixVertexJams

open Filter
open scoped Topology

private theorem eventuallyEq_simple_zero_factor {f : ℝ → ℝ} {x d : ℝ}
    (hAnalytic : AnalyticAt ℝ f x) (hZero : f x = 0) (hDeriv : HasDerivAt f d x)
    (hNonzero : d ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g x ∧ g x = d ∧ f =ᶠ[𝓝 x] (fun z => (z - x) * g z) := by
  have hNe : ¬∀ᶠ z in 𝓝 x, f z = 0 := by
    intro h
    have hz : HasDerivAt f 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h
    exact hNonzero (hDeriv.unique hz)
  obtain ⟨k, g, hg, hgNe, heq⟩ := hAnalytic.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hNe
  have hk : k = 1 := by
    cases k with
    | zero =>
      apply False.elim
      apply hgNe
      have he : f =ᶠ[𝓝 x] g := heq.mono fun _ h => by simpa using h
      rw [← he.eq_of_nhds]
      exact hZero
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        apply False.elim
        have hp : HasDerivAt (fun z : ℝ => (z - x) ^ (k + 2)) 0 x := by
          change HasDerivAt ((fun z : ℝ => z - x) ^ (k + 2)) 0 x
          simpa using ((hasDerivAt_id' x).sub_const x).pow (k + 2)
        have hdg : HasDerivAt g (deriv g x) x := hg.differentiableAt.hasDerivAt
        have hz : HasDerivAt f 0 x := by
          simpa using (hp.mul hdg).congr_of_eventuallyEq heq
        exact hNonzero (hDeriv.unique hz)
  subst k
  have he : f =ᶠ[𝓝 x] fun z => (z - x) * g z :=
    heq.mono fun _ h => by simpa using h
  have hdg : HasDerivAt g (deriv g x) x := hg.differentiableAt.hasDerivAt
  have hp : HasDerivAt (fun z : ℝ => z - x) 1 x := (hasDerivAt_id' x).sub_const x
  have hd' : HasDerivAt f (g x) x := by
    simpa using (hp.mul hdg).congr_of_eventuallyEq he
  exact ⟨g, hg, hd'.unique hDeriv, he⟩

/-- The quotient of two analytic functions with a common simple zero extends
analytically by the quotient of their derivatives. -/
theorem analyticAt_filledQuotient {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hf0 : f x = 0) (hg0 : g x = 0)
    (hdf : HasDerivAt f a x) (hdg : HasDerivAt g b x)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    AnalyticAt ℝ (fun z => if z = x then a / b else f z / g z) x := by
  obtain ⟨F, hF, hFa, heF⟩ := eventuallyEq_simple_zero_factor hf hf0 hdf ha
  obtain ⟨G, hG, hGb, heG⟩ := eventuallyEq_simple_zero_factor hg hg0 hdg hb
  apply (hF.div hG (hGb ▸ hb)).congr
  filter_upwards [heF, heG] with z hFz hGz
  by_cases h : z = x
  · simp [h, hFa, hGb]
  · simp only [if_neg h, Pi.div_apply, hFz, hGz]
    exact (mul_div_mul_left _ _ (sub_ne_zero.mpr h)).symm

end SixVertexJams
