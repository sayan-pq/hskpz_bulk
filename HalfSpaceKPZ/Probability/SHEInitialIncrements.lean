module

public import HalfSpaceKPZ.Probability.SHEMomentIncrements
public import HalfSpaceKPZ.Probability.SHETimeReversal
import Mathlib.Tactic.Ring

/-! # Transfer terminal increment estimates to the initial endpoint -/

noncomputable section

public section

open MeasureTheory
open scoped ENNReal

namespace HalfSpaceKPZ

/-- Reversing the white noise sends the reversed kernel to the original
kernel, as an equality of random variables almost surely. -/
theorem ae_sheChaosKernel_reflectTime {p : ℝ → ℝ → ℝ → ℝ}
    (H : ∀ T, GaussianKernelBound p T) (hp : ∀ d x y, p d x y = p d y x)
    (a b : SpaceTime) (hab : a.2 < b.2) :
    (fun ω ↦ sheChaosKernel (a := reflectTime b) (b := reflectTime a)
        (H ((reflectTime a).2 - (reflectTime b).2)) (reflectTime_snd_lt hab)
          (reindexWhiteNoise measurePreserving_reflectTime ω)) =ᵐ[whiteNoiseLaw]
      ⇑(sheChaosKernel (H (b.2-a.2)) hab) := by
  let e := measurePreserving_reflectTime
  let h := measurePreserving_reindexWhiteNoise e
  let X := sheChaosKernel (a := reflectTime b) (b := reflectTime a)
    (H ((reflectTime a).2-(reflectTime b).2)) (reflectTime_snd_lt hab)
  have hEq := sheChaosKernel_reflectTime H hp a b hab
  exact (Lp.coeFn_compMeasurePreserving X h).symm.trans (by rw [hEq])

/-- Every terminal difference estimate for a symmetric heat kernel gives the
same Lp estimate for an initial difference, via time reversal. -/
theorem exists_lp_sheChaosKernel_sub_initial_le {p : ℝ → ℝ → ℝ → ℝ} {ε T q : ℝ}
    (H : ∀ T, GaussianKernelBound p T) (hp : ∀ d x y, p d x y = p d y x)
    (hε : 0 < ε) (hεT : ε ≤ T) (hq : 0 < 2*q+1/2) (hq₁ : 2*q+1/2 ≤ 1) (m : ℕ) (hm : m ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {C : ℝ}, 0 ≤ C → ∀ a c b : SpaceTime,
      (hab : a.2 < b.2) → (hcb : c.2 < b.2) →
      ε ≤ b.2-a.2 → ε ≤ b.2-c.2 → b.2-a.2 ≤ T → b.2-c.2 ≤ T →
      TerminalIncrementBound p T C q (reflectTime a) (reflectTime c) →
      ∃ X : Lp ℝ ((2*m : ℕ) : ℝ≥0∞) whiteNoiseLaw,
        ⇑X =ᵐ[whiteNoiseLaw] ⇑(sheChaosKernel (H (b.2-c.2)) hcb - sheChaosKernel (H (b.2-a.2)) hab) ∧
          ‖X‖ ≤ B * C := by
  obtain ⟨B,hB,hEnd⟩ := exists_lp_sheChaosKernel_sub_le (H T) hε hεT hq hq₁ m hm
  refine ⟨B,hB,fun {C} hC a c b hab hcb ha₀ hc₀ ha hc hOne ↦ ?_⟩
  have hΔa : (reflectTime a).2 - (reflectTime b).2 = b.2 - a.2 := by simp only [reflectTime, neg_sub_neg]
  have hΔc : (reflectTime c).2 - (reflectTime b).2 = b.2 - c.2 := by simp only [reflectTime, neg_sub_neg]
  obtain ⟨X,hX,hXn⟩ := hEnd hC (reflectTime b) (reflectTime a) (reflectTime c)
    (reflectTime_snd_lt hab) (reflectTime_snd_lt hcb) (hΔa ▸ ha₀) (hΔc ▸ hc₀)
    (hΔa ▸ ha) (hΔc ▸ hc) hOne (H _) (H _)
  let e := measurePreserving_reflectTime
  let f := reindexWhiteNoise e
  let hf := measurePreserving_reindexWhiteNoise e
  refine ⟨Lp.compMeasurePreserving f hf X,
    (Lp.coeFn_compMeasurePreserving X hf).trans ((hf.quasiMeasurePreserving.ae_eq_comp hX).trans ?_),
    (Lp.norm_compMeasurePreserving X hf).trans_le hXn⟩
  let U := sheChaosKernel (a := reflectTime b) (b := reflectTime c) (H _) (reflectTime_snd_lt hcb)
  let V := sheChaosKernel (a := reflectTime b) (b := reflectTime a) (H _) (reflectTime_snd_lt hab)
  let U₀ := sheChaosKernel (H (b.2-c.2)) hcb
  let V₀ := sheChaosKernel (H (b.2-a.2)) hab
  change ⇑(U-V) ∘ f =ᵐ[whiteNoiseLaw] ⇑(U₀-V₀)
  filter_upwards [hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub U V), Lp.coeFn_sub U₀ V₀,
    ae_sheChaosKernel_reflectTime H hp c b hcb, ae_sheChaosKernel_reflectTime H hp a b hab] with ω hRev hOrig hU hV
  exact hRev.trans ((congrArg₂ (·-·) hU hV).trans hOrig.symm)

end HalfSpaceKPZ
