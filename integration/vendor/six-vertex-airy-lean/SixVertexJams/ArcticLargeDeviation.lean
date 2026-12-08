import SixVertexJams.UpperTailLargeDeviation
import SixVertexJams.TangentRate

/-!
# The fixed-row limit at a point of the open frozen corner

Use the two tangent parameters through the observation point, and move to
slightly higher columns and earlier rows for the lower bound.
-/

namespace SixVertexJams.Probe

open Filter Set
open scoped Topology

noncomputable section

theorem continuousAt_fixedRowExponent_tangent (P : Spectral.Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) :
    ContinuousAt (fun w : ℝ × ℝ => fixedRowExponent P (jointTangentParameters P w) w.1 w.2) z := by
  have hθ := (analyticAt_jointTangentParameters P hz).continuousAt
  have hDom : jointTangentParameters P z ∈ sampledRowTransformDomain :=
    jointTangentParameters_mapsTo P hz
  have hJ := (hasFDerivAt_jointRowRate P hDom).continuousAt.comp hθ
  have hX := hθ.fst.mul (continuous_fst.continuousAt (x := z))
  have hY := hθ.snd.mul (continuous_snd.continuousAt (x := z))
  exact (hJ.sub hX).sub hY

theorem exists_aboveBelowGradient (P : Spectral.Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) {c : ℝ}
    (hc : c < fixedRowExponent P (jointTangentParameters P z) z.1 z.2) :
    ∃ θ ∈ sampledRowTransformDomain,
      z.1 < jointRowGradientAbscissa P θ.1 θ.2 ∧ jointRowGradientHeight P θ.1 θ.2 < z.2 ∧
      c < fixedRowExponent P θ (jointRowGradientAbscissa P θ.1 θ.2)
        (jointRowGradientHeight P θ.1 θ.2) := by
  let w (t : ℝ) : ℝ × ℝ := (z.1 + t, z.2 - t)
  have hw : Continuous w := (continuous_const.add continuous_id).prodMk
    (continuous_const.sub continuous_id)
  have hw0 : w 0 = z := by simp [w]
  have hDom : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ largeDeviationDomain P := by
    apply (hw.continuousAt.tendsto.eventually _).filter_mono nhdsWithin_le_nhds
    rw [hw0]
    exact (isOpen_largeDeviationDomain P).eventually_mem hz
  have hContinuous := continuousAt_fixedRowExponent_tangent P hz
  have hL : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c < fixedRowExponent P (jointTangentParameters P (w t)) (w t).1 (w t).2 := by
    have h := (hw.continuousAt (x := (0 : ℝ))).tendsto
    rw [hw0] at h
    exact ((hContinuous.tendsto.comp h).eventually (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, htc, ht₀⟩ := (hDom.and (hL.and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0))).exists
  let θ := jointTangentParameters P (w t)
  have hθ : θ ∈ sampledRowTransformDomain := jointTangentParameters_mapsTo P ht
  have hG := jointGradientPoint_jointTangentParameters P ht
  have hX : jointRowGradientAbscissa P θ.1 θ.2 = (w t).1 := congrArg Prod.fst hG
  have hY : jointRowGradientHeight P θ.1 θ.2 = (w t).2 := congrArg Prod.snd hG
  refine ⟨θ, hθ, ?_, ?_, by rwa [hX, hY]⟩
  · rw [hX]
    exact lt_add_of_pos_right _ ht₀
  · rw [hY]
    exact sub_lt_self _ ht₀

/-- The log-tail limit (1.16), with the two-tangent exponent written using the
joint log-moment function. The entry-cut index is the observation row minus one. -/
theorem tendsto_fixedRowLogTail (P : Spectral.Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) (r : (n : ℕ) → Fin (n + 1)) (u : ℕ → ℝ)
    (hx : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 z.1))
    (hy : Tendsto (fun n => ((r n).val : ℝ) / (n + 1 : ℝ)) atTop (𝓝 z.2)) :
    Tendsto (fun n => fixedRowLogTail P (r n) (u n)) atTop
      (𝓝 (fixedRowExponent P (jointTangentParameters P z) z.1 z.2)) :=
  tendsto_fixedRowLogTail_of_gradient_approximation P (jointTangentParameters_mapsTo P hz) r u hx hy
    (fun _ hc => exists_aboveBelowGradient P hz hc)

/-- The limit in Theorem 1.6, with the same exponent as the tangent area
in (1.15). The one-based observation row is `r n + 1`. -/
theorem tendsto_fixedRowLogTail_arcticRate (P : Spectral.Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) (r : (n : ℕ) → Fin (n + 1)) (u : ℕ → ℝ)
    (hx : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 z.1))
    (hy : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 z.2)) :
    Tendsto (fun n => fixedRowLogTail P (r n) (u n)) atTop (𝓝 (-arcticRate P z)) := by
  have h := hy.sub tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [sub_zero, ← sub_div, add_sub_cancel_right] at h
  have hExp : fixedRowExponent P (jointTangentParameters P z) z.1 z.2 = -arcticRate P z := by
    rw [arcticRate_eq_legendre P hz, fixedRowExponent]
    ring
  rw [← hExp]
  exact tendsto_fixedRowLogTail P hz r u hx h

end

end SixVertexJams.Probe
