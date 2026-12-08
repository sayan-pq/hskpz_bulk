import SixVertexJams.ArcticLDPUniform
import SixVertexJams.ArcticCornerShape

/-!
# Theorem 1.6 in all four corner orientations
-/

namespace SixVertexJams.ArcticCorner

open Set Filter Spectral
open scoped Topology

noncomputable section

/-- The normalized log probability of the reflected upper-tail event
under the original, unreflected configuration law. -/
def fixedRowLogTail (corner : ArcticCorner) (P : Parameters) {n : ℕ}
    (r : Fin (n + 1)) (u : ℝ) : ℝ :=
  Real.log (WindowLowerTail.probabilityOnConfigurations P.weights
    (fun σ : Configuration (n + 1) =>
      u ≤ (WindowLowerTail.outerPosition (corner.reflection (n + 1) σ) (r.val + 1) : ℝ))) /
    (n + 1 : ℝ)

theorem fixedRowLogTail_eq_oriented (corner : ArcticCorner) (P : Parameters)
    {n : ℕ} (r : Fin (n + 1)) (u : ℝ) :
    corner.fixedRowLogTail P r u = Probe.fixedRowLogTail (corner.parameters P) r u := by
  unfold fixedRowLogTail Probe.fixedRowLogTail
  rw [WindowLowerTail.upperTailProbability_eq_oneBased]
  have h := probabilityOnConfigurations_reflection corner P
    (fun σ : Configuration (n + 1) => u ≤ (WindowLowerTail.outerPosition σ (r.val + 1) : ℝ))
  rw [h]

theorem tendsto_fixedRowLogTail_arcticRate (corner : ArcticCorner) (P : Parameters)
    {z : ℝ × ℝ} (hz : z ∈ Probe.largeDeviationDomain (corner.parameters P))
    (r : (n : ℕ) → Fin (n + 1)) (u : ℕ → ℝ)
    (hx : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 z.1))
    (hy : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 z.2)) :
    Tendsto (fun n => corner.fixedRowLogTail P (r n) (u n)) atTop
      (𝓝 (-Probe.arcticRate (corner.parameters P) z)) := by
  simpa only [fixedRowLogTail_eq_oriented] using
    Probe.tendsto_fixedRowLogTail_arcticRate (corner.parameters P) hz r u hx hy

theorem eventually_fixedRowLogTail_arcticRate_uniform (corner : ArcticCorner) (P : Parameters)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hD : K ⊆ Probe.largeDeviationDomain (corner.parameters P))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : Fin (n + 1)) (u : ℝ),
      let z : ℝ × ℝ := (u / (n + 1 : ℝ), ((r.val : ℝ) + 1) / (n + 1 : ℝ))
      z ∈ K → |corner.fixedRowLogTail P r u + Probe.arcticRate (corner.parameters P) z| < ε := by
  simpa only [fixedRowLogTail_eq_oriented] using
    Probe.eventually_fixedRowLogTail_arcticRate_uniform (corner.parameters P) hK hD hε

end

end SixVertexJams.ArcticCorner
