import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Continuity

/-!+# Combining local vanishing at zeros with vanishing at infinity

The auxiliary function need not be continuous away from the zero set.
Compactness supplies the uniform exclusion needed along an arbitrary filter.
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

theorem tendsto_zero_of_image_zero_and_local_zero_control
    {X V U A : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [NormedAddCommGroup V] [NormedAddCommGroup U]
    (F : X → V) (hF : Continuous F) (G : X → U)
    (hInfinity : Tendsto G (Bornology.cobounded X) (𝓝 0))
    (hZero : ∀ z,F z=0 → Tendsto G (𝓝[≠] z) (𝓝 0))
    {l : Filter A} {W : A → X}
    (hImage : Tendsto (fun a => F (W a)) l (𝓝 0))
    (hAvoid : ∀ᶠ a in l,F (W a) ≠ 0) :
    Tendsto (fun a => G (W a)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S : Set X := {w | ε ≤ ‖G w‖ ∧ F w ≠ 0}
  have hInf : ∀ᶠ w in Bornology.cobounded X,‖G w‖ < ε := by
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hInfinity ε hε
  have hBound : Bornology.IsBounded S := Bornology.isBounded_def.mpr
    (hInf.mono fun w hw hs => (not_le_of_gt hw) hs.1)
  have hCompact : IsCompact (closure S) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hBound.closure⟩
  have hPositive : ∀ z ∈ closure S,0 < ‖F z‖ := by
    intro z hz
    apply norm_pos_iff.mpr
    intro hZeroAt
    have hLocal : ∀ᶠ w in 𝓝[≠] z,‖G w‖ < ε := by
      simpa only [dist_zero_right] using Metric.tendsto_nhds.mp (hZero z hZeroAt) ε hε
    have hN := eventually_nhdsWithin_iff.mp hLocal
    have hOut : ∀ᶠ w in 𝓝 z,w ∉ S := hN.mono fun w hw hs => by
      by_cases hwz : w=z
      · exact hs.2 (hwz ▸ hZeroAt)
      · exact (not_le_of_gt (hw hwz)) hs.1
    obtain ⟨w,hwOut,hwS⟩ := mem_closure_iff_nhds.mp hz _ hOut
    exact hwOut hwS
  obtain ⟨δ,hδ,hLower⟩ := hCompact.exists_forall_le' hF.norm.continuousOn hPositive
  have hSmall : ∀ᶠ a in l,‖F (W a)‖ < δ := by
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hImage δ hδ
  filter_upwards [hSmall,hAvoid] with a ha hNZ
  simp only [dist_zero_right]
  by_contra hNot
  have hWS : W a ∈ S := ⟨le_of_not_gt hNot,hNZ⟩
  exact (not_le_of_gt ha) (hLower (W a) (subset_closure hWS))

end AggarwalHuang
