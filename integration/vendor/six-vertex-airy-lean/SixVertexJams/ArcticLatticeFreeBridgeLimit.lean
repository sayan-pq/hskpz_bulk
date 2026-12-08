import SixVertexJams.ArcticEdgeCompactTilts
import SixVertexJams.LatticeCoalescingSandwich

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe Brownian LineEnsemble RowBridge MeasureTheory
open scoped Topology

noncomputable section

/-- Both regularizations of the Brownian free bridge law have one weak limit
at every pair of weakly ordered endpoint vectors. -/
def ClosedFreeBrownianExtension (m : ℕ) : Prop :=
  ∀ (x y : Fin (m + 1) → ℝ) (hx : Antitone x) (hy : Antitone y), ∃ μ : ProbabilityMeasure (Block m),
    ∃ e : ℕ → ℝ, ∃ he : ∀ k, 0 < e k,
      Tendsto (fun k => freeBrownianBlockLaw (freeBridgeLower x (e k)) (freeBridgeLower y (e k))
        (strictAnti_freeBridgeLower hx (he k)) (strictAnti_freeBridgeLower hy (he k))) atTop (𝓝 μ) ∧
      Tendsto (fun k => freeBrownianBlockLaw (freeBridgeRaise x (e k)) (freeBridgeRaise y (e k))
        (strictAnti_freeBridgeRaise hx (he k)) (strictAnti_freeBridgeRaise hy (he k))) atTop (𝓝 μ) ∧
      ∀ᵐ L ∂(μ : Measure (Block m)), InteriorBridgeOrder L

theorem standardFreeBridgeLimit_of_closedExtension (P : Parameters) (m : ℕ)
    (hBrownian : ClosedFreeBrownianExtension m) : StandardFreeBridgeLimit P m := by
  intro B d u v hu hv hU hd hdTop D hD hLower hUpper a R hR hRtop hScale hDrift hCap x y hx hy hStart hFinish
  obtain ⟨μ, e, he, hLo, hHi, hOrder⟩ := hBrownian x y hx hy
  let S := Icc (v / 2) (2 * v)
  have hS : IsCompact S := isCompact_Icc
  have hSpos : S ⊆ Ioi 0 := fun _ hz => (half_pos hv).trans_le hz.1
  have huS : ∀ᶠ i in atTop, u i ∈ S := hU (Icc_mem_nhds (by linarith) (by linarith))
  refine ⟨μ, ?_, hOrder⟩
  apply tendsto_rescaledFreeBridgeLaw_of_endpoint_approximation P.weights P.weights_admissible
    hS hSpos d B D (fun _ => 0) a u R hd hdTop hD hu huS hR hRtop hx hy
    _ _ hScale hDrift hLower hUpper hCap e he hLo hHi
  · intro j
    simpa only [RowBridge.column, zero_add, Int.cast_natCast] using hStart j
  · intro j
    simpa only [RowBridge.column, zero_add, Int.cast_natCast] using hFinish j

end

end SixVertexJams.WindowLowerTail
