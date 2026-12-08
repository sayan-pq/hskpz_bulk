import AggarwalHuang.DysonSourceEndpointRank
import AggarwalHuang.DysonBandDescentGraphPhaseData

/-! # A strict-source descent graph starts at the source selected by its phase band -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section

private theorem dyson_open_integer_phase_band_of_half_band {θ : ℝ} {k : ℕ}
    (hBand : |θ-Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    Real.pi*(k:ℝ) < θ ∧ θ < Real.pi*((k:ℝ)+1) := by
  obtain ⟨hLower,hUpper⟩ := abs_le.mp hBand
  constructor <;> nlinarith only [Real.pi_gt_three,hLower,hUpper]

namespace DysonDescentGraphPhaseData

theorem source_index_of_phase_band {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : StrictMono x) {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    ∃ i : Fin (m+1),D.graph.path 0=(x i:ℂ) ∧ i.val=m-k ∧ gueCountAbove (x i) x=k := by
  obtain ⟨i,hSource⟩ := D.at_source
  have hEnd : Tendsto D.graph.path (𝓝[>] (0:ℝ)) (𝓝 (x i:ℂ)) := by
    rw [←hSource]
    exact D.graph.continuous_path.continuousAt.continuousWithinAt
  have hUpper : ∀ᶠ y in 𝓝[>] (0:ℝ),0 ≤ (D.graph.path y).im := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [D.graph.im_path]
    exact (show 0 < y from hy).le
  have hPhase : ∀ᶠ y in 𝓝[>] (0:ℝ),
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (D.graph.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (D.phase y hy).1
  have hOpen := dyson_open_integer_phase_band_of_half_band hBand
  have hCount := dyson_source_count_eq_of_upper_phase_band_endpoint x hx.injective t
    (dysonGraphEdge t x u v) i k _ hOpen D.graph.path hUpper hPhase hEnd
  have hIndex := dyson_source_index_eq_of_upper_phase_band_endpoint x hx t
    (dysonGraphEdge t x u v) i k _ hOpen D.graph.path hUpper hPhase hEnd
  exact ⟨i,hSource,by simpa only [Nat.add_sub_cancel] using hIndex,hCount⟩

theorem source_eq_of_same_phase_band {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : StrictMono x) {t u₁ v₁ u₂ v₂ : ℝ} {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂) (k : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    D₁.graph.path 0=D₂.graph.path 0 := by
  obtain ⟨i,hi,hIndex₁,-⟩ := D₁.source_index_of_phase_band hx k hBand₁
  obtain ⟨j,hj,hIndex₂,-⟩ := D₂.source_index_of_phase_band hx k hBand₂
  have he : i=j := Fin.ext (hIndex₁.trans hIndex₂.symm)
  rw [hi,hj,he]

end DysonDescentGraphPhaseData
end
end AggarwalHuang
