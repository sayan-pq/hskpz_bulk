module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeBridgeWindowSplit

/-! # Finite-dimensional convergence at exact lattice vertices -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The vertex vector of a polygonally interpolated bridge is exactly the
 corresponding vector of its centered position-coordinate law. -/
theorem coe_map_pinnedFreeGammaPathLaw_vertices {J : Type*} [Fintype J]
    (N q : ℕ) (hq : 0 < q) (initial : Bool) (a b : ℝ) (j : J → Fin (q+2)) :
    (↑((pinnedFreeGammaPathLaw N q hq initial a b).map
      (fun f i => f (freeGammaBridgeVertexFraction q (j i)))) : Measure (J → ℝ)) =
    (pinnedFreeGammaPositionLaw (freeLogGammaShape N) q initial a b
      (ENNReal.ofReal (freeLogGammaBlockDensity (freeLogGammaShape N) ((q+1)/2) ((q+1)%2!=0) initial (b-a)))).map
        (fun z i => freeGammaBridgeVertices a b z (j i)) := by
  let V := pinnedFreeGammaPositionLaw (freeLogGammaShape N) q initial a b
    (ENNReal.ofReal (freeLogGammaBlockDensity (freeLogGammaShape N) ((q+1)/2) ((q+1)%2!=0) initial (b-a)))
  let W (f : UnitIntervalRealPath) (i : J) := f (freeGammaBridgeVertexFraction q (j i))
  have mW : Measurable W := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  change (V.map (freeGammaPositionPath q a b)).map W = _
  rw [Measure.map_map mW (measurable_freeGammaPositionPath _ _ _)]
  congr 1
  funext z i
  exact freeGammaPositionPath_apply_vertex q a b z (j i)

/-- Moving lattice vertices at interior physical times have the corresponding
Brownian bridge finite-dimensional limit. The lattice lengths, endpoint
heights, and initial parity may all move. -/
theorem tendsto_pinnedFreeGammaPathLaw_vertices {J : Type*} [Fintype J]
    (initial : ℕ → Bool) (q : ℕ → ℕ) (hq : ∀ N, 0 < q N) (T : ℝ≥0) (hT : 0 < T)
    (ht : Tendsto (fun N => freeLogGammaMesh N*(q N+1:ℕ)) atTop (𝓝 (T:ℝ)))
    (a b : ℕ → ℝ) (a₀ b₀ : ℝ) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (j : (N : ℕ) → J → Fin (q N+2)) (τ : J → ℝ≥0) (hτ : ∀ i, τ i < T)
    (hj : ∀ i, Tendsto (fun N => freeLogGammaMesh N*(j N i).val) atTop (𝓝 (τ i:ℝ))) :
    Tendsto (fun N => (pinnedFreeGammaPathLaw N (q N) (hq N) (initial N) (a N) (b N)).map
      (fun f i => f (freeGammaBridgeVertexFraction (q N) (j N i)))) atTop
      (𝓝 (brownianPathLaw.toProbabilityMeasure.map (fun p i => brownianBridgePath T a₀ b₀ p (τ i)))) := by
  let u (N : ℕ) (i : J) := freeGammaBridgeVertexFraction (q N) (j N i)
  have hT' : (0:ℝ) < (T:ℝ) := hT
  let u₀ (i : J) : Set.Icc (0:ℝ) 1 :=
    ⟨(τ i:ℝ)/(T:ℝ),div_nonneg (τ i).property hT'.le,(div_le_one hT').2 (hτ i).le⟩
  have hu (i : J) : Tendsto (fun N => u N i) atTop (𝓝 (u₀ i)) := by
    apply tendsto_subtype_rng.2
    have H := (hj i).div ht hT'.ne'
    apply H.congr'
    exact Eventually.of_forall fun N => by
      change (freeLogGammaMesh N*((j N i).val:ℝ))/(freeLogGammaMesh N*(↑(q N+1):ℝ)) =
        ((j N i).val:ℝ)/(q N+1:ℕ)
      have hδ : freeLogGammaMesh N ≠ 0 := by unfold freeLogGammaMesh; positivity
      have hq' : ((q N+1:ℕ):ℝ) ≠ 0 := by positivity
      field_simp
  have hI (i : J) : (u₀ i).val < 1 := (div_lt_one hT').2 (hτ i)
  have H := tendsto_pinnedFreeGammaPathLaw_positions initial q hq T hT ht a b a₀ b₀ ha hb u u₀ hu hI
  have he (i : J) : T*(u₀ i).val.toNNReal = τ i := by
    apply NNReal.eq
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (u₀ i).property.1]
    change (T:ℝ)*((τ i:ℝ)/(T:ℝ)) = τ i
    field_simp
  simpa only [he,u] using H

end HalfSpaceKPZ.Polymer
