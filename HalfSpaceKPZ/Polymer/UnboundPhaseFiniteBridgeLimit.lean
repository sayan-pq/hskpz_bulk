module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeBridgeVertexLimit
public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaRawCenter
public import HalfSpaceKPZ.Polymer.UnboundPhaseFiniteBridgeBound
public import HalfSpaceKPZ.Probability.BrownianBridgeSoftScaling

/-! # Brownian grid limits for the free bridge used in Proposition 3.2 -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem exists_tendsto_extension_of_strictMono {X : Type*} [TopologicalSpace X]
    {s : ℕ → ℕ} (hs : StrictMono s) {x : ℕ → X} {z : X} (hx : Tendsto x atTop (𝓝 z)) :
    ∃ f : ℕ → X, f ∘ s = x ∧ Tendsto f atTop (𝓝 z) := by
  classical
  let f (n : ℕ) := if h : ∃ k, s k = n then x h.choose else z
  have hfs (k : ℕ) : f (s k) = x k := by
    have h : ∃ j, s j = s k := ⟨k,rfl⟩
    simp only [f,dite_eq_left h,hs.injective h.choose_spec]
  refine ⟨f,funext hfs,tendsto_def.mpr ?_⟩
  intro U hU
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hx.eventually hU)
  refine eventually_atTop.mpr ⟨s k,?_⟩
  intro n hn
  by_cases h : ∃ j, s j = n
  · simp only [f,dite_eq_left h]
    exact hk _ (hs.le_iff_le.mp (by simpa only [h.choose_spec] using hn))
  · simp only [f,dite_eq_right h]
    exact mem_of_mem_nhds hU

/-- The continuously transformed free-bridge vertex law has the Brownian
limit in which both duration and affine height coordinates are rescaled. -/
theorem tendsto_pinnedFreeGammaPathLaw_scaledVertices {J : Type*} [Fintype J]
    (p T : ℝ≥0) (hp : 0 < p) (hT : 0 < T)
    (q : ℕ → ℕ) (hq : ∀ N, 0 < q N)
    (hLen : Tendsto (fun N ↦ freeLogGammaMesh N*(q N+1:ℕ)) atTop (𝓝 (↑(p^2*T):ℝ)))
    (a b : ℕ → ℝ) (a₀ b₀ d e : ℝ) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (j : (N : ℕ) → J → Fin (q N+2)) (τ : J → ℝ≥0) (hτ : ∀ i, τ i < T)
    (hj : ∀ i, Tendsto (fun N ↦ freeLogGammaMesh N*(j N i).val) atTop (𝓝 (↑(p^2*τ i):ℝ)))
    (D : ℕ → J → ℝ) (hD : ∀ i, Tendsto (fun N ↦ D N i) atTop (𝓝 (d+e*(τ i:ℝ)))) :
    Tendsto (fun N ↦ (pinnedFreeGammaPathLaw N (q N) (hq N) true (a N) (b N)).map
      (fun f i ↦ f (freeGammaBridgeVertexFraction (q N) (j N i))/(p:ℝ)+D N i)) atTop
      (𝓝 (brownianPathLaw.toProbabilityMeasure.map
        (fun f i ↦ brownianBridgePath T (a₀/(p:ℝ)+d) (b₀/(p:ℝ)+d+e*(T:ℝ)) f (τ i)))) := by
  let D₀ (i : J) := d+e*(τ i:ℝ)
  have hP := tendsto_pinnedFreeGammaPathLaw_vertices (fun _ ↦ true) q hq (p^2*T) (by positivity)
    hLen a b a₀ b₀ ha hb j (fun i ↦ p^2*τ i) (fun i ↦ mul_lt_mul_of_pos_left (hτ i) (by positivity)) hj
  let g (z : (J → ℝ) × (J → ℝ)) (i : J) := z.1 i/(p:ℝ)+z.2 i
  have hg : Continuous g := continuous_pi fun i ↦
    (((continuous_apply i).comp continuous_fst).div_const _).add ((continuous_apply i).comp continuous_snd)
  have h := tendsto_probabilityMeasure_map_param hP (tendsto_pi_nhds.2 hD) g hg
  have hSrc (N : ℕ) :
      ((pinnedFreeGammaPathLaw N (q N) (hq N) true (a N) (b N)).map
        (fun f i ↦ f (freeGammaBridgeVertexFraction (q N) (j N i)))).map (fun z ↦ g (z,D N)) =
      (pinnedFreeGammaPathLaw N (q N) (hq N) true (a N) (b N)).map
        (fun f i ↦ f (freeGammaBridgeVertexFraction (q N) (j N i))/(p:ℝ)+D N i) := by
    apply ProbabilityMeasure.toMeasure_injective
    have hf : Measurable (fun (f : UnitIntervalRealPath) i ↦ f (freeGammaBridgeVertexFraction (q N) (j N i))) :=
      Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
    have hG : Measurable (fun z ↦ g (z,D N)) := (hg.comp (continuous_id.prodMk continuous_const)).measurable
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map hG hf]
    rfl
  have hTar : ((brownianPathLaw.toProbabilityMeasure.map
      (fun f i ↦ brownianBridgePath (p^2*T) a₀ b₀ f (p^2*τ i))).map (fun z ↦ g (z,D₀))) =
      brownianPathLaw.toProbabilityMeasure.map
        (fun f i ↦ brownianBridgePath T (a₀/(p:ℝ)+d) (b₀/(p:ℝ)+d+e*(T:ℝ)) f (τ i)) := by
    apply ProbabilityMeasure.toMeasure_injective
    let u (f : C(ℝ≥0,ℝ)) (i : J) := brownianBridgePath (p^2*T) a₀ b₀ f (p^2*τ i)
    let v (f : C(ℝ≥0,ℝ)) (i : J) := brownianBridgePath T (a₀/(p:ℝ)+d) (b₀/(p:ℝ)+d+e*(T:ℝ)) f (τ i)
    have hu : Measurable u := Measurable.of_eval fun _ ↦ (ContinuousMap.measurable_eval _).comp
      (measurable_brownianBridgePath _ _ _)
    have hv : Measurable v := Measurable.of_eval fun _ ↦ (ContinuousMap.measurable_eval _).comp
      (measurable_brownianBridgePath _ _ _)
    have hG : Measurable (fun z ↦ g (z,D₀)) := (hg.comp (continuous_id.prodMk continuous_const)).measurable
    simp only [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure]
    change (brownianPathLaw.map u).map (fun z ↦ g (z,D₀)) = brownianPathLaw.map v
    rw [Measure.map_map hG hu]
    have hEq : (fun z ↦ g (z,D₀)) ∘ u = v ∘ scaledBrownianPath p := by
      funext f i
      have hE := congrArg (fun (h : C(ℝ≥0,ℝ)) ↦ h (τ i)) (scaledAffineBridgePath_brownianBridgePath hp hT a₀ b₀ d e f)
      change (p:ℝ)⁻¹*brownianBridgePath (p^2*T) a₀ b₀ f (p^2*τ i)+d+e*(τ i:ℝ) = _ at hE
      change brownianBridgePath (p^2*T) a₀ b₀ f (p^2*τ i)/(p:ℝ)+(d+e*(τ i:ℝ)) = _
      rw [div_eq_mul_inv,mul_comm,←add_assoc,hE]
      rfl
    rw [hEq,←Measure.map_map hv (measurable_scaledBrownianPath p),(hasLaw_scaledBrownianPath hp).map_eq]
  simpa only [hSrc,hTar,D₀] using h

end HalfSpaceKPZ.Polymer
