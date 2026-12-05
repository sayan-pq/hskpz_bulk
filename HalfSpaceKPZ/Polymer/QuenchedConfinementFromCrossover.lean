module

public import HalfSpaceKPZ.Polymer.FullSpaceEndpointTails
public import HalfSpaceKPZ.Polymer.PolymerPathIncrementScaling

/-! # Bridge confinement from the exact one-point crossover identity -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem twoCut_law_of_skeleton
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (x s t : ℝ)
    (P : Kernel (NoiseTests → ℝ) C(Icc s t,ℝ))
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo s t), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω (x,s) (x,t) (Subtype.val ∘ τ))
    (a b : Ioo s t) (hab : a < b) : ∀ᵐ ω ∂whiteNoiseLaw,
    (P ω).map (fun f i ↦ f (bridgeInteriorTime ((![a,b] : Fin 2 → Ioo s t) i))) =
      quenchedBridgeSkeletonLaw F ω (x,s) (x,t) ![a.val,b.val] := by
  let τ : Fin 2 → Ioo s t := ![a,b]
  have hτ : StrictMono τ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hab
  have he : Subtype.val ∘ τ = ![a.val,b.val] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he,τ] using hP τ hτ

/-- At diverging durations the scaled annealed bridge supremum laws form
a tight family, conditional on the one-point full-space Laplace law. -/
theorem isTightMeasureSet_bridgeSupDisplacement_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (x s t : ℕ → ℝ)
    (hst : ∀ N, s N < t N) (hT : Tendsto (fun N ↦ t N-s N) atTop atTop)
    (P : ∀ N, Kernel (NoiseTests → ℝ) C(Icc (s N) (t N),ℝ)) [∀ N, IsMarkovKernel (P N)]
    (hWeighted : ∀ N, (bridgeWeightedNoise F (x N,s N) (x N,t N)).bind (P N) =
      heatBridgeSpaceTimeKernel (x N,s N) (x N,t N) • brownianClosedBridgeLaw (x N,s N) (x N,t N))
    (hP : ∀ N {n : ℕ} (τ : Fin n → Ioo (s N) (t N)), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P N ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω (x N,s N) (x N,t N) (Subtype.val ∘ τ)) :
    IsTightMeasureSet (range fun N ↦ (whiteNoiseLaw.bind (P N)).map
      (bridgeSupDisplacement (x N,s N) (x N,t N) (x N) ((t N-s N)^(2/3:ℝ)))) := by
  let ρ (N : ℕ) := (whiteNoiseLaw.bind (P N)).map
    (bridgeSupDisplacement (x N,s N) (x N,t N) (x N) ((t N-s N)^(2/3:ℝ)))
  have hκ : Tendsto (fun N ↦ ((t N-s N)/2)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp (hT.atTop_div_const (by norm_num : (0:ℝ)<2))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp ((hT.eventually_ge_atTop 1).and (hκ.eventually_ge_atTop 4))
  obtain ⟨C,hC,hTail⟩ := exists_fullSHE_endpoint_height_tails_of_crossoverLaw F mF hLaw
  have htight : IsTightMeasureSet (range fun N ↦ ρ (N+N₀)) := by
    exact isTightMeasureSet_bridgeSupDisplacement_of_endpoint_tails F mF
      (fun N ↦ x (N+N₀)) (fun N ↦ s (N+N₀)) (fun N ↦ t (N+N₀)) (fun N ↦ hst _)
      (fun N ↦ (hN₀ (N+N₀) (by omega)).1) (fun N ↦ P (N+N₀)) (fun N ↦ hWeighted _)
      (fun N ↦ twoCut_law_of_skeleton F _ _ _ (P _) (hP _)) hC.le
      (fun N z hz ↦ hTail _ _ _ (hst _) (hN₀ (N+N₀) (by omega)).2 z hz)
  let _ (N : ℕ) : IsFiniteMeasure (ρ N) := by
    have : IsProbabilityMeasure (whiteNoiseLaw.bind (P N)) := isProbabilityMeasure_bind (P N).aemeasurable
      (Eventually.of_forall fun _ ↦ inferInstance)
    unfold ρ
    infer_instance
  change IsTightMeasureSet (range ρ)
  apply isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt
  have h := (isTightMeasureSet_range_iff_tendsto_limsup_measure_norm_gt (μ := fun N ↦ ρ (N+N₀))).mp htight
  have he (r : ℝ) : limsup (fun N ↦ ρ (N+N₀) {z | r < ‖z‖}) atTop =
      limsup (fun N ↦ ρ N {z | r < ‖z‖}) atTop := by
    change limsup ((fun N ↦ ρ N {z | r < ‖z‖}) ∘ fun N ↦ N+N₀) atTop = _
    rw [limsup_comp,map_add_atTop_eq_nat]
  simpa only [he] using h

end HalfSpaceKPZ.Polymer
