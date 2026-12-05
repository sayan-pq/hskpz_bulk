module

public import HalfSpaceKPZ.Polymer.KPZScaledGibbsAcceptanceWindows
public import HalfSpaceKPZ.Polymer.KPZRankedPathTightnessCriterion

/-! # Origin tests sufficient for the actual ranked KPZ convergence -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem map_oyLargeDurationRankedPaths_rank_at {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) (k : ℕ) (x : ℝ) :
    whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths G ω k x) =
      (whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths G ω k 0)).map (fun v ↦ v-x^2) := by
  let V (f : ℕ → C(ℝ,ℝ)) := f k 0-x^2
  have mV : Measurable V :=
    ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply k)).sub_const _
  have mR (b : ℝ) : Measurable (oyLargeDurationRestoredRankedPaths G b) :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun s ↦
      ((ContinuousMap.measurable_eval (s+b)).comp
        ((measurable_pi_apply i).comp (measurable_oyLargeDurationRankedPaths G))).add_const _
  have h := congrArg (fun μ : Measure _ ↦ μ.map V)
    (map_oyLargeDurationRestoredRankedPaths_spatial_shift G x)
  rw [Measure.map_map mV (mR x),Measure.map_map mV (mR 0)] at h
  have hL : V ∘ oyLargeDurationRestoredRankedPaths G x =
      fun ω ↦ oyLargeDurationRankedPaths G ω k x := by
    funext ω
    change oyLargeDurationRankedPaths G ω k (0+x)+(0+x)^2-x^2 = _
    simp
  have hR : V ∘ oyLargeDurationRestoredRankedPaths G 0 =
      (fun v : ℝ ↦ v-x^2) ∘ fun ω ↦ oyLargeDurationRankedPaths G ω k 0 := by
    funext ω
    change oyLargeDurationRankedPaths G ω k (0+0)+(0+0)^2-x^2 = _
    simp
  have mShift : Measurable (fun v : ℝ ↦ v-x^2) := measurable_id.sub_const _
  have mPoint : Measurable (fun ω ↦ oyLargeDurationRankedPaths G ω k 0) :=
    (ContinuousMap.measurable_eval 0).comp ((measurable_pi_apply k).comp
      (measurable_oyLargeDurationRankedPaths G))
  rw [Measure.map_map mShift mPoint]
  simpa only [hL,hR] using h

/-- It suffices to control each rank at the origin to obtain the exact
pinned endpoint-vector tightness on every deterministic window. -/
theorem isTightMeasureSet_oyLargeDurationRanked_endpoints_of_origin
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hOrigin : ∀ k, IsTightMeasureSet (range fun n ↦
      whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω k 0)))
    (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    IsTightMeasureSet (range fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure.map
      (fun f ↦ (kpzScaledGibbsAcceptanceParameters m a T f).1)) := by
  let E (f : ℕ → C(ℝ,ℝ)) := (kpzScaledGibbsAcceptanceParameters m a T f).1
  let μ (n : ℕ) := (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure.map E
  let P (n : ℕ) (x : ℝ) (ω : NoiseTests → ℝ) (i : Fin (m+1)) :=
    oyLargeDurationRankedPaths (G n) ω i.val x
  have mP (n : ℕ) (x : ℝ) : Measurable (P n x) := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval x).comp ((measurable_pi_apply i.val).comp
      (measurable_oyLargeDurationRankedPaths (G n)))
  have hP (x : ℝ) : IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (P n x)) := by
    apply isTightMeasureSet_pi_of_coordinate (fun n ↦ whiteNoiseLaw.map (P n x))
    intro i
    simp_rw [Measure.map_map (measurable_pi_apply i) (mP _ x),
      show ∀ n, (fun p : Fin (m+1) → ℝ ↦ p i) ∘ P n x =
        (fun ω ↦ oyLargeDurationRankedPaths (G n) ω i.val x) from fun _ ↦ rfl,
      show ∀ n, whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω i.val x) =
        (whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω i.val 0)).map (fun v ↦ v-x^2)
        from fun n ↦ map_oyLargeDurationRankedPaths_rank_at (G n) i.val x]
    rw [Set.range_comp']
    exact (hOrigin i.val).map (continuous_id.sub continuous_const)
  have h₁ (n : ℕ) : (μ n).fst = whiteNoiseLaw.map (P n a) := by
    change ((whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))).map E).map Prod.fst = _
    have mE := (continuous_kpzScaledGibbsAcceptanceParameters m a T).fst.measurable
    rw [Measure.map_map measurable_fst mE,Measure.map_map (measurable_fst.comp mE)
      (measurable_oyLargeDurationRankedPaths (G n))]
    rfl
  have h₂ (n : ℕ) : (μ n).snd = whiteNoiseLaw.map (P n (a+(T:ℝ))) := by
    change ((whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))).map E).map Prod.snd = _
    have mE := (continuous_kpzScaledGibbsAcceptanceParameters m a T).fst.measurable
    rw [Measure.map_map measurable_snd mE,Measure.map_map (measurable_snd.comp mE)
      (measurable_oyLargeDurationRankedPaths (G n))]
    rfl
  change IsTightMeasureSet (range μ)
  apply IsTightMeasureSet.prodMk
  · rw [← Set.range_comp]
    change IsTightMeasureSet (range fun n ↦ (μ n).fst)
    simp_rw [h₁]
    exact hP a
  · rw [← Set.range_comp]
    change IsTightMeasureSet (range fun n ↦ (μ n).snd)
    simp_rw [h₂]
    exact hP (a+(T:ℝ))

/-- For the actual ranked KPZ law, it suffices to prove one-point tightness
at each rank, normalizer lower-tail bounds on positive integer windows at
the origin, and the joint narrow-wedge top profile limit. -/
theorem tendsto_oyLargeDurationRankedProbabilityLaw_of_origin_tests
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hPoint : ∀ k, IsTightMeasureSet (range fun n ↦
      whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω k 0)))
    (hOrigin : ∀ (m j : ℕ) (η : ℝ≥0∞), 0 < η → ∃ α : ℝ≥0∞,
      α ≠ 0 ∧ α ≠ ∞ ∧ ∀ᶠ n in atTop, whiteNoiseLaw {ω |
        kpzScaledWindowAcceptance m 0 (T := ((j+1:ℕ):ℝ≥0)) (by positivity)
          (landscapeSHEInverseTemperature (τ n)).toNNReal (oyLargeDurationRankedPaths (G n) ω) < α} ≤ η)
    (hTop : Tendsto (fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).map (fun f ↦ f 0))
      atTop (𝓝 (parabolicAiryRankedProbabilityLaw.map (fun f ↦ f 0)))) :
    Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop
      (𝓝 parabolicAiryRankedProbabilityLaw) := by
  refine tendsto_oyLargeDurationRankedProbabilityLaw_of_acceptance_topProfile
    actualOYRankedTodaBridgeLaw_proved τ hτ hScale G
      (fun m q ↦ isTightMeasureSet_oyLargeDurationRanked_endpoints_of_origin τ hτ G hPoint m (q:ℝ) 1) ?_ hTop
  intro m a T hT η hη
  exact exists_eventually_oyLargeDurationRankedPaths_acceptance_of_origin_natWindows
    τ hτ G hOrigin m a hT hη

end HalfSpaceKPZ.Polymer
