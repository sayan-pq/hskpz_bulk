module

public import HalfSpaceKPZ.Polymer.KPZScaledGibbsAcceptanceParameterLimit
public import HalfSpaceKPZ.Polymer.KPZScaledTopPairTightness
public import HalfSpaceKPZ.Polymer.KPZScaledSecondRankTightness
public import HalfSpaceKPZ.Polymer.KPZActualSoftGibbs

/-! # Top-line Gibbs normalizers from compact tightness of the second curve -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- For the actual one-curve resampling normalizer, compact-open tightness
of the second curve is sufficient. Endpoint separation follows from the
acceptance-free top-pair comparison. -/
theorem exists_eventually_oyLargeDurationRankedPaths_topAcceptance_of_tightSecond
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hSecond : IsTightMeasureSet (range fun n ↦
      whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω 1)))
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop, whiteNoiseLaw {ω |
      kpzScaledWindowAcceptance 0 a hT (landscapeSHEInverseTemperature (τ n)).toNNReal
        (oyLargeDurationRankedPaths (G n) ω) < δ} ≤ η := by
  let P := kpzScaledGibbsAcceptanceParameters 0 a T
  have cP := continuous_kpzScaledGibbsAcceptanceParameters 0 a T
  let F (n : ℕ) := oyLargeDurationRankedPaths (G n)
  have mF (n : ℕ) : Measurable (F n) := measurable_oyLargeDurationRankedPaths (G n)
  let Q (n : ℕ) (ω : NoiseTests → ℝ) := (F n ω 0,F n ω 1)
  have mQ (n : ℕ) : Measurable (Q n) :=
    ((measurable_pi_apply 0).comp (mF n)).prodMk ((measurable_pi_apply 1).comp (mF n))
  let X := C(ℝ,ℝ) × C(ℝ,ℝ)
  let I (f : X) (i : ℕ) := if i = 0 then f.1 else f.2
  have cI : Continuous I := continuous_pi fun i ↦ by
    by_cases hi : i = 0
    · simpa only [I,ite_eq_left hi] using (continuous_fst : Continuous (Prod.fst : X → C(ℝ,ℝ)))
    · simpa only [I,ite_eq_right hi] using (continuous_snd : Continuous (Prod.snd : X → C(ℝ,ℝ)))
  have hQ : IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (Q n)) := by
    apply IsTightMeasureSet.prodMk
    · rw [← Set.range_comp]
      change IsTightMeasureSet (range fun n ↦ (whiteNoiseLaw.map (Q n)).map Prod.fst)
      simp_rw [Measure.map_map measurable_fst (mQ _)]
      exact isTightMeasureSet_oyLargeDurationRankedPaths_top Z mZ τ hτ hScale G
    · rw [← Set.range_comp]
      change IsTightMeasureSet (range fun n ↦ (whiteNoiseLaw.map (Q n)).map Prod.snd)
      simp_rw [Measure.map_map measurable_snd (mQ _)]
      exact hSecond
  have hP (n : ℕ) : ((oyLargeDurationRankedProbabilityLaw (G n)).map P).toMeasure =
      (whiteNoiseLaw.map (Q n)).map (P ∘ I) := by
    rw [ProbabilityMeasure.toMeasure_map]
    change (whiteNoiseLaw.map (F n)).map P = _
    rw [Measure.map_map cP.measurable (mF n),Measure.map_map (cP.comp cI).measurable (mQ n)]
    congr 1
    funext ω
    apply Prod.ext
    · apply Prod.ext <;> funext i <;> have hi : i = 0 := Fin.eq_zero i <;> subst i <;> rfl
    · rfl
  refine exists_eventually_oyLargeDurationRankedPaths_acceptance_of_tight_parameters
    τ hτ hScale G 0 a hT ?_ ?_ hη
  · change IsTightMeasureSet (range fun n ↦ ((oyLargeDurationRankedProbabilityLaw (G n)).map P).toMeasure)
    simp_rw [hP]
    rw [Set.range_comp']
    exact hQ.map (cP.comp cI)
  · intro u hu μ hμ
    have hGap (s : Iic T) (e : BrownianCompactOneLowerParameters 0 T → ℝ) (ce : Continuous e)
        (he : ∀ f, e (P f) = f 0 (a+(s.val:ℝ))) : ∀ᵐ p ∂μ.toMeasure, p.2 s < e p := by
      let E (p : BrownianCompactOneLowerParameters 0 T) := (e p,p.2 s)
      have cE : Continuous E := ce.prodMk ((continuous_eval_const s).comp continuous_snd)
      have hRead (n : ℕ) : (((oyLargeDurationRankedProbabilityLaw (G n)).map P).map E) =
          whiteNoiseLaw.toProbabilityMeasure.map (fun ω ↦
            (F n ω 0 (a+(s.val:ℝ)),F n ω 1 (a+(s.val:ℝ)))) := by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [ProbabilityMeasure.toMeasure_map]
        change (((whiteNoiseLaw.map (F n)).map P).map E) = _
        rw [Measure.map_map cE.measurable cP.measurable,Measure.map_map (cE.comp cP).measurable (mF n)]
        congr 1
        funext ω
        exact Prod.ext (he _) rfl
      have hLim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ hμ cE
      change Tendsto (fun n ↦ (((oyLargeDurationRankedProbabilityLaw (G (u n))).map P).map E))
        atTop (𝓝 (μ.map E)) at hLim
      simp_rw [hRead] at hLim
      have hOrder := ae_strict_oyLargeDurationTopPair_limit Z mZ (τ ∘ u) (fun n ↦ hτ (u n))
        (hScale.comp hu) (fun n ↦ G (u n)) (fun n ↦ oyGaussianRankedPathVersion_topBlockSoftGibbs (G (u n)))
        (a+(s.val:ℝ)) (μ.map E) hLim
      exact ae_of_ae_map cE.measurable.aemeasurable hOrder
    let s₀ : Iic T := ⟨0,show (0:ℝ≥0) ≤ T from bot_le⟩
    let s₁ : Iic T := ⟨T,le_rfl⟩
    have h₀ := hGap s₀ (fun p ↦ p.1.1 (Fin.last 0)) ((continuous_apply _).comp continuous_fst.fst)
      (fun f ↦ by change f 0 a = f 0 (a+0); rw [add_zero])
    have h₁ := hGap s₁ (fun p ↦ p.1.2 (Fin.last 0)) ((continuous_apply _).comp continuous_fst.snd) (fun _ ↦ rfl)
    filter_upwards [h₀,h₁] with p hp₀ hp₁
    have hs (g : Fin 1 → ℝ) : StrictAnti g := by
      intro i j hij
      exact (ne_of_lt hij (Subsingleton.elim i j)).elim
    exact ⟨hs _,hs _,hp₀,hp₁⟩

/-- The actual top curve Gibbs normalizers are bounded away from zero in
probability on every fixed window in the large-duration regime. -/
theorem exists_eventually_oyLargeDurationRankedPaths_topAcceptance
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop, whiteNoiseLaw {ω |
      kpzScaledWindowAcceptance 0 a hT (landscapeSHEInverseTemperature (τ n)).toNNReal
        (oyLargeDurationRankedPaths (G n) ω) < δ} ≤ η :=
  exists_eventually_oyLargeDurationRankedPaths_topAcceptance_of_tightSecond Z mZ τ hτ hScale G
    (isTightMeasureSet_oyLargeDurationSecondRank Z mZ τ hτ hScale G
      (fun n ↦ oyGaussianRankedPathVersion_topBlockSoftGibbs (G n))) a hT hη

end HalfSpaceKPZ.Polymer
