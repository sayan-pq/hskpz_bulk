import AggarwalHuang.CompactSourceMixtureLimit
import AggarwalHuang.DysonBridgeScaling
import AggarwalHuang.ClosedDysonLogEightVariance
import AggarwalHuang.ClosedDysonParameterizedRankBand
import AggarwalHuang.ClosedDysonGeneralCountMean
import AggarwalHuang.BridgeSharpTail
import AggarwalHuang.BridgeWallCut
import AggarwalHuang.UnitBridgeProfileComparison
import AggarwalHuang.ContinuumAirySubintervalComparison
import SixVertexJams.BridgeInteriorMarginal
import SixVertexJams.ClosedBridgeMarkov
import SixVertexJams.DysonMotionScaling

/-!
# Multi-Time Dyson Brownian Motion Process, Two-Wall Tile Cutting, and Uniform Rigidity

This module establishes the probabilistic backbone of Pillar 2 (quantitative bulk concentration
for avoiding Brownian bridges with smooth PDE boundary data):

1. **Multi-time DBM Bridge Process (`dysonProcessBridgeLaw`)**:
   On any time interval `[s₁, s₂]` (`0 < s₁ < s₂`) starting from `x₀ : closedChamber n`, sample
   the endpoint pair `(X₁, X₂)` from the 2-time Karlin–McGregor Markov kernel (`dysonTwoTimeLaw`)
   and bridge `(X₁ ∘ Fin.rev, X₂ ∘ Fin.rev)` by `freeOrderedBridgeMeasure` scaled by `√(s₂ - s₁)`.
   Every fixed-time marginal `u ∈ [0, 1]` of `dysonProcessBridgeLaw` (reversed to increasing order)
   equals `dysonMotionMeasure (s₁ + u * (s₂ - s₁)) x₀` exactly (`dysonProcessBridgeLaw_map_observe_rev`).
2. **Two-Wall Space-Time Tile Cutting & Sub-Block Resampling**:
   - `avoidingUnitBridge_twoWall_cut_event_le_of_ae`: two-wall time-cut disintegration generalizing
     `avoidingUnitBridge_cut_event_le_of_ae`.
   - `twoWall_subblock_upperCrossing_le` & `twoWall_subblock_lowerCrossing_le`: consecutive
     sub-block resampling on `{r₁, ..., r₁ + m'}` handling all four boundary configurations
     (`r₁ = 0` or `0 < r₁`, `r₁ + m' + 1 = n` or `r₁ + m' + 1 < n`).
   - `twoWall_subblock_upperCrossing_le_of_dyson`: compares any two-walled avoiding sub-block
     whose endpoints and walls are dominated by `dysonProcessBridgeLaw` on a good event of
     probability `≥ 1/2`.
3. **Uniform-in-Time Rigidity (`dysonProcessBridgeLaw_uniform_rigidity`)**:
   Combines single-time DBM count-mean/variance rigidity (`ClosedDysonLogEightVariance`,
   `ClosedDysonGeneralCountMean`, `ClosedDysonParameterizedRankBand`) on a deterministic `M`-point
   time mesh with zero-wall sub-block monotonicity and single-bridge Gaussian supremum bounds
   (`exists_brownianUnitBridgeMeasure_nearSharpTail`) to obtain uniform-in-time rank bands across
   the entire interval `[s₁, s₂]`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory Matrix
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory BoundedContinuousFunction

noncomputable section

/-! ### Part 1: Reversal Homeomorphism and the Multi-Time DBM Bridge Process -/

/-- Reverse the curve indices of a `BridgeFamily n` (converting between increasing `StrictMono`
and decreasing `StrictAnti` ordering). -/
def revBridgeFamily {n : ℕ} (p : BridgeFamily n) : BridgeFamily n :=
  fun i => p i.rev

lemma continuous_revBridgeFamily (n : ℕ) : Continuous (revBridgeFamily (n := n)) :=
  continuous_pi fun i => continuous_apply i.rev

@[simp] lemma revBridgeFamily_revBridgeFamily {n : ℕ} (p : BridgeFamily n) :
    revBridgeFamily (revBridgeFamily p) = p := by
  funext i; simp [revBridgeFamily]

lemma revBridgeFamily_preimage_freeBridgeOrdered (n : ℕ) :
    revBridgeFamily (n := n) ⁻¹' freeBridgeOrdered n = strictlyOrderedBridges n := by
  ext p
  simp only [mem_preimage, mem_freeBridgeOrdered, strictlyOrderedBridges, mem_setOf_eq,
    revBridgeFamily]
  constructor
  · intro h t i j hij
    have h1 := h t j.rev i.rev (Fin.rev_lt_rev.mpr hij)
    simpa only [Fin.rev_rev] using h1
  · intro h t i j hij
    exact h t (Fin.rev_lt_rev.mpr hij)

lemma independentUnitBridges_map_rev {n : ℕ} (x y : Fin n → ℝ) :
    (independentUnitBridges x y).map revBridgeFamily =
      independentUnitBridges (x ∘ Fin.rev) (y ∘ Fin.rev) := by
  let e : BridgeFamily n ≃ᵐ BridgeFamily n :=
    MeasurableEquiv.piCongrLeft (fun _ => UnitPath) Fin.revPerm
  have he : (e : BridgeFamily n → BridgeFamily n) = revBridgeFamily := by
    funext p i
    simpa [e, revBridgeFamily] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => UnitPath) Fin.revPerm p i.rev
  rw [← he]
  simpa only [independentUnitBridges, Fin.revPerm_apply, Fin.rev_rev, Function.comp_apply] using
    Measure.pi_map_piCongrLeft Fin.revPerm (fun i => brownianUnitBridgeFromTo (x i.rev) (y i.rev))

lemma nonintersectingUnitBridgeMeasure_map_rev {n : ℕ} (x y : Fin n → ℝ) :
    (nonintersectingUnitBridgeMeasure x y).map revBridgeFamily =
      freeOrderedBridgeMeasure (x ∘ Fin.rev) (y ∘ Fin.rev) := by
  have hM : Measurable (revBridgeFamily (n := n)) := (continuous_revBridgeFamily n).measurable
  have hO : MeasurableSet (freeBridgeOrdered n) := measurableSet_freeBridgeOrdered n
  unfold nonintersectingUnitBridgeMeasure freeOrderedBridgeMeasure
  rw [Measure.map_smul, ← revBridgeFamily_preimage_freeBridgeOrdered n,
    ← Measure.restrict_map hM hO, ← Measure.map_apply hM hO,
    independentUnitBridges_map_rev x y]
  any_goals exact hM.aemeasurable
  dsimp only
  rw [Measure.restrict_apply_univ]

/-- Weak continuity of `t ↦ dysonMotionLaw t x₀` on `Ioi 0`, via spatial scaling from `t = 1`. -/
lemma continuous_dysonMotionLaw_time {n : ℕ} (x₀ : closedChamber n) :
    Continuous (fun t : Ioi (0 : ℝ) => dysonMotionLaw t.property x₀) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have ht0 : 0 < t₀.val := t₀.property
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hRep (t : Ioi (0 : ℝ)) :
      (∫ z, f z ∂(dysonMotionLaw t.property x₀ : Measure (Fin n → ℝ))) =
        ∫ z, f (fun i => Real.sqrt t.val * z i)
          ∂(dysonMotionLaw one_pos (scaleChamberPoint (Real.sqrt t.val)⁻¹
            (inv_nonneg.mpr (Real.sqrt_nonneg t.val)) x₀) : Measure (Fin n → ℝ)) := by
    have hc : 0 < Real.sqrt t.val := Real.sqrt_pos.mpr t.property
    have hMap := dysonMotionMeasure_map_mul hc one_pos
      (scaleChamberPoint (Real.sqrt t.val)⁻¹ (inv_nonneg.mpr hc.le) x₀)
    have hSc : scaleChamberPoint (Real.sqrt t.val) hc.le
        (scaleChamberPoint (Real.sqrt t.val)⁻¹ (inv_nonneg.mpr hc.le) x₀) = x₀ := by
      apply Subtype.ext; funext i
      change Real.sqrt t.val * ((Real.sqrt t.val)⁻¹ * x₀.val i) = x₀.val i
      rw [mul_inv_cancel_left₀ hc.ne']
    rw [mul_one, Real.sq_sqrt t.property.le, hSc] at hMap
    change (∫ z, f z ∂dysonMotionMeasure t.val x₀) = _
    have hScale : Measurable (fun z : Fin n → ℝ => fun i => Real.sqrt t.val * z i) :=
      (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
    rw [← hMap, integral_map hScale.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  simp_rw [hRep]
  let μ_t (t : Ioi (0 : ℝ)) : ProbabilityMeasure (Fin n → ℝ) :=
    dysonMotionLaw one_pos (scaleChamberPoint (Real.sqrt t.val)⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg t.val)) x₀)
  have hμCont : Continuous μ_t := by
    refine (continuous_dysonMotionLaw one_pos).comp ?_
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ((Real.continuous_sqrt.comp continuous_subtype_val).inv₀
      fun t => (Real.sqrt_pos.mpr t.property).ne').mul continuous_const
  let g₀ : (Fin n → ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z => f (fun i => Real.sqrt t₀.val * z i))
      (f.continuous.comp (continuous_pi fun i => continuous_const.mul (continuous_apply i)))
      ‖f‖ (fun z => f.norm_coe_le_norm _)
  have hg₀ (z : Fin n → ℝ) : g₀ z = f (fun i => Real.sqrt t₀.val * z i) := rfl
  have hMainLim : Tendsto (fun t => ∫ z, g₀ z ∂(μ_t t : Measure (Fin n → ℝ))) (𝓝 t₀)
      (𝓝 (∫ z, g₀ z ∂(μ_t t₀ : Measure (Fin n → ℝ)))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hμCont.continuousAt.tendsto) g₀)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hMainEv := (Metric.tendsto_nhds.mp hMainLim) (ε / 2) (by positivity)
  -- Tightness near `t₀` via a continuous cutoff bump `φ_R(z) = max 0 (min 1 (2 - ‖z‖ / R))`!
  have hCompactB : ∃ K : Set (Fin n → ℝ), IsCompact K ∧
      ∀ᶠ t in 𝓝 t₀, (μ_t t : Measure (Fin n → ℝ)).real Kᶜ < ε / (8 * (‖f‖ + 1)) := by
    let δ₀ := ε / (8 * (‖f‖ + 1))
    have hδ₀Pos : 0 < δ₀ := div_pos hε (by positivity)
    have hBallLim : Tendsto (fun R : ℕ => (μ_t t₀ : Measure (Fin n → ℝ)) (Metric.ball 0 (R : ℝ)))
        atTop (𝓝 1) := by
      have hU : (⋃ R : ℕ, Metric.ball (0 : Fin n → ℝ) (R : ℝ)) = univ := by
        ext z; simp only [mem_iUnion, Metric.mem_ball, dist_zero_right, mem_univ, iff_true]
        exact exists_nat_gt ‖z‖
      have hMono : Monotone (fun R : ℕ => Metric.ball (0 : Fin n → ℝ) (R : ℝ)) :=
        fun a b hab => Metric.ball_subset_ball (by exact_mod_cast hab)
      have hLim := tendsto_measure_iUnion_atTop (μ := (μ_t t₀ : Measure (Fin n → ℝ))) hMono
      simpa only [hU, measure_univ, Function.comp_def] using hLim
    have hRealLim : Tendsto (fun R : ℕ => (μ_t t₀ : Measure (Fin n → ℝ)).real (Metric.ball 0 (R : ℝ)))
        atTop (𝓝 1) := by
      have hC := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hBallLim
      simpa only [Function.comp_def, ENNReal.toReal_one, measureReal_def] using hC
    obtain ⟨R, hR1, hR⟩ := (hRealLim.eventually (Ioi_mem_nhds (show 1 - δ₀ / 2 < 1 by linarith)) |>.and
      (eventually_ge_atTop (1 : ℕ))).exists
    have hRPos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    let φ : (Fin n → ℝ) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun z => max 0 (min 1 (2 - ‖z‖ / (R : ℝ))))
        (continuous_const.max (continuous_const.min (continuous_const.sub (continuous_norm.div_const _))))
        1 (fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _))
    have hφ01 (z : Fin n → ℝ) : 0 ≤ φ z ∧ φ z ≤ 1 :=
      show 0 ≤ max 0 (min 1 (2 - ‖z‖ / (R : ℝ))) ∧
          max 0 (min 1 (2 - ‖z‖ / (R : ℝ))) ≤ 1 from
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hφ1 (z : Fin n → ℝ) (hz : z ∈ Metric.ball 0 (R : ℝ)) : φ z = 1 := by
      have hz' : ‖z‖ < (R : ℝ) := by simpa [Metric.mem_ball] using hz
      have hle : ‖z‖ / (R : ℝ) ≤ 1 := (div_le_one hRPos).mpr hz'.le
      change max 0 (min 1 (2 - ‖z‖ / (R : ℝ))) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hφ0 (z : Fin n → ℝ) (hz : z ∈ (Metric.closedBall 0 (2 * (R : ℝ)))ᶜ) : φ z = 0 := by
      have hgt : 2 * (R : ℝ) < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hge : 2 ≤ ‖z‖ / (R : ℝ) := (le_div_iff₀ hRPos).mpr hgt.le
      change max 0 (min 1 (2 - ‖z‖ / (R : ℝ))) = 0
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have hφNorm (z : Fin n → ℝ) : ‖φ z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 z).1]; exact (hφ01 z).2
    have hInt0 : 1 - δ₀ / 2 < ∫ z, φ z ∂(μ_t t₀ : Measure (Fin n → ℝ)) := by
      have hInd : ∀ z, (Metric.ball (0 : Fin n → ℝ) (R : ℝ)).indicator (fun _ => (1 : ℝ)) z ≤ φ z := fun z => by
        by_cases hz : z ∈ Metric.ball 0 (R : ℝ)
        · rw [indicator_of_mem hz, hφ1 z hz]
        · rw [indicator_of_notMem hz]; exact (hφ01 z).1
      have hInt1 : Integrable ((Metric.ball (0 : Fin n → ℝ) (R : ℝ)).indicator (fun _ => (1 : ℝ)))
          (μ_t t₀ : Measure (Fin n → ℝ)) :=
        (integrable_const (1 : ℝ)).indicator Metric.isOpen_ball.measurableSet
      have hI := integral_mono hInt1
        ((integrable_const (1 : ℝ)).mono' φ.continuous.measurable.aestronglyMeasurable
          (ae_of_all _ hφNorm)) hInd
      rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one] at hI
      exact lt_of_lt_of_le hR1 hI
    have hφLim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (hμCont.continuousAt (x := t₀)).tendsto φ
    refine ⟨Metric.closedBall 0 (2 * (R : ℝ)), isCompact_closedBall 0 (2 * (R : ℝ)), ?_⟩
    filter_upwards [hφLim.eventually (Ioi_mem_nhds (show 1 - δ₀ < ∫ z, φ z ∂(μ_t t₀ : Measure (Fin n → ℝ)) by linarith))] with t ht
    have hIndC : ∀ z, (Metric.closedBall (0 : Fin n → ℝ) (2 * (R : ℝ)))ᶜ.indicator (fun _ => (1 : ℝ)) z ≤ 1 - φ z := fun z => by
      by_cases hz : z ∈ (Metric.closedBall (0 : Fin n → ℝ) (2 * (R : ℝ)))ᶜ
      · rw [indicator_of_mem hz, hφ0 z hz, sub_zero]
      · rw [indicator_of_notMem hz]; linarith only [(hφ01 z).2]
    have hIntφ : Integrable φ (μ_t t : Measure (Fin n → ℝ)) :=
      (integrable_const (1 : ℝ)).mono' φ.continuous.measurable.aestronglyMeasurable
        (ae_of_all _ hφNorm)
    have hIntC : Integrable ((Metric.closedBall (0 : Fin n → ℝ) (2 * (R : ℝ)))ᶜ.indicator (fun _ => (1 : ℝ)))
        (μ_t t : Measure (Fin n → ℝ)) :=
      (integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet.compl
    have hLe := integral_mono hIntC ((integrable_const (1 : ℝ)).sub hIntφ) hIndC
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet.compl, setIntegral_const, smul_eq_mul, mul_one] at hLe
    change (μ_t t : Measure (Fin n → ℝ)).real (Metric.closedBall 0 (2 * (R : ℝ)))ᶜ ≤
      ∫ x, (1 - φ x) ∂(μ_t t : Measure (Fin n → ℝ)) at hLe
    have hU1 : (μ_t t : Measure (Fin n → ℝ)).real univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [integral_sub (integrable_const (1 : ℝ)) hIntφ, integral_const, smul_eq_mul, mul_one, hU1] at hLe
    linarith only [hLe, ht]
  obtain ⟨K, hKComp, hKEv⟩ := hCompactB
  have hUC : UniformContinuousOn (fun p : ℝ × (Fin n → ℝ) => f (fun i => Real.sqrt p.1 * p.2 i))
      (Icc (t₀.val / 2) (2 * t₀.val) ×ˢ K) :=
    (isCompact_Icc.prod hKComp).uniformContinuousOn_of_continuous <|
      (f.continuous.comp (continuous_pi fun i =>
        (Real.continuous_sqrt.comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ, hδPos, hδUC⟩ := hUC (ε / 4) (by positivity)
  have hNearT : ∀ᶠ t in 𝓝 t₀, t.val ∈ Icc (t₀.val / 2) (2 * t₀.val) ∧ |t.val - t₀.val| < δ := by
    have hVal : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝 t₀) (𝓝 t₀.val) :=
      continuous_subtypeVal.continuousAt.tendsto
    have hLower : t₀.val / 2 < t₀.val := by linarith only [ht0]
    have hUpper : t₀.val < 2 * t₀.val := by linarith only [ht0]
    have h1 : ∀ᶠ t : Ioi (0 : ℝ) in 𝓝 t₀, t₀.val / 2 < t.val :=
      hVal.eventually (Ioi_mem_nhds hLower)
    have h2 : ∀ᶠ t : Ioi (0 : ℝ) in 𝓝 t₀, t.val < 2 * t₀.val :=
      hVal.eventually (Iio_mem_nhds hUpper)
    have h3 : ∀ᶠ t : Ioi (0 : ℝ) in 𝓝 t₀, |t.val - t₀.val| < δ :=
      ((Metric.tendsto_nhds.mp hVal) δ hδPos).mono fun t ht => by
        simpa only [Real.dist_eq] using! ht
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
    exact ⟨⟨ht1.le, ht2.le⟩, ht3⟩
  filter_upwards [hMainEv, hKEv, hNearT] with t hMain hKT hT
  have hDiffInt : |∫ z, f (fun i => Real.sqrt t.val * z i) ∂(μ_t t : Measure (Fin n → ℝ)) -
      ∫ z, g₀ z ∂(μ_t t : Measure (Fin n → ℝ))| < ε / 2 := by
    have hI1 : Integrable (fun z => f (fun i => Real.sqrt t.val * z i)) (μ_t t : Measure (Fin n → ℝ)) :=
      (integrable_const ‖f‖).mono'
        (f.continuous.comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))).measurable.aestronglyMeasurable
        (ae_of_all _ fun z => f.norm_coe_le_norm _)
    have hI2 : Integrable g₀ (μ_t t : Measure (Fin n → ℝ)) :=
      (integrable_const ‖f‖).mono' g₀.continuous.measurable.aestronglyMeasurable
        (ae_of_all _ fun z => f.norm_coe_le_norm _)
    rw [← integral_sub hI1 hI2]
    let h (z : Fin n → ℝ) : ℝ := |f (fun i => Real.sqrt t.val * z i) - g₀ z|
    have hIntH : Integrable h (μ_t t : Measure (Fin n → ℝ)) := (hI1.sub hI2).abs
    have hAbsLe : |∫ z, (f (fun i => Real.sqrt t.val * z i) - g₀ z) ∂(μ_t t : Measure (Fin n → ℝ))| ≤
        ∫ z, h z ∂(μ_t t : Measure (Fin n → ℝ)) := abs_integral_le_integral_abs
    rw [← integral_add_compl hKComp.isClosed.measurableSet hIntH] at hAbsLe
    have hOnK : ∫ z in K, h z ∂(μ_t t : Measure (Fin n → ℝ)) ≤ ε / 4 := by
      have hPt : ∀ z ∈ K, h z ≤ ε / 4 := fun z hz => by
        have hDist : dist (t.val, z) (t₀.val, z) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]; exact hT.2
        exact (hδUC (t.val, z) ⟨hT.1, hz⟩ (t₀.val, z)
          ⟨⟨by linarith only [ht0], by linarith only [ht0]⟩, hz⟩ hDist).le
      have hLe1 : (μ_t t : Measure (Fin n → ℝ)).real K ≤ 1 := by
        rw [measureReal_def, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      calc ∫ z in K, h z ∂(μ_t t : Measure (Fin n → ℝ))
          ≤ ∫ _ in K, (ε / 4 : ℝ) ∂(μ_t t : Measure (Fin n → ℝ)) :=
            setIntegral_mono_on hIntH.integrableOn (integrable_const _).integrableOn hKComp.isClosed.measurableSet hPt
        _ = (μ_t t : Measure (Fin n → ℝ)).real K * (ε / 4) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hLe1 (by positivity)
        _ = ε / 4 := one_mul _
    have hOffK : ∫ z in Kᶜ, h z ∂(μ_t t : Measure (Fin n → ℝ)) < ε / 4 := by
      have hPt : ∀ z ∈ Kᶜ, h z ≤ 2 * (‖f‖ + 1) := fun z _ => by
        change |f (fun i => Real.sqrt t.val * z i) - f (fun i => Real.sqrt t₀.val * z i)| ≤ 2 * (‖f‖ + 1)
        have h1 : |f (fun i => Real.sqrt t.val * z i)| ≤ ‖f‖ := f.norm_coe_le_norm _
        have h2 : |f (fun i => Real.sqrt t₀.val * z i)| ≤ ‖f‖ := f.norm_coe_le_norm _
        linarith only [abs_sub (f (fun i => Real.sqrt t.val * z i)) (f (fun i => Real.sqrt t₀.val * z i)), h1, h2]
      have h1 : ∫ z in Kᶜ, h z ∂(μ_t t : Measure (Fin n → ℝ)) ≤
          (μ_t t : Measure (Fin n → ℝ)).real Kᶜ * (2 * (‖f‖ + 1)) := by
        calc ∫ z in Kᶜ, h z ∂(μ_t t : Measure (Fin n → ℝ))
            ≤ ∫ _ in Kᶜ, (2 * (‖f‖ + 1)) ∂(μ_t t : Measure (Fin n → ℝ)) :=
              setIntegral_mono_on hIntH.integrableOn (integrable_const _).integrableOn
                hKComp.isClosed.measurableSet.compl hPt
          _ = (μ_t t : Measure (Fin n → ℝ)).real Kᶜ * (2 * (‖f‖ + 1)) := by rw [setIntegral_const, smul_eq_mul]
      have h2 := mul_lt_mul_of_pos_right hKT (show 0 < 2 * (‖f‖ + 1) by positivity)
      have hEq : ε / (8 * (‖f‖ + 1)) * (2 * (‖f‖ + 1)) = ε / 4 := by
        field_simp [(show 0 < ‖f‖ + 1 by positivity).ne']; ring
      linarith only [h1, h2, hEq]
    linarith only [hAbsLe, hOnK, hOffK]
  simp_rw [hg₀] at hMain hDiffInt
  rw [Real.dist_eq] at hMain ⊢
  linarith only [abs_sub_le (∫ z, f (fun i => Real.sqrt t.val * z i) ∂(μ_t t : Measure (Fin n → ℝ)))
    (∫ z, f (fun i => Real.sqrt t₀.val * z i) ∂(μ_t t : Measure (Fin n → ℝ)))
    (∫ z, f (fun i => Real.sqrt t₀.val * z i) ∂(μ_t t₀ : Measure (Fin n → ℝ))), hDiffInt, hMain]

/-- Continuous 2-time Markov kernel `z ↦ dysonMotionLaw Δ (orderedVector z)`. -/
def dysonTransitionLaw {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (z : Fin n → ℝ) :
    ProbabilityMeasure (Fin n → ℝ) :=
  dysonMotionLaw hΔ (orderedVector z)

lemma continuous_dysonTransitionLaw {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) :
    Continuous (dysonTransitionLaw (n := n) hΔ) :=
  (continuous_dysonMotionLaw hΔ).comp continuous_orderedVector

/-- The 2-time DBM endpoint law `(X(s₁), X(s₂))` starting from `x₀ : closedChamber n`. -/
def dysonTwoTimeMeasure {n : ℕ} {s₁ s₂ : ℝ} (_hs₁ : 0 < s₁) (h₁₂ : s₁ < s₂)
    (x₀ : closedChamber n) : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (dysonMotionMeasure s₁ x₀) ⊗ₘ
    probKernel (dysonTransitionLaw (sub_pos.mpr h₁₂))
      (continuous_probMeasurable _ (continuous_dysonTransitionLaw (sub_pos.mpr h₁₂)))

instance dysonTwoTimeMeasure_isProbability {n : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h₁₂ : s₁ < s₂)
    (x₀ : closedChamber n) : IsProbabilityMeasure (dysonTwoTimeMeasure hs₁ h₁₂ x₀) := by
  haveI : IsProbabilityMeasure (dysonMotionMeasure s₁ x₀) := dysonMotionMeasure_isProbability hs₁ x₀
  unfold dysonTwoTimeMeasure
  infer_instance

def dysonTwoTimeLaw {n : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h₁₂ : s₁ < s₂)
    (x₀ : closedChamber n) : ProbabilityMeasure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  ⟨dysonTwoTimeMeasure hs₁ h₁₂ x₀, dysonTwoTimeMeasure_isProbability hs₁ h₁₂ x₀⟩

lemma dysonTwoTimeMeasure_ae_strict {n : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h₁₂ : s₁ < s₂)
    (x₀ : closedChamber n) :
    ∀ᵐ xy ∂dysonTwoTimeMeasure hs₁ h₁₂ x₀, xy.1 ∈ strictChamber n ∧ xy.2 ∈ strictChamber n := by
  haveI : IsProbabilityMeasure (dysonMotionMeasure s₁ x₀) := dysonMotionMeasure_isProbability hs₁ x₀
  have hSet : MeasurableSet (strictChamber n ×ˢ strictChamber n) :=
    (isOpen_strictChamber n).measurableSet.prod (isOpen_strictChamber n).measurableSet
  rw [ae_iff]
  have hCompl : {xy : (Fin n → ℝ) × (Fin n → ℝ) | ¬(xy.1 ∈ strictChamber n ∧ xy.2 ∈ strictChamber n)} =
      (strictChamber n ×ˢ strictChamber n)ᶜ := rfl
  rw [hCompl, dysonTwoTimeMeasure, Measure.compProd_apply hSet.compl]
  refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hSet.compl)).mpr ?_
  filter_upwards [ae_mem_strictChamber_dysonMotionMeasure s₁ x₀] with x hx
  have hSec : Prod.mk x ⁻¹' (strictChamber n ×ˢ strictChamber n)ᶜ = (strictChamber n)ᶜ := by
    ext y; simp [hx]
  rw [hSec]
  exact ae_iff.mp (ae_mem_strictChamber_dysonMotionMeasure (s₂ - s₁) (orderedVector x))

/-- Given increasing endpoints `(X₁, X₂)` and duration `Δ > 0`, sample the non-intersecting
Brownian bridge family on `[0, 1]` with diffusion `Δ` in **decreasing** order `StrictAnti`. -/
def dysonBridgeFromEndpointsLaw {n : ℕ} {Δ : ℝ} (_hΔ : 0 < Δ)
    (xy : (Fin n → ℝ) × (Fin n → ℝ)) : ProbabilityMeasure (BridgeFamily n) :=
  let c := Real.sqrt Δ
  (closedNonintersectingUnitBridgeLaw
    (orderedVector (fun i => c⁻¹ * xy.1 i))
    (orderedVector (fun i => c⁻¹ * xy.2 i))).map
    (revBridgeFamily ∘ scaleBridgeFamily c)

lemma continuous_dysonBridgeFromEndpointsLaw {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) :
    Continuous (dysonBridgeFromEndpointsLaw (n := n) hΔ) := by
  let c := Real.sqrt Δ
  have hScale : Continuous (fun z : Fin n → ℝ => fun i => c⁻¹ * z i) :=
    continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have h1 := continuous_orderedVector.comp (hScale.comp (continuous_fst (X := Fin n → ℝ) (Y := Fin n → ℝ)))
  have h2 := continuous_orderedVector.comp (hScale.comp (continuous_snd (X := Fin n → ℝ) (Y := Fin n → ℝ)))
  exact (ProbabilityMeasure.continuous_map
    ((continuous_revBridgeFamily n).comp (continuous_scaleBridgeFamily c))).comp
    (continuous_closedNonintersectingUnitBridgeLaw.comp (h1.prodMk h2))

lemma dysonBridgeFromEndpointsLaw_eq_of_strict {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    (dysonBridgeFromEndpointsLaw hΔ (x, y) : Measure (BridgeFamily n)) =
      (freeOrderedBridgeMeasure (fun i => (Real.sqrt Δ)⁻¹ * x i.rev)
        (fun i => (Real.sqrt Δ)⁻¹ * y i.rev)).map (scaleBridgeFamily (Real.sqrt Δ)) := by
  let c := Real.sqrt Δ
  have hc : 0 < c := Real.sqrt_pos.mpr hΔ
  have hcx : StrictMono (fun i => c⁻¹ * x i) := fun _ _ h => mul_lt_mul_of_pos_left (hx h) (inv_pos.mpr hc)
  have hcy : StrictMono (fun i => c⁻¹ * y i) := fun _ _ h => mul_lt_mul_of_pos_left (hy h) (inv_pos.mpr hc)
  have hComm : revBridgeFamily (n := n) ∘ scaleBridgeFamily c = scaleBridgeFamily c ∘ revBridgeFamily := by
    funext p i; rfl
  change ((closedNonintersectingUnitBridgeLaw (orderedVector (fun i => c⁻¹ * x i))
      (orderedVector (fun i => c⁻¹ * y i)) : Measure (BridgeFamily n)).map
      (revBridgeFamily ∘ scaleBridgeFamily c)) = _
  rw [orderedVector_eq_of_monotone _ hcx.monotone, orderedVector_eq_of_monotone _ hcy.monotone,
    closedNonintersectingUnitBridgeLaw_eq_of_strict ⟨_, hcx⟩ ⟨_, hcy⟩,
    hComm, ← Measure.map_map (continuous_scaleBridgeFamily c).measurable (continuous_revBridgeFamily n).measurable]
  change ((nonintersectingUnitBridgeMeasure _ _).map revBridgeFamily).map (scaleBridgeFamily c) = _
  rw [nonintersectingUnitBridgeMeasure_map_rev]
  rfl

/-- The continuous multi-time DBM process on `[s₁, s₂]` (in **decreasing** order `StrictAnti` on
`UnitTime`, with diffusion `s₂ - s₁`). -/
def dysonProcessBridgeLaw {n : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h₁₂ : s₁ < s₂)
    (x₀ : closedChamber n) : ProbabilityMeasure (BridgeFamily n) :=
  continuousProbabilityMixture
    (dysonBridgeFromEndpointsLaw (sub_pos.mpr h₁₂))
    (continuous_dysonBridgeFromEndpointsLaw (sub_pos.mpr h₁₂))
    (dysonTwoTimeLaw hs₁ h₁₂ x₀)

private def rawDetKernel {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (heatMatrix t x y).det / ((Matrix.vandermonde x).det * (Matrix.vandermonde y).det)

private lemma measurable_vandermonde_det_alg {n : ℕ} :
    Measurable (fun x : Fin n → ℝ => (Matrix.vandermonde x).det) := by
  have hMatrix : Continuous (fun x : Fin n → ℝ => Matrix.vandermonde x) :=
    continuous_matrix fun i j => (continuous_apply i).pow j.val
  exact hMatrix.matrix_det.measurable

private lemma measurable_rawDetKernel {n : ℕ} (t : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => rawDetKernel t p.1 p.2) := by
  have hHeat : Continuous (heatDensity t) := by
    unfold heatDensity
    exact continuous_const.mul (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))
  have hMatrix : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => heatMatrix t p.1 p.2) :=
    continuous_matrix fun i j =>
      hHeat.comp (((continuous_apply j).comp continuous_snd).sub
        ((continuous_apply i).comp continuous_fst))
  exact hMatrix.matrix_det.measurable.div
    ((measurable_vandermonde_det_alg.comp measurable_fst).mul
      (measurable_vandermonde_det_alg.comp measurable_snd))

private lemma rawDetKernel_eq_normalizedHeatKernel {n : ℕ} {t : ℝ} (ht : t ≠ 0)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    rawDetKernel t x y = normalizedHeatKernel t x y :=
  (normalizedHeatKernel_eq_det_div ht hx hy).symm

private lemma measurable_triple_kernel_lintegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ]
    {K₁ K₂ K₃ : α → α → ℝ} {V : α → ℝ}
    (hK₁ : Measurable (fun p : α × α => K₁ p.1 p.2))
    (hK₂ : Measurable (fun p : α × α => K₂ p.1 p.2))
    (hK₃ : Measurable (fun p : α × α => K₃ p.1 p.2))
    (hV : Measurable V) :
    Measurable (fun xy : α × α =>
      ∫⁻ z, ENNReal.ofReal ((K₁ xy.1 z * K₂ z xy.2 * V z ^ 2) / K₃ xy.1 xy.2) ∂μ) := by
  have hg1 : Measurable (fun p : (α × α) × α => (p.1.1, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hg2 : Measurable (fun p : (α × α) × α => (p.2, p.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have h1 : Measurable (fun p : (α × α) × α => K₁ p.1.1 p.2) := hK₁.comp hg1
  have h2 : Measurable (fun p : (α × α) × α => K₂ p.2 p.1.2) := hK₂.comp hg2
  have h3 : Measurable (fun p : (α × α) × α => V p.2 ^ 2) := (hV.comp measurable_snd).pow_const 2
  have h4 : Measurable (fun p : (α × α) × α => K₃ p.1.1 p.1.2) := hK₃.comp measurable_fst
  have hAll : Measurable (fun p : (α × α) × α =>
      ENNReal.ofReal ((K₁ p.1.1 p.2 * K₂ p.2 p.1.2 * V p.2 ^ 2) / K₃ p.1.1 p.1.2)) :=
    ENNReal.continuous_ofReal.measurable.comp (((h1.mul h2).mul h3).div h4)
  exact hAll.lintegral_prod_right'

private lemma measurable_rawMarg {n : ℕ} (t₁ t₂ t₃ : ℝ) (E : Set (Fin n → ℝ)) :
    let cV : Measure (Fin n → ℝ) := (volume : Measure (Fin n → ℝ)).restrict (strictChamber n)
    Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∫⁻ z in E, ENNReal.ofReal ((rawDetKernel t₁ xy.1 z *
        rawDetKernel t₂ z xy.2 * (Matrix.vandermonde z).det ^ 2) /
        rawDetKernel t₃ xy.1 xy.2) ∂cV) :=
  measurable_triple_kernel_lintegral (((volume : Measure (Fin n → ℝ)).restrict (strictChamber n)).restrict E)
    (measurable_rawDetKernel (n := n) t₁)
    (measurable_rawDetKernel (n := n) t₂)
    (measurable_rawDetKernel (n := n) t₃)
    (measurable_vandermonde_det_alg (n := n))

private lemma dysonProcessBridgeLaw_map_observe_rev_rat {n : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (h₁₂ : s₁ < s₂) (x₀ : closedChamber n) (a b : ℕ) :
    let v := rationalBridgeTime a b
    (dysonProcessBridgeLaw hs₁ h₁₂ x₀ : Measure (BridgeFamily n)).map (fun p i => p i.rev v) =
      dysonMotionMeasure (s₁ + (v : ℝ) * (s₂ - s₁)) x₀ := by
  intro v
  let Δ := s₂ - s₁
  have hΔ : 0 < Δ := sub_pos.mpr h₁₂
  let c := Real.sqrt Δ
  have hc : 0 < c := Real.sqrt_pos.mpr hΔ
  have hc2 : c ^ 2 = Δ := Real.sq_sqrt hΔ.le
  let cV : Measure (Fin n → ℝ) := (volume : Measure (Fin n → ℝ)).restrict (strictChamber n)
  have hvPos : 0 < (v : ℝ) := rationalBridgeTime_pos a b
  have hvLt1 : (v : ℝ) < 1 := rationalBridgeTime_lt_one a b
  have hv1 : 0 < 1 - (v : ℝ) := sub_pos.mpr hvLt1
  have hvΔ : 0 < (v : ℝ) * Δ := mul_pos hvPos hΔ
  have hv1Δ : 0 < (1 - (v : ℝ)) * Δ := mul_pos hv1 hΔ
  have hObsM : Measurable (fun p : BridgeFamily n => fun i : Fin n => p i.rev v) :=
    (continuous_pi fun i : Fin n => (continuous_eval_const v).comp (continuous_apply i.rev)).measurable
  ext E hE
  rw [Measure.map_apply hObsM hE]
  unfold dysonProcessBridgeLaw
  rw [continuousProbabilityMixture_apply _ _ _ (hObsM hE)]
  have hInner (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
      (dysonBridgeFromEndpointsLaw hΔ (x, y) : Measure (BridgeFamily n)) ((fun p i => p i.rev v) ⁻¹' E) =
        dysonBridgeMarginalMeasure ((v : ℝ) * Δ) ((1 - (v : ℝ)) * Δ)
          (orderedVector x) (orderedVector y) E := by
    have hcx : StrictMono (fun i => c⁻¹ * x i) := fun _ _ h => mul_lt_mul_of_pos_left (hx h) (inv_pos.mpr hc)
    have hcy : StrictMono (fun i => c⁻¹ * y i) := fun _ _ h => mul_lt_mul_of_pos_left (hy h) (inv_pos.mpr hc)
    rw [← Measure.map_apply hObsM hE]
    change (((closedNonintersectingUnitBridgeLaw (orderedVector (fun i => c⁻¹ * x i))
        (orderedVector (fun i => c⁻¹ * y i)) : Measure (BridgeFamily n)).map
        (revBridgeFamily ∘ scaleBridgeFamily c)).map (fun p i => p i.rev v)) E = _
    rw [orderedVector_eq_of_monotone _ hcx.monotone, orderedVector_eq_of_monotone _ hcy.monotone,
      closedNonintersectingUnitBridgeLaw_eq_of_strict ⟨_, hcx⟩ ⟨_, hcy⟩,
      Measure.map_map hObsM ((continuous_revBridgeFamily n).comp (continuous_scaleBridgeFamily c)).measurable]
    have hComp : (fun p : BridgeFamily n => fun i : Fin n => p i.rev v) ∘ (revBridgeFamily ∘ scaleBridgeFamily c) =
        (fun z : Fin n → ℝ => fun i => c * z i) ∘ observeBridgeFamily v := by
      funext p i; simp [revBridgeFamily, scaleBridgeFamily, observeBridgeFamily]
    have hScaleM : Measurable (fun z : Fin n → ℝ => fun i => c * z i) :=
      (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
    rw [hComp]
    erw [← Measure.map_map hScaleM (continuous_observeBridgeFamily v).measurable]
    change (((nonintersectingUnitBridgeMeasure _ _).map (observeBridgeFamily v)).map
        (fun z : Fin n → ℝ => fun i => c * z i)) E = _
    rw [nonintersectingUnitBridgeMeasure_map_rationalTime hcx hcy a b,
      dysonBridgeMarginalMeasure_map_mul hc hvPos hv1 ⟨_, hcx.monotone⟩ ⟨_, hcy.monotone⟩ hcy]
    have hScX : scaleChamberPoint c hc.le ⟨fun i => c⁻¹ * x i, hcx.monotone⟩ = orderedVector x := by
      rw [orderedVector_eq_of_monotone x hx.monotone]
      apply Subtype.ext; funext i; change c * (c⁻¹ * x i) = x i; rw [mul_inv_cancel_left₀ hc.ne']
    have hScY : scaleChamberPoint c hc.le ⟨fun i => c⁻¹ * y i, hcy.monotone⟩ = orderedVector y := by
      rw [orderedVector_eq_of_monotone y hy.monotone]
      apply Subtype.ext; funext i; change c * (c⁻¹ * y i) = y i; rw [mul_inv_cancel_left₀ hc.ne']
    rw [hScX, hScY, mul_comm (c ^ 2), mul_comm (c ^ 2), hc2]
  let rawMarg (xy : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ≥0∞ :=
    ∫⁻ z in E, ENNReal.ofReal ((rawDetKernel ((v : ℝ) * Δ) xy.1 z *
      rawDetKernel ((1 - (v : ℝ)) * Δ) z xy.2 * (Matrix.vandermonde z).det ^ 2) /
      rawDetKernel Δ xy.1 xy.2) ∂cV
  have hSumΔ : (v : ℝ) * Δ + (1 - (v : ℝ)) * Δ = Δ := by ring
  have hRawEq (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
      dysonBridgeMarginalMeasure ((v : ℝ) * Δ) ((1 - (v : ℝ)) * Δ)
        (orderedVector x) (orderedVector y) E = rawMarg (x, y) := by
    rw [dysonBridgeDensity_apply _ _ hE, orderedVector_eq_of_monotone x hx.monotone,
      orderedVector_eq_of_monotone y hy.monotone]
    refine setLIntegral_congr_fun_ae hE ?_
    filter_upwards [ae_restrict_mem (isOpen_strictChamber n).measurableSet] with z hz _
    dsimp only [dysonBridgeDensity]
    rw [hSumΔ, rawDetKernel_eq_normalizedHeatKernel hvΔ.ne' hx hz,
      rawDetKernel_eq_normalizedHeatKernel hv1Δ.ne' hz hy,
      rawDetKernel_eq_normalizedHeatKernel hΔ.ne' hx hy]
  have hAE_eq : (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
        (dysonBridgeFromEndpointsLaw hΔ xy : Measure (BridgeFamily n)) ((fun p i => p i.rev v) ⁻¹' E)) =ᵐ[dysonTwoTimeMeasure hs₁ h₁₂ x₀]
      rawMarg := by
    filter_upwards [dysonTwoTimeMeasure_ae_strict hs₁ h₁₂ x₀] with xy hxy
    exact (hInner xy.1 xy.2 hxy.1 hxy.2).trans (hRawEq xy.1 xy.2 hxy.1 hxy.2)
  change (∫⁻ xy, (dysonBridgeFromEndpointsLaw hΔ xy : Measure (BridgeFamily n))
      ((fun p i => p i.rev v) ⁻¹' E) ∂dysonTwoTimeMeasure hs₁ h₁₂ x₀) = _
  rw [lintegral_congr_ae hAE_eq]
  have hMeasRaw : Measurable rawMarg := measurable_rawMarg ((v : ℝ) * Δ) ((1 - (v : ℝ)) * Δ) Δ E
  haveI : IsProbabilityMeasure (dysonMotionMeasure s₁ x₀) := dysonMotionMeasure_isProbability hs₁ x₀
  rw [dysonTwoTimeMeasure, Measure.lintegral_compProd hMeasRaw]
  have hCollapse : ∀ᵐ x ∂dysonMotionMeasure s₁ x₀,
      (∫⁻ y, rawMarg (x, y) ∂dysonMotionMeasure Δ (orderedVector x)) =
        dysonMotionMeasure ((v : ℝ) * Δ) (orderedVector x) E := by
    filter_upwards [ae_mem_strictChamber_dysonMotionMeasure s₁ x₀] with x hx
    have hInnerAE : (fun y => rawMarg (x, y)) =ᵐ[dysonMotionMeasure Δ (orderedVector x)]
        fun y => ∫⁻ z in E, ENNReal.ofReal (dysonBridgeDensity ((v : ℝ) * Δ) ((1 - (v : ℝ)) * Δ)
          (orderedVector x).val z y) ∂cV := by
      filter_upwards [ae_mem_strictChamber_dysonMotionMeasure Δ (orderedVector x)] with y hy
      rw [← hRawEq x y hx hy, dysonBridgeDensity_apply _ _ hE,
        orderedVector_eq_of_monotone y (show StrictMono y from hy).monotone]
    rw [lintegral_congr_ae hInnerAE]
    have hMix := dysonMotion_bridgeMarginal_mixture hvΔ hv1Δ (orderedVector x) hE
    rw [hSumΔ] at hMix
    exact hMix
  change (∫⁻ x, ∫⁻ y, rawMarg (x, y) ∂dysonMotionMeasure Δ (orderedVector x) ∂dysonMotionMeasure s₁ x₀) = _
  rw [lintegral_congr_ae hCollapse]
  let rawTwo (x z : Fin n → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (chamberHeatDensity s₁ x₀.val x) *
      ENNReal.ofReal (rawDetKernel ((v : ℝ) * Δ) x z * (Matrix.vandermonde z).det ^ 2)
  have hRawTwoMeas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => rawTwo p.1 p.2) :=
    ((measurable_chamberHeatDensity hs₁ x₀.val).ennreal_ofReal.comp measurable_fst).mul
      (((measurable_rawDetKernel ((v : ℝ) * Δ)).mul
        ((measurable_vandermonde_det_alg.comp measurable_snd).pow_const 2)).ennreal_ofReal)
  have hMeasX : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (chamberHeatDensity s₁ x₀.val x)) :=
    (measurable_chamberHeatDensity hs₁ x₀.val).ennreal_ofReal
  have hStep2AE : (fun x => dysonMotionMeasure ((v : ℝ) * Δ) (orderedVector x) E) =ᵐ[dysonMotionMeasure s₁ x₀]
      fun x => ∫⁻ z in E, ENNReal.ofReal (rawDetKernel ((v : ℝ) * Δ) x z * (Matrix.vandermonde z).det ^ 2) ∂cV := by
    filter_upwards [ae_mem_strictChamber_dysonMotionMeasure s₁ x₀] with x hx
    rw [orderedVector_eq_of_monotone x (show StrictMono x from hx).monotone,
      dysonMotionMeasure, withDensity_apply _ hE]
    refine setLIntegral_congr_fun_ae hE ?_
    filter_upwards [ae_restrict_mem (isOpen_strictChamber n).measurableSet] with z hz _
    dsimp only [chamberHeatDensity]
    rw [rawDetKernel_eq_normalizedHeatKernel hvΔ.ne' hx hz]
  have hMeasInner : Measurable (fun x : Fin n → ℝ =>
      ∫⁻ z in E, ENNReal.ofReal (rawDetKernel ((v : ℝ) * Δ) x z * (Matrix.vandermonde z).det ^ 2) ∂cV) :=
    (((measurable_rawDetKernel ((v : ℝ) * Δ)).mul
      ((measurable_vandermonde_det_alg.comp measurable_snd).pow_const 2)).ennreal_ofReal).lintegral_prod_right'
  rw [lintegral_congr_ae hStep2AE, dysonMotionMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hMeasX hMeasInner]
  have hMulIn : ∀ᵐ x ∂cV,
      ENNReal.ofReal (chamberHeatDensity s₁ x₀.val x) *
        (∫⁻ z in E, ENNReal.ofReal (rawDetKernel ((v : ℝ) * Δ) x z * (Matrix.vandermonde z).det ^ 2) ∂cV) =
      ∫⁻ z in E, rawTwo x z ∂cV := by
    filter_upwards with x
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change (∫⁻ x, ENNReal.ofReal (chamberHeatDensity s₁ x₀.val x) *
    (∫⁻ z in E, ENNReal.ofReal (rawDetKernel ((v : ℝ) * Δ) x z * (Matrix.vandermonde z).det ^ 2) ∂cV) ∂cV) = _
  rw [lintegral_congr_ae hMulIn,
    lintegral_lintegral_swap (μ := cV) (ν := cV.restrict E)
      (show Measurable (Function.uncurry rawTwo) from hRawTwoMeas).aemeasurable]
  have hEvalZ : ∀ᵐ z ∂(cV.restrict E),
      (∫⁻ x, rawTwo x z ∂cV) = ENNReal.ofReal (chamberHeatDensity (s₁ + (v : ℝ) * Δ) x₀.val z) := by
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem (isOpen_strictChamber n).measurableSet)] with z hz
    have hFactX : ∀ᵐ x ∂cV, rawTwo x z =
        ENNReal.ofReal ((Matrix.vandermonde z).det ^ 2) *
          ENNReal.ofReal (normalizedHeatKernel s₁ x₀.val x * normalizedHeatKernel ((v : ℝ) * Δ) x z *
            (Matrix.vandermonde x).det ^ 2) := by
      filter_upwards [ae_restrict_mem (isOpen_strictChamber n).measurableSet] with x hx
      dsimp only [rawTwo]
      rw [rawDetKernel_eq_normalizedHeatKernel hvΔ.ne' hx hz]
      have hP0 : 0 ≤ chamberHeatDensity s₁ x₀.val x :=
        mul_nonneg (normalizedHeatKernel_nonneg hs₁ _ _ x₀.property (show StrictMono x from hx).monotone) (sq_nonneg _)
      rw [← ENNReal.ofReal_mul hP0, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; dsimp only [chamberHeatDensity]; ring
    rw [lintegral_congr_ae hFactX, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hSemi := normalizedHeatKernel_semigroup hs₁ hvΔ x₀.property (show StrictMono z from hz).monotone
    have hInt : Integrable (fun x => normalizedHeatKernel s₁ x₀.val x * normalizedHeatKernel ((v : ℝ) * Δ) x z *
        (Matrix.vandermonde x).det ^ 2) cV := by
      obtain ⟨D, hD, hBd⟩ := kernelProduct_integrable_bound (n := n) hs₁ hvΔ (max ‖x₀.val‖ ‖z‖)
      refine hD.restrict.mono' ?_ (ae_of_all _ (hBd x₀.val z (le_max_left _ _) (le_max_right _ _)))
      exact ((((continuous_normalizedHeatKernel_endpoints hs₁).comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_normalizedHeatKernel_endpoints hvΔ).comp (continuous_id.prodMk continuous_const))).mul
        (continuous_vandermonde_det.pow 2)).measurable.aestronglyMeasurable
    have hNNx : ∀ᵐ x ∂cV, 0 ≤ normalizedHeatKernel s₁ x₀.val x * normalizedHeatKernel ((v : ℝ) * Δ) x z *
        (Matrix.vandermonde x).det ^ 2 := by
      filter_upwards [ae_restrict_mem (isOpen_strictChamber n).measurableSet] with x hx
      exact mul_nonneg (mul_nonneg
        (normalizedHeatKernel_nonneg hs₁ _ _ x₀.property (show StrictMono x from hx).monotone)
        (normalizedHeatKernel_nonneg hvΔ _ _ (show StrictMono x from hx).monotone (show StrictMono z from hz).monotone))
        (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hNNx, hSemi, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; dsimp only [chamberHeatDensity]; ring
  rw [lintegral_congr_ae hEvalZ, dysonMotionMeasure, withDensity_apply _ hE]

set_option maxHeartbeats 1000000 in
/-- Exact fixed-time marginal of `dysonProcessBridgeLaw`: at every `u : UnitTime`, reversing the
curve indices yields `dysonMotionMeasure (s₁ + u * (s₂ - s₁)) x₀`. -/
theorem dysonProcessBridgeLaw_map_observe_rev {n : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h₁₂ : s₁ < s₂)
    (x₀ : closedChamber n) (u : UnitTime) :
    (dysonProcessBridgeLaw hs₁ h₁₂ x₀ : Measure (BridgeFamily n)).map (fun p i => p i.rev u) =
      dysonMotionMeasure (s₁ + (u : ℝ) * (s₂ - s₁)) x₀ := by
  let Δ := s₂ - s₁
  have hΔ : 0 < Δ := sub_pos.mpr h₁₂
  let F_lhs (w : UnitTime) : ProbabilityMeasure (Fin n → ℝ) :=
    (dysonProcessBridgeLaw hs₁ h₁₂ x₀).map (fun p i => p i.rev w)
  let g_t (w : UnitTime) : Ioi (0 : ℝ) :=
    ⟨s₁ + (w : ℝ) * Δ, add_pos_of_pos_of_nonneg hs₁ (mul_nonneg w.property.1 hΔ.le)⟩
  let F_rhs (w : UnitTime) : ProbabilityMeasure (Fin n → ℝ) :=
    dysonMotionLaw (g_t w).property x₀
  have hContL : Continuous F_lhs := by
    rw [continuous_iff_continuousAt]; intro w₀
    rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have hEq (w : UnitTime) : (∫ z, f z ∂(F_lhs w : Measure (Fin n → ℝ))) =
        ∫ p, f (fun i => p i.rev w) ∂(dysonProcessBridgeLaw hs₁ h₁₂ x₀ : Measure (BridgeFamily n)) :=
      integral_map (continuous_pi fun i : Fin n => (continuous_eval_const w).comp (continuous_apply i.rev)).measurable.aemeasurable
        f.continuous.measurable.aestronglyMeasurable
    simp_rw [hEq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
      (Eventually.of_forall fun w =>
        (f.continuous.comp (continuous_pi fun i : Fin n => (continuous_eval_const w).comp (continuous_apply i.rev))).measurable.aestronglyMeasurable)
      (Eventually.of_forall fun w => ae_of_all _ fun p => f.norm_coe_le_norm _)
      (integrable_const _) (ae_of_all _ fun p => ?_)
    exact (f.continuous.comp (continuous_pi fun i => (p i.rev).continuous)).continuousAt.tendsto
  have hContR : Continuous F_rhs := by
    have hgC : Continuous g_t :=
      Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.mul continuous_const)) _
    exact Continuous.comp
      (g := fun t : Ioi (0 : ℝ) => dysonMotionLaw t.property x₀)
      (f := g_t) (continuous_dysonMotionLaw_time x₀) hgC
  have hAgree : ∀ q : ℕ × ℕ, F_lhs (rationalBridgeTime q.1 q.2) = F_rhs (rationalBridgeTime q.1 q.2) := fun q =>
    Subtype.ext (dysonProcessBridgeLaw_map_observe_rev_rat hs₁ h₁₂ x₀ q.1 q.2)
  exact congrArg Subtype.val (congrFun (hContL.ext_on denseRange_rationalBridgeTimes hContR (by
    rintro _ ⟨q, rfl⟩; exact hAgree q)) u)

/-- Rescaling `dysonProcessBridgeLaw` by `(√Δ)⁻¹` yields the exact mixture of diffusion-one
`freeOrderedBridgeMeasure` over `dysonTwoTimeLaw`. -/
lemma dysonProcessBridgeLaw_map_invScale_apply {n : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h₁₂ : s₁ < s₂)
    (x₀ : closedChamber n) {E : Set (BridgeFamily n)} (hE : MeasurableSet E) :
    let Δ := s₂ - s₁
    let c := Real.sqrt Δ
    (dysonProcessBridgeLaw hs₁ h₁₂ x₀ : Measure (BridgeFamily n)) (scaleBridgeFamily c⁻¹ ⁻¹' E) =
      ∫⁻ xy, freeOrderedBridgeMeasure (fun i => c⁻¹ * xy.1 i.rev) (fun i => c⁻¹ * xy.2 i.rev) E
        ∂dysonTwoTimeMeasure hs₁ h₁₂ x₀ := by
  intro Δ c
  have hΔ : 0 < Δ := sub_pos.mpr h₁₂
  have hc : 0 < c := Real.sqrt_pos.mpr hΔ
  unfold dysonProcessBridgeLaw
  rw [continuousProbabilityMixture_apply _ _ _ ((continuous_scaleBridgeFamily c⁻¹).measurable hE)]
  refine lintegral_congr_ae ?_
  filter_upwards [dysonTwoTimeMeasure_ae_strict hs₁ h₁₂ x₀] with xy hxy
  rw [dysonBridgeFromEndpointsLaw_eq_of_strict hΔ hxy.1 hxy.2,
    Measure.map_apply (continuous_scaleBridgeFamily c).measurable ((continuous_scaleBridgeFamily c⁻¹).measurable hE)]
  have hPre : scaleBridgeFamily c ⁻¹' (scaleBridgeFamily c⁻¹ ⁻¹' E) = E := by
    ext p; simp only [mem_preimage]
    have hCancel : scaleBridgeFamily c⁻¹ (scaleBridgeFamily c p) = p := by
      funext i; ext u
      simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc.ne']
    rw [hCancel]
  rw [hPre]

/-- Evaluating `dysonProcessBridgeLaw` on any measurable event `E` via the 2-time mixture of
diffusion-one `freeOrderedBridgeMeasure` pulled back by `scaleBridgeFamily (√(s₂ - s₁))`. -/
lemma dysonProcessBridgeLaw_apply {n : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h₁₂ : s₁ < s₂)
    (x₀ : closedChamber n) {E : Set (BridgeFamily n)} (hE : MeasurableSet E) :
    let Δ := s₂ - s₁
    let c := Real.sqrt Δ
    (dysonProcessBridgeLaw hs₁ h₁₂ x₀ : Measure (BridgeFamily n)) E =
      ∫⁻ xy, freeOrderedBridgeMeasure (fun i => c⁻¹ * xy.1 i.rev) (fun i => c⁻¹ * xy.2 i.rev)
        (scaleBridgeFamily c ⁻¹' E) ∂dysonTwoTimeMeasure hs₁ h₁₂ x₀ := by
  intro Δ c
  have hΔ : 0 < Δ := sub_pos.mpr h₁₂
  have hc : 0 < c := Real.sqrt_pos.mpr hΔ
  have hc' : 0 < Real.sqrt (s₂ - s₁) := hc
  have hInv : scaleBridgeFamily (Real.sqrt (s₂ - s₁))⁻¹ ⁻¹' (scaleBridgeFamily (Real.sqrt (s₂ - s₁)) ⁻¹' E) = E := by
    ext p; simp only [mem_preimage]
    have hCancel : scaleBridgeFamily (Real.sqrt (s₂ - s₁)) (scaleBridgeFamily (Real.sqrt (s₂ - s₁))⁻¹ p) = p := by
      funext i; ext u
      simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc'.ne']
    rw [hCancel]
  have hStep := dysonProcessBridgeLaw_map_invScale_apply hs₁ h₁₂ x₀
    ((continuous_scaleBridgeFamily (Real.sqrt (s₂ - s₁))).measurable hE)
  dsimp only at hStep
  rw [hInv] at hStep
  exact hStep

/-! ### Part 2: Two-Wall Space-Time Tile Cutting and Consecutive Sub-Block Resampling -/

/-- Two-wall exterior avoidance event on `[0, a]` and `[b, 1]`. -/
def bridgeTwoWallExteriorAvoidance {n : ℕ} (a b : UnitTime) (l u : UnitTime → EReal) :
    Set (ExteriorBridgeFamily n) :=
  {o |
    (fun i => (o i).1) ∈ unitBridgeAvoidanceEvent
      (bridgeCutWall unitTimeZero a a.property.1 l) (bridgeCutWall unitTimeZero a a.property.1 u) ∧
    (fun i => (o i).2) ∈ unitBridgeAvoidanceEvent
      (bridgeCutWall b unitTimeOne b.property.2 l) (bridgeCutWall b unitTimeOne b.property.2 u)}

lemma measurableSet_bridgeTwoWallExteriorAvoidance {n : ℕ} (a b : UnitTime)
    {l u : UnitTime → EReal} (hl : Continuous l) (hu : Continuous u) :
    MeasurableSet (bridgeTwoWallExteriorAvoidance (n := n) a b l u) :=
  ((measurableSet_unitBridgeAvoidanceEvent
      (continuous_bridgeCutWall a.property.1 hl) (continuous_bridgeCutWall a.property.1 hu)).preimage
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i))).inter
  ((measurableSet_unitBridgeAvoidanceEvent
      (continuous_bridgeCutWall b.property.2 hl) (continuous_bridgeCutWall b.property.2 hu)).preimage
    (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)))

lemma unitBridgeAvoidanceEvent_twoWall_iff_cut {n : ℕ} {p : BridgeFamily n} {a b : UnitTime}
    (hab : a < b) (l u : UnitTime → EReal) :
    p ∈ unitBridgeAvoidanceEvent l u ↔
      bridgeFamilyExterior a b p ∈ bridgeTwoWallExteriorAvoidance a b l u ∧
      bridgeFamilyInterior a b hab.le p ∈
        unitBridgeAvoidanceEvent (bridgeCutWall a b hab.le l) (bridgeCutWall a b hab.le u) := by
  constructor
  · intro hp
    exact ⟨⟨fun t => hp (bridgeCutTime unitTimeZero a _ t),
      fun t => hp (bridgeCutTime b unitTimeOne _ t)⟩,
      fun t => hp (bridgeCutTime a b hab.le t)⟩
  · rintro ⟨⟨hLeft, hRight⟩, hInside⟩ t
    by_cases hLa : t < a
    · obtain ⟨s, hs⟩ := exists_bridgeCutTime_eq unitTimeZero a t
        (lt_of_le_of_lt t.property.1 hLa) t.property.1 hLa.le
      simpa only [bridgeFamilyExterior, bridgeCutExterior, bridgeCutPath, ContinuousMap.comp_apply,
        bridgeCutWall, Function.comp_apply, hs] using hLeft s
    · by_cases hRb : b < t
      · obtain ⟨s, hs⟩ := exists_bridgeCutTime_eq b unitTimeOne t
          (lt_of_lt_of_le hRb t.property.2) hRb.le t.property.2
        simpa only [bridgeFamilyExterior, bridgeCutExterior, bridgeCutPath, ContinuousMap.comp_apply,
          bridgeCutWall, Function.comp_apply, hs] using hRight s
      · obtain ⟨s, hs⟩ := exists_bridgeCutTime_eq a b t hab (le_of_not_gt hLa) (le_of_not_gt hRb)
        simpa only [bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply,
          bridgeCutWall, Function.comp_apply, hs] using hInside s

set_option maxHeartbeats 1000000 in
/-- Two-wall generalization of `avoidingUnitBridge_cut_event_le_of_ae`: a bound valid for
almost every compatible exterior bounds the full avoiding-bridge event on `[a, b]`. -/
theorem avoidingUnitBridge_twoWall_cut_event_le_of_ae {n : ℕ} (x y : Fin n → ℝ)
    {a b : UnitTime} (hab : a < b) {l u : UnitTime → EReal} (hl : Continuous l) (hu : Continuous u)
    {G : Set (ExteriorBridgeFamily n × BridgeFamily n)} (hG : MeasurableSet G)
    {q : ℝ≥0∞}
    (hBound : ∀ᵐ o ∂((independentUnitBridges x y).map (bridgeFamilyExterior a b)),
      o ∈ bridgeTwoWallExteriorAvoidance a b l u →
      let ν := segmentIndependentBridgeMeasure ((b : ℝ) - a) o
      let I := unitBridgeAvoidanceEvent (n := n) (bridgeCutWall a b hab.le l) (bridgeCutWall a b hab.le u)
      0 < ν I → normalizedRestriction ν I {p | (o, p) ∈ G} ≤ q) :
    let μ := independentUnitBridges x y
    let E := unitBridgeAvoidanceEvent (n := n) l u
    normalizedRestriction μ E
      {p | (bridgeFamilyExterior a b p, bridgeFamilyInterior a b hab.le p) ∈ G} ≤ q := by
  intro μ E
  let O := bridgeFamilyExterior (n := n) a b
  let R := bridgeFamilyResidual (n := n) a b hab.le
  let ρ := μ.map O
  let θ := scaledCenteredBridgeFamily n ((b : ℝ) - a)
  let Q := ρ.prod θ
  haveI : IsFiniteMeasure θ := ⟨by
    change scaledCenteredBridgeFamily n ((b : ℝ) - a) univ < ⊤
    rw [measure_univ]; exact ENNReal.one_lt_top⟩
  haveI : SFinite θ := ⟨⟨fun k : ℕ => if k = 0 then θ else 0,
    fun k => by dsimp only; split_ifs <;> infer_instance, by
      ext s hs; rw [Measure.sum_apply _ hs, tsum_eq_single 0 (fun k hk => by simp [hk])]; simp⟩⟩
  let D := bridgeTwoWallExteriorAvoidance (n := n) a b l u
  let I := unitBridgeAvoidanceEvent (n := n) (bridgeCutWall a b hab.le l) (bridgeCutWall a b hab.le u)
  let W : Set (ExteriorBridgeFamily n × BridgeFamily n) :=
    {z | z.1 ∈ D ∧ reconstructBridgeInterior z.1 z.2 ∈ I}
  let H (z : ExteriorBridgeFamily n × BridgeFamily n) := (z.1, reconstructBridgeInterior z.1 z.2)
  let F (p : BridgeFamily n) := (O p, R p)
  have hH : Measurable H := measurable_fst.prodMk continuous_reconstructBridgeInterior.measurable
  have hF : Measurable F :=
    (continuous_bridgeFamilyExterior _ _).measurable.prodMk
      (continuous_bridgeFamilyResidual _ _ hab.le).measurable
  have hD := measurableSet_bridgeTwoWallExteriorAvoidance (n := n) a b hl hu
  have hI := measurableSet_unitBridgeAvoidanceEvent (n := n)
    (continuous_bridgeCutWall hab.le hl) (continuous_bridgeCutWall hab.le hu)
  have hW : MeasurableSet W :=
    (measurable_fst hD).inter (continuous_reconstructBridgeInterior.measurable hI)
  have hGpre : MeasurableSet (H ⁻¹' G) := hH hG
  have hPre : {p | (O p, bridgeFamilyInterior a b hab.le p) ∈ G} = F ⁻¹' (H ⁻¹' G) := by
    ext p
    change (O p, bridgeFamilyInterior a b hab.le p) ∈ G ↔
      (O p, reconstructBridgeInterior (O p) (R p)) ∈ G
    rw [bridgeFamilyInterior_eq_reconstruct]
  have hCut : (normalizedRestriction μ E).map F = normalizedRestriction Q W := by
    have hQ : μ.map F = Q := independentUnitBridges_cut_law x y a b hab.le
    have hE : E = F ⁻¹' W := by
      ext p
      have hp := unitBridgeAvoidanceEvent_twoWall_iff_cut (p := p) hab l u
      rw [bridgeFamilyInterior_eq_reconstruct] at hp
      exact hp
    rw [normalizedRestriction, normalizedRestriction, Measure.map_smul, hE,
      ← Measure.restrict_map hF hW, ← Measure.map_apply hF hW, hQ]
    all_goals exact hF.aemeasurable
  have hSec : ∀ᵐ o ∂ρ, θ ((fun r => (o, r)) ⁻¹' (H ⁻¹' G ∩ W)) ≤ q * θ ((fun r => (o, r)) ⁻¹' W) := by
    filter_upwards [hBound] with o hBoundO
    by_cases hOD : o ∈ D
    · let J : Set (BridgeFamily n) := {p | (o, p) ∈ G}
      let ν := segmentIndependentBridgeMeasure ((b : ℝ) - a) o
      have hJ : MeasurableSet J := measurable_prodMk_left hG
      have hRec : Measurable (reconstructBridgeInterior o) :=
        continuous_reconstructBridgeInterior.measurable.comp (measurable_const.prodMk measurable_id)
      have hEqW : (fun r => (o, r)) ⁻¹' W = reconstructBridgeInterior o ⁻¹' I := by
        ext r; change (o ∈ D ∧ reconstructBridgeInterior o r ∈ I) ↔ _; exact and_iff_right hOD
      have hEqG : (fun r => (o, r)) ⁻¹' (H ⁻¹' G ∩ W) = reconstructBridgeInterior o ⁻¹' (J ∩ I) := by
        ext r; change ((o, reconstructBridgeInterior o r) ∈ G ∧ (o ∈ D ∧ reconstructBridgeInterior o r ∈ I)) ↔ _
        simp only [hOD, true_and, mem_preimage, mem_inter_iff, J, mem_setOf_eq]
      rw [hEqW, hEqG, ← Measure.map_apply hRec hI, ← Measure.map_apply hRec (hJ.inter hI)]
      change ν (J ∩ I) ≤ q * ν I
      by_cases hP : 0 < ν I
      · apply (ENNReal.div_le_iff hP.ne' (measure_ne_top _ _)).mp
        have hh := hBoundO hOD hP
        change normalizedRestriction ν I J ≤ q at hh
        rw [normalizedRestriction, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hJ,
          mul_comm, ← div_eq_mul_inv] at hh
        exact hh
      · have hZero := nonpos_iff_eq_zero.mp (le_of_not_gt hP)
        exact (measure_mono_null inter_subset_right hZero).le.trans bot_le
    · have he : (fun r => (o, r)) ⁻¹' (H ⁻¹' G ∩ W) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun r hr => hOD hr.2.1
      rw [he, measure_empty]; exact bot_le
  change normalizedRestriction μ E {p | (O p, bridgeFamilyInterior a b hab.le p) ∈ G} ≤ q
  rw [hPre, ← Measure.map_apply hF hGpre, hCut, normalizedRestriction, Measure.smul_apply,
    smul_eq_mul, Measure.restrict_apply hGpre]
  have hProd : Q (H ⁻¹' G ∩ W) ≤ q * Q W := by
    change ρ.prod θ (H ⁻¹' G ∩ W) ≤ q * (ρ.prod θ) W
    rw [Measure.prod_apply (hGpre.inter hW), Measure.prod_apply hW,
      ← lintegral_const_mul q (measurable_measure_prodMk_left hW)]
    exact lintegral_mono_ae hSec
  calc _ ≤ (Q W)⁻¹ * (q * Q W) := mul_le_mul_right hProd _
    _ = q * normalizedRestriction Q W univ := by
      rw [normalizedRestriction, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]; ac_rfl
    _ ≤ q * 1 := mul_le_mul_right (normalizedRestriction_univ_le_one Q W) q
    _ = q := mul_one q

/-- Embedding of a consecutive sub-block `{r₁, ..., r₁ + m'}` into `Fin n`. -/
def subblockPick {r₁ m' n : ℕ} (h : r₁ + m' < n) : Fin (m' + 1) ↪ Fin n where
  toFun i := ⟨r₁ + i.val, by omega⟩
  inj' _ _ hij := Fin.ext (by have := congrArg Fin.val hij; dsimp only at this; omega)

/-- Lower wall seen by the sub-block `{r₁, ..., r₁ + m'}` inside `unitBridgeAvoidanceEvent l u`. -/
def subblockLowerWall {r₁ m' n : ℕ} (_h : r₁ + m' < n) (l : UnitTime → EReal)
    (p : BridgeFamily n) : UnitTime → EReal :=
  if hLt : r₁ + m' + 1 < n then fun t => (p ⟨r₁ + m' + 1, hLt⟩ t : EReal) else l

/-- Upper wall seen by the sub-block `{r₁, ..., r₁ + m'}` inside `unitBridgeAvoidanceEvent l u`. -/
def subblockUpperWall {r₁ m' n : ℕ} (h : r₁ + m' < n) (u : UnitTime → EReal)
    (p : BridgeFamily n) : UnitTime → EReal :=
  if hr : 0 < r₁ then fun t => (p ⟨r₁ - 1, by omega⟩ t : EReal) else u

lemma continuous_subblockLowerWall {r₁ m' n : ℕ} (h : r₁ + m' < n)
    {l : UnitTime → EReal} (hl : Continuous l) (p : BridgeFamily n) :
    Continuous (subblockLowerWall h l p) := by
  unfold subblockLowerWall
  split_ifs
  · exact continuous_coe_real_ereal.comp (p _).continuous
  · exact hl

lemma continuous_subblockUpperWall {r₁ m' n : ℕ} (h : r₁ + m' < n)
    {u : UnitTime → EReal} (hu : Continuous u) (p : BridgeFamily n) :
    Continuous (subblockUpperWall h u p) := by
  unfold subblockUpperWall
  split_ifs
  · exact continuous_coe_real_ereal.comp (p _).continuous
  · exact hu

lemma replaceSubblock_at {r₁ m' n : ℕ} (h : r₁ + m' < n) (p : BridgeFamily n) (z : Block m')
    {i : Fin n} (hLo : r₁ ≤ i.val) (hHi : i.val ≤ r₁ + m') :
    replaceBridgeSubset (subblockPick h) p z i = z ⟨i.val - r₁, by omega⟩ := by
  have hEq : subblockPick h ⟨i.val - r₁, by omega⟩ = i :=
    Fin.ext (by change r₁ + (i.val - r₁) = i.val; omega)
  have h1 := replaceBridgeSubset_at_pick (subblockPick h) p z ⟨i.val - r₁, by omega⟩
  rw [hEq] at h1
  exact h1

lemma replaceSubblock_off {r₁ m' n : ℕ} (h : r₁ + m' < n) (p : BridgeFamily n) (z : Block m')
    {i : Fin n} (hOff : i.val < r₁ ∨ r₁ + m' < i.val) :
    replaceBridgeSubset (subblockPick h) p z i = p i := by
  apply replaceBridgeSubset_off_pick
  rintro ⟨j, hj⟩
  have hVal : r₁ + j.val = i.val := congrArg Fin.val hj
  have := j.isLt; omega

/-- Exact openness of `unitBridgeAvoidanceEvent l u` for continuous `l, u : UnitTime → EReal`. -/
lemma isOpen_unitBridgeAvoidanceEvent {n : ℕ} {l u : UnitTime → EReal}
    (hl : Continuous l) (hu : Continuous u) :
    IsOpen (unitBridgeAvoidanceEvent (n := n) l u) := by
  have hEq : unitBridgeAvoidanceEvent (n := n) l u =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {p : BridgeFamily n | ∀ t, p j t < p i t}) ∩
      (⋂ i : Fin n, {p : BridgeFamily n | ∀ t, l t < (p i t : EReal)} ∩
        {p : BridgeFamily n | ∀ t, (p i t : EReal) < u t}) := by
    ext p; simp only [unitBridgeAvoidanceEvent, mem_setOf_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨fun i j hij t => (h t).1 i j hij, fun i => ⟨fun t => ((h t).2 i).1, fun t => ((h t).2 i).2⟩⟩,
      fun ⟨h1, h2⟩ t => ⟨fun i j hij => h1 i j hij t, fun i => ⟨(h2 i).1 t, (h2 i).2 t⟩⟩⟩
  rw [hEq]
  have hOpenPair (i j : Fin n) : IsOpen {p : BridgeFamily n | ∀ t, p j t < p i t} := by
    have hSub : {p : BridgeFamily n | ∀ t, p j t < p i t} =
        {p : BridgeFamily n | ∀ t, 0 < (p i - p j) t} := by
      ext p; simp only [mem_setOf_eq, ContinuousMap.sub_apply, sub_pos]
    rw [hSub]
    exact isOpen_positiveUnitPaths.preimage
      ((continuous_apply (A := fun _ : Fin n => UnitPath) i).sub
        (continuous_apply (A := fun _ : Fin n => UnitPath) j))
  have hEvalC (i : Fin n) : Continuous (fun q : BridgeFamily n × UnitTime => (q.1 i q.2 : EReal)) :=
    continuous_coe_real_ereal.comp
      (continuous_eval.comp (((continuous_apply (A := fun _ : Fin n => UnitPath) i).comp
        continuous_fst).prodMk continuous_snd))
  have hOpenLow (i : Fin n) : IsOpen {p : BridgeFamily n | ∀ t, l t < (p i t : EReal)} := by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    let U : Set (BridgeFamily n × UnitTime) := {q | l q.2 < (q.1 i q.2 : EReal)}
    have hUOpen : IsOpen U := isOpen_lt (hl.comp continuous_snd) (hEvalC i)
    obtain ⟨V, W, hVOpen, _, hpV, hUW, hVU⟩ :=
      generalized_tube_lemma (isCompact_singleton (x := p)) isCompact_univ hUOpen (by
        rintro ⟨q, t⟩ ⟨hq, _⟩
        dsimp only at hq
        rw [mem_singleton_iff.mp hq]
        exact hp t)
    exact ⟨V, fun q hq t => hVU (show (q, t) ∈ V ×ˢ W from ⟨hq, hUW (mem_univ t)⟩), hVOpen, hpV rfl⟩
  have hOpenUp (i : Fin n) : IsOpen {p : BridgeFamily n | ∀ t, (p i t : EReal) < u t} := by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    let U : Set (BridgeFamily n × UnitTime) := {q | (q.1 i q.2 : EReal) < u q.2}
    have hUOpen : IsOpen U := isOpen_lt (hEvalC i) (hu.comp continuous_snd)
    obtain ⟨V, W, hVOpen, _, hpV, hUW, hVU⟩ :=
      generalized_tube_lemma (isCompact_singleton (x := p)) isCompact_univ hUOpen (by
        rintro ⟨q, t⟩ ⟨hq, _⟩
        dsimp only at hq
        rw [mem_singleton_iff.mp hq]
        exact hp t)
    exact ⟨V, fun q hq t => hVU (show (q, t) ∈ V ×ˢ W from ⟨hq, hUW (mem_univ t)⟩), hVOpen, hpV rfl⟩
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => hOpenPair i j).inter
    (isOpen_iInter_of_finite fun i => (hOpenLow i).inter (hOpenUp i))

/-- Exact avoidance characterization for resampling any consecutive sub-block `{r₁, ..., r₁ + m'}`
inside `unitBridgeAvoidanceEvent l u` (handling all 4 boundary cases uniformly). -/
lemma replaceSubblock_avoidance_iff {r₁ m' n : ℕ} (h : r₁ + m' < n)
    {l u : UnitTime → EReal} {p : BridgeFamily n} (hp : p ∈ unitBridgeAvoidanceEvent l u) (z : Block m') :
    replaceBridgeSubset (subblockPick h) p z ∈ unitBridgeAvoidanceEvent l u ↔
      z ∈ unitBridgeAvoidanceEvent (subblockLowerWall h l p) (subblockUpperWall h u p) := by
  constructor
  · intro hz t
    refine ⟨fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩
    · have hlt : subblockPick h i < subblockPick h j := by
        change r₁ + i.val < r₁ + j.val; have : i.val < j.val := hij; omega
      simpa only [replaceBridgeSubset_at_pick] using (hz t).1 (subblockPick h i) (subblockPick h j) hlt
    · unfold subblockLowerWall
      split_ifs with hLt
      · have hlt : subblockPick h i < ⟨r₁ + m' + 1, hLt⟩ := by
          change r₁ + i.val < r₁ + m' + 1; have := i.isLt; omega
        have h1 := (hz t).1 (subblockPick h i) ⟨r₁ + m' + 1, hLt⟩ hlt
        rw [replaceBridgeSubset_at_pick, replaceSubblock_off h p z (Or.inr (by dsimp; omega))] at h1
        exact EReal.coe_lt_coe_iff.mpr h1
      · simpa only [replaceBridgeSubset_at_pick] using ((hz t).2 (subblockPick h i)).1
    · unfold subblockUpperWall
      split_ifs with hr
      · have hlt : ⟨r₁ - 1, by omega⟩ < subblockPick h i := by
          change r₁ - 1 < r₁ + i.val; omega
        have h1 := (hz t).1 ⟨r₁ - 1, by omega⟩ (subblockPick h i) hlt
        rw [replaceBridgeSubset_at_pick, replaceSubblock_off h p z (Or.inl (by dsimp; omega))] at h1
        exact EReal.coe_lt_coe_iff.mpr h1
      · simpa only [replaceBridgeSubset_at_pick] using ((hz t).2 (subblockPick h i)).2
  · intro hz t
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have hijVal : i.val < j.val := hij
      by_cases hiLo : r₁ ≤ i.val
      · by_cases hiHi : i.val ≤ r₁ + m'
        · by_cases hjHi : j.val ≤ r₁ + m'
          · rw [replaceSubblock_at h p z hiLo hiHi,
              replaceSubblock_at h p z (hiLo.trans hij.le) hjHi]
            exact (hz t).1 ⟨i.val - r₁, by omega⟩ ⟨j.val - r₁, by omega⟩
              (by change i.val - r₁ < j.val - r₁; omega)
          · have hLt : r₁ + m' + 1 < n := by have := j.isLt; omega
            rw [replaceSubblock_at h p z hiLo hiHi, replaceSubblock_off h p z (Or.inr (by omega))]
            have hLow := ((hz t).2 ⟨i.val - r₁, by omega⟩).1
            rw [subblockLowerWall, dif_pos hLt, EReal.coe_lt_coe_iff] at hLow
            rcases eq_or_lt_of_le (show r₁ + m' + 1 ≤ j.val by omega) with hEq | hStrict
            · have hjEq : j = ⟨r₁ + m' + 1, hLt⟩ := Fin.ext hEq.symm
              rw [hjEq]; exact hLow
            · exact ((hp t).1 ⟨r₁ + m' + 1, hLt⟩ j hStrict).trans hLow
        · rw [replaceSubblock_off h p z (Or.inr (by omega)),
            replaceSubblock_off h p z (Or.inr (by omega))]
          exact (hp t).1 i j hij
      · by_cases hjLo : r₁ ≤ j.val
        · by_cases hjHi : j.val ≤ r₁ + m'
          · have hr : 0 < r₁ := by omega
            rw [replaceSubblock_off h p z (i := i) (Or.inl (by omega)),
              replaceSubblock_at h p z (i := j) hjLo hjHi]
            have hUp := ((hz t).2 ⟨j.val - r₁, by omega⟩).2
            rw [subblockUpperWall, dif_pos hr, EReal.coe_lt_coe_iff] at hUp
            rcases eq_or_lt_of_le (show i.val ≤ r₁ - 1 by omega) with hEq | hStrict
            · have hiEq : i = ⟨r₁ - 1, by omega⟩ := Fin.ext hEq
              rw [hiEq]; exact hUp
            · exact hUp.trans ((hp t).1 i ⟨r₁ - 1, by omega⟩ hStrict)
          · rw [replaceSubblock_off h p z (i := j) (Or.inr (by omega)),
              replaceSubblock_off h p z (i := i) (Or.inl (by omega))]
            exact (hp t).1 i j hij
        · rw [replaceSubblock_off h p z (i := j) (Or.inl (by omega)),
            replaceSubblock_off h p z (i := i) (Or.inl (by omega))]
          exact (hp t).1 i j hij
    · by_cases hiLo : r₁ ≤ i.val
      · by_cases hiHi : i.val ≤ r₁ + m'
        · rw [replaceSubblock_at h p z hiLo hiHi]
          obtain ⟨hL, hU⟩ := (hz t).2 ⟨i.val - r₁, by omega⟩
          constructor
          · unfold subblockLowerWall at hL; split_ifs at hL with hLt
            · exact ((hp t).2 ⟨r₁ + m' + 1, hLt⟩).1.trans hL
            · exact hL
          · unfold subblockUpperWall at hU; split_ifs at hU with hr
            · exact hU.trans ((hp t).2 ⟨r₁ - 1, by omega⟩).2
            · exact hU
        · rw [replaceSubblock_off h p z (Or.inr (by omega))]; exact (hp t).2 i
      · rw [replaceSubblock_off h p z (Or.inl (by omega))]; exact (hp t).2 i

/-- Positive real scaling of an `EReal`-valued wall function. -/
def scaleERealWall (c : ℝ) (w : UnitTime → EReal) (t : UnitTime) : EReal :=
  (c : EReal) * w t

lemma scaleERealWall_mono {c : ℝ} (hc : 0 < c) {w₁ w₂ : UnitTime → EReal} (h : w₁ ≤ w₂) :
    scaleERealWall c w₁ ≤ scaleERealWall c w₂ := by
  intro t
  have hle : w₁ t ≤ w₂ t := h t
  unfold scaleERealWall
  cases h1 : w₁ t using EReal.rec <;> cases h2 : w₂ t using EReal.rec
  · simp [EReal.coe_mul_bot_of_pos hc]
  · simp [EReal.coe_mul_bot_of_pos hc]
  · simp [EReal.coe_mul_bot_of_pos hc]
  · rw [h1, h2] at hle; exact absurd hle (by simp)
  · rw [h1, h2, EReal.coe_le_coe_iff] at hle
    rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left hle hc.le
  · simp [EReal.coe_mul_top_of_pos hc]
  · rw [h1, h2] at hle; exact absurd hle (by simp)
  · rw [h1, h2] at hle; exact absurd hle (by simp)
  · simp [EReal.coe_mul_top_of_pos hc]

lemma scaleERealWall_lt_coe {c : ℝ} (hc : 0 < c) (w : UnitTime → EReal) (t : UnitTime) (r : ℝ) :
    scaleERealWall c⁻¹ w t < (r : EReal) ↔ w t < ((c * r : ℝ) : EReal) := by
  unfold scaleERealWall
  have hcInv : 0 < c⁻¹ := inv_pos.mpr hc
  cases hw : w t using EReal.rec
  · rw [EReal.coe_mul_bot_of_pos hcInv]
    exact iff_of_true (EReal.bot_lt_coe r) (EReal.bot_lt_coe (c * r))
  · rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    constructor
    · intro h; simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left h hc
    · intro h; simpa only [inv_mul_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left h hcInv
  · simp [EReal.coe_mul_top_of_pos hcInv]

lemma coe_lt_scaleERealWall {c : ℝ} (hc : 0 < c) (w : UnitTime → EReal) (t : UnitTime) (r : ℝ) :
    (r : EReal) < scaleERealWall c⁻¹ w t ↔ ((c * r : ℝ) : EReal) < w t := by
  unfold scaleERealWall
  have hcInv : 0 < c⁻¹ := inv_pos.mpr hc
  cases hw : w t using EReal.rec
  · simp [EReal.coe_mul_bot_of_pos hcInv]
  · rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    constructor
    · intro h; simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left h hc
    · intro h; simpa only [inv_mul_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left h hcInv
  · rw [EReal.coe_mul_top_of_pos hcInv]
    exact iff_of_true (EReal.coe_lt_top r) (EReal.coe_lt_top (c * r))

lemma scaleERealWall_inv_mul {c : ℝ} (hc : 0 < c) (w : UnitTime → EReal) :
    scaleERealWall c⁻¹ (scaleERealWall c w) = w := by
  funext t
  unfold scaleERealWall
  have hcInv : 0 < c⁻¹ := inv_pos.mpr hc
  cases hw : w t using EReal.rec
  · simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos hcInv]
  · rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
  · simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos hcInv]

lemma scaleERealWall_mul_inv {c : ℝ} (hc : 0 < c) (w : UnitTime → EReal) :
    scaleERealWall c (scaleERealWall c⁻¹ w) = w := by
  simpa only [inv_inv] using scaleERealWall_inv_mul (inv_pos.mpr hc) w

lemma scaleERealWall_bot (c : ℝ) (hc : 0 < c) :
    scaleERealWall c (fun _ => ⊥) = fun _ => ⊥ := by
  funext t; exact EReal.coe_mul_bot_of_pos hc

lemma scaleERealWall_top (c : ℝ) (hc : 0 < c) :
    scaleERealWall c (fun _ => ⊤) = fun _ => ⊤ := by
  funext t; exact EReal.coe_mul_top_of_pos hc

lemma continuous_scaleERealWall {c : ℝ} (hc : 0 < c) {w : UnitTime → EReal} (hw : Continuous w) :
    Continuous (scaleERealWall c w) := by
  have hcInv : 0 < c⁻¹ := inv_pos.mpr hc
  let e : EReal ≃o EReal :=
    { toFun := fun x => (c : EReal) * x
      invFun := fun x => ((c⁻¹ : ℝ) : EReal) * x
      left_inv := fun x => by
        dsimp only
        cases x using EReal.rec
        · simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos hcInv]
        · rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
        · simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos hcInv]
      right_inv := fun x => by
        dsimp only
        cases x using EReal.rec
        · simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos hcInv]
        · rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']
        · simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos hcInv]
      map_rel_iff' := fun {x y} => by
        constructor
        · intro h
          have h' := scaleERealWall_mono hcInv (w₁ := fun _ => (c : EReal) * x)
            (w₂ := fun _ => (c : EReal) * y) (fun _ => h) unitTimeZero
          have hx : scaleERealWall c⁻¹ (fun _ => (c : EReal) * x) unitTimeZero = x := by
            have := congrFun (scaleERealWall_inv_mul hc (fun _ => x)) unitTimeZero
            simpa only [scaleERealWall] using this
          have hy : scaleERealWall c⁻¹ (fun _ => (c : EReal) * y) unitTimeZero = y := by
            have := congrFun (scaleERealWall_inv_mul hc (fun _ => y)) unitTimeZero
            simpa only [scaleERealWall] using this
          rwa [hx, hy] at h'
        · intro h
          exact scaleERealWall_mono hc (w₁ := fun _ => x) (w₂ := fun _ => y) (fun _ => h) unitTimeZero }
  exact e.continuous.comp hw

/-- Two-wall version of `avoidingSegmentBridge_map_scale`. -/
theorem twoWallAvoidingSegmentBridge_map_scale {n : ℕ} {d : ℝ} (hd : 0 < d)
    (o : ExteriorBridgeFamily n) {l u : UnitTime → EReal} (hl : Continuous l) (hu : Continuous u) :
    let c := Real.sqrt d
    normalizedRestriction (segmentIndependentBridgeMeasure d o) (unitBridgeAvoidanceEvent l u) =
      (normalizedRestriction
        (independentUnitBridges (segmentEndpointNormalizer c o) (segmentRightEndpointNormalizer c o))
        (unitBridgeAvoidanceEvent (scaleERealWall c⁻¹ l) (scaleERealWall c⁻¹ u))).map
          (scaleBridgeFamily c) := by
  intro c
  have hc : 0 < c := Real.sqrt_pos.mpr hd
  have hE : MeasurableSet (unitBridgeAvoidanceEvent (n := n) l u) :=
    measurableSet_unitBridgeAvoidanceEvent hl hu
  have hPre : scaleBridgeFamily c ⁻¹' unitBridgeAvoidanceEvent (n := n) l u =
      unitBridgeAvoidanceEvent (scaleERealWall c⁻¹ l) (scaleERealWall c⁻¹ u) := by
    ext p
    simp only [mem_preimage, unitBridgeAvoidanceEvent, mem_setOf_eq, scaleBridgeFamily,
      ContinuousMap.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ hc,
      scaleERealWall_lt_coe hc, coe_lt_scaleERealWall hc]
  rw [← hPre, normalizedRestriction_map (continuous_scaleBridgeFamily c).measurable _ hE,
    ← segmentIndependentBridgeMeasure_map_scale hd]

set_option maxHeartbeats 1500000 in
/-- Sub-block resampling comparison for **upper crossing** under a two-walled avoiding bridge law:
on any exterior-invariant event `G` where the sub-block walls are dominated by deterministic
`(l', u')` (and endpoints by `(a', b')`), the upper-crossing probability on `G` is bounded by `Q'`. -/
theorem twoWall_subblock_upperCrossing_le {r₁ m' n : ℕ} (h : r₁ + m' < n)
    {x y : Fin n → ℝ} {l u : UnitTime → EReal} (hl : Continuous l) (hu : Continuous u)
    (hAcc : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l u))
    {a' b' : Fin (m' + 1) → ℝ} {l' u' : UnitTime → EReal}
    (hl' : Continuous l') (hu' : Continuous u')
    (hAcc' : 0 < independentUnitBridges a' b' (unitBridgeAvoidanceEvent l' u'))
    (hDomA : (fun j => x (subblockPick h j)) ≤ a')
    (hDomB : (fun j => y (subblockPick h j)) ≤ b')
    {G : Set (BridgeFamily n)} (hG : MeasurableSet G)
    (hGext : ∀ p z, replaceBridgeSubset (subblockPick h) p z ∈ G ↔ p ∈ G)
    (hDomWalls : ∀ p ∈ G, subblockLowerWall h l p ≤ l' ∧ subblockUpperWall h u p ≤ u')
    (i : Fin (m' + 1)) (g : UnitPath) :
    let P := normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)
    let Q' := normalizedRestriction (independentUnitBridges a' b') (unitBridgeAvoidanceEvent l' u')
    P (G ∩ {p | ∃ t : UnitTime, g t < p (subblockPick h i) t}) ≤ Q' (bridgeProfile false i g)ᶜ := by
  intro P Q'
  let E := unitBridgeAvoidanceEvent (n := n) l u
  have hE : MeasurableSet E := measurableSet_unitBridgeAvoidanceEvent hl hu
  haveI : IsProbabilityMeasure P := normalizedRestriction_isProbability _ hAcc
  let F : Set (BridgeFamily n) := {p | ∃ t : UnitTime, g t < p (subblockPick h i) t}
  have hF : MeasurableSet F := by
    have hEq : F = ⋃ t : UnitTime, {p : BridgeFamily n | g t < p (subblockPick h i) t} := by
      ext p; simp only [F, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    exact (isOpen_iUnion fun t => isOpen_lt continuous_const
      ((continuous_eval_const t).comp (continuous_apply (subblockPick h i)))).measurableSet
  let K := bridgeSubsetResamplingKernel (subblockPick h)
    (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE
  have hInv : K ∘ₘ P = P := bridgeSubsetResamplingKernel_invariant _ _ hE
  have hAE : ∀ᵐ p ∂P, p ∈ E ∧
      (fun j => p j unitTimeZero) = x ∧ (fun j => p j unitTimeOne) = y :=
    (ae_cond_mem hE).and (cond_absolutelyContinuous.ae_le (independentUnitBridges_endpoints_ae x y))
  have hBound : ∀ᵐ p ∂P, K p (G ∩ F) ≤ Q' (bridgeProfile false i g)ᶜ := by
    filter_upwards [hAE] with p hp
    let x_m := fun j => x (subblockPick h j)
    let y_m := fun j => y (subblockPick h j)
    let l_p := subblockLowerWall h l p
    let u_p := subblockUpperWall h u p
    have hl_p : Continuous l_p := continuous_subblockLowerWall h hl p
    have hu_p : Continuous u_p := continuous_subblockUpperWall h hu p
    have hPreE : replaceBridgeSubset (subblockPick h) p ⁻¹' E =
        unitBridgeAvoidanceEvent l_p u_p := Set.ext fun z => replaceSubblock_avoidance_iff h hp.1 z
    have hPosTwo : 0 < independentUnitBridges x_m y_m (unitBridgeAvoidanceEvent l_p u_p) := by
      let q : Block m' := fun j => p (subblockPick h j)
      have hQ : q ∈ unitBridgeAvoidanceEvent l_p u_p := by
        have hId : replaceBridgeSubset (subblockPick h) p q = p := by
          funext k
          by_cases hkLo : r₁ ≤ k.val
          · by_cases hkHi : k.val ≤ r₁ + m'
            · rw [replaceSubblock_at h p q hkLo hkHi]
              dsimp only [q]; congr 1; exact Fin.ext (by change r₁ + (k.val - r₁) = k.val; omega)
            · exact replaceSubblock_off h p q (Or.inr (by omega))
          · exact replaceSubblock_off h p q (Or.inl (by omega))
        exact (replaceSubblock_avoidance_iff h hp.1 q).mp (hId.symm ▸ hp.1)
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (isOpen_unitBridgeAvoidanceEvent hl_p hu_p) q hQ
      exact (independentUnitBridges_tube_pos x_m y_m q
        (fun j => congrFun hp.2.1 (subblockPick h j))
        (fun j => congrFun hp.2.2 (subblockPick h j)) hε).trans_le (measure_mono hBall)
    have hPosNE : (Measure.pi fun j => brownianUnitBridgeFromTo (x_m j) (y_m j))
        (replaceBridgeSubset (subblockPick h) p ⁻¹' E) ≠ 0 := hPreE.symm ▸ hPosTwo.ne'
    have hReplace : Measurable (replaceBridgeSubset (subblockPick h) p) :=
      (measurable_replaceBridgeSubset (subblockPick h)).comp (measurable_const.prodMk measurable_id)
    change bridgeSubsetResamplingKernel (subblockPick h)
      (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE p (G ∩ F) ≤ _
    have hK := bridgeSubsetResamplingKernel_apply (subblockPick h)
      (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE p hPosNE
    rw [hK, hPreE, Measure.map_apply hReplace (hG.inter hF)]
    by_cases hpG : p ∈ G
    · have hPreGF : replaceBridgeSubset (subblockPick h) p ⁻¹' (G ∩ F) = (bridgeProfile false i g)ᶜ := by
        ext z
        simp only [mem_preimage, mem_inter_iff, hGext p z, hpG, true_and, F, mem_setOf_eq,
          replaceBridgeSubset_at_pick, mem_compl_iff, bridgeProfile, Bool.false_eq_true,
          ↓reduceIte, not_forall, not_le]
      rw [hPreGF]
      obtain ⟨hLo, hUp⟩ := hDomWalls p hpG
      exact normalized_unitBridgeAvoidance_upperCrossing_compare hDomA hDomB hl_p hl' hu_p hu'
        hLo hUp hPosTwo hAcc' i g
    · have hPreGF : replaceBridgeSubset (subblockPick h) p ⁻¹' (G ∩ F) = ∅ := by
        ext z; simp only [mem_preimage, mem_inter_iff, hGext p z, hpG, false_and, mem_empty_iff_false]
      rw [hPreGF, measure_empty]; exact bot_le
  rw [← invariantKernel_event_integral P K hInv (hG.inter hF)]
  refine (lintegral_mono_ae hBound).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

set_option maxHeartbeats 1500000 in
/-- Sub-block resampling comparison for **lower crossing** under a two-walled avoiding bridge law:
on any exterior-invariant event `G` where the sub-block walls dominate deterministic `(l', u')`
from above (and endpoints dominate `(a', b')`), the lower-crossing probability on `G` is bounded
by `Q'`. -/
theorem twoWall_subblock_lowerCrossing_le {r₁ m' n : ℕ} (h : r₁ + m' < n)
    {x y : Fin n → ℝ} {l u : UnitTime → EReal} (hl : Continuous l) (hu : Continuous u)
    (hAcc : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l u))
    {a' b' : Fin (m' + 1) → ℝ} {l' u' : UnitTime → EReal}
    (hl' : Continuous l') (hu' : Continuous u')
    (hAcc' : 0 < independentUnitBridges a' b' (unitBridgeAvoidanceEvent l' u'))
    (hDomA : a' ≤ (fun j => x (subblockPick h j)))
    (hDomB : b' ≤ (fun j => y (subblockPick h j)))
    {G : Set (BridgeFamily n)} (hG : MeasurableSet G)
    (hGext : ∀ p z, replaceBridgeSubset (subblockPick h) p z ∈ G ↔ p ∈ G)
    (hDomWalls : ∀ p ∈ G, l' ≤ subblockLowerWall h l p ∧ u' ≤ subblockUpperWall h u p)
    (i : Fin (m' + 1)) (g : UnitPath) :
    let P := normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)
    let Q' := normalizedRestriction (independentUnitBridges a' b') (unitBridgeAvoidanceEvent l' u')
    P (G ∩ {p | ∃ t : UnitTime, p (subblockPick h i) t < g t}) ≤ Q' (bridgeProfile true i g)ᶜ := by
  intro P Q'
  let E := unitBridgeAvoidanceEvent (n := n) l u
  have hE : MeasurableSet E := measurableSet_unitBridgeAvoidanceEvent hl hu
  haveI : IsProbabilityMeasure P := normalizedRestriction_isProbability _ hAcc
  haveI : IsProbabilityMeasure Q' := normalizedRestriction_isProbability _ hAcc'
  let F : Set (BridgeFamily n) := {p | ∃ t : UnitTime, p (subblockPick h i) t < g t}
  have hF : MeasurableSet F := by
    have hEq : F = ⋃ t : UnitTime, {p : BridgeFamily n | p (subblockPick h i) t < g t} := by
      ext p; simp only [F, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    exact (isOpen_iUnion fun t => isOpen_lt
      ((continuous_eval_const t).comp (continuous_apply (subblockPick h i))) continuous_const).measurableSet
  let K := bridgeSubsetResamplingKernel (subblockPick h)
    (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE
  have hInv : K ∘ₘ P = P := bridgeSubsetResamplingKernel_invariant _ _ hE
  have hAE : ∀ᵐ p ∂P, p ∈ E ∧
      (fun j => p j unitTimeZero) = x ∧ (fun j => p j unitTimeOne) = y :=
    (ae_cond_mem hE).and (cond_absolutelyContinuous.ae_le (independentUnitBridges_endpoints_ae x y))
  have hBound : ∀ᵐ p ∂P, K p (G ∩ F) ≤ Q' (bridgeProfile true i g)ᶜ := by
    filter_upwards [hAE] with p hp
    let x_m := fun j => x (subblockPick h j)
    let y_m := fun j => y (subblockPick h j)
    let l_p := subblockLowerWall h l p
    let u_p := subblockUpperWall h u p
    have hl_p : Continuous l_p := continuous_subblockLowerWall h hl p
    have hu_p : Continuous u_p := continuous_subblockUpperWall h hu p
    have hPreE : replaceBridgeSubset (subblockPick h) p ⁻¹' E =
        unitBridgeAvoidanceEvent l_p u_p := Set.ext fun z => replaceSubblock_avoidance_iff h hp.1 z
    have hPosTwo : 0 < independentUnitBridges x_m y_m (unitBridgeAvoidanceEvent l_p u_p) := by
      let q : Block m' := fun j => p (subblockPick h j)
      have hQ : q ∈ unitBridgeAvoidanceEvent l_p u_p := by
        have hId : replaceBridgeSubset (subblockPick h) p q = p := by
          funext k
          by_cases hkLo : r₁ ≤ k.val
          · by_cases hkHi : k.val ≤ r₁ + m'
            · rw [replaceSubblock_at h p q hkLo hkHi]
              dsimp only [q]; congr 1; exact Fin.ext (by change r₁ + (k.val - r₁) = k.val; omega)
            · exact replaceSubblock_off h p q (Or.inr (by omega))
          · exact replaceSubblock_off h p q (Or.inl (by omega))
        exact (replaceSubblock_avoidance_iff h hp.1 q).mp (hId.symm ▸ hp.1)
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (isOpen_unitBridgeAvoidanceEvent hl_p hu_p) q hQ
      exact (independentUnitBridges_tube_pos x_m y_m q
        (fun j => congrFun hp.2.1 (subblockPick h j))
        (fun j => congrFun hp.2.2 (subblockPick h j)) hε).trans_le (measure_mono hBall)
    have hPosNE : (Measure.pi fun j => brownianUnitBridgeFromTo (x_m j) (y_m j))
        (replaceBridgeSubset (subblockPick h) p ⁻¹' E) ≠ 0 := hPreE.symm ▸ hPosTwo.ne'
    have hReplace : Measurable (replaceBridgeSubset (subblockPick h) p) :=
      (measurable_replaceBridgeSubset (subblockPick h)).comp (measurable_const.prodMk measurable_id)
    change bridgeSubsetResamplingKernel (subblockPick h)
      (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE p (G ∩ F) ≤ _
    have hK := bridgeSubsetResamplingKernel_apply (subblockPick h)
      (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE p hPosNE
    rw [hK, hPreE, Measure.map_apply hReplace (hG.inter hF)]
    by_cases hpG : p ∈ G
    · have hPreGF : replaceBridgeSubset (subblockPick h) p ⁻¹' (G ∩ F) = (bridgeProfile true i g)ᶜ := by
        ext z
        simp only [mem_preimage, mem_inter_iff, hGext p z, hpG, true_and, F, mem_setOf_eq,
          replaceBridgeSubset_at_pick, mem_compl_iff, bridgeProfile, ↓reduceIte, not_forall, not_le]
      rw [hPreGF]
      obtain ⟨hLo, hUp⟩ := hDomWalls p hpG
      have hProf := (normalized_unitBridgeAvoidance_profile_compare hDomA hDomB hl' hl_p hu' hu_p
        hLo hUp hAcc' hPosTwo i g).1
      let μ_p := normalizedRestriction (independentUnitBridges x_m y_m) (unitBridgeAvoidanceEvent l_p u_p)
      haveI : IsProbabilityMeasure μ_p := normalizedRestriction_isProbability _ hPosTwo
      change μ_p (bridgeProfile true i g)ᶜ ≤ Q' (bridgeProfile true i g)ᶜ
      rw [measure_compl (measurableSet_bridgeProfile true i g) (measure_ne_top _ _),
        measure_compl (measurableSet_bridgeProfile true i g) (measure_ne_top _ _),
        measure_univ, measure_univ]
      exact tsub_le_tsub_left hProf 1
    · have hPreGF : replaceBridgeSubset (subblockPick h) p ⁻¹' (G ∩ F) = ∅ := by
        ext z; simp only [mem_preimage, mem_inter_iff, hGext p z, hpG, false_and, mem_empty_iff_false]
      rw [hPreGF, measure_empty]; exact bot_le
  rw [← invariantKernel_event_integral P K hInv (hG.inter hF)]
  refine (lintegral_mono_ae hBound).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

set_option maxHeartbeats 7500000 in
/-- Direct comparison of a diffusion-one two-walled avoiding bridge sub-block against a sub-block
of `dysonProcessBridgeLaw` on `[s₁, s₂]` (with spatial scale `c = √(s₂ - s₁)`), requiring NO
positivity proof for an intermediate deterministic avoiding bridge. -/
theorem twoWall_subblock_upperCrossing_le_of_dyson {r₁ j₁ m' n n_d : ℕ}
    (h : r₁ + m' < n) (h_d : j₁ + m' < n_d)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h₁₂ : s₁ < s₂) (x₀ : closedChamber n_d)
    {x y : Fin n → ℝ} {l u : UnitTime → EReal} (hl : Continuous l) (hu : Continuous u)
    (hAcc : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent l u))
    {G : Set (BridgeFamily n)} (hG : MeasurableSet G)
    (hGext : ∀ p z, replaceBridgeSubset (subblockPick h) p z ∈ G ↔ p ∈ G)
    {H_d : Set (BridgeFamily n_d)} (hHd : MeasurableSet H_d)
    (hHalf : ENNReal.ofReal (1 / 2 : ℝ) ≤ (dysonProcessBridgeLaw hs₁ h₁₂ x₀ : Measure (BridgeFamily n_d)) H_d)
    (hDom : ∀ p ∈ G, ∀ q ∈ H_d,
      let c := Real.sqrt (s₂ - s₁)
      (∀ k : Fin (m' + 1), c * x (subblockPick h k) ≤ q (subblockPick h_d k) unitTimeZero) ∧
      (∀ k : Fin (m' + 1), c * y (subblockPick h k) ≤ q (subblockPick h_d k) unitTimeOne) ∧
      scaleERealWall c (subblockLowerWall h l p) ≤ subblockLowerWall h_d (fun _ => ⊥) q ∧
      scaleERealWall c (subblockUpperWall h u p) ≤ subblockUpperWall h_d (fun _ => ⊤) q)
    (i : Fin (m' + 1)) (g : UnitPath) :
    let c := Real.sqrt (s₂ - s₁)
    let P := normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)
    let D := (dysonProcessBridgeLaw hs₁ h₁₂ x₀ : Measure (BridgeFamily n_d))
    P (G ∩ {p | ∃ t : UnitTime, c⁻¹ * g t < p (subblockPick h i) t}) ≤
      2 * D {q | ∃ t : UnitTime, g t < q (subblockPick h_d i) t} := by
  intro c P D
  have hΔ : 0 < s₂ - s₁ := sub_pos.mpr h₁₂
  have hc : 0 < c := Real.sqrt_pos.mpr hΔ
  let E := unitBridgeAvoidanceEvent (n := n) l u
  have hE : MeasurableSet E := measurableSet_unitBridgeAvoidanceEvent hl hu
  haveI : IsProbabilityMeasure P := normalizedRestriction_isProbability _ hAcc
  let g_sc : UnitPath := c⁻¹ • g
  let F_P : Set (BridgeFamily n) := {p | ∃ t : UnitTime, c⁻¹ * g t < p (subblockPick h i) t}
  let F_D : Set (BridgeFamily n_d) := {q | ∃ t : UnitTime, g t < q (subblockPick h_d i) t}
  have hFP : MeasurableSet F_P := by
    have hEq : F_P = ⋃ t : UnitTime, {p : BridgeFamily n | c⁻¹ * g t < p (subblockPick h i) t} := by
      ext p; simp only [F_P, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    exact (isOpen_iUnion fun t => isOpen_lt continuous_const
      ((continuous_eval_const t).comp (continuous_apply (subblockPick h i)))).measurableSet
  have hFD : MeasurableSet F_D := by
    have hEq : F_D = ⋃ t : UnitTime, {q : BridgeFamily n_d | g t < q (subblockPick h_d i) t} := by
      ext q; simp only [F_D, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    exact (isOpen_iUnion fun t => isOpen_lt continuous_const
      ((continuous_eval_const t).comp (continuous_apply (subblockPick h_d i)))).measurableSet
  let K_P := bridgeSubsetResamplingKernel (subblockPick h)
    (fun k => brownianUnitBridgeFromTo (x k) (y k)) hE
  have hInvP : K_P ∘ₘ P = P := bridgeSubsetResamplingKernel_invariant _ _ hE
  have hAEP : ∀ᵐ p ∂P, p ∈ E ∧
      (fun k => p k unitTimeZero) = x ∧ (fun k => p k unitTimeOne) = y :=
    (ae_cond_mem hE).and (cond_absolutelyContinuous.ae_le (independentUnitBridges_endpoints_ae x y))
  have hPreFD : scaleBridgeFamily c ⁻¹' F_D = {q : BridgeFamily n_d | ∃ t : UnitTime, g_sc t < q (subblockPick h_d i) t} := by
    ext q
    simp only [mem_preimage, F_D, mem_setOf_eq, scaleBridgeFamily, ContinuousMap.smul_apply,
      smul_eq_mul, g_sc]
    constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩
    · simpa only [inv_mul_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left ht (inv_pos.mpr hc)
    · simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left ht hc
  let E_free := unitBridgeAvoidanceEvent (n := n_d) (fun _ => ⊥) (fun _ => ⊤)
  have hEfree : MeasurableSet E_free := measurableSet_unitBridgeAvoidanceEvent continuous_const continuous_const
  have hBoundP : ∀ᵐ p ∂P, K_P p (G ∩ F_P) ≤ 2 * D F_D := by
    filter_upwards [hAEP] with p hp
    let x_m := fun k => x (subblockPick h k)
    let y_m := fun k => y (subblockPick h k)
    let l_p := subblockLowerWall h l p
    let u_p := subblockUpperWall h u p
    have hl_p : Continuous l_p := continuous_subblockLowerWall h hl p
    have hu_p : Continuous u_p := continuous_subblockUpperWall h hu p
    have hPreE : replaceBridgeSubset (subblockPick h) p ⁻¹' E = unitBridgeAvoidanceEvent l_p u_p :=
      Set.ext fun z => replaceSubblock_avoidance_iff h hp.1 z
    have hPosTwo : 0 < independentUnitBridges x_m y_m (unitBridgeAvoidanceEvent l_p u_p) := by
      let q : Block m' := fun k => p (subblockPick h k)
      have hQ : q ∈ unitBridgeAvoidanceEvent l_p u_p := by
        have hId : replaceBridgeSubset (subblockPick h) p q = p := by
          funext k
          by_cases hkLo : r₁ ≤ k.val
          · by_cases hkHi : k.val ≤ r₁ + m'
            · rw [replaceSubblock_at h p q hkLo hkHi]
              dsimp only [q]; congr 1; exact Fin.ext (by change r₁ + (k.val - r₁) = k.val; omega)
            · exact replaceSubblock_off h p q (Or.inr (by omega))
          · exact replaceSubblock_off h p q (Or.inl (by omega))
        exact (replaceSubblock_avoidance_iff h hp.1 q).mp (hId.symm ▸ hp.1)
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (isOpen_unitBridgeAvoidanceEvent hl_p hu_p) q hQ
      exact (independentUnitBridges_tube_pos x_m y_m q
        (fun k => congrFun hp.2.1 (subblockPick h k))
        (fun k => congrFun hp.2.2 (subblockPick h k)) hε).trans_le (measure_mono hBall)
    have hPosNE : (Measure.pi fun k => brownianUnitBridgeFromTo (x_m k) (y_m k))
        (replaceBridgeSubset (subblockPick h) p ⁻¹' E) ≠ 0 := hPreE.symm ▸ hPosTwo.ne'
    have hReplaceP : Measurable (replaceBridgeSubset (subblockPick h) p) :=
      (measurable_replaceBridgeSubset (subblockPick h)).comp (measurable_const.prodMk measurable_id)
    change bridgeSubsetResamplingKernel (subblockPick h)
      (fun k => brownianUnitBridgeFromTo (x k) (y k)) hE p (G ∩ F_P) ≤ 2 * D F_D
    have hK := bridgeSubsetResamplingKernel_apply (subblockPick h)
      (fun j => brownianUnitBridgeFromTo (x j) (y j)) hE p hPosNE
    rw [hK, hPreE, Measure.map_apply hReplaceP (hG.inter hFP)]
    by_cases hpG : p ∈ G
    · have hPreGF : replaceBridgeSubset (subblockPick h) p ⁻¹' (G ∩ F_P) = (bridgeProfile false i g_sc)ᶜ := by
        ext z
        simp only [mem_preimage, mem_inter_iff, hGext p z, hpG, true_and, F_P, mem_setOf_eq,
          replaceBridgeSubset_at_pick, mem_compl_iff, bridgeProfile, Bool.false_eq_true,
          ↓reduceIte, not_forall, not_le, g_sc, ContinuousMap.smul_apply, smul_eq_mul]
      rw [hPreGF]
      let α : ℝ≥0∞ := normalizedRestriction (independentUnitBridges x_m y_m)
        (unitBridgeAvoidanceEvent l_p u_p) (bridgeProfile false i g_sc)ᶜ
      -- Compare `α` directly against the conditional sub-block law of EVERY `q ∈ H_d`!
      have hMixLe : α * D H_d ≤ D F_D := by
        rw [dysonProcessBridgeLaw_apply hs₁ h₁₂ x₀ hHd, dysonProcessBridgeLaw_apply hs₁ h₁₂ x₀ hFD,
          ← lintegral_const_mul' α _ (by
            haveI : IsProbabilityMeasure (normalizedRestriction (independentUnitBridges x_m y_m)
              (unitBridgeAvoidanceEvent l_p u_p)) := normalizedRestriction_isProbability _ hPosTwo
            exact measure_ne_top _ _)]
        refine lintegral_mono_ae ?_
        filter_upwards [dysonTwoTimeMeasure_ae_strict hs₁ h₁₂ x₀] with xy hxy
        let a_d := fun k : Fin n_d => c⁻¹ * xy.1 k.rev
        let b_d := fun k : Fin n_d => c⁻¹ * xy.2 k.rev
        have haA : StrictAnti a_d := fun _ _ hlt =>
          mul_lt_mul_of_pos_left (hxy.1 (Fin.rev_lt_rev.mpr hlt)) (inv_pos.mpr hc)
        have hbA : StrictAnti b_d := fun _ _ hlt =>
          mul_lt_mul_of_pos_left (hxy.2 (Fin.rev_lt_rev.mpr hlt)) (inv_pos.mpr hc)
        let μ_d := freeOrderedBridgeMeasure a_d b_d
        have hμEq : μ_d = normalizedRestriction (independentUnitBridges a_d b_d) E_free :=
          freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance a_d b_d
        let K_d := bridgeSubsetResamplingKernel (subblockPick h_d)
          (fun k => brownianUnitBridgeFromTo (a_d k) (b_d k)) hEfree
        have hInvD : K_d ∘ₘ μ_d = μ_d := by
          rw [hμEq]; exact bridgeSubsetResamplingKernel_invariant _ _ hEfree
        have hAED : ∀ᵐ q ∂μ_d, q ∈ E_free ∧
            (fun k => q k unitTimeZero) = a_d ∧ (fun k => q k unitTimeOne) = b_d := by
          rw [hμEq]
          exact (ae_cond_mem hEfree).and
            (cond_absolutelyContinuous.ae_le (independentUnitBridges_endpoints_ae a_d b_d))
        have hPtwise : ∀ᵐ q ∂μ_d, (scaleBridgeFamily c ⁻¹' H_d).indicator (fun _ => α) q ≤
            K_d q (scaleBridgeFamily c ⁻¹' F_D) := by
          filter_upwards [hAED] with q hq
          by_cases hqH : scaleBridgeFamily c q ∈ H_d
          · rw [indicator_of_mem (show q ∈ scaleBridgeFamily c ⁻¹' H_d from hqH)]
            obtain ⟨hA0, hB0, hL0, hU0⟩ := hDom p hpG (scaleBridgeFamily c q) hqH
            let a_dm := fun k => a_d (subblockPick h_d k)
            let b_dm := fun k => b_d (subblockPick h_d k)
            let l_q := subblockLowerWall h_d (fun _ => ⊥) q
            let u_q := subblockUpperWall h_d (fun _ => ⊤) q
            have hl_q : Continuous l_q := continuous_subblockLowerWall h_d continuous_const q
            have hu_q : Continuous u_q := continuous_subblockUpperWall h_d continuous_const q
            have hPreEd : replaceBridgeSubset (subblockPick h_d) q ⁻¹' E_free =
                unitBridgeAvoidanceEvent l_q u_q :=
              Set.ext fun z => replaceSubblock_avoidance_iff h_d hq.1 z
            have hPosD : 0 < independentUnitBridges a_dm b_dm (unitBridgeAvoidanceEvent l_q u_q) := by
              let r : Block m' := fun k => q (subblockPick h_d k)
              have hR : r ∈ unitBridgeAvoidanceEvent l_q u_q := by
                have hId : replaceBridgeSubset (subblockPick h_d) q r = q := by
                  funext k
                  by_cases hkLo : j₁ ≤ k.val
                  · by_cases hkHi : k.val ≤ j₁ + m'
                    · rw [replaceSubblock_at h_d q r hkLo hkHi]
                      dsimp only [r]; congr 1; exact Fin.ext (by change j₁ + (k.val - j₁) = k.val; omega)
                    · exact replaceSubblock_off h_d q r (Or.inr (by omega))
                  · exact replaceSubblock_off h_d q r (Or.inl (by omega))
                exact (replaceSubblock_avoidance_iff h_d hq.1 r).mp (hId.symm ▸ hq.1)
              obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (isOpen_unitBridgeAvoidanceEvent hl_q hu_q) r hR
              exact (independentUnitBridges_tube_pos a_dm b_dm r
                (fun k => congrFun hq.2.1 (subblockPick h_d k))
                (fun k => congrFun hq.2.2 (subblockPick h_d k)) hε).trans_le (measure_mono hBall)
            have hPosNED : (Measure.pi fun k => brownianUnitBridgeFromTo (a_dm k) (b_dm k))
                (replaceBridgeSubset (subblockPick h_d) q ⁻¹' E_free) ≠ 0 := hPreEd.symm ▸ hPosD.ne'
            have hReplaceD : Measurable (replaceBridgeSubset (subblockPick h_d) q) :=
              (measurable_replaceBridgeSubset (subblockPick h_d)).comp
                (measurable_const.prodMk measurable_id)
            change α ≤ bridgeSubsetResamplingKernel (subblockPick h_d)
              (fun k => brownianUnitBridgeFromTo (a_d k) (b_d k)) hEfree q
              (scaleBridgeFamily c ⁻¹' F_D)
            have hK := bridgeSubsetResamplingKernel_apply (subblockPick h_d)
              (fun k => brownianUnitBridgeFromTo (a_d k) (b_d k)) hEfree q hPosNED
            rw [hK, hPreEd, Measure.map_apply hReplaceD
              ((continuous_scaleBridgeFamily c).measurable hFD), hPreFD]
            have hPreF2 : replaceBridgeSubset (subblockPick h_d) q ⁻¹'
                {r : BridgeFamily n_d | ∃ t : UnitTime, g_sc t < r (subblockPick h_d i) t} =
                (bridgeProfile false i g_sc)ᶜ := by
              ext z
              simp only [mem_preimage, mem_setOf_eq, replaceBridgeSubset_at_pick, mem_compl_iff,
                bridgeProfile, Bool.false_eq_true, ↓reduceIte, not_forall, not_le]
            rw [hPreF2]
            have hDomA' : x_m ≤ a_dm := fun k => by
              have h1 := hA0 k
              simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul] at h1
              rw [congrFun hq.2.1 (subblockPick h_d k)] at h1
              exact le_of_mul_le_mul_left h1 hc
            have hDomB' : y_m ≤ b_dm := fun k => by
              have h1 := hB0 k
              simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul] at h1
              rw [congrFun hq.2.2 (subblockPick h_d k)] at h1
              exact le_of_mul_le_mul_left h1 hc
            have hSubL : subblockLowerWall h_d (fun _ => ⊥) (scaleBridgeFamily c q) = scaleERealWall c l_q := by
              funext t; dsimp only [l_q]; unfold subblockLowerWall scaleERealWall
              split_ifs
              · simp [scaleBridgeFamily, EReal.coe_mul]
              · exact (EReal.coe_mul_bot_of_pos hc).symm
            have hSubU : subblockUpperWall h_d (fun _ => ⊤) (scaleBridgeFamily c q) = scaleERealWall c u_q := by
              funext t; dsimp only [u_q]; unfold subblockUpperWall scaleERealWall
              split_ifs
              · simp [scaleBridgeFamily, EReal.coe_mul]
              · exact (EReal.coe_mul_top_of_pos hc).symm
            have hDomL' : l_p ≤ l_q := by
              rw [← scaleERealWall_inv_mul hc l_p, ← scaleERealWall_inv_mul hc l_q]
              exact scaleERealWall_mono (inv_pos.mpr hc) (hSubL ▸ hL0)
            have hDomU' : u_p ≤ u_q := by
              rw [← scaleERealWall_inv_mul hc u_p, ← scaleERealWall_inv_mul hc u_q]
              exact scaleERealWall_mono (inv_pos.mpr hc) (hSubU ▸ hU0)
            exact normalized_unitBridgeAvoidance_upperCrossing_compare hDomA' hDomB'
              hl_p hl_q hu_p hu_q hDomL' hDomU' hPosTwo hPosD i g_sc
          · rw [indicator_of_notMem (show q ∉ scaleBridgeFamily c ⁻¹' H_d from hqH)]
            exact bot_le
        calc α * μ_d (scaleBridgeFamily c ⁻¹' H_d)
            = ∫⁻ q, (scaleBridgeFamily c ⁻¹' H_d).indicator (fun _ => α) q ∂μ_d := by
              rw [lintegral_indicator ((continuous_scaleBridgeFamily c).measurable hHd),
                lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ∫⁻ q, K_d q (scaleBridgeFamily c ⁻¹' F_D) ∂μ_d := lintegral_mono_ae hPtwise
          _ = μ_d (scaleBridgeFamily c ⁻¹' F_D) :=
              invariantKernel_event_integral μ_d K_d hInvD ((continuous_scaleBridgeFamily c).measurable hFD)
      -- Since `1/2 ≤ D H_d`, multiply `α * (1/2) ≤ D F_D` by `2`!
      have hHalf' : (2 : ℝ≥0∞)⁻¹ ≤ D H_d := by
        simpa only [show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]] using hHalf
      have h1 : α * (2 : ℝ≥0∞)⁻¹ ≤ D F_D := (mul_le_mul_right hHalf' α).trans hMixLe
      calc α = 2 * (α * (2 : ℝ≥0∞)⁻¹) := by
            rw [mul_left_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
        _ ≤ 2 * D F_D := mul_le_mul_right h1 2
    · have hPreGF : replaceBridgeSubset (subblockPick h) p ⁻¹' (G ∩ F_P) = ∅ := by
        ext z; simp only [mem_preimage, mem_inter_iff, hGext p z, hpG, false_and, mem_empty_iff_false]
      rw [hPreGF, measure_empty]; exact bot_le
  rw [← invariantKernel_event_integral P K_P hInvP (hG.inter hFP)]
  refine (lintegral_mono_ae hBoundP).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- Master space-time tile comparison theorem: for any two-walled avoiding bridge on `[0, 1]`,
any time slice `[a, b]` with `b - a = s₂ - s₁`, and any sub-block `{r₁, ..., r₁ + m'}`, on the
event `G_tile` where the tile's left/right endpoints and top/bottom walls are dominated by
deterministic `(a_dom, b_dom, l_dom, u_dom)` which in turn lie below a sub-block of
`dysonProcessBridgeLaw` on an event `H_d` of probability `≥ 1/2`, the upper crossing probability
on `[a, b]` is bounded by `2` times the DBM upper crossing probability. -/
theorem twoWall_tile_upperCrossing_le_of_dyson {r₁ j₁ m' n n_d : ℕ}
    (h : r₁ + m' < n) (h_d : j₁ + m' < n_d)
    {a b : UnitTime} (hab : a < b)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h₁₂ : s₁ < s₂) (hWidth : (b : ℝ) - (a : ℝ) = s₂ - s₁)
    (x₀ : closedChamber n_d)
    {x y : Fin n → ℝ} {l u : UnitTime → EReal} (hl : Continuous l) (hu : Continuous u)
    (a_dom b_dom : Fin (m' + 1) → ℝ) (l_dom u_dom : UnitTime → EReal)
    {H_d : Set (BridgeFamily n_d)} (hHd : MeasurableSet H_d)
    (hHalf : ENNReal.ofReal (1 / 2 : ℝ) ≤ (dysonProcessBridgeLaw hs₁ h₁₂ x₀ : Measure (BridgeFamily n_d)) H_d)
    (hDomD : ∀ q ∈ H_d,
      (∀ k : Fin (m' + 1), a_dom k ≤ q (subblockPick h_d k) unitTimeZero) ∧
      (∀ k : Fin (m' + 1), b_dom k ≤ q (subblockPick h_d k) unitTimeOne) ∧
      l_dom ≤ subblockLowerWall h_d (fun _ => ⊥) q ∧
      u_dom ≤ subblockUpperWall h_d (fun _ => ⊤) q)
    (i : Fin (m' + 1)) (g : UnitPath) :
    let P := normalizedRestriction (independentUnitBridges x y) (unitBridgeAvoidanceEvent l u)
    let D := (dysonProcessBridgeLaw hs₁ h₁₂ x₀ : Measure (BridgeFamily n_d))
    let G_tile : Set (BridgeFamily n) :=
      {p | (∀ k : Fin (m' + 1), p (subblockPick h k) a ≤ a_dom k) ∧
           (∀ k : Fin (m' + 1), p (subblockPick h k) b ≤ b_dom k) ∧
           subblockLowerWall h (bridgeCutWall a b hab.le l) (bridgeFamilyInterior a b hab.le p) ≤ l_dom ∧
           subblockUpperWall h (bridgeCutWall a b hab.le u) (bridgeFamilyInterior a b hab.le p) ≤ u_dom}
    P (G_tile ∩ {p | ∃ s : UnitTime, g s < p (subblockPick h i) (bridgeCutTime a b hab.le s)}) ≤
      2 * D {q | ∃ s : UnitTime, g s < q (subblockPick h_d i) s} := by
  intro P D G_tile
  let d := (b : ℝ) - (a : ℝ)
  have hd : 0 < d := sub_pos.mpr hab
  let c := Real.sqrt d
  have hc : 0 < c := Real.sqrt_pos.mpr hd
  have hcEq : c = Real.sqrt (s₂ - s₁) := congrArg Real.sqrt hWidth
  let l_cut := bridgeCutWall a b hab.le l
  let u_cut := bridgeCutWall a b hab.le u
  have hl_cut : Continuous l_cut := continuous_bridgeCutWall hab.le hl
  have hu_cut : Continuous u_cut := continuous_bridgeCutWall hab.le hu
  let G_ext : Set (ExteriorBridgeFamily n) :=
    {o | (∀ k : Fin (m' + 1), exteriorLeftEndpoint o (subblockPick h k) ≤ a_dom k) ∧
         (∀ k : Fin (m' + 1), exteriorRightEndpoint o (subblockPick h k) ≤ b_dom k)}
  let G_int : Set (BridgeFamily n) :=
    {p | subblockLowerWall h l_cut p ≤ l_dom ∧ subblockUpperWall h u_cut p ≤ u_dom}
  let F_int : Set (BridgeFamily n) := {p | ∃ s : UnitTime, g s < p (subblockPick h i) s}
  have hGextM : MeasurableSet G_ext := by
    have hEq : G_ext =
        (⋂ k : Fin (m' + 1), {o : ExteriorBridgeFamily n | exteriorLeftEndpoint o (subblockPick h k) ≤ a_dom k}) ∩
        (⋂ k : Fin (m' + 1), {o : ExteriorBridgeFamily n | exteriorRightEndpoint o (subblockPick h k) ≤ b_dom k}) := by
      ext o; simp [G_ext]
    rw [hEq]
    exact (MeasurableSet.iInter fun k => (isClosed_le ((continuous_eval_const unitTimeOne).comp
      (continuous_fst.comp (continuous_apply (A := fun _ : Fin n => UnitPath × UnitPath) (subblockPick h k))))
      continuous_const).measurableSet).inter
      (MeasurableSet.iInter fun k => (isClosed_le ((continuous_eval_const unitTimeZero).comp
      (continuous_snd.comp (continuous_apply (A := fun _ : Fin n => UnitPath × UnitPath) (subblockPick h k))))
      continuous_const).measurableSet)
  have hGintL : MeasurableSet {p : BridgeFamily n | subblockLowerWall h l_cut p ≤ l_dom} := by
    unfold subblockLowerWall
    split_ifs with hLt
    · have hEq : {p : BridgeFamily n | (fun t => (p ⟨r₁ + m' + 1, hLt⟩ t : EReal)) ≤ l_dom} =
          ⋂ t : UnitTime, {p : BridgeFamily n | (p ⟨r₁ + m' + 1, hLt⟩ t : EReal) ≤ l_dom t} := by
        ext p; simp only [mem_setOf_eq, mem_iInter]; rfl
      rw [hEq]
      exact (isClosed_iInter fun t => isClosed_le
        (continuous_coe_real_ereal.comp ((continuous_eval_const t).comp
          (continuous_apply (A := fun _ : Fin n => UnitPath) ⟨r₁ + m' + 1, hLt⟩))) continuous_const).measurableSet
    · exact MeasurableSet.const _
  have hGintU : MeasurableSet {p : BridgeFamily n | subblockUpperWall h u_cut p ≤ u_dom} := by
    unfold subblockUpperWall
    split_ifs with hr
    · have hEq : {p : BridgeFamily n | (fun t => (p ⟨r₁ - 1, by omega⟩ t : EReal)) ≤ u_dom} =
          ⋂ t : UnitTime, {p : BridgeFamily n | (p ⟨r₁ - 1, by omega⟩ t : EReal) ≤ u_dom t} := by
        ext p; simp only [mem_setOf_eq, mem_iInter]; rfl
      rw [hEq]
      exact (isClosed_iInter fun t => isClosed_le
        (continuous_coe_real_ereal.comp ((continuous_eval_const t).comp
          (continuous_apply (A := fun _ : Fin n => UnitPath) ⟨r₁ - 1, by omega⟩))) continuous_const).measurableSet
    · exact MeasurableSet.const _
  have hGintM : MeasurableSet G_int := hGintL.inter hGintU
  have hFintM : MeasurableSet F_int := by
    have hEq : F_int = ⋃ s : UnitTime, {p : BridgeFamily n | g s < p (subblockPick h i) s} := by
      ext p; simp only [F_int, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    exact (isOpen_iUnion fun s => isOpen_lt continuous_const
      ((continuous_eval_const s).comp (continuous_apply (subblockPick h i)))).measurableSet
  let G_pair : Set (ExteriorBridgeFamily n × BridgeFamily n) := G_ext ×ˢ (G_int ∩ F_int)
  have hEqPair : G_tile ∩ {p | ∃ s : UnitTime, g s < p (subblockPick h i) (bridgeCutTime a b hab.le s)} =
      {p | (bridgeFamilyExterior a b p, bridgeFamilyInterior a b hab.le p) ∈ G_pair} := by
    ext p
    have hL_eq (k : Fin n) : exteriorLeftEndpoint (bridgeFamilyExterior a b p) k = p k a := by
      exact congrArg (p k) (bridgeCutTime_one unitTimeZero a (show unitTimeZero ≤ a from a.property.1))
    have hR_eq (k : Fin n) : exteriorRightEndpoint (bridgeFamilyExterior a b p) k = p k b := by
      exact congrArg (p k) (bridgeCutTime_zero b unitTimeOne (show b ≤ unitTimeOne from b.property.2))
    simp only [G_tile, G_pair, G_ext, G_int, F_int, mem_inter_iff, mem_setOf_eq, mem_prod,
      hL_eq, hR_eq, bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply]
    tauto
  rw [hEqPair]
  refine avoidingUnitBridge_twoWall_cut_event_le_of_ae x y hab hl hu (hGextM.prod (hGintM.inter hFintM))
    (Eventually.of_forall fun o _ hPosSeg => ?_)
  by_cases ho : o ∈ G_ext
  · have hSec : {p | (o, p) ∈ G_pair} = G_int ∩ F_int := by
      ext p; simp only [G_pair, mem_setOf_eq, mem_prod, ho, true_and]
    rw [hSec, twoWallAvoidingSegmentBridge_map_scale hd o hl_cut hu_cut,
      Measure.map_apply (continuous_scaleBridgeFamily c).measurable (hGintM.inter hFintM)]
    let x_o := segmentEndpointNormalizer c o
    let y_o := segmentRightEndpointNormalizer c o
    let l_o := scaleERealWall c⁻¹ l_cut
    let u_o := scaleERealWall c⁻¹ u_cut
    have hl_o : Continuous l_o := continuous_scaleERealWall (inv_pos.mpr hc) hl_cut
    have hu_o : Continuous u_o := continuous_scaleERealWall (inv_pos.mpr hc) hu_cut
    have hAccO : 0 < independentUnitBridges x_o y_o (unitBridgeAvoidanceEvent l_o u_o) := by
      have hPre : scaleBridgeFamily c ⁻¹' unitBridgeAvoidanceEvent (n := n) l_cut u_cut =
          unitBridgeAvoidanceEvent l_o u_o := by
        ext p
        simp only [mem_preimage, unitBridgeAvoidanceEvent, mem_setOf_eq, scaleBridgeFamily,
          ContinuousMap.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ hc, l_o, u_o,
          scaleERealWall_lt_coe hc, coe_lt_scaleERealWall hc]
      rw [← hPre, ← Measure.map_apply (continuous_scaleBridgeFamily c).measurable
        (measurableSet_unitBridgeAvoidanceEvent hl_cut hu_cut),
        ← segmentIndependentBridgeMeasure_map_scale hd o]
      exact hPosSeg
    let G_sc : Set (BridgeFamily n) := scaleBridgeFamily c ⁻¹' G_int
    have hGscM : MeasurableSet G_sc := (continuous_scaleBridgeFamily c).measurable hGintM
    have hGscExt : ∀ p z, replaceBridgeSubset (subblockPick h) p z ∈ G_sc ↔ p ∈ G_sc := by
      intro p z
      have hSubL_eq : subblockLowerWall h l_cut (scaleBridgeFamily c (replaceBridgeSubset (subblockPick h) p z)) =
          subblockLowerWall h l_cut (scaleBridgeFamily c p) := by
        funext t; unfold subblockLowerWall
        split_ifs with hLt
        · simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul,
            replaceSubblock_off h p z (i := ⟨r₁ + m' + 1, hLt⟩) (Or.inr (by change r₁ + m' < r₁ + m' + 1; omega))]
        · rfl
      have hSubU_eq : subblockUpperWall h u_cut (scaleBridgeFamily c (replaceBridgeSubset (subblockPick h) p z)) =
          subblockUpperWall h u_cut (scaleBridgeFamily c p) := by
        funext t; unfold subblockUpperWall
        split_ifs with hr
        · simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul,
            replaceSubblock_off h p z (i := ⟨r₁ - 1, by omega⟩) (Or.inl (by change r₁ - 1 < r₁; omega))]
        · rfl
      simp only [G_sc, G_int, mem_preimage, mem_setOf_eq, hSubL_eq, hSubU_eq]
    have hPreF : scaleBridgeFamily c ⁻¹' F_int =
        {p : BridgeFamily n | ∃ s : UnitTime, (Real.sqrt (s₂ - s₁))⁻¹ * g s < p (subblockPick h i) s} := by
      ext p
      simp only [mem_preimage, F_int, mem_setOf_eq, scaleBridgeFamily, ContinuousMap.smul_apply,
        smul_eq_mul, ← hcEq]
      constructor <;> rintro ⟨s, hs⟩ <;> refine ⟨s, ?_⟩
      · simpa only [inv_mul_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left hs (inv_pos.mpr hc)
      · simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left hs hc
    rw [preimage_inter, hPreF]
    refine twoWall_subblock_upperCrossing_le_of_dyson h h_d hs₁ h₁₂ x₀ hl_o hu_o hAccO
      hGscM hGscExt hHd hHalf ?_ i g
    intro p hp q hq
    obtain ⟨hDqA, hDqB, hDqL, hDqU⟩ := hDomD q hq
    refine ⟨fun k => ?_, fun k => ?_, ?_, ?_⟩
    · rw [← hcEq]
      have h1 : c * x_o (subblockPick h k) = exteriorLeftEndpoint o (subblockPick h k) := by
        simp [x_o, segmentEndpointNormalizer, mul_div_cancel₀ _ hc.ne']
      rw [h1]; exact (ho.1 k).trans (hDqA k)
    · rw [← hcEq]
      have h1 : c * y_o (subblockPick h k) = exteriorRightEndpoint o (subblockPick h k) := by
        simp [y_o, segmentRightEndpointNormalizer, mul_div_cancel₀ _ hc.ne']
      rw [h1]; exact (ho.2 k).trans (hDqB k)
    · rw [← hcEq]
      have hEqL : scaleERealWall c (subblockLowerWall h l_o p) =
          subblockLowerWall h l_cut (scaleBridgeFamily c p) := by
        funext t; unfold subblockLowerWall scaleERealWall
        split_ifs
        · simp [scaleBridgeFamily, EReal.coe_mul]
        · exact congrFun (scaleERealWall_mul_inv hc l_cut) t
      rw [hEqL]; exact hp.1.trans hDqL
    · rw [← hcEq]
      have hEqU : scaleERealWall c (subblockUpperWall h u_o p) =
          subblockUpperWall h u_cut (scaleBridgeFamily c p) := by
        funext t; unfold subblockUpperWall scaleERealWall
        split_ifs
        · simp [scaleBridgeFamily, EReal.coe_mul]
        · exact congrFun (scaleERealWall_mul_inv hc u_cut) t
      rw [hEqU]; exact hp.2.trans hDqU
  · have hSec : {p | (o, p) ∈ G_pair} = ∅ := by
      ext p; simp only [G_pair, mem_setOf_eq, mem_prod, ho, false_and, mem_empty_iff_false]
    rw [hSec, measure_empty]; exact bot_le

/-! ### Part 3: Uniform-in-Time Rigidity for `dysonProcessBridgeLaw` -/

/-- Well-separated free ordered Brownian bridges have acceptance probability `≥ 1/2` and inherit
single-bridge Gaussian supremum bounds with factor `2`. -/
theorem freeOrderedBridge_separated_oscillation_le {m : ℕ} {a b : Fin m → ℝ}
    {sep C_tail : ℝ} (hsep : 0 < sep) (_hC : 0 < C_tail)
    (hTail : ∀ R ≥ 0, brownianUnitBridgeMeasure {p | R < ‖p‖} ≤
      ENNReal.ofReal (C_tail * Real.exp (-R ^ 2 / 2)))
    (haSep : ∀ i j : Fin m, i < j → a j + sep ≤ a i)
    (hbSep : ∀ i j : Fin m, i < j → b j + sep ≤ b i)
    (hHalf : (m : ℝ) * C_tail * Real.exp (-(sep / 4) ^ 2 / 2) ≤ 1 / 2) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ independentUnitBridges a b (freeBridgeOrdered m) ∧
    (∀ (i : Fin m) {R : ℝ}, 0 ≤ R →
      freeOrderedBridgeMeasure a b {p | ∃ t : UnitTime, max (a i) (b i) + R < p i t} ≤
        ENNReal.ofReal (2 * C_tail * Real.exp (-R ^ 2 / 2)) ∧
      freeOrderedBridgeMeasure a b {p | ∃ t : UnitTime, p i t < min (a i) (b i) - R} ≤
        ENNReal.ofReal (2 * C_tail * Real.exp (-R ^ 2 / 2))) := by
  let μ := independentUnitBridges a b
  have hCoord (j : Fin m) (S : Set UnitPath) (hS : MeasurableSet S) :
      μ {p : BridgeFamily m | p j - unitChord (a j) (b j) ∈ S} = brownianUnitBridgeMeasure S := by
    have hProj : μ.map (fun p : BridgeFamily m => p j) = brownianUnitBridgeFromTo (a j) (b j) :=
      (MeasureTheory.measurePreserving_eval (fun k => brownianUnitBridgeFromTo (a k) (b k)) j).map_eq
    have hSub : (fun p : BridgeFamily m => p j - unitChord (a j) (b j)) =
        (fun f : UnitPath => f - unitChord (a j) (b j)) ∘ (fun p : BridgeFamily m => p j) := rfl
    have hM1 : Measurable (fun f : UnitPath => f - unitChord (a j) (b j)) :=
      (continuous_id.sub continuous_const).measurable
    have hM2 : Measurable (fun p : BridgeFamily m => p j) := (continuous_apply j).measurable
    have hMadd : Measurable (fun f : UnitPath => f + unitChord (a j) (b j)) :=
      (continuous_id.add continuous_const).measurable
    change μ ((fun p : BridgeFamily m => p j - unitChord (a j) (b j)) ⁻¹' S) = _
    rw [hSub, ← Measure.map_apply (hM1.comp hM2) hS, ← Measure.map_map hM1 hM2, hProj,
      brownianUnitBridgeFromTo, Measure.map_map hM1 hMadd]
    have hId : (fun f : UnitPath => f - unitChord (a j) (b j)) ∘
        (fun f : UnitPath => f + unitChord (a j) (b j)) = id := by
      funext f; simp
    rw [hId, Measure.map_id]
  have hComplSub : (freeBridgeOrdered m)ᶜ ⊆
      ⋃ j : Fin m, {p : BridgeFamily m | sep / 4 < ‖p j - unitChord (a j) (b j)‖} := by
    intro p hp
    by_contra hNot
    apply hp
    rw [mem_freeBridgeOrdered]
    intro t i j hij
    have hi : ‖p i - unitChord (a i) (b i)‖ ≤ sep / 4 :=
      le_of_not_gt fun hgt => hNot (mem_iUnion.mpr ⟨i, hgt⟩)
    have hj : ‖p j - unitChord (a j) (b j)‖ ≤ sep / 4 :=
      le_of_not_gt fun hgt => hNot (mem_iUnion.mpr ⟨j, hgt⟩)
    have hiT : |p i t - unitChord (a i) (b i) t| ≤ sep / 4 :=
      (ContinuousMap.norm_coe_le_norm (p i - unitChord (a i) (b i)) t).trans hi
    have hjT : |p j t - unitChord (a j) (b j) t| ≤ sep / 4 :=
      (ContinuousMap.norm_coe_le_norm (p j - unitChord (a j) (b j)) t).trans hj
    have hChord : unitChord (a j) (b j) t + sep ≤ unitChord (a i) (b i) t := by
      simp only [unitChord_apply]
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
      have h1 := mul_le_mul_of_nonneg_left (haSep i j hij) ht1
      have h2 := mul_le_mul_of_nonneg_left (hbSep i j hij) ht0
      nlinarith only [h1, h2]
    linarith only [(abs_le.mp hiT).1, (abs_le.mp hjT).2, hChord, hsep]
  have hNormMeas (R : ℝ) : MeasurableSet {f : UnitPath | R < ‖f‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hComplLe : μ (freeBridgeOrdered m)ᶜ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    calc μ (freeBridgeOrdered m)ᶜ
        ≤ μ (⋃ j : Fin m, {p : BridgeFamily m | sep / 4 < ‖p j - unitChord (a j) (b j)‖}) :=
          measure_mono hComplSub
      _ ≤ ∑ j : Fin m, μ {p : BridgeFamily m | sep / 4 < ‖p j - unitChord (a j) (b j)‖} :=
          measure_iUnion_fintype_le _ _
      _ = ∑ _j : Fin m, brownianUnitBridgeMeasure {f : UnitPath | sep / 4 < ‖f‖} := by
          congr 1; ext j; exact hCoord j _ (hNormMeas _)
      _ ≤ ∑ _j : Fin m, ENNReal.ofReal (C_tail * Real.exp (-(sep / 4) ^ 2 / 2)) :=
          Finset.sum_le_sum fun _ _ => hTail (sep / 4) (by positivity)
      _ = ENNReal.ofReal ((m : ℝ) * C_tail * Real.exp (-(sep / 4) ^ 2 / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.ofReal_le_ofReal hHalf
  have hAccHalf : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ (freeBridgeOrdered m) := by
    have h1 : μ (freeBridgeOrdered m) = 1 - μ (freeBridgeOrdered m)ᶜ := by
      rw [measure_compl (measurableSet_freeBridgeOrdered m) (measure_ne_top _ _), measure_univ]
      exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
    rw [h1]
    have hOne : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    conv_rhs => rw [hOne]
    exact ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) (add_le_add_right hComplLe _)
  refine ⟨hAccHalf, fun i R hR => ?_⟩
  have hCondLe (S : Set (BridgeFamily m)) :
      freeOrderedBridgeMeasure a b S ≤ 2 * μ S := by
    rw [freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance,
      unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered, normalizedRestriction,
      Measure.smul_apply, smul_eq_mul]
    have hInv : (μ (freeBridgeOrdered m))⁻¹ ≤ 2 := by
      have hHalf' : (2 : ℝ≥0∞)⁻¹ ≤ μ (freeBridgeOrdered m) := by
        simpa only [show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]] using hAccHalf
      simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hHalf'
    exact mul_le_mul' hInv (Measure.restrict_le_self S)
  have hUpSub : {p : BridgeFamily m | ∃ t : UnitTime, max (a i) (b i) + R < p i t} ⊆
      {p : BridgeFamily m | R < ‖p i - unitChord (a i) (b i)‖} := by
    rintro p ⟨t, ht⟩
    have hChordLe : unitChord (a i) (b i) t ≤ max (a i) (b i) := by
      simp only [unitChord_apply]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (a i) (b i)) (sub_nonneg.mpr t.property.2)
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (a i) (b i)) t.property.1
      nlinarith only [h1, h2]
    have hDiff : R < |p i t - unitChord (a i) (b i) t| :=
      lt_of_lt_of_le (by linarith only [ht, hChordLe]) (le_abs_self _)
    exact hDiff.trans_le (ContinuousMap.norm_coe_le_norm (p i - unitChord (a i) (b i)) t)
  have hLoSub : {p : BridgeFamily m | ∃ t : UnitTime, p i t < min (a i) (b i) - R} ⊆
      {p : BridgeFamily m | R < ‖p i - unitChord (a i) (b i)‖} := by
    rintro p ⟨t, ht⟩
    have hChordGe : min (a i) (b i) ≤ unitChord (a i) (b i) t := by
      simp only [unitChord_apply]
      have h1 := mul_le_mul_of_nonneg_left (min_le_left (a i) (b i)) (sub_nonneg.mpr t.property.2)
      have h2 := mul_le_mul_of_nonneg_left (min_le_right (a i) (b i)) t.property.1
      nlinarith only [h1, h2]
    have hDiff : R < |p i t - unitChord (a i) (b i) t| :=
      lt_of_lt_of_le (by linarith only [ht, hChordGe]) (neg_le_abs _)
    exact hDiff.trans_le (ContinuousMap.norm_coe_le_norm (p i - unitChord (a i) (b i)) t)
  have hTail2 : 2 * μ {p : BridgeFamily m | R < ‖p i - unitChord (a i) (b i)‖} ≤
      ENNReal.ofReal (2 * C_tail * Real.exp (-R ^ 2 / 2)) := by
    change 2 * μ {p : BridgeFamily m | p i - unitChord (a i) (b i) ∈ {f : UnitPath | R < ‖f‖}} ≤ _
    rw [hCoord i _ (hNormMeas R)]
    refine (mul_le_mul_right (hTail R hR) 2).trans_eq ?_
    have hTwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [hTwo, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  exact ⟨(hCondLe _).trans ((mul_le_mul_right (measure_mono hUpSub) 2).trans hTail2),
    (hCondLe _).trans ((mul_le_mul_right (measure_mono hLoSub) 2).trans hTail2)⟩

/-- Uniform `M`-mesh time points in `UnitTime`. -/
def meshUnitTime (M : ℕ) (hM : 0 < M) (r : Fin (M + 1)) : UnitTime :=
  ⟨(r.val : ℝ) / (M : ℝ), by
    constructor
    · positivity
    · exact div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ r.isLt) (by positivity)⟩

lemma meshUnitTime_step_lt (M : ℕ) (hM : 0 < M) (r : Fin M) :
    meshUnitTime M hM ⟨r.val, by omega⟩ < meshUnitTime M hM ⟨r.val + 1, by omega⟩ := by
  change (r.val : ℝ) / (M : ℝ) < ((r.val + 1 : ℕ) : ℝ) / (M : ℝ)
  have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  exact div_lt_div_of_pos_right (by push_cast; linarith) hMp

lemma meshUnitTime_step_sub (M : ℕ) (hM : 0 < M) (r : Fin M) :
    (meshUnitTime M hM ⟨r.val + 1, by omega⟩ : ℝ) - (meshUnitTime M hM ⟨r.val, by omega⟩ : ℝ) =
      (1 : ℝ) / (M : ℝ) := by
  change ((r.val + 1 : ℕ) : ℝ) / (M : ℝ) - (r.val : ℝ) / (M : ℝ) = 1 / (M : ℝ)
  push_cast; ring

/-- Uniform-in-time rigidity for `dysonProcessBridgeLaw`: combines single-time DBM rank-band
estimates on an `M`-point time mesh with zero-wall sub-block monotonicity and separated-bridge
Gaussian oscillation bounds to control every curve uniformly across all `t ∈ [0, 1]`. -/
theorem dysonProcessBridgeLaw_uniform_rigidity {n M : ℕ} (hM : 0 < M)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h₁₂ : s₁ < s₂) (x₀ : closedChamber n)
    (padding : ℕ) (Γ : UnitTime → ℕ → ℝ)
    {sep C_tail η_osc : ℝ} (hsep : 0 < sep) (hC : 0 < C_tail) (hη : 0 ≤ η_osc)
    (hTail : ∀ R ≥ 0, brownianUnitBridgeMeasure {p | R < ‖p‖} ≤
      ENNReal.ofReal (C_tail * Real.exp (-R ^ 2 / 2)))
    (hSepMesh : ∀ r : Fin (M + 1), ∀ i j : ℕ, i < j → j < n →
      Γ (meshUnitTime M hM r) j + sep ≤ Γ (meshUnitTime M hM r) i)
    {p_mesh : ℝ≥0∞}
    (hMesh : ∀ r : Fin (M + 1),
      let u := meshUnitTime M hM r
      dysonMotionMeasure (s₁ + (u : ℝ) * (s₂ - s₁)) x₀
        {y | ¬∀ i : Fin n,
          (padding ≤ i.val → y i.rev ≤ Γ u (i.val - padding)) ∧
          (i.val + padding < n → Γ u (i.val + padding) ≤ y i.rev)} ≤ p_mesh)
    (hHalf :
      let c_sub := Real.sqrt ((s₂ - s₁) / (M : ℝ))
      (n : ℝ) * C_tail * Real.exp (-(sep / (4 * c_sub)) ^ 2 / 2) ≤ 1 / 2) :
    let c_sub := Real.sqrt ((s₂ - s₁) / (M : ℝ))
    let D := (dysonProcessBridgeLaw hs₁ h₁₂ x₀ : Measure (BridgeFamily n))
    let B_bad : Set (BridgeFamily n) :=
      ⋃ r : Fin M, ⋃ i : Fin n,
        let u₀ := meshUnitTime M hM ⟨r.val, by omega⟩
        let u₁ := meshUnitTime M hM ⟨r.val + 1, by omega⟩
        {p | (padding ≤ i.val ∧ ∃ s : UnitTime,
              max (Γ u₀ (i.val - padding)) (Γ u₁ (i.val - padding)) + η_osc <
                p i (bridgeCutTime u₀ u₁ (meshUnitTime_step_lt M hM r).le s)) ∨
             (i.val + padding < n ∧ ∃ s : UnitTime,
              p i (bridgeCutTime u₀ u₁ (meshUnitTime_step_lt M hM r).le s) <
                min (Γ u₀ (i.val + padding)) (Γ u₁ (i.val + padding)) - η_osc)}
    D B_bad ≤ ((M + 1 : ℕ) : ℝ≥0∞) * p_mesh +
      ((2 * M * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * C_tail * Real.exp (-(η_osc / c_sub) ^ 2 / 2)) := by
  intro c_sub D B_bad
  have hΔ : 0 < s₂ - s₁ := sub_pos.mpr h₁₂
  have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let c := Real.sqrt (s₂ - s₁)
  let c_seg := Real.sqrt ((1 : ℝ) / (M : ℝ))
  have hc : 0 < c := Real.sqrt_pos.mpr hΔ
  have hcSeg : 0 < c_seg := Real.sqrt_pos.mpr (by positivity)
  have hcSub : 0 < c_sub := Real.sqrt_pos.mpr (div_pos hΔ hMp)
  have hcProd : c * c_seg = c_sub := by
    dsimp only [c, c_seg, c_sub]
    rw [← Real.sqrt_mul hΔ.le, mul_one_div]
  let G_mesh : Set (BridgeFamily n) :=
    ⋂ r : Fin (M + 1),
      let u := meshUnitTime M hM r
      {p | ∀ i : Fin n,
        (padding ≤ i.val → p i u ≤ Γ u (i.val - padding)) ∧
        (i.val + padding < n → Γ u (i.val + padding) ≤ p i u)}
  have hMeshBad : D G_meshᶜ ≤ ((M + 1 : ℕ) : ℝ≥0∞) * p_mesh := by
    have hCompl : G_meshᶜ = ⋃ r : Fin (M + 1),
        let u := meshUnitTime M hM r
        {p : BridgeFamily n | ¬∀ i : Fin n,
          (padding ≤ i.val → p i u ≤ Γ u (i.val - padding)) ∧
          (i.val + padding < n → Γ u (i.val + padding) ≤ p i u)} := by
      ext p; simp [G_mesh]
    rw [hCompl]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc ∑ r : Fin (M + 1), D _ ≤ ∑ _r : Fin (M + 1), p_mesh := Finset.sum_le_sum fun r _ => ?_
      _ = ((M + 1 : ℕ) : ℝ≥0∞) * p_mesh := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    let u := meshUnitTime M hM r
    let S : Set (Fin n → ℝ) := {y | ¬∀ i : Fin n,
      (padding ≤ i.val → y i.rev ≤ Γ u (i.val - padding)) ∧
      (i.val + padding < n → Γ u (i.val + padding) ≤ y i.rev)}
    have hSM : MeasurableSet S := by
      have hC : IsClosed Sᶜ := by
        simp only [S, compl_setOf, not_not]
        have hEq : {y : Fin n → ℝ | ∀ i : Fin n,
            (padding ≤ i.val → y i.rev ≤ Γ u (i.val - padding)) ∧
            (i.val + padding < n → Γ u (i.val + padding) ≤ y i.rev)} =
            ⋂ i : Fin n,
              ({y : Fin n → ℝ | padding ≤ i.val → y i.rev ≤ Γ u (i.val - padding)} ∩
               {y : Fin n → ℝ | i.val + padding < n → Γ u (i.val + padding) ≤ y i.rev}) := by
          ext y; simp
        rw [hEq]
        refine isClosed_iInter fun i => IsClosed.inter ?_ ?_
        · by_cases hi : padding ≤ i.val
          · simpa only [hi, forall_true_left] using isClosed_le (continuous_apply i.rev) continuous_const
          · simp [hi]
        · by_cases hi : i.val + padding < n
          · simpa only [hi, forall_true_left] using isClosed_le continuous_const (continuous_apply i.rev)
          · simp [hi]
      exact hC.measurableSet.of_compl
    have hObsM : Measurable (fun p : BridgeFamily n => fun i : Fin n => p i.rev u) :=
      (continuous_pi fun i : Fin n => (continuous_eval_const u).comp (continuous_apply i.rev)).measurable
    have hPreS : (fun p : BridgeFamily n => fun i : Fin n => p i.rev u) ⁻¹' S =
        {p : BridgeFamily n | ¬∀ i : Fin n,
          (padding ≤ i.val → p i u ≤ Γ u (i.val - padding)) ∧
          (i.val + padding < n → Γ u (i.val + padding) ≤ p i u)} := by
      ext p; simp [S]
    rw [← hPreS, ← Measure.map_apply hObsM hSM, dysonProcessBridgeLaw_map_observe_rev hs₁ h₁₂ x₀ u]
    exact hMesh r
  -- For each mesh interval `r` and curve `i`, bound the upper/lower crossings intersected with `G_mesh`!
  let tail : ℝ≥0∞ := ENNReal.ofReal (2 * C_tail * Real.exp (-(η_osc / c_sub) ^ 2 / 2))
  let U_ev (r : Fin M) (i : Fin n) : Set (BridgeFamily n) :=
    let u₀ := meshUnitTime M hM ⟨r.val, by omega⟩
    let u₁ := meshUnitTime M hM ⟨r.val + 1, by omega⟩
    {p | padding ≤ i.val ∧ ∃ s : UnitTime,
      max (Γ u₀ (i.val - padding)) (Γ u₁ (i.val - padding)) + η_osc <
        p i (bridgeCutTime u₀ u₁ (meshUnitTime_step_lt M hM r).le s)}
  let L_ev (r : Fin M) (i : Fin n) : Set (BridgeFamily n) :=
    let u₀ := meshUnitTime M hM ⟨r.val, by omega⟩
    let u₁ := meshUnitTime M hM ⟨r.val + 1, by omega⟩
    {p | i.val + padding < n ∧ ∃ s : UnitTime,
      p i (bridgeCutTime u₀ u₁ (meshUnitTime_step_lt M hM r).le s) <
        min (Γ u₀ (i.val + padding)) (Γ u₁ (i.val + padding)) - η_osc}
  have hUpBound (r : Fin M) (i : Fin n) : D (G_mesh ∩ U_ev r i) ≤ tail := by
    by_cases hi : padding ≤ i.val
    · have hPadLt : padding < n := lt_of_le_of_lt hi i.isLt
      let m' := n - 1 - padding
      have hSub : padding + m' < n := by omega
      let u₀ := meshUnitTime M hM ⟨r.val, by omega⟩
      let u₁ := meshUnitTime M hM ⟨r.val + 1, by omega⟩
      have hu01 : u₀ < u₁ := meshUnitTime_step_lt M hM r
      have hdu : (u₁ : ℝ) - (u₀ : ℝ) = (1 : ℝ) / (M : ℝ) := meshUnitTime_step_sub M hM r
      let i_sub : Fin (m' + 1) := ⟨i.val - padding, by omega⟩
      have hPickI : subblockPick hSub i_sub = i := Fin.ext (by change padding + (i.val - padding) = i.val; omega)
      let G_end : Set (BridgeFamily n) :=
        {p | ∀ k : Fin (m' + 1),
          p (subblockPick hSub k) u₀ ≤ Γ u₀ k.val ∧ p (subblockPick hSub k) u₁ ≤ Γ u₁ k.val}
      have hSubG : G_mesh ⊆ G_end := by
        intro p hp k
        have h0 := (mem_iInter.mp hp ⟨r.val, by omega⟩ (subblockPick hSub k)).1 (by change padding ≤ padding + k.val; omega)
        have h1 := (mem_iInter.mp hp ⟨r.val + 1, by omega⟩ (subblockPick hSub k)).1 (by change padding ≤ padding + k.val; omega)
        have hK : (subblockPick hSub k).val - padding = k.val := by change padding + k.val - padding = k.val; omega
        rw [hK] at h0 h1; exact ⟨h0, h1⟩
      let thr := max (Γ u₀ (i.val - padding)) (Γ u₁ (i.val - padding)) + η_osc
      let F_u : Set (BridgeFamily n) :=
        {p | ∃ s : UnitTime, thr < p i (bridgeCutTime u₀ u₁ hu01.le s)}
      have hGendM : MeasurableSet G_end := by
        have hEq : G_end = ⋂ k : Fin (m' + 1),
            ({p : BridgeFamily n | p (subblockPick hSub k) u₀ ≤ Γ u₀ k.val} ∩
             {p : BridgeFamily n | p (subblockPick hSub k) u₁ ≤ Γ u₁ k.val}) := by
          ext p; simp [G_end]
        rw [hEq]
        exact MeasurableSet.iInter fun k =>
          (isClosed_le ((continuous_eval_const u₀).comp (continuous_apply (subblockPick hSub k))) continuous_const).measurableSet.inter
          (isClosed_le ((continuous_eval_const u₁).comp (continuous_apply (subblockPick hSub k))) continuous_const).measurableSet
      have hFuM : MeasurableSet F_u := by
        have hEq : F_u = ⋃ s : UnitTime, {p : BridgeFamily n | thr < p i (bridgeCutTime u₀ u₁ hu01.le s)} := by
          ext p; simp only [F_u, mem_setOf_eq, mem_iUnion]
        rw [hEq]
        exact (isOpen_iUnion fun s => isOpen_lt continuous_const
          ((continuous_eval_const _).comp (continuous_apply i))).measurableSet
      have hMono : G_mesh ∩ U_ev r i ⊆ G_end ∩ F_u := by
        rintro p ⟨hpG, _, hs⟩; exact ⟨hSubG hpG, hs⟩
      refine (measure_mono hMono).trans ?_
      rw [dysonProcessBridgeLaw_apply hs₁ h₁₂ x₀ (hGendM.inter hFuM)]
      have hOne : tail = ∫⁻ _xy, tail ∂dysonTwoTimeMeasure hs₁ h₁₂ x₀ := by
        rw [lintegral_const, measure_univ, mul_one]
      rw [hOne]
      refine lintegral_mono_ae ?_
      filter_upwards [dysonTwoTimeMeasure_ae_strict hs₁ h₁₂ x₀] with xy hxy
      let a_d := fun k : Fin n => c⁻¹ * xy.1 k.rev
      let b_d := fun k : Fin n => c⁻¹ * xy.2 k.rev
      let G_pair : Set (ExteriorBridgeFamily n × BridgeFamily n) :=
        {o | ∀ k : Fin (m' + 1),
          c * exteriorLeftEndpoint o (subblockPick hSub k) ≤ Γ u₀ k.val ∧
          c * exteriorRightEndpoint o (subblockPick hSub k) ≤ Γ u₁ k.val} ×ˢ
        {p | ∃ s : UnitTime, c⁻¹ * thr < p i s}
      have hPairM : MeasurableSet G_pair := by
        refine MeasurableSet.prod ?_ ?_
        · have hEq : {o : ExteriorBridgeFamily n | ∀ k : Fin (m' + 1),
              c * exteriorLeftEndpoint o (subblockPick hSub k) ≤ Γ u₀ k.val ∧
              c * exteriorRightEndpoint o (subblockPick hSub k) ≤ Γ u₁ k.val} =
              ⋂ k : Fin (m' + 1),
                ({o : ExteriorBridgeFamily n | c * exteriorLeftEndpoint o (subblockPick hSub k) ≤ Γ u₀ k.val} ∩
                 {o : ExteriorBridgeFamily n | c * exteriorRightEndpoint o (subblockPick hSub k) ≤ Γ u₁ k.val}) := by
            ext o; simp
          rw [hEq]
          exact MeasurableSet.iInter fun k =>
            (isClosed_le (continuous_const.mul ((continuous_eval_const unitTimeOne).comp
              (continuous_fst.comp (continuous_apply (A := fun _ : Fin n => UnitPath × UnitPath)
                (subblockPick hSub k))))) continuous_const).measurableSet.inter
            (isClosed_le (continuous_const.mul ((continuous_eval_const unitTimeZero).comp
              (continuous_snd.comp (continuous_apply (A := fun _ : Fin n => UnitPath × UnitPath)
                (subblockPick hSub k))))) continuous_const).measurableSet
        · have hEq : {p : BridgeFamily n | ∃ s : UnitTime, c⁻¹ * thr < p i s} =
              ⋃ s : UnitTime, {p : BridgeFamily n | c⁻¹ * thr < p i s} := by ext p; simp
          rw [hEq]
          exact (isOpen_iUnion fun s => isOpen_lt continuous_const
            ((continuous_eval_const s).comp (continuous_apply i))).measurableSet
      have hPreEq : scaleBridgeFamily c ⁻¹' (G_end ∩ F_u) =
          {p | (bridgeFamilyExterior u₀ u₁ p, bridgeFamilyInterior u₀ u₁ hu01.le p) ∈ G_pair} := by
        ext p
        have hL_eq (k : Fin n) : exteriorLeftEndpoint (bridgeFamilyExterior u₀ u₁ p) k = p k u₀ := by
          exact congrArg (p k) (bridgeCutTime_one unitTimeZero u₀ (show unitTimeZero ≤ u₀ from u₀.property.1))
        have hR_eq (k : Fin n) : exteriorRightEndpoint (bridgeFamilyExterior u₀ u₁ p) k = p k u₁ := by
          exact congrArg (p k) (bridgeCutTime_zero u₁ unitTimeOne (show u₁ ≤ unitTimeOne from u₁.property.2))
        simp only [mem_preimage, mem_inter_iff, G_end, F_u, G_pair, mem_setOf_eq, mem_prod,
          scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, hL_eq, hR_eq,
          bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply]
        constructor
        · rintro ⟨h1, s, hs⟩
          exact ⟨h1, s, by simpa only [inv_mul_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left hs (inv_pos.mpr hc)⟩
        · rintro ⟨h1, s, hs⟩
          exact ⟨h1, s, by simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left hs hc⟩
      rw [hPreEq, freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance]
      refine avoidingUnitBridge_twoWall_cut_event_le_of_ae a_d b_d hu01 continuous_const continuous_const
        hPairM (Eventually.of_forall fun o _ hPosSeg => ?_)
      by_cases ho : ∀ k : Fin (m' + 1),
          c * exteriorLeftEndpoint o (subblockPick hSub k) ≤ Γ u₀ k.val ∧
          c * exteriorRightEndpoint o (subblockPick hSub k) ≤ Γ u₁ k.val
      · have hSec : {p | (o, p) ∈ G_pair} = {p | ∃ s : UnitTime, c⁻¹ * thr < p i s} := by
          ext p; simp only [G_pair, mem_setOf_eq, mem_prod, ho, true_and, forall_const]
        have hBotCut : bridgeCutWall u₀ u₁ hu01.le (fun _ => (⊥ : EReal)) = fun _ => ⊥ := by ext s; rfl
        have hTopCut : bridgeCutWall u₀ u₁ hu01.le (fun _ => (⊤ : EReal)) = fun _ => ⊤ := by ext s; rfl
        rw [hSec, hBotCut, hTopCut, twoWallAvoidingSegmentBridge_map_scale (sub_pos.mpr hu01) o
          continuous_const continuous_const,
          scaleERealWall_bot _ (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hu01))),
          scaleERealWall_top _ (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hu01)))]
        have hFMeas : MeasurableSet {p : BridgeFamily n | ∃ s : UnitTime, c⁻¹ * thr < p i s} := by
          have hEq : {p : BridgeFamily n | ∃ s : UnitTime, c⁻¹ * thr < p i s} =
              ⋃ s : UnitTime, {p : BridgeFamily n | c⁻¹ * thr < p i s} := by ext p; simp
          rw [hEq]
          exact (isOpen_iUnion fun s => isOpen_lt continuous_const
            ((continuous_eval_const s).comp (continuous_apply i))).measurableSet
        rw [Measure.map_apply (continuous_scaleBridgeFamily _).measurable hFMeas]
        let c_d := Real.sqrt ((u₁ : ℝ) - (u₀ : ℝ))
        have hcdEq : c_d = c_seg := congrArg Real.sqrt hdu
        have hcdPos : 0 < c_d := Real.sqrt_pos.mpr (sub_pos.mpr hu01)
        let x_o := segmentEndpointNormalizer c_d o
        let y_o := segmentRightEndpointNormalizer c_d o
        have hAccO : 0 < independentUnitBridges x_o y_o
            (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
          rw [unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered]
          have hPreO : scaleBridgeFamily c_d ⁻¹' unitBridgeAvoidanceEvent (n := n) (fun _ => ⊥) (fun _ => ⊤) =
              freeBridgeOrdered n := by
            ext p; simp only [mem_preimage, unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered,
              mem_freeBridgeOrdered, scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul,
              mul_lt_mul_iff_right₀ hcdPos]
          rw [← hPreO, ← Measure.map_apply (continuous_scaleBridgeFamily c_d).measurable
            (measurableSet_unitBridgeAvoidanceEvent continuous_const continuous_const),
            ← segmentIndependentBridgeMeasure_map_scale (sub_pos.mpr hu01) o]
          simpa only [hBotCut, hTopCut] using hPosSeg
        let a' : Fin (m' + 1) → ℝ := fun k => c_sub⁻¹ * Γ u₀ k.val
        let b' : Fin (m' + 1) → ℝ := fun k => c_sub⁻¹ * Γ u₁ k.val
        have hSepA' : ∀ k₁ k₂ : Fin (m' + 1), k₁ < k₂ → a' k₂ + sep / c_sub ≤ a' k₁ := by
          intro k₁ k₂ hk
          have hS := hSepMesh ⟨r.val, by omega⟩ k₁.val k₂.val hk (by omega)
          calc a' k₂ + sep / c_sub = c_sub⁻¹ * (Γ u₀ k₂.val + sep) := by dsimp only [a']; ring
            _ ≤ c_sub⁻¹ * Γ u₀ k₁.val := mul_le_mul_of_nonneg_left hS (inv_pos.mpr hcSub).le
        have hSepB' : ∀ k₁ k₂ : Fin (m' + 1), k₁ < k₂ → b' k₂ + sep / c_sub ≤ b' k₁ := by
          intro k₁ k₂ hk
          have hS := hSepMesh ⟨r.val + 1, by omega⟩ k₁.val k₂.val hk (by omega)
          calc b' k₂ + sep / c_sub = c_sub⁻¹ * (Γ u₁ k₂.val + sep) := by dsimp only [b']; ring
            _ ≤ c_sub⁻¹ * Γ u₁ k₁.val := mul_le_mul_of_nonneg_left hS (inv_pos.mpr hcSub).le
        have hHalfSub : ((m' + 1 : ℕ) : ℝ) * C_tail * Real.exp (-((sep / c_sub) / 4) ^ 2 / 2) ≤ 1 / 2 := by
          have hle : ((m' + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m' + 1 ≤ n by omega)
          have hEqDiv : (sep / c_sub) / 4 = sep / (4 * c_sub) := by ring
          rw [hEqDiv]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hC.le)
            (Real.exp_nonneg _)).trans hHalf
        obtain ⟨hAccHalf', hOsc'⟩ := freeOrderedBridge_separated_oscillation_le
          (div_pos hsep hcSub) hC hTail hSepA' hSepB' hHalfSub
        have hAcc' : 0 < independentUnitBridges a' b'
            (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
          rw [unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered]
          exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hAccHalf'
        let g_c : UnitPath := ContinuousMap.const UnitTime (c_sub⁻¹ * thr)
        have hPreU : scaleBridgeFamily c_d ⁻¹' {p : BridgeFamily n | ∃ s : UnitTime, c⁻¹ * thr < p i s} =
            univ ∩ {p : BridgeFamily n | ∃ s : UnitTime, g_c s < p (subblockPick hSub i_sub) s} := by
          ext p
          rw [hPickI, univ_inter]
          simp only [mem_preimage, mem_setOf_eq, scaleBridgeFamily, ContinuousMap.smul_apply,
            smul_eq_mul, g_c, ContinuousMap.const_apply]
          have hInvProd : c_d⁻¹ * (c⁻¹ * thr) = c_sub⁻¹ * thr := by
            rw [← mul_assoc, ← mul_inv, hcdEq, mul_comm c_seg c, hcProd]
          constructor <;> rintro ⟨s, hs⟩ <;> refine ⟨s, ?_⟩
          · rw [← hInvProd]; simpa only [inv_mul_cancel_left₀ hcdPos.ne'] using
              mul_lt_mul_of_pos_left hs (inv_pos.mpr hcdPos)
          · rw [← hInvProd] at hs; simpa only [mul_inv_cancel_left₀ hcdPos.ne'] using
              mul_lt_mul_of_pos_left hs hcdPos
        rw [hPreU]
        have hDomA : (fun k => x_o (subblockPick hSub k)) ≤ a' := fun k => by
          have h1 := mul_le_mul_of_nonneg_left (ho k).1 (inv_pos.mpr hcSub).le
          have hEqL : c_sub⁻¹ * (c * exteriorLeftEndpoint o (subblockPick hSub k)) = x_o (subblockPick hSub k) := by
            dsimp only [x_o, segmentEndpointNormalizer]
            rw [← hcProd, ← hcdEq]; field_simp [hc.ne', hcdPos.ne']
          rwa [hEqL] at h1
        have hDomB : (fun k => y_o (subblockPick hSub k)) ≤ b' := fun k => by
          have h1 := mul_le_mul_of_nonneg_left (ho k).2 (inv_pos.mpr hcSub).le
          have hEqR : c_sub⁻¹ * (c * exteriorRightEndpoint o (subblockPick hSub k)) = y_o (subblockPick hSub k) := by
            dsimp only [y_o, segmentRightEndpointNormalizer]
            rw [← hcProd, ← hcdEq]; field_simp [hc.ne', hcdPos.ne']
          rwa [hEqR] at h1
        have hWalls : ∀ p ∈ (univ : Set (BridgeFamily n)),
            subblockLowerWall hSub (fun _ => ⊥) p ≤ (fun _ => ⊥) ∧
            subblockUpperWall hSub (fun _ => ⊤) p ≤ (fun _ => ⊤) := fun p _ => by
          refine ⟨?_, fun _ => le_top⟩
          have hNotLt : ¬(padding + m' + 1 < n) := by omega
          unfold subblockLowerWall; rw [dif_neg hNotLt]
        have hStep := twoWall_subblock_upperCrossing_le hSub continuous_const continuous_const hAccO
          continuous_const continuous_const hAcc' hDomA hDomB MeasurableSet.univ (fun _ _ => Iff.rfl)
          hWalls i_sub g_c
        refine hStep.trans ?_
        rw [← freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance]
        have hComplEq : (bridgeProfile false i_sub g_c)ᶜ =
            {p : Block m' | ∃ t : UnitTime, max (a' i_sub) (b' i_sub) + η_osc / c_sub < p i_sub t} := by
          ext p
          simp only [mem_compl_iff, bridgeProfile, Bool.false_eq_true, ↓reduceIte, not_forall,
            not_le, mem_setOf_eq, g_c, ContinuousMap.const_apply, thr, a', b', i_sub]
          have hMax : max (c_sub⁻¹ * Γ u₀ (i.val - padding)) (c_sub⁻¹ * Γ u₁ (i.val - padding)) +
              η_osc / c_sub = c_sub⁻¹ * (max (Γ u₀ (i.val - padding)) (Γ u₁ (i.val - padding)) + η_osc) := by
            rw [← mul_max_of_nonneg _ _ (inv_pos.mpr hcSub).le]; ring
          rw [hMax]
        rw [hComplEq]
        exact (hOsc' i_sub (div_nonneg hη hcSub.le)).1
      · have hSec : {p | (o, p) ∈ G_pair} = ∅ := by
          ext p; simp only [G_pair, mem_setOf_eq, mem_prod, ho, false_and, mem_empty_iff_false]
        rw [hSec, measure_empty]; exact bot_le
    · have hEmpty : G_mesh ∩ U_ev r i = ∅ := by
        ext p; simp only [U_ev, mem_inter_iff, mem_setOf_eq, hi, false_and, and_false, mem_empty_iff_false]
      rw [hEmpty, measure_empty]; exact bot_le
  have hLoBound (r : Fin M) (i : Fin n) : D (G_mesh ∩ L_ev r i) ≤ tail := by
    by_cases hi : i.val + padding < n
    · have hPadLt : padding < n := by omega
      let m' := n - 1 - padding
      have hSub : 0 + m' < n := by omega
      let u₀ := meshUnitTime M hM ⟨r.val, by omega⟩
      let u₁ := meshUnitTime M hM ⟨r.val + 1, by omega⟩
      have hu01 : u₀ < u₁ := meshUnitTime_step_lt M hM r
      have hdu : (u₁ : ℝ) - (u₀ : ℝ) = (1 : ℝ) / (M : ℝ) := meshUnitTime_step_sub M hM r
      let i_sub : Fin (m' + 1) := ⟨i.val, by omega⟩
      have hPickI : subblockPick hSub i_sub = i := Fin.ext (by change 0 + i.val = i.val; omega)
      let G_end : Set (BridgeFamily n) :=
        {p | ∀ k : Fin (m' + 1),
          Γ u₀ (k.val + padding) ≤ p (subblockPick hSub k) u₀ ∧
          Γ u₁ (k.val + padding) ≤ p (subblockPick hSub k) u₁}
      have hSubG : G_mesh ⊆ G_end := by
        intro p hp k
        have hkLt : (subblockPick hSub k).val + padding < n := by change 0 + k.val + padding < n; have := k.isLt; omega
        have h0 := (mem_iInter.mp hp ⟨r.val, by omega⟩ (subblockPick hSub k)).2 hkLt
        have h1 := (mem_iInter.mp hp ⟨r.val + 1, by omega⟩ (subblockPick hSub k)).2 hkLt
        have hK : (subblockPick hSub k).val + padding = k.val + padding := by change 0 + k.val + padding = k.val + padding; omega
        rw [hK] at h0 h1; exact ⟨h0, h1⟩
      let thr := min (Γ u₀ (i.val + padding)) (Γ u₁ (i.val + padding)) - η_osc
      let F_l : Set (BridgeFamily n) :=
        {p | ∃ s : UnitTime, p i (bridgeCutTime u₀ u₁ hu01.le s) < thr}
      have hGendM : MeasurableSet G_end := by
        have hEq : G_end = ⋂ k : Fin (m' + 1),
            ({p : BridgeFamily n | Γ u₀ (k.val + padding) ≤ p (subblockPick hSub k) u₀} ∩
             {p : BridgeFamily n | Γ u₁ (k.val + padding) ≤ p (subblockPick hSub k) u₁}) := by
          ext p; simp [G_end]
        rw [hEq]
        exact MeasurableSet.iInter fun k =>
          (isClosed_le continuous_const ((continuous_eval_const u₀).comp (continuous_apply (subblockPick hSub k)))).measurableSet.inter
          (isClosed_le continuous_const ((continuous_eval_const u₁).comp (continuous_apply (subblockPick hSub k)))).measurableSet
      have hFlM : MeasurableSet F_l := by
        have hEq : F_l = ⋃ s : UnitTime, {p : BridgeFamily n | p i (bridgeCutTime u₀ u₁ hu01.le s) < thr} := by
          ext p; simp only [F_l, mem_setOf_eq, mem_iUnion]
        rw [hEq]
        exact (isOpen_iUnion fun s => isOpen_lt
          ((continuous_eval_const _).comp (continuous_apply i)) continuous_const).measurableSet
      have hMono : G_mesh ∩ L_ev r i ⊆ G_end ∩ F_l := by
        rintro p ⟨hpG, _, hs⟩; exact ⟨hSubG hpG, hs⟩
      refine (measure_mono hMono).trans ?_
      rw [dysonProcessBridgeLaw_apply hs₁ h₁₂ x₀ (hGendM.inter hFlM)]
      have hOne : tail = ∫⁻ _xy, tail ∂dysonTwoTimeMeasure hs₁ h₁₂ x₀ := by
        rw [lintegral_const, measure_univ, mul_one]
      rw [hOne]
      refine lintegral_mono_ae ?_
      filter_upwards [dysonTwoTimeMeasure_ae_strict hs₁ h₁₂ x₀] with xy hxy
      let a_d := fun k : Fin n => c⁻¹ * xy.1 k.rev
      let b_d := fun k : Fin n => c⁻¹ * xy.2 k.rev
      let G_pair : Set (ExteriorBridgeFamily n × BridgeFamily n) :=
        {o | ∀ k : Fin (m' + 1),
          Γ u₀ (k.val + padding) ≤ c * exteriorLeftEndpoint o (subblockPick hSub k) ∧
          Γ u₁ (k.val + padding) ≤ c * exteriorRightEndpoint o (subblockPick hSub k)} ×ˢ
        {p | ∃ s : UnitTime, p i s < c⁻¹ * thr}
      have hPairM : MeasurableSet G_pair := by
        refine MeasurableSet.prod ?_ ?_
        · have hEq : {o : ExteriorBridgeFamily n | ∀ k : Fin (m' + 1),
              Γ u₀ (k.val + padding) ≤ c * exteriorLeftEndpoint o (subblockPick hSub k) ∧
              Γ u₁ (k.val + padding) ≤ c * exteriorRightEndpoint o (subblockPick hSub k)} =
              ⋂ k : Fin (m' + 1),
                ({o : ExteriorBridgeFamily n | Γ u₀ (k.val + padding) ≤ c * exteriorLeftEndpoint o (subblockPick hSub k)} ∩
                 {o : ExteriorBridgeFamily n | Γ u₁ (k.val + padding) ≤ c * exteriorRightEndpoint o (subblockPick hSub k)}) := by
            ext o; simp
          rw [hEq]
          exact MeasurableSet.iInter fun k =>
            (isClosed_le continuous_const (continuous_const.mul ((continuous_eval_const unitTimeOne).comp
              (continuous_fst.comp (continuous_apply (A := fun _ : Fin n => UnitPath × UnitPath)
                (subblockPick hSub k)))))).measurableSet.inter
            (isClosed_le continuous_const (continuous_const.mul ((continuous_eval_const unitTimeZero).comp
              (continuous_snd.comp (continuous_apply (A := fun _ : Fin n => UnitPath × UnitPath)
                (subblockPick hSub k)))))).measurableSet
        · have hEq : {p : BridgeFamily n | ∃ s : UnitTime, p i s < c⁻¹ * thr} =
              ⋃ s : UnitTime, {p : BridgeFamily n | p i s < c⁻¹ * thr} := by ext p; simp
          rw [hEq]
          exact (isOpen_iUnion fun s => isOpen_lt
            ((continuous_eval_const s).comp (continuous_apply i)) continuous_const).measurableSet
      have hPreEq : scaleBridgeFamily c ⁻¹' (G_end ∩ F_l) =
          {p | (bridgeFamilyExterior u₀ u₁ p, bridgeFamilyInterior u₀ u₁ hu01.le p) ∈ G_pair} := by
        ext p
        have hL_eq (k : Fin n) : exteriorLeftEndpoint (bridgeFamilyExterior u₀ u₁ p) k = p k u₀ := by
          exact congrArg (p k) (bridgeCutTime_one unitTimeZero u₀ (show unitTimeZero ≤ u₀ from u₀.property.1))
        have hR_eq (k : Fin n) : exteriorRightEndpoint (bridgeFamilyExterior u₀ u₁ p) k = p k u₁ := by
          exact congrArg (p k) (bridgeCutTime_zero u₁ unitTimeOne (show u₁ ≤ unitTimeOne from u₁.property.2))
        simp only [mem_preimage, mem_inter_iff, G_end, F_l, G_pair, mem_setOf_eq, mem_prod,
          scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, hL_eq, hR_eq,
          bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply]
        constructor
        · rintro ⟨h1, s, hs⟩
          exact ⟨h1, s, by simpa only [inv_mul_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left hs (inv_pos.mpr hc)⟩
        · rintro ⟨h1, s, hs⟩
          exact ⟨h1, s, by simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left hs hc⟩
      rw [hPreEq, freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance]
      refine avoidingUnitBridge_twoWall_cut_event_le_of_ae a_d b_d hu01 continuous_const continuous_const
        hPairM (Eventually.of_forall fun o _ hPosSeg => ?_)
      by_cases ho : ∀ k : Fin (m' + 1),
          Γ u₀ (k.val + padding) ≤ c * exteriorLeftEndpoint o (subblockPick hSub k) ∧
          Γ u₁ (k.val + padding) ≤ c * exteriorRightEndpoint o (subblockPick hSub k)
      · have hSec : {p | (o, p) ∈ G_pair} = {p | ∃ s : UnitTime, p i s < c⁻¹ * thr} := by
          ext p; simp only [G_pair, mem_setOf_eq, mem_prod, ho, true_and, forall_const]
        have hBotCut : bridgeCutWall u₀ u₁ hu01.le (fun _ => (⊥ : EReal)) = fun _ => ⊥ := by ext s; rfl
        have hTopCut : bridgeCutWall u₀ u₁ hu01.le (fun _ => (⊤ : EReal)) = fun _ => ⊤ := by ext s; rfl
        rw [hSec, hBotCut, hTopCut, twoWallAvoidingSegmentBridge_map_scale (sub_pos.mpr hu01) o
          continuous_const continuous_const,
          scaleERealWall_bot _ (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hu01))),
          scaleERealWall_top _ (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hu01)))]
        have hFMeas : MeasurableSet {p : BridgeFamily n | ∃ s : UnitTime, p i s < c⁻¹ * thr} := by
          have hEq : {p : BridgeFamily n | ∃ s : UnitTime, p i s < c⁻¹ * thr} =
              ⋃ s : UnitTime, {p : BridgeFamily n | p i s < c⁻¹ * thr} := by ext p; simp
          rw [hEq]
          exact (isOpen_iUnion fun s => isOpen_lt
            ((continuous_eval_const s).comp (continuous_apply i)) continuous_const).measurableSet
        rw [Measure.map_apply (continuous_scaleBridgeFamily _).measurable hFMeas]
        let c_d := Real.sqrt ((u₁ : ℝ) - (u₀ : ℝ))
        have hcdEq : c_d = c_seg := congrArg Real.sqrt hdu
        have hcdPos : 0 < c_d := Real.sqrt_pos.mpr (sub_pos.mpr hu01)
        let x_o := segmentEndpointNormalizer c_d o
        let y_o := segmentRightEndpointNormalizer c_d o
        have hAccO : 0 < independentUnitBridges x_o y_o
            (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
          rw [unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered]
          have hPreO : scaleBridgeFamily c_d ⁻¹' unitBridgeAvoidanceEvent (n := n) (fun _ => ⊥) (fun _ => ⊤) =
              freeBridgeOrdered n := by
            ext p; simp only [mem_preimage, unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered,
              mem_freeBridgeOrdered, scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul,
              mul_lt_mul_iff_right₀ hcdPos]
          rw [← hPreO, ← Measure.map_apply (continuous_scaleBridgeFamily c_d).measurable
            (measurableSet_unitBridgeAvoidanceEvent continuous_const continuous_const),
            ← segmentIndependentBridgeMeasure_map_scale (sub_pos.mpr hu01) o]
          simpa only [hBotCut, hTopCut] using hPosSeg
        let a' : Fin (m' + 1) → ℝ := fun k => c_sub⁻¹ * Γ u₀ (k.val + padding)
        let b' : Fin (m' + 1) → ℝ := fun k => c_sub⁻¹ * Γ u₁ (k.val + padding)
        have hSepA' : ∀ k₁ k₂ : Fin (m' + 1), k₁ < k₂ → a' k₂ + sep / c_sub ≤ a' k₁ := by
          intro k₁ k₂ hk
          have hS := hSepMesh ⟨r.val, by omega⟩ (k₁.val + padding) (k₂.val + padding)
            (by have : k₁.val < k₂.val := hk; omega) (by have := k₂.isLt; omega)
          calc a' k₂ + sep / c_sub = c_sub⁻¹ * (Γ u₀ (k₂.val + padding) + sep) := by dsimp only [a']; ring
            _ ≤ c_sub⁻¹ * Γ u₀ (k₁.val + padding) := mul_le_mul_of_nonneg_left hS (inv_pos.mpr hcSub).le
        have hSepB' : ∀ k₁ k₂ : Fin (m' + 1), k₁ < k₂ → b' k₂ + sep / c_sub ≤ b' k₁ := by
          intro k₁ k₂ hk
          have hS := hSepMesh ⟨r.val + 1, by omega⟩ (k₁.val + padding) (k₂.val + padding)
            (by have : k₁.val < k₂.val := hk; omega) (by have := k₂.isLt; omega)
          calc b' k₂ + sep / c_sub = c_sub⁻¹ * (Γ u₁ (k₂.val + padding) + sep) := by dsimp only [b']; ring
            _ ≤ c_sub⁻¹ * Γ u₁ (k₁.val + padding) := mul_le_mul_of_nonneg_left hS (inv_pos.mpr hcSub).le
        have hHalfSub : ((m' + 1 : ℕ) : ℝ) * C_tail * Real.exp (-((sep / c_sub) / 4) ^ 2 / 2) ≤ 1 / 2 := by
          have hle : ((m' + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m' + 1 ≤ n by omega)
          have hEqDiv : (sep / c_sub) / 4 = sep / (4 * c_sub) := by ring
          rw [hEqDiv]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hC.le)
            (Real.exp_nonneg _)).trans hHalf
        obtain ⟨hAccHalf', hOsc'⟩ := freeOrderedBridge_separated_oscillation_le
          (div_pos hsep hcSub) hC hTail hSepA' hSepB' hHalfSub
        have hAcc' : 0 < independentUnitBridges a' b'
            (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
          rw [unitBridgeAvoidanceEvent_bot_top_eq_freeBridgeOrdered]
          exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hAccHalf'
        let g_c : UnitPath := ContinuousMap.const UnitTime (c_sub⁻¹ * thr)
        have hPreL : scaleBridgeFamily c_d ⁻¹' {p : BridgeFamily n | ∃ s : UnitTime, p i s < c⁻¹ * thr} =
            univ ∩ {p : BridgeFamily n | ∃ s : UnitTime, p (subblockPick hSub i_sub) s < g_c s} := by
          ext p
          rw [hPickI, univ_inter]
          simp only [mem_preimage, mem_setOf_eq, scaleBridgeFamily, ContinuousMap.smul_apply,
            smul_eq_mul, g_c, ContinuousMap.const_apply]
          have hInvProd : c_d⁻¹ * (c⁻¹ * thr) = c_sub⁻¹ * thr := by
            rw [← mul_assoc, ← mul_inv, hcdEq, mul_comm c_seg c, hcProd]
          constructor <;> rintro ⟨s, hs⟩ <;> refine ⟨s, ?_⟩
          · rw [← hInvProd]; simpa only [inv_mul_cancel_left₀ hcdPos.ne'] using
              mul_lt_mul_of_pos_left hs (inv_pos.mpr hcdPos)
          · rw [← hInvProd] at hs; simpa only [mul_inv_cancel_left₀ hcdPos.ne'] using
              mul_lt_mul_of_pos_left hs hcdPos
        rw [hPreL]
        have hDomA : a' ≤ (fun k => x_o (subblockPick hSub k)) := fun k => by
          have h1 := mul_le_mul_of_nonneg_left (ho k).1 (inv_pos.mpr hcSub).le
          have hEqL : c_sub⁻¹ * (c * exteriorLeftEndpoint o (subblockPick hSub k)) = x_o (subblockPick hSub k) := by
            dsimp only [x_o, segmentEndpointNormalizer]
            rw [← hcProd, ← hcdEq]; field_simp [hc.ne', hcdPos.ne']
          rwa [hEqL] at h1
        have hDomB : b' ≤ (fun k => y_o (subblockPick hSub k)) := fun k => by
          have h1 := mul_le_mul_of_nonneg_left (ho k).2 (inv_pos.mpr hcSub).le
          have hEqR : c_sub⁻¹ * (c * exteriorRightEndpoint o (subblockPick hSub k)) = y_o (subblockPick hSub k) := by
            dsimp only [y_o, segmentRightEndpointNormalizer]
            rw [← hcProd, ← hcdEq]; field_simp [hc.ne', hcdPos.ne']
          rwa [hEqR] at h1
        have hWalls : ∀ p ∈ (univ : Set (BridgeFamily n)),
            (fun _ => ⊥) ≤ subblockLowerWall hSub (fun _ => ⊥) p ∧
            (fun _ => ⊤) ≤ subblockUpperWall hSub (fun _ => ⊤) p := fun p _ => by
          refine ⟨fun _ => bot_le, ?_⟩
          unfold subblockUpperWall; rw [dif_neg (lt_irrefl 0)]
        have hStep := twoWall_subblock_lowerCrossing_le hSub continuous_const continuous_const hAccO
          continuous_const continuous_const hAcc' hDomA hDomB MeasurableSet.univ (fun _ _ => Iff.rfl)
          hWalls i_sub g_c
        refine hStep.trans ?_
        rw [← freeOrderedBridgeMeasure_eq_normalized_unitBridgeAvoidance]
        have hComplEq : (bridgeProfile true i_sub g_c)ᶜ =
            {p : Block m' | ∃ t : UnitTime, p i_sub t < min (a' i_sub) (b' i_sub) - η_osc / c_sub} := by
          ext p
          simp only [mem_compl_iff, bridgeProfile, ↓reduceIte, not_forall, not_le, mem_setOf_eq,
            g_c, ContinuousMap.const_apply, thr, a', b', i_sub]
          have hMin : min (c_sub⁻¹ * Γ u₀ (i.val + padding)) (c_sub⁻¹ * Γ u₁ (i.val + padding)) -
              η_osc / c_sub = c_sub⁻¹ * (min (Γ u₀ (i.val + padding)) (Γ u₁ (i.val + padding)) - η_osc) := by
            rw [← mul_min_of_nonneg _ _ (inv_pos.mpr hcSub).le]; ring
          rw [hMin]
        rw [hComplEq]
        exact (hOsc' i_sub (div_nonneg hη hcSub.le)).2
      · have hSec : {p | (o, p) ∈ G_pair} = ∅ := by
          ext p; simp only [G_pair, mem_setOf_eq, mem_prod, ho, false_and, mem_empty_iff_false]
        rw [hSec, measure_empty]; exact bot_le
    · have hEmpty : G_mesh ∩ L_ev r i = ∅ := by
        ext p; simp only [L_ev, mem_inter_iff, mem_setOf_eq, hi, false_and, and_false, mem_empty_iff_false]
      rw [hEmpty, measure_empty]; exact bot_le
  have hUnionSub : B_bad ⊆ G_meshᶜ ∪ ⋃ r : Fin M, ⋃ i : Fin n, ((G_mesh ∩ U_ev r i) ∪ (G_mesh ∩ L_ev r i)) := by
    intro p hp
    by_cases hpG : p ∈ G_mesh
    · right
      rcases mem_iUnion.mp hp with ⟨r, hr⟩
      rcases mem_iUnion.mp hr with ⟨i, hi⟩
      refine mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨i, ?_⟩⟩
      rcases hi with hU | hL
      · exact Or.inl ⟨hpG, hU⟩
      · exact Or.inr ⟨hpG, hL⟩
    · exact Or.inl hpG
  calc D B_bad
      ≤ D G_meshᶜ + D (⋃ r : Fin M, ⋃ i : Fin n, ((G_mesh ∩ U_ev r i) ∪ (G_mesh ∩ L_ev r i))) :=
        (measure_mono hUnionSub).trans (measure_union_le _ _)
    _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) * p_mesh +
          ∑ r : Fin M, ∑ i : Fin n, (D (G_mesh ∩ U_ev r i) + D (G_mesh ∩ L_ev r i)) := by
        refine add_le_add hMeshBad ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun r _ => ?_))
        exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => measure_union_le _ _)
    _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) * p_mesh + ∑ _r : Fin M, ∑ _i : Fin n, (tail + tail) :=
        add_le_add_right (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun i _ =>
          add_le_add (hUpBound r i) (hLoBound r i)) _
    _ = ((M + 1 : ℕ) : ℝ≥0∞) * p_mesh + ((2 * M * n : ℕ) : ℝ≥0∞) * tail := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        rw [← two_mul]
        push_cast
        ring

end

end AggarwalHuang
