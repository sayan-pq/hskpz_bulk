import AggarwalHuang.BridgeHeightComparison
import AggarwalHuang.BridgeAssociation

/-!
# One-point upper tails under ordered bridge boundaries
-/

namespace AggarwalHuang

open Set Filter MeasureTheory SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

/-- Moving either endpoint or wall up increases the conditional probability
of lying at or above a fixed height at one site. -/
theorem unitBridgeAvoidance_upperTail_compare {n : ℕ} {a a' b b' : Fin n → ℝ}
    (ha : a ≤ a') (hb : b ≤ b') {l l' u u' : UnitTime → EReal}
    (hl : Continuous l) (hl' : Continuous l') (hu : Continuous u) (hu' : Continuous u')
    (hlo : l ≤ l') (hup : u ≤ u') (i : Fin n) (t : UnitTime) (x : ℝ)
    (hE : 0 < independentUnitBridges a b (unitBridgeAvoidanceEvent l u))
    (hE' : 0 < independentUnitBridges a' b' (unitBridgeAvoidanceEvent l' u')) :
    let H : Set (BridgeFamily n) := {p | x ≤ p i t}
    let μ := independentUnitBridges a b
    let ν := independentUnitBridges a' b'
    μ (H ∩ unitBridgeAvoidanceEvent l u) / μ (unitBridgeAvoidanceEvent l u) ≤
      ν (H ∩ unitBridgeAvoidanceEvent l' u') / ν (unitBridgeAvoidanceEvent l' u') := by
  classical
  intro H μ ν
  let E := unitBridgeAvoidanceEvent (n := n) l u
  let E' := unitBridgeAvoidanceEvent (n := n) l' u'
  let sites : Fin 1 → Fin n × UnitTime := fun _ => (i,t)
  let F (j : ℕ) (z : Fin 1 → ℝ) := closedRamp j (z 0 - x)
  have hF (j : ℕ) : Continuous (F j) :=
    continuous_const.min <| continuous_const.max <| continuous_const.add <|
      continuous_const.mul <| (continuous_apply (0 : Fin 1)).sub continuous_const
  have hFm (j : ℕ) : Monotone (F j) :=
    fun z w h => clipUnit_mono (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (h 0) _) (Nat.cast_nonneg j)) _)
  have hFI (j : ℕ) (z : Fin 1 → ℝ) : F j z ∈ Icc 0 1 :=
    ⟨clipUnit_nonneg _,clipUnit_le_one _⟩
  have hmH : MeasurableSet H :=
    measurableSet_le measurable_const ((continuous_eval_const t).measurable.comp (measurable_pi_apply i))
  have hn (j : ℕ) := unitBridgeAvoidance_expectation_compare ha hb hl hl' hu hu'
    hlo hup sites (F j) (hF j) (hFm j) (hFI j)
  have hLim (ρ : Measure (BridgeFamily n)) [IsFiniteMeasure ρ] (W : Set (BridgeFamily n)) :
      Tendsto (fun j => ∫ p in W, F j (bridgeSites sites p) ∂ρ) atTop (𝓝 ((ρ.restrict W).real H)) := by
    rw [← integral_indicator_one hmH]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => ((hF j).comp (continuous_bridgeSites sites)).measurable.aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro j
      exact ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hFI _ _).1]
        exact (hFI _ _).2
    · apply ae_of_all
      intro p
      simpa [H, F, bridgeSites, sites, sub_nonneg, Set.indicator_apply] using
        tendsto_closedRamp (p i t - x)
  have hL := hLim μ E
  have hR := hLim ν E'
  simp only [integral_const, smul_eq_mul, mul_one] at hn
  have h := le_of_tendsto_of_tendsto (hL.mul tendsto_const_nhds) (tendsto_const_nhds.mul hR)
    (Eventually.of_forall hn)
  rw [measureReal_restrict_apply hmH, measureReal_restrict_apply hmH] at h
  have hd (ρ : Measure (BridgeFamily n)) [IsFiniteMeasure ρ] (W : Set (BridgeFamily n))
      (hW : 0 < ρ W) : (ρ (H ∩ W) / ρ W).toReal = ρ.real (H ∩ W) / ρ.real W := by
    rw [ENNReal.toReal_div]
    rfl
  have hm : μ (H ∩ E) / μ E ≠ ∞ :=
    ENNReal.div_ne_top (measure_ne_top _ _) hE.ne'
  have hm' : ν (H ∩ E') / ν E' ≠ ∞ :=
    ENNReal.div_ne_top (measure_ne_top _ _) hE'.ne'
  apply (ENNReal.toReal_le_toReal hm hm').mp
  rw [hd μ E hE, hd ν E' hE']
  apply (div_le_div_iff₀
    (ENNReal.toReal_pos hE.ne' (measure_ne_top _ _))
    (ENNReal.toReal_pos hE'.ne' (measure_ne_top _ _))).mpr
  have h' : (μ (H ∩ E)).toReal * (ν E').toReal ≤
      (μ E).toReal * (ν (H ∩ E')).toReal := by
    simpa only [measureReal_def, Measure.restrict_apply_univ] using h
  exact h'.trans_eq (mul_comm _ _)

end

end AggarwalHuang
