import AggarwalHuang.DysonSquareRootStrictUpper
import AggarwalHuang.DysonEmpiricalPerturbation
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Passing uniform Dyson gap bounds to coincident starting particles
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

private theorem exists_weakened_upperOrthant {k : ℕ} (μ : Measure (Fin k → ℝ))
    [IsFiniteMeasure μ] (r : Fin k → ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ r' : Fin k → ℝ, (∀ i, r' i < r i) ∧ μ (Ici r') ≤ μ (Ici r)+ENNReal.ofReal q := by
  let δ (j : ℕ) := (1:ℝ)/((j:ℝ)+1)
  let R (j : ℕ) (i : Fin k) := r i-δ j
  have hδ (j : ℕ) : 0 < δ j := by dsimp only [δ]; positivity
  have hDT : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAnti : Antitone (fun j : ℕ => Ici (R j)) := by
    intro a b hab
    apply Ici_subset_Ici.mpr
    intro i
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hab) 1)) _
  have hEq : (⋂ j : ℕ, Ici (R j)) = Ici r := by
    ext v
    simp only [mem_iInter,mem_Ici,Pi.le_def]
    constructor
    · intro hv i
      have hT : Tendsto (fun j : ℕ => R j i) atTop (𝓝 (r i)) := by
        simpa only [sub_zero] using hDT.const_sub (r i)
      exact le_of_tendsto hT (Eventually.of_forall fun j => hv j i)
    · intro hv j i
      exact (sub_le_self _ (hδ j).le).trans (hv i)
  have hT := tendsto_measure_iInter_atTop (μ := μ) (s := fun j : ℕ => Ici (R j))
    (fun _ => measurableSet_Ici.nullMeasurableSet) hAnti ⟨0,measure_ne_top _ _⟩
  rw [hEq] at hT
  have hLT := ENNReal.lt_add_right (measure_ne_top μ (Ici r)) (ENNReal.ofReal_pos.mpr hq).ne'
  obtain ⟨j,hj⟩ := (hT.eventually_lt_const hLT).exists
  exact ⟨R j,fun _ => sub_lt_self _ (hδ j),hj.le⟩

private theorem isOpen_dysonGapObservation_strictUpper {m k : ℕ} (scale : ℝ) (hk : k ≤ m)
    (r : Fin k → ℝ) : IsOpen {y : Fin (m+1) → ℝ | ∀ i, r i < dysonGapObservation scale hk y i} := by
  rw [show {y : Fin (m+1) → ℝ | ∀ i, r i < dysonGapObservation scale hk y i} =
    ⋂ i : Fin k, {y : Fin (m+1) → ℝ | r i < dysonGapObservation scale hk y i} by ext y; simp]
  refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
  unfold dysonGapObservation
  exact continuous_const.mul ((continuous_apply _).sub (continuous_apply _))

theorem dysonMotionMeasure_gapIci_le_of_approx_upper {m k : ℕ} (hk : k ≤ m)
    {t : ℝ} (ht : 0 < t) (x : closedChamber (m+1)) (scale : ℝ)
    (r r' : Fin k → ℝ) (hr : ∀ i, r' i < r i) {Q : ℝ≥0∞}
    (hApprox : ∀ᶠ j : ℕ in atTop,
      dysonMotionMeasure t ⟨(strictBridgeEndpointApprox x j).val,(strictBridgeEndpointApprox x j).property.monotone⟩
        (dysonGapObservation scale hk ⁻¹' Ici r') ≤ Q) :
    dysonMotionMeasure t x (dysonGapObservation scale hk ⁻¹' Ici r) ≤ Q := by
  let y (j : ℕ) : closedChamber (m+1) :=
    ⟨(strictBridgeEndpointApprox x j).val,(strictBridgeEndpointApprox x j).property.monotone⟩
  let G := {z : Fin (m+1) → ℝ | ∀ i, r' i < dysonGapObservation scale hk z i}
  have hX : Tendsto y atTop (𝓝 x) := tendsto_subtype_rng.mpr (tendsto_strictBridgeEndpointApprox x)
  have hL := ((continuous_dysonMotionLaw ht).tendsto x).comp hX
  have hOpen := isOpen_dysonGapObservation_strictUpper scale hk r'
  have hLower := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL hOpen
  have hSub : dysonGapObservation scale hk ⁻¹' Ici r ⊆ G := fun y hy i => (hr i).trans_le (hy i)
  have hSub' : G ⊆ dysonGapObservation scale hk ⁻¹' Ici r' := fun y hy i => (hy i).le
  refine (measure_mono hSub).trans (hLower.trans (liminf_le_of_frequently_le' ?_))
  exact (hApprox.mono fun j hj => (measure_mono hSub').trans hj).frequently

theorem eventually_squareRootDysonEmpirical_strictBridgeEndpointApprox {m : ℕ}
    (x : closedChamber (m+1)) {η δ : ℝ} (hx : HasSquareRootDysonEmpirical η x.val) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop,
      HasSquareRootDysonEmpirical (η+max 1 (3/dysonSquareRootCutoff)*δ)
        (strictBridgeEndpointApprox x j).val := by
  have hEach (i : Fin (m+1)) : Tendsto
      (fun j : ℕ => (strictBridgeEndpointApprox x j).val i/criticalCount m)
      atTop (𝓝 (x.val i/criticalCount m)) :=
    ((tendsto_pi_nhds.mp (tendsto_strictBridgeEndpointApprox x)) i).div_const _
  have hClose : ∀ᶠ j : ℕ in atTop,
      ∀ i, |(strictBridgeEndpointApprox x j).val i/criticalCount m-x.val i/criticalCount m| ≤ δ :=
    eventually_all.mpr fun i => ((Metric.tendsto_nhds.mp (hEach i)) δ hδ).mono (
      fun j hj => by simpa only [Real.dist_eq] using hj.le)
  exact hClose.mono fun j hj => hasSquareRootDysonEmpirical_of_close hx hδ.le hj

theorem hasSquareRootDysonUpperLimit_of_strict {A : ProbabilityMeasure Ensemble}
    (h : HasStrictSquareRootDysonUpperLimit A) : HasSquareRootDysonUpperLimit A := by
  intro t ht η hη k r q hq
  obtain ⟨r',hr,hBound⟩ := exists_weakened_upperOrthant (airyGapLaw A k) r (half_pos hq)
  let δ (m : ℕ) := (1:ℝ)/((m:ℝ)+1)
  let ζ (m : ℕ) := η m + max 1 (3/dysonSquareRootCutoff)*δ m
  have hδ (m : ℕ) : 0 < δ m := by unfold δ; positivity
  have hζ : Tendsto ζ atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using hη.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (max 1 (3/dysonSquareRootCutoff)))
  filter_upwards [h t ht ζ hζ k r' (q/2) (half_pos hq)] with m hm
  intro hk x hx
  let T := t*criticalCount m
  let s := criticalDysonScale t/criticalTimeScale m
  have hT : 0 < T := mul_pos ht.1 (criticalCount_pos _)
  refine (dysonMotionMeasure_gapIci_le_of_approx_upper hk hT x s r r' hr
    (Q := airyGapLaw A k (Ici r')+ENNReal.ofReal (q/2)) ?_).trans ?_
  · filter_upwards [eventually_squareRootDysonEmpirical_strictBridgeEndpointApprox x hx (hδ m)]
      with j hj
    exact hm hk (strictBridgeEndpointApprox x j) hj
  · refine (add_le_add_left hBound _).trans_eq ?_
    rw [add_assoc,← ENNReal.ofReal_add (half_pos hq).le (half_pos hq).le,
      show q/2+q/2 = q by ring]

theorem hasSquareRootDysonUpperLimit_of_Airy {A : ProbabilityMeasure Ensemble}
    (hA : SixVertexJams.Airy.IsStationaryAiryLaw (A : Measure Ensemble)) :
    HasSquareRootDysonUpperLimit A :=
  hasSquareRootDysonUpperLimit_of_strict (hasStrictSquareRootDysonUpperLimit_of_Airy A hA)

end
end AggarwalHuang
