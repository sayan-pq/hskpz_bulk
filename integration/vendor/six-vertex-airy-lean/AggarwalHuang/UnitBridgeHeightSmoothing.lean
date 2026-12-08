import AggarwalHuang.UnitBridgeHeightCoupling
import AggarwalHuang.BridgeUnitTransforms

/-!
# Quantitative comparison of finitely many bridge heights
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal ProbabilityTheory Topology BigOperators

noncomputable section

private theorem integrable_avoidingUnitBridge_eval {n : ℕ} (x y : Fin (n+1) → ℝ) (f : UnitPath)
    (hP : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (i : Fin (n+1)) (t : UnitTime) :
    Integrable (fun p : Block n => p i t)
      (normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))) := by
  let F (p : UnitPath) := p t
  have hF : Measurable F := (continuous_eval_const (x := t)).measurable
  have hMap := brownianUnitBridgeFromTo_linearCombination_gaussian (x i) (y i)
    (fun _ : Fin 1 => t) (fun _ => 1)
  have hMap' : (brownianUnitBridgeFromTo (x i) (y i)).map F =
      gaussianReal (unitChord (x i) (y i) t) (min (t:ℝ) (t:ℝ)-(t:ℝ)*(t:ℝ)).toNNReal := by
    simpa [F] using hMap
  have hGauss : Integrable id ((brownianUnitBridgeFromTo (x i) (y i)).map F) := by
    rw [hMap']
    exact (memLp_one_iff_integrable).mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
  have hFInt := (integrable_map_measure measurable_id.aestronglyMeasurable hF.aemeasurable).mp hGauss
  have hEval := measurePreserving_eval (fun j => brownianUnitBridgeFromTo (x j) (y j)) i
  have hInt : Integrable (fun p : Block n => p i t) (independentUnitBridges x y) :=
    hEval.integrable_comp_of_integrable hFInt
  exact hInt.restrict.smul_measure (ENNReal.inv_ne_top.mpr hP.ne')

/-- Monotone wall and endpoint perturbations bounded by a common chord change selected
bridge heights by at most the displayed sum of chord values in expectation. -/
theorem exists_unitBridgeHeightCoupling_finiteSite_smoothing
    {n q : ℕ} {x y x' y' : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : x ≤ x') (hY : y ≤ y') (f g : UnitPath) (hW : ∀ t, f t ≤ g t)
    {c d : ℝ} (hX' : ∀ i, x' i ≤ x i+c) (hY' : ∀ i, y' i ≤ y i+d)
    (hW' : ∀ t, g t ≤ f t+unitChord c d t)
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (hQ : 0 < independentUnitBridges x' y'
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)))
    (sites : Fin q → Fin (n+1) × UnitTime) {e : ℝ} (he : 0 < e) :
    ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst = normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) ∧
      π.toMeasure.snd = normalizedRestriction (independentUnitBridges x' y')
        (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)) ∧
      (∀ᵐ p ∂π.toMeasure, ∀ (i : Fin (n+1)) (t : UnitTime), p.1 i t ≤ p.2 i t) ∧
      π.toMeasure {p | ¬ ∀ j,
        |p.2 (sites j).1 (sites j).2 - p.1 (sites j).1 (sites j).2| ≤ e} ≤
        ENNReal.ofReal ((∑ j, unitChord c d (sites j).2)/e) := by
  let E (a : UnitPath) := unitBridgeAvoidanceEvent (n := n+1) (fun u => (a u : EReal)) (fun _ => ⊤)
  let μ := normalizedRestriction (independentUnitBridges x y) (E f)
  let ν := normalizedRestriction (independentUnitBridges x' y') (E g)
  let X := fun i => x i+c
  let Y := fun i => y i+d
  let h := f+unitChord c d
  let ω := normalizedRestriction (independentUnitBridges X Y) (E h)
  let S := unitBlockChordShift (n := n+1) (unitChord c d)
  have hS : Measurable S := (continuous_unitBlockChordShift _).measurable
  have hUncond : (independentUnitBridges x y).map S = independentUnitBridges X Y :=
    independentUnitBridges_map_chordShift x y c d
  have hPre : S ⁻¹' E h = E f := by
    ext p
    simp only [S,E,h,mem_preimage,unitBridgeAvoidanceEvent,unitBlockChordShift,mem_setOf_eq,
      ContinuousMap.add_apply,EReal.coe_lt_coe_iff,EReal.coe_lt_top,and_true,add_lt_add_iff_right]
  have hShiftPos : 0 < independentUnitBridges X Y (E h) := by
    have hMeas : MeasurableSet (E h) := measurableSet_unitBridgeAvoidanceEvent
      (continuous_coe_real_ereal.comp h.continuous) continuous_const
    rw [← hUncond, Measure.map_apply hS hMeas,hPre]
    exact hP
  have hShift : μ.map S = ω := avoidingUnitBridge_map_chordShift x y f c d
  letI : IsProbabilityMeasure μ := cond_isProbabilityMeasure hP.ne'
  obtain ⟨π,hπL,hπR,hπ⟩ := exists_unitBridgeHeightCoupling hx hy hx' hy' hX hY f g hW hP hQ
  obtain ⟨γ,hγL,hγR,hγ⟩ := exists_unitBridgeHeightCoupling hx' hy'
    (fun _ _ hr => add_lt_add_left (hx hr) c) (fun _ _ hr => add_lt_add_left (hy hr) d)
    hX' hY' g h (by simpa only [h,ContinuousMap.add_apply] using hW') hQ hShiftPos
  let F (j : Fin q) (p : Block n) := p (sites j).1 (sites j).2
  let D (j : Fin q) (p : Block n × Block n) := F j p.2-F j p.1
  let Z (p : Block n × Block n) := ∑ j, D j p
  have hEval (j : Fin q) : Measurable (F j) :=
    (continuous_eval_const (x := (sites j).2)).measurable.comp (measurable_pi_apply (sites j).1)
  have hIntL (j : Fin q) : Integrable (F j) μ :=
    integrable_avoidingUnitBridge_eval x y f hP _ _
  have hIntR (j : Fin q) : Integrable (F j) ν :=
    integrable_avoidingUnitBridge_eval x' y' g hQ _ _
  have hIntU (j : Fin q) : Integrable (F j) ω :=
    integrable_avoidingUnitBridge_eval X Y h hShiftPos _ _
  have hLift {τ : Measure (Block n × Block n)} {P : Measure (Block n)}
      {p : Block n × Block n → Block n} (hp : Measurable p)
      (hP : τ.map p = P) (j : Fin q) (hInt : Integrable (F j) P) :
      Integrable (fun z => F j (p z)) τ :=
    (integrable_map_measure (hEval j).aestronglyMeasurable hp.aemeasurable).mp (hP.symm ▸ hInt)
  have hEval' {τ : Measure (Block n × Block n)} {P : Measure (Block n)}
      {p : Block n × Block n → Block n} (hp : Measurable p) (hP : τ.map p = P) (j : Fin q) :
      (∫ z, F j (p z) ∂τ) = ∫ z, F j z ∂P := by
    rw [← hP]
    exact (integral_map hp.aemeasurable (hEval j).aestronglyMeasurable).symm
  have hD (j : Fin q) : Integrable (D j) π.toMeasure :=
    (hLift measurable_snd hπR j (hIntR j)).sub (hLift measurable_fst hπL j (hIntL j))
  have hMeanOne (j : Fin q) : (∫ z, D j z ∂π.toMeasure) ≤ unitChord c d (sites j).2 := by
    have hCompare := integral_mono_ae (hLift measurable_fst hγL j (hIntR j))
      (hLift measurable_snd hγR j (hIntU j)) (hγ.mono fun z hz => hz _ _)
    rw [hEval' measurable_fst hγL j,hEval' measurable_snd hγR j] at hCompare
    have hI : (∫ p, F j p ∂ω) = (∫ p, F j p ∂μ) + unitChord c d (sites j).2 := by
      rw [← hShift,integral_map hS.aemeasurable (hEval j).aestronglyMeasurable]
      change (∫ p, F j p+unitChord c d (sites j).2 ∂μ) = _
      rw [integral_add (hIntL j) (integrable_const _),integral_const,measureReal_def,
        measure_univ,ENNReal.toReal_one,one_smul]
    rw [hI] at hCompare
    unfold D
    rw [integral_sub (hLift measurable_snd hπR j (hIntR j)) (hLift measurable_fst hπL j (hIntL j)),
      hEval' measurable_snd hπR j,hEval' measurable_fst hπL j]
    linarith
  have hI : Integrable Z π.toMeasure := integrable_finsetSum _ fun j _ => hD j
  have hMean : (∫ z, Z z ∂π.toMeasure) ≤ ∑ j, unitChord c d (sites j).2 := by
    unfold Z
    rw [integral_finsetSum _ fun j _ => hD j]
    exact Finset.sum_le_sum fun j _ => hMeanOne j
  refine ⟨π,hπL,hπR,hπ,?_⟩
  have hSub : ∀ᵐ z ∂π.toMeasure, (¬ ∀ j, |D j z| ≤ e) → e < Z z := by
    filter_upwards [hπ] with z hz hBad
    push_neg at hBad
    obtain ⟨j,hj⟩ := hBad
    have hD₀ (i : Fin q) : 0 ≤ D i z := sub_nonneg.mpr (hz (sites i).1 (sites i).2)
    rw [abs_of_nonneg (hD₀ j)] at hj
    exact hj.trans_le (Finset.single_le_sum (fun i _ => hD₀ i) (Finset.mem_univ j))
  refine (measure_mono_ae
    (show {z | ¬ ∀ j, |D j z| ≤ e} ≤ᵐ[π.toMeasure] {z | e < Z z} from hSub)).trans ?_
  have hNN : 0 ≤ᵐ[π.toMeasure] fun z => Z z/e :=
    hπ.mono fun z hz => div_nonneg (Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hz _ _))) he.le
  refine ((hI.div_const e).measure_le_integral hNN (s := {z | e < Z z})
    (fun z hz => (le_div_iff₀ he).mpr (by simpa using (show e ≤ Z z from hz.le)))).trans ?_
  rw [integral_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hMean he.le)

end
end AggarwalHuang
