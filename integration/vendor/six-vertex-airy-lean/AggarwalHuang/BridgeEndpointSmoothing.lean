import AggarwalHuang.BridgeUnitTransforms
import SixVertexJams.BrownianBridgeMonotonicity
import SixVertexJams.FreeFermionRows

/-!
# Quantitative endpoint smoothing from ordered height couplings

Two monotone comparisons bound the mean increase in each ordinate
by the common affine chord. A Markov estimate then bounds the
probability that any ordinate changes by more than the tolerance.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal BigOperators

noncomputable section

private theorem freeBridge_eq_normalized {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) :
    (freeBrownianBlockLaw x y hx hy : Measure (Block m)) =
      normalizedRestriction (independentUnitBridges x y) (freeBlockOrdered m) := by
  let μ := independentUnitBridges x y
  let E := freeBlockOrdered m
  let ρ : FiniteMeasure (Block m) := ⟨μ.restrict E, inferInstance⟩
  have hPos := independentUnitBridges_freeBlockOrdered_pos hx hy
  have hρ0 : ρ ≠ 0 := by
    intro h
    have he := congrArg (fun w : FiniteMeasure (Block m) => (w : Measure (Block m)) univ) h
    change μ.restrict E univ = 0 at he
    rw [Measure.restrict_apply_univ] at he
    exact hPos.ne' he
  change (ρ.normalize : Measure (Block m)) = _
  rw [ρ.toMeasure_normalize_eq_of_nonzero hρ0,normalizedRestriction]
  have hMass : (ρ.mass⁻¹ : ℝ≥0) = ((μ E).toNNReal)⁻¹ := by
    rw [← Measure.restrict_apply_univ]
    rfl
  ext1 S _
  rw [Measure.coe_nnreal_smul_apply, Measure.smul_apply, hMass,
    ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨hPos.ne',measure_ne_top _ _⟩),
    ENNReal.coe_toNNReal (measure_ne_top _ _), smul_eq_mul]
  rfl

theorem freeBrownianBlockLaw_map_rightShift {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (d : ℝ) :
    (freeBrownianBlockLaw x y hx hy : Measure (Block m)).map
      (unitBlockChordShift (unitChord 0 d)) =
      freeBrownianBlockLaw x (fun j => y j+d) hx (fun _ _ h => add_lt_add_left (hy h) d) := by
  let S := unitBlockChordShift (n := m+1) (unitChord 0 d)
  have hPre : S ⁻¹' freeBlockOrdered m = freeBlockOrdered m := by
    ext Z
    simp only [mem_preimage,mem_freeBlockOrdered,S,unitBlockChordShift,
      ContinuousMap.add_apply,add_lt_add_iff_right]
  change (freeBrownianBlockLaw x y hx hy : Measure (Block m)).map S = _
  have hy' : StrictAnti (fun j => y j + d) := fun _ _ h => add_lt_add_left (hy h) d
  change (freeBrownianBlockLaw x y hx hy).toMeasure.map S =
    (freeBrownianBlockLaw x (fun j => y j + d) hx hy').toMeasure
  rw [freeBridge_eq_normalized hx hy, freeBridge_eq_normalized hx hy', ← hPre,
    normalizedRestriction_map (continuous_unitBlockChordShift _).measurable _
      (isOpen_freeBlockOrdered m).measurableSet]
  rw [show (independentUnitBridges x y).map S =
    independentUnitBridges x (fun j => y j+d) by
    simpa only [add_zero] using independentUnitBridges_map_chordShift x y 0 d,hPre]

private theorem integrable_freeBrownianBlock_eval {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (i : Fin (m+1)) (u : UnitTime) :
    Integrable (fun Z : Block m => Z i u) (freeBrownianBlockLaw x y hx hy : Measure (Block m)) := by
  let g (p : UnitPath) := p u
  have hg : Measurable g := (continuous_eval_const (x := u)).measurable
  have hMap := brownianUnitBridgeFromTo_linearCombination_gaussian (x i) (y i)
    (fun _ : Fin 1 => u) (fun _ => 1)
  have hMap' : (brownianUnitBridgeFromTo (x i) (y i)).map g =
      gaussianReal (unitChord (x i) (y i) u) (min (u:ℝ) (u:ℝ)-(u:ℝ)*(u:ℝ)).toNNReal := by
    simpa [g] using hMap
  have hGauss : Integrable id ((brownianUnitBridgeFromTo (x i) (y i)).map g) := by
    rw [hMap']
    exact (memLp_one_iff_integrable).mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
  have hgI := (integrable_map_measure (measurable_id.aestronglyMeasurable)
    hg.aemeasurable).mp hGauss
  have hEval := measurePreserving_eval (fun j => brownianUnitBridgeFromTo (x j) (y j)) i
  have hInt : Integrable (fun Z : Block m => Z i u) (independentUnitBridges x y) :=
    hEval.integrable_comp_of_integrable hgI
  rw [freeBridge_eq_normalized,normalizedRestriction]
  exact hInt.restrict.smul_measure (ENNReal.inv_ne_top.mpr
    (independentUnitBridges_freeBlockOrdered_pos hx hy).ne')

theorem exists_freeBrownianBlock_rightEndpoint_smoothing {m : ℕ} {x y v : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hv : StrictAnti v)
    {d : ℝ} (hLo : y ≤ v) (hHi : ∀ i, v i ≤ y i+d) (u : UnitTime) {e : ℝ} (he : 0 < e) :
    ∃ ρ : ProbabilityMeasure (Block m × Block m),
      (ρ : Measure (Block m × Block m)).fst = freeBrownianBlockLaw x v hx hv ∧
      (ρ : Measure (Block m × Block m)).snd = freeBrownianBlockLaw x y hx hy ∧
      (ρ : Measure (Block m × Block m)) {z | ¬ ∀ i, |z.1 i u-z.2 i u| ≤ e} ≤
        ENNReal.ofReal (((m:ℝ)+1)*(u:ℝ)*d/e) := by
  let μ : Measure (Block m) := freeBrownianBlockLaw x y hx hy
  let ν : Measure (Block m) := freeBrownianBlockLaw x v hx hv
  let w := fun i => y i+d
  have hw : StrictAnti w := fun _ _ h => add_lt_add_left (hy h) d
  let ω : Measure (Block m) := freeBrownianBlockLaw x w hx hw
  obtain ⟨ξ,hξ₁,hξ₂,hξOrder⟩ := freeBrownianBlockLaw_exists_orderedCoupling
    FreeFermion.weights FreeFermion.weights_admissible hx hy hx hv le_rfl hLo
  obtain ⟨ζ,hζ₁,hζ₂,hζOrder⟩ := freeBrownianBlockLaw_exists_orderedCoupling
    FreeFermion.weights FreeFermion.weights_admissible hx hv hx hw le_rfl hHi
  have h₁ : (ξ : Measure (Block m × Block m)).fst = μ := congrArg Subtype.val hξ₁
  have h₂ : (ξ : Measure (Block m × Block m)).snd = ν := congrArg Subtype.val hξ₂
  have h₃ : (ζ : Measure (Block m × Block m)).fst = ν := congrArg Subtype.val hζ₁
  have h₄ : (ζ : Measure (Block m × Block m)).snd = ω := congrArg Subtype.val hζ₂
  let D (i : Fin (m+1)) (z : Block m × Block m) := z.2 i u-z.1 i u
  let F (z : Block m × Block m) := ∑ i, D i z
  have hf (i : Fin (m+1)) : Measurable (fun p : Block m => p i u) :=
    (continuous_eval_const (x := u)).measurable.comp (measurable_pi_apply i)
  have hLift {τ : Measure (Block m × Block m)} {P : Measure (Block m)}
      {p : Block m × Block m → Block m} (hp : Measurable p)
      (hP : τ.map p = P) (i : Fin (m+1))
      (hInt : Integrable (fun q : Block m => q i u) P) :
      Integrable (fun q => p q i u) τ :=
    (integrable_map_measure (hf i).aestronglyMeasurable hp.aemeasurable).mp (hP.symm ▸ hInt)
  have hL (i : Fin (m+1)) := integrable_freeBrownianBlock_eval hx hy i u
  have hM (i : Fin (m+1)) := integrable_freeBrownianBlock_eval hx hv i u
  have hR (i : Fin (m+1)) := integrable_freeBrownianBlock_eval hx hw i u
  have hI (i : Fin (m+1)) : Integrable (D i) (ξ : Measure (Block m × Block m)) :=
    (hLift measurable_snd h₂ i (hM i)).sub (hLift measurable_fst h₁ i (hL i))
  have hEval {τ : Measure (Block m × Block m)} {P : Measure (Block m)}
      {p : Block m × Block m → Block m} (hp : Measurable p)
      (hP : τ.map p = P) (i : Fin (m+1)) :
      (∫ z, p z i u ∂τ) = ∫ z, z i u ∂P := by
    rw [← hP]
    exact (integral_map hp.aemeasurable (hf i).aestronglyMeasurable).symm
  have hΔ (i : Fin (m+1)) : (∫ z, D i z ∂(ξ : Measure (Block m × Block m))) ≤ (u:ℝ)*d := by
    have hComp := integral_mono_ae (hLift measurable_fst h₃ i (hM i))
      (hLift measurable_snd h₄ i (hR i)) (hζOrder.mono fun z hz => hz i u)
    rw [hEval measurable_fst h₃ i, hEval measurable_snd h₄ i] at hComp
    have hShift : (∫ p, p i u ∂ω) = (∫ p, p i u ∂μ)+(u:ℝ)*d := by
      have hLaw : μ.map (unitBlockChordShift (unitChord 0 d)) = ω :=
        freeBrownianBlockLaw_map_rightShift hx hy d
      rw [← hLaw,
        integral_map (continuous_unitBlockChordShift _).measurable.aemeasurable (hf i).aestronglyMeasurable]
      have heq : (fun z : Block m => unitBlockChordShift (unitChord 0 d) z i u) =
          fun z => z i u+(u:ℝ)*d := by
        funext z
        simp [unitBlockChordShift,unitChord_apply,mul_comm]
      rw [heq, integral_add (hL i) (integrable_const _)]
      simp [μ]
    rw [hShift] at hComp
    unfold D
    rw [integral_sub (hLift measurable_snd h₂ i (hM i)) (hLift measurable_fst h₁ i (hL i)),
      hEval measurable_snd h₂ i,hEval measurable_fst h₁ i]
    exact sub_le_iff_le_add'.mpr hComp
  have hF : Integrable F (ξ : Measure (Block m × Block m)) := integrable_finsetSum _ (fun i _ => hI i)
  have hMean : (∫ z, F z ∂(ξ : Measure (Block m × Block m))) ≤ ((m:ℝ)+1)*(u:ℝ)*d := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => hI i)]
    calc
      _ ≤ ∑ _ : Fin (m+1), (u:ℝ)*d := Finset.sum_le_sum fun i _ => hΔ i
      _ = _ := by simp; ring
  let ρ := ξ.map Prod.swap
  have hSwap : (ρ : Measure (Block m × Block m)) = (ξ : Measure (Block m × Block m)).map Prod.swap := rfl
  refine ⟨ρ,?_,?_,?_⟩
  · rw [hSwap,Measure.fst,Measure.map_map measurable_fst measurable_swap]
    exact h₂
  · rw [hSwap,Measure.snd,Measure.map_map measurable_snd measurable_swap]
    exact h₁
  have hBad : MeasurableSet {z : Block m × Block m | ¬ ∀ i, |z.1 i u-z.2 i u| ≤ e} := by
    change MeasurableSet {z : Block m × Block m | ∀ i, |z.1 i u-z.2 i u| ≤ e}ᶜ
    apply MeasurableSet.compl
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (((hf i).comp measurable_fst).sub ((hf i).comp measurable_snd)).abs measurable_const
  rw [hSwap,Measure.map_apply measurable_swap hBad]
  have hDom : ∀ᵐ z ∂(ξ : Measure (Block m × Block m)),
      z ∈ Prod.swap ⁻¹' {z : Block m × Block m | ¬ ∀ i, |z.1 i u-z.2 i u| ≤ e} →
        z ∈ {z | e < F z} := hξOrder.mono fun z hz hBadZ => by
    rw [mem_preimage,mem_setOf_eq] at hBadZ
    push_neg at hBadZ
    obtain ⟨i,hi⟩ := hBadZ
    have hDi : 0 ≤ D i z := sub_nonneg.mpr (hz i u)
    change e < |D i z| at hi
    rw [abs_of_nonneg hDi] at hi
    exact hi.trans_le (Finset.single_le_sum
      (fun j _ => sub_nonneg.mpr (hz j u)) (Finset.mem_univ i))
  refine (measure_mono_ae hDom).trans ?_
  have hNN : 0 ≤ᵐ[(ξ : Measure (Block m × Block m))] fun z => F z/e :=
    hξOrder.mono fun z hz => div_nonneg (Finset.sum_nonneg
      (fun j _ => sub_nonneg.mpr (hz j u))) he.le
  refine ((hF.div_const e).measure_le_integral hNN (s := {z | e < F z})
    (fun z hz => (le_div_iff₀ he).mpr (by simpa using (show e ≤ F z from hz.le)))).trans ?_
  rw [integral_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hMean he.le)

end

end AggarwalHuang
