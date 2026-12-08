import AggarwalHuang.KernelStationaryUniqueness
import AggarwalHuang.ContinuousCouplingUpdate
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Cesàro limits of dominated Markov chains with continuous transitions
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory SixVertexJams
open scoped ENNReal Topology ProbabilityTheory

noncomputable section

def averageProbability {X : Type*} [MeasurableSpace X]
    (ν : ℕ → ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨((n+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range (n+1), (ν j).toMeasure, by
    constructor
    simp only [Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,measure_univ,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    rw [ENNReal.inv_mul_cancel] <;> simp⟩

theorem averageProbability_toMeasure {X : Type*} [MeasurableSpace X]
    (ν : ℕ → ProbabilityMeasure X) (n : ℕ) :
    (averageProbability ν n).toMeasure =
      ((n+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range (n+1), (ν j).toMeasure := rfl

theorem integral_averageProbability {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (ν : ℕ → ProbabilityMeasure X) (n : ℕ)
    (f : BoundedContinuousFunction X ℝ) :
    (∫ x, f x ∂(averageProbability ν n).toMeasure) =
      (∑ j ∈ Finset.range (n+1), ∫ x, f x ∂(ν j).toMeasure) / (n+1) := by
  rw [averageProbability_toMeasure,integral_smul_measure,integral_finsetSum_measure]
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]
    simp
  · exact fun j _ => BoundedContinuousFunction.integrable (ν j).toMeasure f

private theorem integral_probKernel_comp {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (ν : ProbabilityMeasure X)
    (f : BoundedContinuousFunction X ℝ) :
    ∫ y, f y ∂(κ ∘ₘ ν.toMeasure) = ∫ x, ∫ y, f y ∂κ x ∂ν.toMeasure := by
  let g (p : X×X) := f p.2
  have hg : Integrable g (ν.toMeasure ⊗ₘ κ) := by
    apply (integrable_const ‖f‖).mono'
      (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    exact ae_of_all _ fun x => f.norm_coe_le_norm x.2
  have hS : (ν.toMeasure ⊗ₘ κ).map Prod.snd = κ ∘ₘ ν.toMeasure := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs,Measure.compProd_apply (measurable_snd hs),
      Measure.bind_apply hs κ.aemeasurable]
    rfl
  rw [← hS, integral_map measurable_snd.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    Measure.integral_compProd hg]

def probKernelStep {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨κ ∘ₘ ν.toMeasure,inferInstance⟩

def probKernelAt {X : Type*} [MeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ]
    (x : X) : ProbabilityMeasure X := ⟨κ x,inferInstance⟩

/-- An invariant-preserving kernel is continuous on probability laws if
its one-step probability laws vary continuously. -/
theorem continuous_probKernelStep {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : Continuous (probKernelAt κ)) :
    Continuous (probKernelStep κ) := by
  rw [continuous_iff_continuousAt]
  intro μ
  change Tendsto (probKernelStep κ) (nhds (X := ProbabilityMeasure X) μ)
    (nhds (X := ProbabilityMeasure X) (probKernelStep κ μ))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let a (x : X) := ∫ y, f y ∂κ x
  have ha : Continuous a := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hκ
  have hA (x : X) : ‖a x‖ ≤ ‖f‖ := by
    have h := norm_integral_le_of_norm_le_const
      (ae_of_all (κ x) fun y => f.norm_coe_le_norm y)
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using h
  let g : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup a ha ‖f‖ hA
  change Tendsto (fun ν => ∫ y, f y ∂(κ ∘ₘ ν.toMeasure)) (𝓝 μ)
    (𝓝 (∫ y, f y ∂(κ ∘ₘ μ.toMeasure)))
  simp_rw [integral_probKernel_comp]
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt

theorem averageProbability_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : ℕ → ProbabilityMeasure X) (n : ℕ) {F : X → Y} (hF : Measurable F) :
    (averageProbability ν n).map F =
      averageProbability (fun j => (ν j).map F) n := by
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  change ((averageProbability ν n).map F).toMeasure s =
    (averageProbability (fun j => (ν j).map F) n).toMeasure s
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hF hs]
  simp [averageProbability_toMeasure,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,
    ProbabilityMeasure.toMeasure_map,Measure.map_apply hF hs]

theorem ae_averageProbability {X : Type*} [MeasurableSpace X]
    (ν : ℕ → ProbabilityMeasure X) (n : ℕ) {P : X → Prop}
    (h : ∀ j, ∀ᵐ x ∂(ν j).toMeasure, P x) :
    ∀ᵐ x ∂(averageProbability ν n).toMeasure, P x := by
  apply ae_iff.mpr
  rw [averageProbability_toMeasure,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
  simp only [fun j => ae_iff.mp (h j),Finset.sum_const_zero,mul_zero]

private theorem probKernelStep_averageProbability {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (ν : ℕ → ProbabilityMeasure X) (n : ℕ) :
    probKernelStep κ (averageProbability ν n) =
      averageProbability (fun j => probKernelStep κ (ν j)) n := by
  apply Subtype.ext
  change κ ∘ₘ (averageProbability ν n).toMeasure =
    (averageProbability (fun j => probKernelStep κ (ν j)) n).toMeasure
  rw [averageProbability_toMeasure, averageProbability_toMeasure, Measure.comp_smul]
  congr 1
  induction (Finset.range (n+1)) using Finset.induction_on with
  | empty => simp [probKernelStep]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs,Finset.sum_insert hjs,Measure.comp_add,ih]
    rfl

private theorem integral_averageProbability_shift_diff {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X]
    (ν : ℕ → ProbabilityMeasure X) (n : ℕ)
    (f : BoundedContinuousFunction X ℝ) :
    |(∫ x, f x ∂(averageProbability (fun j => ν (j+1)) n).toMeasure) -
      (∫ x, f x ∂(averageProbability ν n).toMeasure)| ≤ 2*‖f‖ / (n+1) := by
  rw [integral_averageProbability, integral_averageProbability, ← sub_div]
  let a (j : ℕ) := ∫ x, f x ∂(ν j).toMeasure
  have hsum : (∑ i ∈ Finset.range (n+1), a (i+1)) - (∑ i ∈ Finset.range (n+1), a i) =
      a (n+1)-a 0 := by
    have h := Finset.sum_range_succ' a (n+1)
    rw [Finset.sum_range_succ] at h
    linarith only [h]
  change |((∑ i ∈ Finset.range (n+1), a (i+1)) - (∑ i ∈ Finset.range (n+1), a i)) /
    ((n : ℝ)+1)| ≤ _
  rw [hsum,abs_div,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hA (j : ℕ) : |a j| ≤ ‖f‖ := by
    have hh := norm_integral_le_of_norm_le_const
      (ae_of_all (ν j).toMeasure fun y => f.norm_coe_le_norm y)
    simpa only [a,Real.norm_eq_abs,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using hh
  have hAbs : |a (n+1)-a 0| ≤ |a (n+1)| + |a 0| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a (n+1)) (-a 0)
  exact hAbs.trans (by linarith only [hA (n+1),hA 0])

private theorem measure_probability_limit_le_smul {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    {ν : ℕ → ProbabilityMeasure X} {ρ : ProbabilityMeasure X}
    (hT : Tendsto ν atTop (𝓝 ρ))
    (μ : ProbabilityMeasure X) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hDom : ∀ j, (ν j).toMeasure ≤ C • μ.toMeasure) :
    ρ.toMeasure ≤ C • μ.toMeasure := by
  letI : IsFiniteMeasure (C • μ.toMeasure) := Measure.smul_finite _ hC
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Set.measure_eq_iInf_isOpen s (C • μ.toMeasure)]
  refine le_iInf₂ fun G hSG => le_iInf fun hG => (measure_mono hSG).trans ?_
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT hG
  exact h.trans (liminf_le_of_frequently_le' (Eventually.of_forall (fun j => hDom j G)).frequently)

/-- When a Feller kernel has a positive invariant reference law and the
orbit is uniformly dominated, its Cesàro averages converge weakly to the
reference law. This applies to a complete finite Gaussian Gibbs sweep. -/
theorem tendsto_averageProbability_of_dominated_positive_kernel
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [T2Space (ProbabilityMeasure X)]
    (κ : Kernel X X) [IsMarkovKernel κ] (hκ : Continuous (probKernelAt κ))
    (μ : ProbabilityMeasure X)
    (hTμ : ∀ c : ℝ≥0∞, c ≠ ∞ → IsTightMeasureSet ({c • μ.toMeasure} : Set (Measure X)))
    (hInv : κ.Invariant μ.toMeasure)
    (hPositive : ∀ s, MeasurableSet s → 0 < μ.toMeasure s → ∀ᵐ x ∂μ.toMeasure, 0 < κ x s)
    (ν : ℕ → ProbabilityMeasure X) (hStep : ∀ j, probKernelStep κ (ν j) = ν (j+1))
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hDom : ∀ j, (ν j).toMeasure ≤ C • μ.toMeasure) :
    Tendsto (averageProbability ν) atTop (𝓝 μ) := by
  have hAvg (j : ℕ) : (averageProbability ν j).toMeasure ≤ C • μ.toMeasure := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [averageProbability_toMeasure,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
    calc
      _ ≤ ((j+1 : ℕ) : ℝ≥0∞)⁻¹ *
          (∑ _ ∈ Finset.range (j+1), (C • μ.toMeasure) s) := by
        gcongr with k hk
        exact hDom k
      _ = _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]
  have hT : IsTightMeasureSet (range fun j => (averageProbability ν j).toMeasure) := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
    obtain ⟨K,hK,hKμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hTμ C hC) ε hε
    refine ⟨K,hK,?_⟩
    rintro _ ⟨j,rfl⟩
    exact (hAvg j Kᶜ).trans (hKμ (C • μ.toMeasure) (by simp))
  have hSub (q : ℕ → ℕ) (hq : Tendsto q atTop atTop) :
      ∃ p : ℕ → ℕ, StrictMono p ∧ Tendsto (averageProbability ν ∘ q ∘ p) atTop (𝓝 μ) := by
    obtain ⟨ρ,p,hp,hρ⟩ := exists_weakSubsequence_of_tight (averageProbability ν ∘ q)
      (hT.subset (by rintro _ ⟨j,rfl⟩; exact mem_range_self (q j)))
    refine ⟨p,hp,?_⟩
    have hDomρ := measure_probability_limit_le_smul hρ μ hC (fun j => hAvg (q (p j)))
    have hAt : Tendsto (q ∘ p) atTop atTop := hq.comp hp.tendsto_atTop
    have hInvρ : κ.Invariant ρ.toMeasure := by
      have hT' := (continuous_probKernelStep κ hκ).continuousAt.tendsto.comp hρ
      have hSame : Tendsto (fun j => probKernelStep κ (averageProbability ν (q (p j))))
          atTop (𝓝 ρ) := by
        apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
        intro f
        have hA := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ) f
        let diff (j : ℕ) :=
          (∫ x, f x ∂(probKernelStep κ (averageProbability ν (q (p j)))).toMeasure) -
            ∫ x, f x ∂(averageProbability ν (q (p j))).toMeasure
        have hDiff : Tendsto diff atTop (𝓝 0) := by
          apply squeeze_zero_norm (a := fun j => 2*‖f‖ / ((q (p j) : ℝ)+1))
          · intro j
            change |diff j| ≤ _
            dsimp only [diff]
            rw [probKernelStep_averageProbability]
            simp_rw [hStep]
            exact integral_averageProbability_shift_diff ν _ f
          · have hZero : Tendsto (fun n : ℕ => 2*‖f‖ / ((n : ℝ)+1)) atTop (𝓝 0) := by
              simpa only [mul_one_div, mul_zero] using
                tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*‖f‖)
            exact hZero.comp hAt
        simpa only [diff, Function.comp_apply, sub_add_cancel, zero_add] using hDiff.add hA
      have he : probKernelStep κ ρ = ρ := tendsto_nhds_unique hT' hSame
      exact congrArg Subtype.val he
    have hρμ : ρ = μ := Subtype.ext
      (@eq_of_invariant_of_positive X _ κ _ μ.toMeasure ρ.toMeasure μ.property ρ.property
        hInv hInvρ (Measure.absolutelyContinuous_of_le_smul hDomρ) hPositive)
    exact hρμ ▸ hρ
  refine tendsto_def.mpr fun S hS => ?_
  by_contra! h
  have hn : ∀ n, ∃ j ≥ n, averageProbability ν j ∉ S := by
    change ¬ (∀ᶠ j in atTop, averageProbability ν j ∈ S) at h
    exact frequently_atTop.mp (not_eventually.mp h)
  choose q hq hBad using hn
  obtain ⟨p,hp,hpT⟩ := hSub q (tendsto_atTop_mono hq tendsto_id)
  obtain ⟨j,hj⟩ := (hpT.eventually hS).exists
  exact hBad (p j) hj


end
end AggarwalHuang
