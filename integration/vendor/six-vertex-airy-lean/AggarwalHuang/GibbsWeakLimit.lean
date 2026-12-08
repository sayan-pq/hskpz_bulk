import SixVertexJams.BrownianGibbsTestFunctions
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Passing the Brownian Gibbs test identities through weak convergence
-/

namespace AggarwalHuang

open Filter MeasureTheory Set ProbabilityTheory
open SixVertexJams.LineEnsemble
open scoped ENNReal Topology BoundedContinuousFunction

noncomputable section

theorem tendsto_probabilityMeasure_map_of_aeContinuous {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X} (hP : Tendsto P atTop (𝓝 Q))
    {f : X → Y} (hf : Measurable f)
    (hCont : ∀ᵐ x ∂(Q : Measure X), ContinuousAt f x) :
    Tendsto (fun n => (P n).map f) atTop (𝓝 (Q.map f)) := by
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  let U := interior (f ⁻¹' G)
  have hU : IsOpen U := isOpen_interior
  have he : (Q : Measure X) (f ⁻¹' G) = (Q : Measure X) U := by
    apply measure_congr
    filter_upwards [hCont] with x hx
    constructor
    · intro hp
      exact mem_interior_iff_mem_nhds.mpr (hx (hG.mem_nhds hp))
    · exact fun hp => (show U ⊆ f ⁻¹' G from interior_subset) hp
  have hPort := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP hU
  let Q₀ := Q.map f
  let P₀ (n : ℕ) := (P n).map f
  change Q₀ G ≤ atTop.liminf (fun n => P₀ n G)
  have hCoe : ENNReal.ofNNReal (liminf (fun n => P₀ n G) atTop) =
      liminf (ENNReal.ofNNReal ∘ fun n => P₀ n G) atTop := by
    refine Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono (P₀ · G) ?_ ?_ ?_
    · exact ENNReal.continuous_coe.continuousAt
    · exact IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  apply ENNReal.coe_le_coe.mp
  rw [hCoe]
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,Q₀,P₀,
    ProbabilityMeasure.toMeasure_map,Measure.map_apply hf hG.measurableSet]
  rw [he]
  refine hPort.trans (liminf_le_liminf ?_)
  exact Eventually.of_forall fun n => by
    rw [Function.comp_apply, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ProbabilityMeasure.toMeasure_map,Measure.map_apply hf hG.measurableSet]
    exact measure_mono (μ := (P n : Measure X)) (show U ⊆ f ⁻¹' G from interior_subset)

theorem tendsto_integral_of_bounded_aeContinuous {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X} (hP : Tendsto P atTop (𝓝 Q))
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x, ‖f x‖ ≤ C)
    (hCont : ∀ᵐ x ∂(Q : Measure X), ContinuousAt f x) :
    Tendsto (fun n => ∫ x, f x ∂(P n : Measure X)) atTop (𝓝 (∫ x, f x ∂(Q : Measure X))) := by
  let g (t : ℝ) := max (-C) (min C t)
  have hg : Continuous g := continuous_const.max (continuous_const.min continuous_id)
  have hG (t : ℝ) : ‖g t‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  let G := BoundedContinuousFunction.ofNormedAddCommGroup g hg C hG
  have hEq (x : X) : G (f x) = f x := by
    have h := abs_le.mp (by simpa only [Real.norm_eq_abs] using hBound x)
    change max (-C) (min C (f x)) = f x
    rw [min_eq_right h.2,max_eq_right h.1]
  have h := tendsto_probabilityMeasure_map_of_aeContinuous hP hf hCont
  have hInt := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h G
  simp_rw [ProbabilityMeasure.toMeasure_map,
    integral_map hf.aemeasurable G.continuous.aestronglyMeasurable,hEq] at hInt
  exact hInt

def gibbsTestAverage (d : ℝ) {a b : ℝ} {k m : ℕ}
    (I : Finset (ExteriorIndex k m a b)) (ψ : ((I → ℝ) × Block m) →ᵇ ℝ) (L : Ensemble) : ℝ :=
  ∫ z, ψ (exteriorEvaluations I L,z) ∂avoidanceBlockMeasure d a b k m L

theorem measurable_gibbsTestAverage (d : ℝ) {a b : ℝ} {k m : ℕ}
    (I : Finset (ExteriorIndex k m a b)) (ψ : ((I → ℝ) × Block m) →ᵇ ℝ) :
    Measurable (gibbsTestAverage d I ψ) := by
  let f (p : Ensemble × Block m) := ψ (exteriorEvaluations I p.1,p.2)
  have hf : Continuous f :=
    ψ.continuous.comp (((continuous_exteriorEvaluations I).comp continuous_fst).prodMk continuous_snd)
  exact (hf.stronglyMeasurable.integral_kernel_prod_right'
    (κ := avoidanceKernel d a b k m)).measurable

theorem norm_gibbsTestAverage_le (d : ℝ) {a b : ℝ} {k m : ℕ}
    (I : Finset (ExteriorIndex k m a b)) (ψ : ((I → ℝ) × Block m) →ᵇ ℝ) (L : Ensemble) :
    ‖gibbsTestAverage d I ψ L‖ ≤ ‖ψ‖ := by
  let ν := avoidanceBlockMeasure d a b k m L
  have h : ν univ ≤ 1 := by
    let μ := blockBridgeMeasure d a b k m L
    let A := {Z | AcceptsBlock a b k m L Z}
    change ((μ A)⁻¹ • μ.restrict A) univ ≤ 1
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    by_cases h : μ A = 0
    · simp [h]
    · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _)]
  haveI : IsFiniteMeasure ν := ⟨h.trans_lt ENNReal.one_lt_top⟩
  change ‖∫ z, ψ (exteriorEvaluations I L,z) ∂ν‖ ≤ ‖ψ‖
  refine (norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun z => ψ (exteriorEvaluations I L,z))
    (Eventually.of_forall fun z => ψ.norm_coe_le_norm (exteriorEvaluations I L,z))).trans ?_
  have hν : (ν univ).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h
  exact mul_le_of_le_one_right (norm_nonneg _) hν

theorem hasBrownianGibbs_of_weakLimit_tests {d : ℝ} (hd : 0 < d)
    {P : ℕ → ProbabilityMeasure Ensemble} {A : ProbabilityMeasure Ensemble}
    (hP : Tendsto P atTop (𝓝 A))
    (hOrder : ∀ᵐ L ∂(A : Measure Ensemble), StrictlyOrdered L)
    (hPrelimit : ∀ (a b : ℝ) (k m : ℕ), a < b →
      ∀ (I : Finset (ExteriorIndex k m a b)) (ψ : ((I → ℝ) × Block m) →ᵇ ℝ),
        ∀ᶠ n in atTop,
          (∫ L, ψ (exteriorEvaluations I L,extractBlock a b k m L) ∂(P n : Measure Ensemble)) =
          ∫ L, gibbsTestAverage d I ψ L ∂(P n : Measure Ensemble))
    (hContinuity : ∀ (a b : ℝ) (k m : ℕ), a < b →
      ∀ (I : Finset (ExteriorIndex k m a b)) (ψ : ((I → ℝ) × Block m) →ᵇ ℝ),
        ∀ᵐ L ∂(A : Measure Ensemble), ContinuousAt (gibbsTestAverage d I ψ) L) :
    HasBrownianGibbs d (A : Measure Ensemble) := by
  apply hasBrownianGibbs_of_continuous_test_integrals hd hOrder
  intro a b k m hab I ψ
  let f (L : Ensemble) := ψ (exteriorEvaluations I L,extractBlock a b k m L)
  have hf : Continuous f :=
    ψ.continuous.comp ((continuous_exteriorEvaluations I).prodMk (continuous_extractBlock a b k m))
  have hL := tendsto_integral_of_bounded_aeContinuous hP hf.measurable
    (norm_nonneg ψ) (fun L => ψ.norm_coe_le_norm _) (Eventually.of_forall fun L => hf.continuousAt)
  have hR := tendsto_integral_of_bounded_aeContinuous hP (measurable_gibbsTestAverage d I ψ)
    (norm_nonneg ψ) (norm_gibbsTestAverage_le d I ψ) (hContinuity a b k m hab I ψ)
  have hEq : (fun n => ∫ L, gibbsTestAverage d I ψ L ∂(P n : Measure Ensemble)) =ᶠ[atTop]
      (fun n => ∫ L, f L ∂(P n : Measure Ensemble)) :=
    (hPrelimit a b k m hab I ψ).mono fun _ h => h.symm
  exact tendsto_nhds_unique hL (hR.congr' hEq)

end

end AggarwalHuang
