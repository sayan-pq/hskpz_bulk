import AggarwalHuang.AiryCounting
import AggarwalHuang.AiryApproximateDeterminant
import Mathlib.Probability.Moments.Basic

/-!
# Exponential concentration of Airy counts

The finite positive contractions give the centered exponential bound.
The Fredholm limits identify the determinant and its first two coefficients
with the exponential moment, mean, and variance of the actual Airy count.
-/

namespace AggarwalHuang

open MeasureTheory Set Filter SixVertexJams Airy AiryCells LineEnsemble ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

private theorem map_halfLineVolume_add (s : ℝ) :
    halfLineVolume.map (fun x => s + x) = volume.restrict (Ioi s) := by
  have hp := measurePreserving_add_left (volume : Measure ℝ) s
  have hPre : (fun x : ℝ => s + x) ⁻¹' Ioi s = Ioi 0 := by
    ext x
    simp
  rw [halfLineVolume_def, ← hPre, ← Measure.restrict_map hp.measurable measurableSet_Ioi, hp.map_eq]

theorem shiftedAiryTupleDet_integral_eq_correlation (t s : ℝ) (k : ℕ) :
    (∫ z, shiftedAiryTupleDet s k z ∂tupleHalfLineVolume k) =
      regionCorrelationIntegral ({t} : Finset ℝ) (upperRegion ({t} : Finset ℝ) (fun _ => s)) k := by
  classical
  let E (z : Fin k → ℝ) (i : Fin k) := s + z i
  let ν := Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict (Ioi s))
  have hE : Measurable E := Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i)
  have hν : (tupleHalfLineVolume k).map E = ν := by
    have hσ : ∀ _ : Fin k, SigmaFinite (halfLineVolume.map fun x => s + x) := by
      intro _
      rw [map_halfLineVolume_add]
      infer_instance
    have h := Measure.pi_map_pi (μ := fun _ : Fin k => halfLineVolume) (hμ := hσ)
      (f := fun _ => fun x => s + x) (fun _ =>
        (measurable_const.add (measurable_id : Measurable fun x : ℝ => x)).aemeasurable)
    change (tupleHalfLineVolume k).map E =
      Measure.pi (fun _ : Fin k => halfLineVolume.map fun x => s + x) at h
    simpa only [map_halfLineVolume_add] using h
  have hD : Measurable (airyDeterminant k) := by
    rw [show airyDeterminant k = shiftedAiryTupleDet 0 k by
      funext z
      simp only [airyDeterminant, shiftedAiryTupleDet, zero_add]
      rfl]
    exact measurable_shiftedAiryTupleDet 0 k
  rw [regionCorrelationIntegral_singleton, Measure.restrict_pi_pi]
  change (∫ z, airyDeterminant k (E z) ∂tupleHalfLineVolume k) = ∫ z, airyDeterminant k z ∂ν
  rw [← hν, integral_map hE.aemeasurable hD.aestronglyMeasurable]

private theorem sum_tupleDet_one_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (∑ z : Fin 1 → ι, (M.submatrix z z).det) = M.trace := by
  have h := (Equiv.funUnique (Fin 1) ι).sum_comp fun x => M x x
  change (∑ z : Fin 1 → ι, M (z 0) (z 0)) = ∑ i, M i i at h
  simpa only [Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.trace, Matrix.diag] using h

private theorem sum_tupleDet_two_eq_traces {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (∑ z : Fin 2 → ι, (M.submatrix z z).det) = M.trace ^ 2 - (M * M).trace := by
  let e : (Fin 2 → ι) ≃ ι × ι := finTwoArrowEquiv ι
  have h1 : (∑ z : ι × ι, M z.1 z.1 * M z.2 z.2) = M.trace ^ 2 := by
    rw [Fintype.sum_prod_type, Matrix.trace, pow_two, Finset.sum_mul]
    simp only [Matrix.diag, Finset.mul_sum]
  have h2 : (∑ z : ι × ι, M z.1 z.2 * M z.2 z.1) = (M * M).trace := by
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h := e.sum_comp (fun z : ι × ι => M z.1 z.1 * M z.2 z.2 - M z.1 z.2 * M z.2 z.1)
  change (∑ z : Fin 2 → ι, (M (z 0) (z 0) * M (z 1) (z 1) -
    M (z 0) (z 1) * M (z 1) (z 0))) = _ at h
  simpa only [Matrix.det_fin_two, Matrix.submatrix_apply, Finset.sum_sub_distrib, h1, h2] using h

private theorem gram_trace_tendsto_mean {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s : ℝ) :
    Tendsto (fun n => (gram s n).trace) atTop
      (𝓝 (∫ L, (airyCountAbove t s L).toReal ∂μ)) := by
  have h := integral_kernelTupleDet_tendsto s 1
  simp_rw [integral_kernelTupleDet s, sum_tupleDet_one_eq_trace,
    shiftedAiryTupleDet_integral_eq_correlation t,
    ← airyCountAbove_mean_eq_correlationIntegral hμ t s] at h
  exact h

private theorem gram_variance_tendsto_countVariance {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s : ℝ) :
    Tendsto (fun n => (gram s n).trace - (gram s n * gram s n).trace) atTop
      (𝓝 (variance (fun L => (airyCountAbove t s L).toReal) μ)) := by
  have h1 := gram_trace_tendsto_mean hμ t s
  have h2 := integral_kernelTupleDet_tendsto s 2
  simp_rw [integral_kernelTupleDet s, sum_tupleDet_two_eq_traces,
    shiftedAiryTupleDet_integral_eq_correlation t] at h2
  have h := (h1.add h2).sub (h1.pow 2)
  have hL (n : ℕ) :
      (gram s n).trace + ((gram s n).trace ^ 2 - (gram s n * gram s n).trace) -
        (gram s n).trace ^ 2 = (gram s n).trace - (gram s n * gram s n).trace := by ring
  have hLimit :
      (∫ L, (airyCountAbove t s L).toReal ∂μ) +
          regionCorrelationIntegral ({t} : Finset ℝ) (upperRegion ({t} : Finset ℝ) (fun _ => s)) 2 -
          (∫ L, (airyCountAbove t s L).toReal ∂μ) ^ 2 =
        variance (fun L => (airyCountAbove t s L).toReal) μ := by
    rw [airyCountAbove_mean hμ t, oneTimeSecondCorrelation t s, airyCountAbove_variance hμ t s]
    ring
  simpa only [hL, hLimit] using h

private theorem gram_determinant_tendsto_expMoment {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s θ : ℝ) :
    Tendsto (fun n => (1 + (Real.exp θ - 1) • gram s n).det) atTop
      (𝓝 (∫ L, Real.exp (θ * (airyCountAbove t s L).toReal) ∂μ)) := by
  have h := det_gram_tendsto_fredholm s (Real.exp θ - 1)
  have hm := (airyCountAbove_expMoment_hasSum hμ t s θ).2.tsum_eq
  have hCoeffs (k : ℕ) :
      ((Real.exp θ - 1) ^ k / (k.factorial : ℝ)) *
          (∫ z, shiftedAiryTupleDet s k z ∂tupleHalfLineVolume k) =
        (Real.exp θ - 1) ^ k *
          ((∫ z : Fin k → ℝ in univ.pi (fun _ : Fin k => Ioi s),
            airyDeterminant k z ∂Measure.pi (fun _ : Fin k => (volume : Measure ℝ))) /
              (k.factorial : ℝ)) := by
    rw [shiftedAiryTupleDet_integral_eq_correlation t s k, regionCorrelationIntegral_singleton]
    ring
  simp_rw [hCoeffs, hm] at h
  exact h

/-- The variance bound on the centered exponential moments of the actual Airy count. -/
theorem airyCountAbove_centered_expMoment_bound {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s θ : ℝ) (hθ : |θ| ≤ 1) :
    let N := fun L => (airyCountAbove t s L).toReal
    let m := ∫ L, N L ∂μ
    Integrable (fun L => Real.exp (θ * (N L - m))) μ ∧
      (∫ L, Real.exp (θ * (N L - m)) ∂μ) ≤ Real.exp (θ ^ 2 * variance N μ) := by
  dsimp
  let N := fun L => (airyCountAbove t s L).toReal
  let m := ∫ L, N L ∂μ
  let f (L : Ensemble) := Real.exp (θ * (N L - m))
  have hCentered : f = fun L => Real.exp (-θ * m) * Real.exp (θ * N L) := by
    funext L
    unfold f
    rw [← Real.exp_add]
    congr 1
    ring
  have hInt : Integrable f μ := by
    rw [hCentered]
    exact (airyCountAbove_expMoment_hasSum hμ t s θ).1.const_mul _
  refine ⟨hInt, ?_⟩
  change (∫ L, f L ∂μ) ≤ _
  rw [hCentered, integral_const_mul]
  have hTr := gram_trace_tendsto_mean hμ t s
  have hDet := gram_determinant_tendsto_expMoment hμ t s θ
  have hVar := gram_variance_tendsto_countVariance hμ t s
  have hExpTr : Tendsto (fun n => Real.exp (-θ * (gram s n).trace)) atTop (𝓝 (Real.exp (-θ * m))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hTr.const_mul (-θ))
  have hExpVar : Tendsto (fun n => Real.exp (θ ^ 2 * ((gram s n).trace - (gram s n * gram s n).trace)))
      atTop (𝓝 (Real.exp (θ ^ 2 * variance N μ))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hVar.const_mul (θ ^ 2))
  exact le_of_tendsto_of_tendsto' (hExpTr.mul hDet) hExpVar fun n =>
    centered_det_exp_bound _ (gram_posSemidef s n) (one_sub_gram_posSemidef s n) θ hθ

/-- An exponential deviation bound for the Airy count at any fixed threshold. -/
theorem airyCountAbove_exponential_deviation {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s r : ℝ) :
    let N := fun L => (airyCountAbove t s L).toReal
    let m := ∫ L, N L ∂μ
    μ {L | r ≤ |N L - m|} ≤ ENNReal.ofReal (2 * Real.exp (variance N μ - r)) := by
  dsimp
  letI : IsProbabilityMeasure μ := hμ.1
  let N := fun L => (airyCountAbove t s L).toReal
  let m := ∫ L, N L ∂μ
  let X := fun L => N L - m
  let V := variance N μ
  have hPlus := airyCountAbove_centered_expMoment_bound hμ t s 1 (by norm_num)
  have hMinus := airyCountAbove_centered_expMoment_bound hμ t s (-1) (by norm_num)
  have hConv (S : Set Ensemble) : ENNReal.ofReal (μ.real S) = μ S :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hUpper : μ {L | r ≤ X L} ≤ ENNReal.ofReal (Real.exp (V - r)) := by
    have hm := measure_ge_le_exp_mul_mgf (X := X) (μ := μ) (t := 1) r zero_le_one hPlus.1
    refine (hConv _).symm.trans_le (ENNReal.ofReal_le_ofReal (hm.trans ?_))
    calc
      _ ≤ Real.exp (-r) * Real.exp V := by
        simp only [neg_one_mul, mgf, one_mul]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        simpa only [one_mul, one_pow] using hPlus.2
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hLower : μ {L | X L ≤ -r} ≤ ENNReal.ofReal (Real.exp (V - r)) := by
    have hm := measure_le_le_exp_mul_mgf (X := X) (μ := μ) (t := -1) (-r)
      (by norm_num) hMinus.1
    refine (hConv _).symm.trans_le (ENNReal.ofReal_le_ofReal (hm.trans ?_))
    calc
      _ ≤ Real.exp (-r) * Real.exp V := by
        simp only [neg_neg, one_mul, mgf]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        simpa only [neg_sq, one_pow, one_mul] using hMinus.2
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hSub : {L : Ensemble | r ≤ |X L|} ⊆ {L : Ensemble | r ≤ X L} ∪ {L : Ensemble | X L ≤ -r} := by
    intro L hL
    change r ≤ |X L| at hL
    rcases le_abs.mp hL with h | h
    · exact Or.inl h
    · exact Or.inr (by change X L ≤ -r; linarith)
  change μ {L | r ≤ |X L|} ≤ _
  refine ((measure_mono hSub).trans (measure_union_le _ _)).trans ((add_le_add hUpper hLower).trans_eq ?_)
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]

end

end AggarwalHuang
