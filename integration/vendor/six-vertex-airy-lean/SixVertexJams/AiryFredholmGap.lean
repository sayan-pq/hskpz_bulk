import SixVertexJams.AiryPointCounts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite-time Fredholm gap probabilities

The factorial moment expansion of an empty region can be integrated
termwise by the determinant majorant.
-/

namespace SixVertexJams.Airy

open MeasureTheory LineEnsemble Set
open scoped ENNReal

noncomputable section

/-- The integral of the correlation determinant over all ordered tuples
whose points belong to the region. -/
def regionCorrelationIntegral (T : Finset ℝ) (A : Set (T × ℝ)) (n : ℕ) : ℝ :=
  ∫ z : Fin n → T × ℝ in Set.univ.pi (fun _ : Fin n => A),
    correlationDensity T n z ∂Measure.pi (fun _ : Fin n => finiteTimeIntensity T)

/-- The number of ordered distinct tuples with all entries in the region. -/
def tupleMass (T : Finset ℝ) (A : Set (T × ℝ)) (n : ℕ) (L : Ensemble) : ℝ≥0∞ :=
  sumDistinctPoints T n L (regionTupleTest T A n)

theorem integral_tupleMass_lt_top {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (T : Finset ℝ) (A : Set (T × ℝ)) (hA : MeasurableSet A) (x₀ : ℝ)
    (hx₀ : ∀ z ∈ A, x₀ ≤ z.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫⁻ L, tupleMass T A n L ∂μ) ≤ ENNReal.ofReal ((Real.sqrt n * C) ^ n) := by
  obtain ⟨C, hC, hB⟩ := exists_correlationDensity_lintegral_bound T A hA x₀ hx₀
  refine ⟨C, hC, fun n => ?_⟩
  unfold tupleMass
  rw [(hμ.2.2 T n).2 _ (measurable_regionTupleTest T A hA n)]
  refine (lintegral_mono fun z => ?_).trans (hB n)
  by_cases hz : z ∈ Set.univ.pi (fun _ : Fin n => A)
  · simp only [regionTupleTest, Set.indicator_of_mem hz, one_mul]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · simp [regionTupleTest, Set.indicator_of_notMem hz]

theorem integral_tupleMass_eq_correlation {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (T : Finset ℝ) (A : Set (T × ℝ)) (hA : MeasurableSet A) (n : ℕ)
    (hfin : ∀ᵐ L ∂μ, tupleMass T A n L < ∞) :
    (∫ L, (tupleMass T A n L).toReal ∂μ) = regionCorrelationIntegral T A n := by
  have hm : Measurable (tupleMass T A n) :=
    measurable_sumDistinctPoints T n (measurable_regionTupleTest T A hA n)
  rw [integral_toReal hm.aemeasurable hfin]
  unfold tupleMass
  rw [(hμ.2.2 T n).2 _ (measurable_regionTupleTest T A hA n)]
  let D := Set.univ.pi (fun _ : Fin n => A)
  let ν := Measure.pi (fun _ : Fin n => finiteTimeIntensity T)
  let f (z : Fin n → T × ℝ) := ENNReal.ofReal (correlationDensity T n z)
  have hD : MeasurableSet D := MeasurableSet.univ_pi fun _ => hA
  have hF : Measurable f := ENNReal.measurable_ofReal.comp (measurable_correlationDensity T n)
  have hE (z : Fin n → T × ℝ) :
      regionTupleTest T A n z * ENNReal.ofReal (correlationDensity T n z) = D.indicator f z := by
    by_cases hz : z ∈ D <;> simp [regionTupleTest, D, f, hz]
  simp_rw [hE]
  rw [lintegral_indicator hD, ← integral_toReal hF.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold regionCorrelationIntegral
  apply integral_congr_ae
  have hnon := (ae_restrict_of_ae (s := D) (hμ.2.2 T n).1)
  filter_upwards [hnon] with z hz
  exact ENNReal.toReal_ofReal hz

private def signedGapTerm (T : Finset ℝ) (A : Set (T × ℝ)) (n : ℕ) (L : Ensemble) : ℝ :=
  (-1 : ℝ) ^ n * ((tupleMass T A n L).toReal / (n.factorial : ℝ))

private theorem signedGapTerm_tsum (T : Finset ℝ) (A : Set (T × ℝ)) (L : Ensemble)
    (hL : (regionLabels T A L).Finite) :
    (∑' n : ℕ, signedGapTerm T A n L) =
      {L : Ensemble | regionCount T A L = 0}.indicator (fun _ => (1 : ℝ)) L := by
  classical
  let k := (regionLabels T A L).ncard
  have hterm (n : ℕ) : signedGapTerm T A n L = (-1 : ℝ) ^ n * (k.choose n : ℝ) := by
    unfold signedGapTerm tupleMass
    rw [sumDistinctPoints_region_eq_descFactorial T A L n hL, ENNReal.toReal_natCast,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    congr 1
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
    rfl
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun n hn => ?_)]
  swap
  · have hn' : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (not_lt.mp (Finset.mem_range.not.mp hn))
    rw [Nat.choose_eq_zero_of_lt hn', Nat.cast_zero, mul_zero]
  have hBin : (∑ n ∈ Finset.range (k + 1), (-1 : ℝ) ^ n * (k.choose n : ℝ)) = (0 : ℝ) ^ k := by
    simpa only [one_pow, mul_one, neg_add_cancel] using (add_pow (-1 : ℝ) 1 k).symm
  rw [hBin]
  have hc : regionCount T A L = (k : ℝ≥0∞) := by
    unfold regionCount k
    rw [Measure.count_apply_finite _ hL, Set.ncard_eq_toFinset_card _ hL]
  by_cases hk : k = 0
  · simp [hk, hc]
  · have hne : L ∉ {L : Ensemble | regionCount T A L = 0} := by simpa [hc] using hk
    rw [zero_pow hk, Set.indicator_of_notMem hne]

/-- The Fredholm inclusion-exclusion series for gaps in any measurable
finite-time region with spatial coordinates bounded below. -/
theorem airy_gapProbability_hasSum {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (T : Finset ℝ) (A : Set (T × ℝ)) (hA : MeasurableSet A) (x₀ : ℝ)
    (hx₀ : ∀ z ∈ A, x₀ ≤ z.2) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * (regionCorrelationIntegral T A n / (n.factorial : ℝ)))
      (μ {L | regionCount T A L = 0}).toReal := by
  classical
  obtain ⟨C, hC, hBd⟩ := integral_tupleMass_lt_top hμ T A hA x₀ hx₀
  have hm (n : ℕ) : Measurable (tupleMass T A n) :=
    measurable_sumDistinctPoints T n (measurable_regionTupleTest T A hA n)
  have hlt (n : ℕ) : (∫⁻ L, tupleMass T A n L ∂μ) < ∞ :=
    (hBd n).trans_lt ENNReal.ofReal_lt_top
  have hInt (n : ℕ) : Integrable (signedGapTerm T A n) μ := by
    exact ((integrable_toReal_of_lintegral_ne_top (hm n).aemeasurable (hlt n).ne).div_const
      (n.factorial : ℝ)).const_mul ((-1 : ℝ) ^ n)
  have hNorm (n : ℕ) (L : Ensemble) : ‖signedGapTerm T A n L‖ =
      (tupleMass T A n L).toReal / (n.factorial : ℝ) := by
    rw [Real.norm_eq_abs, signedGapTerm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]
  have hBound (n : ℕ) :
      (∫ L, ‖signedGapTerm T A n L‖ ∂μ) ≤ (Real.sqrt n * C) ^ n / (n.factorial : ℝ) := by
    simp_rw [hNorm]
    rw [integral_div, integral_toReal (hm n).aemeasurable (ae_lt_top (hm n) (hlt n).ne)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hLe := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBd n)
    rwa [ENNReal.toReal_ofReal (by positivity)] at hLe
  have hSum : Summable (fun n : ℕ => ∫ L, ‖signedGapTerm T A n L‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hBound
      (summable_fredholmMajorant hC)
  have h := hasSum_integral_of_summable_integral_norm hInt hSum
  have hT : (∫ L, (∑' n : ℕ, signedGapTerm T A n L) ∂μ) =
      (μ {L | regionCount T A L = 0}).toReal := by
    have hE := (regionLabels_finite_ae hμ T A hA x₀ hx₀).mono fun L hL => signedGapTerm_tsum T A L hL
    have hS : MeasurableSet {L | regionCount T A L = 0} :=
      (measurable_regionCount T A hA) (measurableSet_singleton 0)
    rw [integral_congr_ae hE, integral_indicator hS]
    simp [measureReal_def]
  rw [hT] at h
  convert h using 1
  funext n
  unfold signedGapTerm
  rw [integral_const_mul, integral_div, integral_tupleMass_eq_correlation hμ T A hA n (ae_lt_top (hm n) (hlt n).ne)]

/-- Points strictly above the thresholds at the selected times. -/
def upperRegion (T : Finset ℝ) (a : T → ℝ) : Set (T × ℝ) :=
  {z | a z.1 < z.2}

theorem airy_top_jointCDF_hasSum {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (T : Finset ℝ) (a : T → ℝ) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n *
      (regionCorrelationIntegral T (upperRegion T a) n / (n.factorial : ℝ)))
      (μ {L | ∀ t : T, L 0 t.val ≤ a t}).toReal := by
  let x₀ := -(∑ t : T, |a t|)
  have hA : MeasurableSet (upperRegion T a) :=
    measurableSet_lt ((measurable_of_countable a).comp measurable_fst) measurable_snd
  have hx₀ (z : T × ℝ) (hz : z ∈ upperRegion T a) : x₀ ≤ z.2 := by
    have h : |a z.1| ≤ ∑ t : T, |a t| :=
      Finset.single_le_sum (fun t _ => abs_nonneg (a t)) (Finset.mem_univ z.1)
    exact (neg_le_neg h).trans ((neg_abs_le _).trans (show a z.1 < z.2 from hz).le)
  have h := airy_gapProbability_hasSum hμ T (upperRegion T a) hA x₀ hx₀
  have he : {L | ∀ t : T, L 0 t.val ≤ a t} =ᵐ[μ]
      {L | regionCount T (upperRegion T a) L = 0} := by
    filter_upwards [hμ.2.1] with L hOrd
    change (∀ t : T, L 0 t.val ≤ a t) ↔ regionCount T (upperRegion T a) L = 0
    rw [regionCount, Measure.count_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
    constructor
    · intro h z hz
      have hAnti : StrictAnti (fun i : ℕ => L i z.1.val) :=
        strictAnti_nat_of_succ_lt (fun i => hOrd i z.1.val)
      exact not_lt_of_ge ((hAnti.antitone (Nat.zero_le z.2)).trans (h z.1)) hz
    · intro h t
      exact le_of_not_gt (h (t, 0))
  rwa [measure_congr he]

end

end SixVertexJams.Airy
