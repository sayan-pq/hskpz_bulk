import SixVertexJams.AiryTracyWidom
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Probability.Moments.Variance

/-!
# Counts at a fixed time of the Airy line ensemble

The determinantal correlations give factorial moments and an everywhere
convergent series for the exponential moments. The rank of an ordered line
is related to the number of points strictly above a level.
-/

namespace AggarwalHuang

open MeasureTheory Set SixVertexJams LineEnsemble Airy ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The number of lines strictly above a level at the specified time. -/
def airyCountAbove (t s : ℝ) (L : Ensemble) : ℝ≥0∞ :=
  regionCount ({t} : Finset ℝ) (upperRegion ({t} : Finset ℝ) (fun _ => s)) L

private theorem measurableSet_oneTimeRegion (t s : ℝ) :
    MeasurableSet (upperRegion ({t} : Finset ℝ) (fun _ => s)) :=
  measurableSet_lt measurable_const measurable_snd

theorem measurable_airyCountAbove (t s : ℝ) : Measurable (airyCountAbove t s) :=
  measurable_regionCount _ _ (measurableSet_oneTimeRegion t s)

theorem airyCountAbove_lt_top_ae {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s : ℝ) : ∀ᵐ L ∂μ, airyCountAbove t s L < ∞ := by
  filter_upwards [regionLabels_finite_ae hμ _ _ (measurableSet_oneTimeRegion t s) s
    (fun _ hz => (show s < _ from hz).le)] with L hfin
  unfold airyCountAbove regionCount
  rw [Measure.count_apply_finite _ hfin]
  exact ENNReal.natCast_lt_top _

private theorem regionCount_of_finite (T : Finset ℝ) (A : Set (T × ℝ)) (L : Ensemble)
    (hL : (regionLabels T A L).Finite) :
    regionCount T A L = ((regionLabels T A L).ncard : ℝ≥0∞) := by
  rw [regionCount, Measure.count_apply_finite _ hL, Set.ncard_eq_toFinset_card _ hL]

/-- Zero-based rank (j) is above (s) exactly when more than (j) points are above (s). -/
theorem rank_above_iff_count_above {L : Ensemble} (hL : StrictlyOrdered L)
    (t s : ℝ) (j : ℕ) : s < L j t ↔ (j : ℝ≥0∞) < airyCountAbove t s L := by
  classical
  let T := ({t} : Finset ℝ)
  let A := upperRegion T (fun _ => s)
  let t₀ : T := ⟨t, Finset.mem_singleton_self t⟩
  let S := regionLabels T A L
  let emb (n : ℕ) (i : Fin n) : T × ℕ := (t₀, i)
  have hInj (n : ℕ) : Function.Injective (emb n) := fun _ _ h =>
    Fin.ext (congrArg Prod.snd h)
  have hCard (n : ℕ) : Measure.count (Set.range (emb n)) = (n : ℝ≥0∞) := by
    have hF := Set.finite_range (emb n)
    rw [Measure.count_apply_finite _ hF, ← Set.ncard_eq_toFinset_card _ hF,
      Set.ncard_range_of_injective (hInj n), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hAnti : StrictAnti fun i : ℕ => L i t := strictAnti_nat_of_succ_lt fun i => hL i t
  change s < L j t ↔ (j : ℝ≥0∞) < Measure.count S
  constructor
  · intro hj
    have hsub : Set.range (emb (j + 1)) ⊆ S := by
      rintro _ ⟨i, rfl⟩
      change s < L i t
      exact hj.trans_le (hAnti.antitone (Nat.lt_succ_iff.mp i.isLt))
    calc
      (j : ℝ≥0∞) < ((j + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self j
      _ = Measure.count (Set.range (emb (j + 1))) := (hCard (j + 1)).symm
      _ ≤ Measure.count S := measure_mono hsub
  · contrapose!
    intro hj
    have hsub : S ⊆ Set.range (emb j) := by
      rintro ⟨u, i⟩ hi
      have hu : u = t₀ := Subtype.ext (Finset.mem_singleton.mp u.prop)
      subst u
      have hl : s < L i t := hi
      have hij : i < j := by
        by_contra! h
        exact hl.not_ge ((hAnti.antitone h).trans hj)
      exact ⟨⟨i, hij⟩, rfl⟩
    exact (measure_mono hsub).trans_eq (hCard j)

/-- The (j)-th line lies at or below (s) exactly when at most (j) points lie above (s). -/
theorem rank_le_iff_count_le {L : Ensemble} (hL : StrictlyOrdered L)
    (t s : ℝ) (j : ℕ) : L j t ≤ s ↔ airyCountAbove t s L ≤ (j : ℝ≥0∞) := by
  rw [← not_lt, ← not_lt, rank_above_iff_count_above hL t s j]

theorem measure_rank_le_eq_measure_count_le {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s : ℝ) (j : ℕ) :
    μ {L | L j t ≤ s} = μ {L | airyCountAbove t s L ≤ (j : ℝ≥0∞)} := by
  apply measure_congr
  filter_upwards [hμ.2.1] with L hL
  exact rank_le_iff_count_le hL t s j

private theorem tupleMass_integrable {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (T : Finset ℝ) (A : Set (T × ℝ)) (hA : MeasurableSet A)
    (x₀ : ℝ) (hx₀ : ∀ z ∈ A, x₀ ≤ z.2) (n : ℕ) :
    Integrable (fun L => (tupleMass T A n L).toReal) μ := by
  obtain ⟨C, _, hBd⟩ := integral_tupleMass_lt_top hμ T A hA x₀ hx₀
  have hm : Measurable (tupleMass T A n) :=
    measurable_sumDistinctPoints T n (measurable_regionTupleTest T A hA n)
  exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    ((hBd n).trans_lt ENNReal.ofReal_lt_top).ne

/-- The expectation of the real-valued point count equals the integrated first correlation. -/
theorem airyCountAbove_mean_eq_correlationIntegral {μ : Measure Ensemble}
    (hμ : IsStationaryAiryLaw μ) (t s : ℝ) :
    (∫ L, (airyCountAbove t s L).toReal ∂μ) =
      regionCorrelationIntegral ({t} : Finset ℝ) (upperRegion ({t} : Finset ℝ) (fun _ => s)) 1 := by
  let T := ({t} : Finset ℝ)
  let A := upperRegion T (fun _ => s)
  have hA : MeasurableSet A := measurableSet_oneTimeRegion t s
  have hE : ∀ L : Ensemble, tupleMass T A 1 L = airyCountAbove t s L :=
    sumDistinctPoints_region_one T A
  rw [show (fun L => (airyCountAbove t s L).toReal) =
    (fun L => (tupleMass T A 1 L).toReal) from funext fun L => congrArg ENNReal.toReal (hE L).symm]
  exact integral_tupleMass_eq_correlation hμ T A hA 1
    ((airyCountAbove_lt_top_ae hμ t s).mono fun L h => hE L ▸ h)

private def factorialMomentTerm (T : Finset ℝ) (A : Set (T × ℝ))
    (v : ℝ) (n : ℕ) (L : Ensemble) : ℝ :=
  v ^ n * ((tupleMass T A n L).toReal / (n.factorial : ℝ))

private theorem factorialMomentTerm_tsum (T : Finset ℝ) (A : Set (T × ℝ))
    (v : ℝ) (L : Ensemble) (hL : (regionLabels T A L).Finite) :
    (∑' n : ℕ, factorialMomentTerm T A v n L) = (v + 1) ^ (regionLabels T A L).ncard := by
  classical
  let k := (regionLabels T A L).ncard
  have hterm (n : ℕ) : factorialMomentTerm T A v n L = v ^ n * (k.choose n : ℝ) := by
    unfold factorialMomentTerm tupleMass
    rw [sumDistinctPoints_region_eq_descFactorial T A L n hL, ENNReal.toReal_natCast,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    congr 1
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
    rfl
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun n hn => ?_)]
  swap
  · have hn' : k < n := by simp only [Finset.mem_range, not_lt] at hn; omega
    rw [Nat.choose_eq_zero_of_lt hn', Nat.cast_zero, mul_zero]
  simpa only [one_pow, mul_one] using (add_pow v 1 k).symm

/-- The exponential moment of a point count in any finite set of times, for a measurable
region bounded below in space, equals its integrated factorial-moment series. -/
theorem regionCount_expMoment_hasSum {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (T : Finset ℝ) (A : Set (T × ℝ)) (hA : MeasurableSet A) (x₀ : ℝ)
    (hx₀ : ∀ z ∈ A, x₀ ≤ z.2) (θ : ℝ) :
    Integrable (fun L => Real.exp (θ * (regionCount T A L).toReal)) μ ∧
      HasSum (fun n : ℕ => (Real.exp θ - 1) ^ n *
        (regionCorrelationIntegral T A n / (n.factorial : ℝ)))
        (∫ L, Real.exp (θ * (regionCount T A L).toReal) ∂μ) := by
  classical
  obtain ⟨C, hC, hBd⟩ := integral_tupleMass_lt_top hμ T A hA x₀ hx₀
  let v := Real.exp θ - 1
  let F := factorialMomentTerm T A v
  have hm (n : ℕ) : Measurable (tupleMass T A n) :=
    measurable_sumDistinctPoints T n (measurable_regionTupleTest T A hA n)
  have hlt (n : ℕ) : (∫⁻ L, tupleMass T A n L ∂μ) < ∞ :=
    (hBd n).trans_lt ENNReal.ofReal_lt_top
  have hInt (n : ℕ) : Integrable (F n) μ :=
    ((tupleMass_integrable hμ T A hA x₀ hx₀ n).div_const _).const_mul _
  have hNorm (n : ℕ) (L : Ensemble) : ‖F n L‖ =
      |v| ^ n * ((tupleMass T A n L).toReal / (n.factorial : ℝ)) := by
    change |v ^ n * ((tupleMass T A n L).toReal / (n.factorial : ℝ))| = _
    have hNon : 0 ≤ (tupleMass T A n L).toReal / (n.factorial : ℝ) := by positivity
    rw [abs_mul, abs_pow, abs_of_nonneg hNon]
  have hBound (n : ℕ) :
      (∫ L, ‖F n L‖ ∂μ) ≤ (Real.sqrt n * (|v| * C)) ^ n / (n.factorial : ℝ) := by
    simp_rw [hNorm]
    rw [integral_const_mul, integral_div,
      integral_toReal (hm n).aemeasurable (ae_lt_top (hm n) (hlt n).ne)]
    rw [← mul_left_comm |v|, mul_pow, mul_div_assoc]
    gcongr
    have hLe := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBd n)
    rwa [ENNReal.toReal_ofReal (by positivity)] at hLe
  have hSum : Summable (fun n : ℕ => ∫ L, ‖F n L‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hBound
      (summable_fredholmMajorant (mul_nonneg (abs_nonneg _) hC))
  have hPoint : (fun L => ∑' n : ℕ, F n L) =ᵐ[μ]
      (fun L => Real.exp (θ * (regionCount T A L).toReal)) := by
    filter_upwards [regionLabels_finite_ae hμ T A hA x₀ hx₀] with L hL
    rw [factorialMomentTerm_tsum T A v L hL, regionCount_of_finite T A L hL,
      ENNReal.toReal_natCast, mul_comm θ, Real.exp_nat_mul,
      show v + 1 = Real.exp θ by simp [v]]
  have hLinNorm (n : ℕ) : (∫⁻ L, ‖F n L‖ₑ ∂μ) = ‖∫ L, ‖F n L‖ ∂μ‖ₑ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hInt n), ← ofReal_norm,
      Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hLinTop : (∑' n : ℕ, ∫⁻ L, ‖F n L‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [hLinNorm, enorm_eq_nnnorm]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hSum.abs)
  have hExp : Integrable (fun L => Real.exp (θ * (regionCount T A L).toReal)) μ := by
    refine ⟨(Real.measurable_exp.comp
      ((measurable_regionCount T A hA).ennreal_toReal.const_mul θ)).aestronglyMeasurable, ?_⟩
    calc
      _ ≤ ∫⁻ L, ∑' n, ‖F n L‖ₑ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hPoint] with L hL
        rw [← hL]
        exact enorm_tsum_le_tsum_enorm
      _ < ∞ := by
        rw [lintegral_tsum (fun n => (hInt n).aemeasurable.enorm)]
        exact lt_top_iff_ne_top.mpr hLinTop
  refine ⟨hExp, ?_⟩
  have h := hasSum_integral_of_summable_integral_norm hInt hSum
  rw [integral_congr_ae hPoint] at h
  convert h using 1
  funext n
  change _ = ∫ L, v ^ n * ((tupleMass T A n L).toReal / (n.factorial : ℝ)) ∂μ
  rw [integral_const_mul, integral_div,
    integral_tupleMass_eq_correlation hμ T A hA n (ae_lt_top (hm n) (hlt n).ne)]

/-- The Airy count exponential moment, with its coefficients written using the
one-time Airy determinant on a real half-line. -/
theorem airyCountAbove_expMoment_hasSum {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s θ : ℝ) :
    Integrable (fun L => Real.exp (θ * (airyCountAbove t s L).toReal)) μ ∧
      HasSum (fun n : ℕ => (Real.exp θ - 1) ^ n *
        ((∫ z : Fin n → ℝ in univ.pi (fun _ : Fin n => Ioi s),
          airyDeterminant n z ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) /
            (n.factorial : ℝ)))
        (∫ L, Real.exp (θ * (airyCountAbove t s L).toReal) ∂μ) := by
  simpa only [regionCorrelationIntegral_singleton t s, airyCountAbove] using
    regionCount_expMoment_hasSum hμ _ _ (measurableSet_oneTimeRegion t s) s
      (fun _ hz => (show s < _ from hz).le) θ

theorem memLp_airyCountAbove {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ) (t s : ℝ) :
    MemLp (fun L => (airyCountAbove t s L).toReal) 2 μ := by
  have hm := (measurable_airyCountAbove t s).ennreal_toReal
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  have hExp := (airyCountAbove_expMoment_hasSum hμ t s 1).1.const_mul 2
  refine hExp.mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with L
  let N := (airyCountAbove t s L).toReal
  change ‖N ^ 2‖ ≤ 2 * Real.exp (1 * N)
  rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]
  have h := Real.pow_div_factorial_le_exp N (show 0 ≤ N from ENNReal.toReal_nonneg) 2
  norm_num at h
  linarith

/-- Above a fixed level, the count is almost surely a finite natural cardinality. -/
theorem airyCountAbove_natCast_ae {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s : ℝ) : ∀ᵐ L ∂μ, ∃ n : ℕ, airyCountAbove t s L = (n : ℝ≥0∞) := by
  let T := ({t} : Finset ℝ)
  let A := upperRegion T (fun _ => s)
  filter_upwards [regionLabels_finite_ae hμ T A (measurableSet_oneTimeRegion t s) s
    (fun _ hz => (show s < _ from hz).le)] with L hL
  exact ⟨(regionLabels T A L).ncard, regionCount_of_finite T A L hL⟩

/-- The probability of exceeding a rank threshold is bounded by the matching factorial moment. -/
theorem measureReal_rank_above_le_factorialCorrelation {μ : Measure Ensemble}
    (hμ : IsStationaryAiryLaw μ) (t s : ℝ) (j : ℕ) :
    μ.real {L | s < L j t} ≤
      regionCorrelationIntegral ({t} : Finset ℝ) (upperRegion ({t} : Finset ℝ) (fun _ => s))
        (j + 1) / ((j + 1).factorial : ℝ) := by
  letI : IsProbabilityMeasure μ := hμ.1
  let T := ({t} : Finset ℝ)
  let A := upperRegion T (fun _ => s)
  let E : Set Ensemble := {L | s < L j t}
  let k := j + 1
  let g (L : Ensemble) := (tupleMass T A k L).toReal / (k.factorial : ℝ)
  have hA := measurableSet_oneTimeRegion t s
  have hBound : ∀ q ∈ A, s ≤ q.2 := fun _ hz => (show s < _ from hz).le
  have hF := regionLabels_finite_ae hμ T A hA s hBound
  have hg : Integrable g μ := (tupleMass_integrable hμ T A hA s hBound k).div_const _
  have hS : MeasurableSet E := measurableSet_lt measurable_const (measurable_eval j t)
  have hmeas : (∫ L, E.indicator (fun _ => (1 : ℝ)) L ∂μ) = μ.real E := by
    rw [integral_indicator hS, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
  have hDom : E.indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] g := by
    filter_upwards [hF, hμ.2.1] with L hL hOrd
    by_cases hE : L ∈ E
    · have hn := (rank_above_iff_count_above hOrd t s j).mp hE
      change (j : ℝ≥0∞) < regionCount T A L at hn
      rw [regionCount_of_finite T A L hL] at hn
      have hk : k ≤ (regionLabels T A L).ncard := Nat.succ_le_of_lt (by exact_mod_cast hn)
      rw [Set.indicator_of_mem hE]
      change (1 : ℝ) ≤ (tupleMass T A k L).toReal / (k.factorial : ℝ)
      rw [tupleMass, sumDistinctPoints_region_eq_descFactorial T A L k hL,
        ENNReal.toReal_natCast, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have hpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      apply (le_div_iff₀ hpos).2
      rw [one_mul]
      have hc : (1 : ℝ) ≤ ((regionLabels T A L).ncard.choose k : ℝ) := by
        exact_mod_cast Nat.choose_pos hk
      exact le_mul_of_one_le_right hpos.le hc
    · rw [Set.indicator_of_notMem hE]
      unfold g
      positivity
  have hFin : ∀ᵐ L ∂μ, tupleMass T A k L < ∞ := by
    filter_upwards [hF] with L hL
    rw [tupleMass, sumDistinctPoints_region_eq_descFactorial T A L k hL]
    exact ENNReal.natCast_lt_top _
  change μ.real E ≤ regionCorrelationIntegral T A k / (k.factorial : ℝ)
  rw [← hmeas]
  refine (integral_mono_ae ((integrable_const (1 : ℝ)).indicator hS) hg hDom).trans_eq ?_
  change (∫ L, (tupleMass T A k L).toReal / (k.factorial : ℝ) ∂μ) = _
  rw [integral_div, integral_tupleMass_eq_correlation hμ T A hA k hFin]

/-- The Airy count mean is the integral of the Airy kernel on the diagonal. -/
theorem airyCountAbove_mean {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ) (t s : ℝ) :
    (∫ L, (airyCountAbove t s L).toReal ∂μ) = ∫ x in Ioi s, airyKernel x x := by
  rw [airyCountAbove_mean_eq_correlationIntegral hμ t s, regionCorrelationIntegral_singleton]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hp : MeasurePreserving e (Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ))) volume :=
    measurePreserving_funUnique volume (Fin 1)
  have hPre : e ⁻¹' Ioi s = univ.pi (fun _ : Fin 1 => Ioi s) := by
    ext z
    simp only [mem_preimage, mem_univ_pi]
    have he : e z = z 0 := by rfl
    rw [he]
    exact ⟨fun hz i => (Subsingleton.elim (0 : Fin 1) i) ▸ hz, fun h => h 0⟩
  rw [← hPre, ← hp.setIntegral_preimage_emb e.measurableEmbedding (fun x => airyKernel x x)]
  congr 1
  funext z
  change airyDeterminant 1 z = airyKernel (z 0) (z 0)
  simp [airyDeterminant]

theorem airyKernel_symm (x y : ℝ) : airyKernel x y = airyKernel y x := by
  simp only [airyKernel, mul_comm]

theorem measurable_airyKernel : Measurable (fun z : ℝ × ℝ => airyKernel z.1 z.2) := by
  have hm : Measurable (fun z : ℝ × ℝ => (((0 : ℝ), z.1), ((0 : ℝ), z.2))) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  simpa only [Function.comp_def, extendedKernel_same_time] using measurable_extendedKernel.comp hm

theorem airyKernel_integrableOn_Ioi_diag (s : ℝ) :
    IntegrableOn (fun x => airyKernel x x) (Ioi s) := by
  obtain ⟨c, K, hc, hK, h⟩ := exists_extendedKernel_exp_bound 0 0
  refine ((integrableOn_exp_mul_Ioi (show -2 * c < 0 by linarith) s).const_mul K).mono' ?_ ?_
  · exact (measurable_airyKernel.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards with x
    have hx := h x x
    rw [extendedKernel_same_time] at hx
    simpa only [Real.norm_eq_abs, show -c * (x + x) = -2 * c * x by ring] using hx

private theorem airyKernel_sq_integrableOn_Ioi_prod (s : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ => airyKernel z.1 z.2 ^ 2) (Ioi s ×ˢ Ioi s)
      (volume.prod volume) := by
  obtain ⟨c, K, hc, hK, h⟩ := exists_extendedKernel_exp_bound 0 0
  have hExp := integrableOn_exp_mul_Ioi (show -2 * c < 0 by linarith) s
  have hDom := (hExp.mul_prod hExp).const_mul (K ^ 2)
  rw [IntegrableOn, ← Measure.prod_restrict]
  refine hDom.mono' (measurable_airyKernel.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with z
  have hz := h z.1 z.2
  rw [extendedKernel_same_time] at hz
  calc
    ‖airyKernel z.1 z.2 ^ 2‖ = |airyKernel z.1 z.2| ^ 2 := by rw [Real.norm_eq_abs, abs_pow]
    _ ≤ (K * Real.exp (-c * (z.1 + z.2))) ^ 2 := by gcongr
    _ = K ^ 2 * (Real.exp (-2 * c * z.1) * Real.exp (-2 * c * z.2)) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      ring_nf

theorem oneTimeSecondCorrelation (t s : ℝ) :
    regionCorrelationIntegral ({t} : Finset ℝ) (upperRegion ({t} : Finset ℝ) (fun _ => s)) 2 =
      (∫ x in Ioi s, airyKernel x x) ^ 2 -
        ∫ z in Ioi s ×ˢ Ioi s, airyKernel z.1 z.2 ^ 2 ∂volume.prod volume := by
  rw [regionCorrelationIntegral_singleton]
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hp : MeasurePreserving e (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)))
      (volume.prod volume) := measurePreserving_piFinTwo (fun _ => volume)
  have hPre : e ⁻¹' (Ioi s ×ˢ Ioi s) = univ.pi (fun _ : Fin 2 => Ioi s) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    change (z 0 ∈ Ioi s ∧ z 1 ∈ Ioi s) ↔ ∀ j, z j ∈ Ioi s
    exact (Fin.forall_fin_two (p := fun j => z j ∈ Ioi s)).symm
  let f (z : ℝ × ℝ) := airyKernel z.1 z.1 * airyKernel z.2 z.2
  let g (z : ℝ × ℝ) := airyKernel z.1 z.2 ^ 2
  rw [← hPre]
  have hEq : airyDeterminant 2 = fun z => f (e z) - g (e z) := by
    funext z
    unfold airyDeterminant
    rw [Matrix.det_fin_two]
    change f (e z) - airyKernel (z 0) (z 1) * airyKernel (z 1) (z 0) =
      f (e z) - airyKernel (z 0) (z 1)^2
    rw [airyKernel_symm (z 1) (z 0), pow_two]
  rw [hEq, hp.setIntegral_preimage_emb e.measurableEmbedding (fun z => f z - g z) (Ioi s ×ˢ Ioi s)]
  have hf : IntegrableOn f (Ioi s ×ˢ Ioi s) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (airyKernel_integrableOn_Ioi_diag s).mul_prod (airyKernel_integrableOn_Ioi_diag s)
  rw [integral_sub hf (airyKernel_sq_integrableOn_Ioi_prod s)]
  congr 1
  exact (setIntegral_prod_mul (fun x => airyKernel x x) (fun x => airyKernel x x)
    (Ioi s) (Ioi s)).trans (pow_two _).symm

/-- The Airy count variance is its mean minus the squared-kernel integral over the region. -/
theorem airyCountAbove_variance {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ) (t s : ℝ) :
    variance (fun L => (airyCountAbove t s L).toReal) μ =
      (∫ x in Ioi s, airyKernel x x) -
        ∫ z in Ioi s ×ˢ Ioi s, airyKernel z.1 z.2 ^ 2 ∂volume.prod volume := by
  letI : IsProbabilityMeasure μ := hμ.1
  let T := ({t} : Finset ℝ)
  let A := upperRegion T (fun _ => s)
  let N (L : Ensemble) := (airyCountAbove t s L).toReal
  have hA : MeasurableSet A := measurableSet_oneTimeRegion t s
  have hx₀ : ∀ z ∈ A, s ≤ z.2 := fun _ hz => (show s < _ from hz).le
  have hInt (n : ℕ) := tupleMass_integrable hμ T A hA s hx₀ n
  have hN : Integrable N μ := by
    simpa only [N, airyCountAbove, tupleMass, sumDistinctPoints_region_one] using hInt 1
  have hSecond : (fun L => (tupleMass T A 2 L).toReal) =ᵐ[μ] (fun L => N L ^ 2 - N L) := by
    filter_upwards [regionLabels_finite_ae hμ T A hA s hx₀] with L hL
    rw [tupleMass, sumDistinctPoints_region_eq_descFactorial T A L 2 hL, ENNReal.toReal_natCast]
    change _ = (regionCount T A L).toReal ^ 2 - (regionCount T A L).toReal
    rw [regionCount_of_finite T A L hL, ENNReal.toReal_natCast, Nat.cast_descFactorial_two]
    ring
  have hSquare : (fun L => N L ^ 2) =ᵐ[μ] fun L => (tupleMass T A 2 L).toReal + N L := by
    filter_upwards [hSecond] with L h
    change (tupleMass T A 2 L).toReal = N L ^ 2 - N L at h
    rw [h, sub_add_cancel]
  have hLp : MemLp N 2 μ :=
    (memLp_two_iff_integrable_sq hN.aestronglyMeasurable).2 (((hInt 2).add hN).congr hSquare.symm)
  have hfin : ∀ᵐ L ∂μ, tupleMass T A 2 L < ∞ := by
    filter_upwards [regionLabels_finite_ae hμ T A hA s hx₀] with L hL
    rw [tupleMass, sumDistinctPoints_region_eq_descFactorial T A L 2 hL]
    exact ENNReal.natCast_lt_top _
  change variance N μ = _
  rw [variance_eq_sub hLp]
  change (∫ L, N L ^ 2 ∂μ) - (∫ L, N L ∂μ) ^ 2 = _
  rw [integral_congr_ae hSquare, integral_add (hInt 2) hN,
    integral_tupleMass_eq_correlation hμ T A hA 2 hfin, oneTimeSecondCorrelation t s]
  have hmean : (∫ L, N L ∂μ) = ∫ x in Ioi s, airyKernel x x := airyCountAbove_mean hμ t s
  rw [hmean]
  ring

end

end AggarwalHuang
