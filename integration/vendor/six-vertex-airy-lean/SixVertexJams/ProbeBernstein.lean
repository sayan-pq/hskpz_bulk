import SixVertexJams.ProbeStepConcentration
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Independence.Integration

/-!
# The maximal exponential estimate for the probe walk
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SixVertexJams.Probe

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private def prefixProduct (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ j ∈ Finset.range (n + 1), Y j ω

private theorem integral_prefixProduct (Y : ℕ → Ω → ℝ) (hInd : iIndepFun Y μ)
    (hM : ∀ j, StronglyMeasurable (Y j)) (hInt : ∀ j, Integrable (Y j) μ)
    (hOne : ∀ j, (∫ ω, Y j ω ∂μ) = 1) (n : ℕ) :
    Integrable (prefixProduct Y n) μ ∧ (∫ ω, prefixProduct Y n ω ∂μ) = 1 := by
  induction n with
  | zero =>
    have hEq : prefixProduct Y 0 = Y 0 := by funext ω; simp [prefixProduct]
    rw [hEq]
    exact ⟨hInt 0, hOne 0⟩
  | succ n ih =>
    have hI := hInd.indepFun_finsetProd_of_notMem (fun j => (hM j).measurable)
      (s := Finset.range (n + 1)) (i := n + 1) (by simp)
    have hI' : IndepFun (prefixProduct Y n) (Y (n + 1)) μ := by
      have hEq : prefixProduct Y n = ∏ j ∈ Finset.range (n + 1), Y j := by
        funext ω
        rw [prefixProduct, Finset.prod_apply]
      rw [hEq]
      exact hI
    have hEq : prefixProduct Y (n + 1) = prefixProduct Y n * Y (n + 1) := by
      funext ω
      rw [Pi.mul_apply, prefixProduct, prefixProduct, Finset.prod_range_succ]
    rw [hEq]
    refine ⟨hI'.integrable_mul ih.1 (hInt _), ?_⟩
    have hLeft : AEStronglyMeasurable (prefixProduct Y n) μ := ih.1.aestronglyMeasurable
    rw [hI'.integral_mul_eq_mul_integral hLeft ((hM _).aestronglyMeasurable), ih.2, hOne, mul_one]

private theorem prefixProduct_martingale (Y : ℕ → Ω → ℝ) (hInd : iIndepFun Y μ)
    (hM : ∀ j, StronglyMeasurable (Y j)) (hInt : ∀ j, Integrable (Y j) μ)
    (hOne : ∀ j, (∫ ω, Y j ω ∂μ) = 1) :
    Martingale (prefixProduct Y) (Filtration.natural Y hM) μ := by
  letI : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  have hPrefixInt := fun n => (integral_prefixProduct Y hInd hM hInt hOne n).1
  have hAdapt : StronglyAdapted (Filtration.natural Y hM) (prefixProduct Y) := by
    intro n
    unfold prefixProduct
    refine (Finset.range (n + 1)).stronglyMeasurable_fun_prod (f := Y) fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hS : MeasurableSpace.comap (Y i) inferInstance ≤ Filtration.natural Y hM n :=
      le_iSup₂_of_le i hi' le_rfl
    exact (comap_measurable (Y i)).stronglyMeasurable.mono hS
  apply martingale_nat hAdapt hPrefixInt
  intro i
  have hEq : prefixProduct Y (i + 1) = prefixProduct Y i * Y (i + 1) := by
    funext ω
    rw [Pi.mul_apply, prefixProduct, prefixProduct, Finset.prod_range_succ]
  have hPull := condExp_mul_of_stronglyMeasurable_left (hAdapt i)
    (hEq ▸ hPrefixInt (i + 1)) (hInt (i + 1))
  have hNext := hInd.condExp_natural_ae_eq_of_lt hM (Nat.lt_succ_self i)
  rw [hOne (i + 1)] at hNext
  rw [hEq]
  filter_upwards [hPull, hNext] with ω hω hω'
  rw [hω, Pi.mul_apply, hω', mul_one]

private theorem prefixProduct_maximal (Y : ℕ → Ω → ℝ) (hInd : iIndepFun Y μ)
    (hM : ∀ j, StronglyMeasurable (Y j)) (hInt : ∀ j, Integrable (Y j) μ)
    (hOne : ∀ j, (∫ ω, Y j ω ∂μ) = 1) (hPos : ∀ j ω, 0 ≤ Y j ω)
    (n : ℕ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ j ≤ n, a ≤ prefixProduct Y j ω} ≤ a⁻¹ := by
  letI : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  have hNonneg : 0 ≤ prefixProduct Y := fun i ω => Finset.prod_nonneg fun j _ => hPos j ω
  let e : ℝ≥0 := ⟨a, ha.le⟩
  have hD := maximal_ineq (prefixProduct_martingale Y hInd hM hInt hOne).submartingale
    hNonneg (ε := e) n
  have hSet : {ω | (e : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun j => prefixProduct Y j ω)} = {ω | ∃ j ≤ n, a ≤ prefixProduct Y j ω} := by
    ext ω
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, Finset.le_sup'_iff]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    rfl
  rw [hSet] at hD
  have hLe := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg (hNonneg n))] at hLe
  simp only [ENNReal.coe_toReal, e, NNReal.coe_mk] at hLe
  have hPrefix := integral_prefixProduct Y hInd hM hInt hOne n
  have hLe' := setIntegral_le_integral (s := {ω | ∃ j ≤ n, a ≤ prefixProduct Y j ω})
    hPrefix.1 (ae_of_all _ (hNonneg n))
  rw [hPrefix.2] at hLe'
  rw [← one_div, le_div_iff₀' ha]
  exact hLe.trans hLe'

/-- The sum of the first `d` centered increments. -/
def centeredPrefix (X : ℕ → Ω → ℝ) (d : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range d, X j ω

theorem measure_max_centeredPrefix_ge_le_exp (X : ℕ → Ω → ℝ) (hInd : iIndepFun X μ)
    (hM : ∀ j, Measurable (X j)) (n : ℕ) {z C u : ℝ} (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hInt : ∀ j, Integrable (fun ω => Real.exp (z * X j ω)) μ)
    (hMGF : ∀ j, mgf (X j) μ z ≤ Real.exp (C * z ^ 2)) :
    μ.real {ω | ∃ j ≤ n, u ≤ centeredPrefix X (j + 1) ω} ≤
      Real.exp (C * (n + 1 : ℝ) * z ^ 2 - z * u) := by
  letI : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  let Y := fun j ω => Real.exp (z * X j ω) / mgf (X j) μ z
  have hMGFpos (j : ℕ) : 0 < mgf (X j) μ z := mgf_pos (hInt j)
  have hNormMeas (j : ℕ) : Measurable (fun x : ℝ => Real.exp (z * x) / mgf (X j) μ z) :=
    ((measurable_const.mul measurable_id).exp).div_const _
  have hIndY : iIndepFun Y μ := hInd.comp _ hNormMeas
  have hMY (j : ℕ) : StronglyMeasurable (Y j) := ((hNormMeas j).comp (hM j)).stronglyMeasurable
  have hIntY (j : ℕ) : Integrable (Y j) μ := (hInt j).div_const _
  have hOne (j : ℕ) : (∫ ω, Y j ω ∂μ) = 1 := by
    change (∫ ω, Real.exp (z * X j ω) / mgf (X j) μ z ∂μ) = 1
    rw [integral_div]
    exact div_self (hMGFpos j).ne'
  have hPos (j : ℕ) (ω : Ω) : 0 ≤ Y j ω := div_nonneg (Real.exp_pos _).le (hMGFpos j).le
  let a := Real.exp (z * u - C * (n + 1 : ℝ) * z ^ 2)
  have hDom : {ω | ∃ j ≤ n, u ≤ centeredPrefix X (j + 1) ω} ⊆
      {ω | ∃ j ≤ n, a ≤ prefixProduct Y j ω} := by
    rintro ω ⟨j, hj, hu⟩
    refine ⟨j, hj, ?_⟩
    have hProdPos : 0 < ∏ i ∈ Finset.range (j + 1), mgf (X i) μ z :=
      Finset.prod_pos fun i _ => hMGFpos i
    have hProdBound : (∏ i ∈ Finset.range (j + 1), mgf (X i) μ z) ≤
        Real.exp (C * (n + 1 : ℝ) * z ^ 2) := by
      calc
        _ ≤ ∏ _i ∈ Finset.range (j + 1), Real.exp (C * z ^ 2) :=
          Finset.prod_le_prod₀ (fun i _ => (hMGFpos i).le) (fun i _ => hMGF i)
        _ = Real.exp (C * (j + 1 : ℝ) * z ^ 2) := by
          rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
          ring_nf
        _ ≤ _ := Real.exp_le_exp.mpr (by gcongr)
    unfold prefixProduct Y
    rw [Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← centeredPrefix]
    apply (le_div_iff₀ hProdPos).mpr
    calc
      _ ≤ a * Real.exp (C * (n + 1 : ℝ) * z ^ 2) := mul_le_mul_of_nonneg_left hProdBound (Real.exp_pos _).le
      _ = Real.exp (z * u) := by dsimp only [a]; rw [← Real.exp_add, sub_add_cancel]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hz)
  calc
    _ ≤ μ.real {ω | ∃ j ≤ n, a ≤ prefixProduct Y j ω} := measureReal_mono hDom
    _ ≤ a⁻¹ := prefixProduct_maximal Y hIndY hMY hIntY hOne hPos n (Real.exp_pos _)
    _ = _ := by dsimp only [a]; rw [← Real.exp_neg, neg_sub]

private theorem exp_bernstein_optimized {C z0 u : ℝ} {d : ℕ}
    (hC : 0 < C) (hZ : 0 < z0) (hu : 0 ≤ u) (hd : 0 < (d : ℝ)) :
    ∃ z, z ∈ Icc 0 z0 ∧
      C * d * z ^ 2 - z * u ≤ -(min (1 / (4 * C)) (z0 / 2)) * min (u ^ 2 / d) u := by
  let z := min z0 (u / (2 * C * d))
  let c := min (1 / (4 * C)) (z0 / 2)
  have hz : 0 ≤ z := le_min hZ.le (div_nonneg hu (by positivity))
  refine ⟨z, ⟨hz, min_le_left _ _⟩, ?_⟩
  have hzn := (le_div_iff₀ (by positivity : 0 < 2 * C * (d : ℝ))).mp
    (show z ≤ u / (2 * C * d) from min_le_right _ _)
  have h1 : C * d * z ^ 2 - z * u ≤ -(z * u / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hzn hz]
  apply h1.trans
  have hc : 0 ≤ c := le_min (by positivity) (by positivity)
  have h2 : c * min (u ^ 2 / d) u ≤ z * u / 2 := by
    rcases le_total z0 (u / (2 * C * d)) with h | h
    · dsimp only [z]
      rw [min_eq_left h]
      calc
        _ ≤ c * u := mul_le_mul_of_nonneg_left (min_le_right _ _) hc
        _ ≤ (z0 / 2) * u := mul_le_mul_of_nonneg_right (min_le_right _ _) hu
        _ = _ := by ring
    · dsimp only [z]
      rw [min_eq_right h]
      calc
        _ ≤ c * (u ^ 2 / d) := mul_le_mul_of_nonneg_left (min_le_left _ _) hc
        _ ≤ (1 / (4 * C)) * (u ^ 2 / d) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = _ := by ring
  simpa only [neg_mul] using neg_le_neg h2

/-- The one-sided maximal Bernstein bound for independent centered increments
with a common quadratic log-MGF bound on a fixed interval. -/
theorem measure_max_centeredPrefix_ge_le_bernstein (X : ℕ → Ω → ℝ) (hInd : iIndepFun X μ)
    (hM : ∀ j, Measurable (X j)) (n : ℕ) {C z0 u : ℝ} (hC : 0 < C) (hZ : 0 < z0) (hu : 0 ≤ u)
    (hInt : ∀ j z, z ∈ Icc 0 z0 → Integrable (fun ω => Real.exp (z * X j ω)) μ)
    (hMGF : ∀ j z, z ∈ Icc 0 z0 → mgf (X j) μ z ≤ Real.exp (C * z ^ 2)) :
    μ.real {ω | ∃ j ≤ n, u ≤ centeredPrefix X (j + 1) ω} ≤
      Real.exp (-(min (1 / (4 * C)) (z0 / 2)) * min (u ^ 2 / (n + 1 : ℝ)) u) := by
  obtain ⟨z, hz, hBound⟩ := exp_bernstein_optimized hC hZ hu (d := n + 1) (by positivity)
  have hExp := measure_max_centeredPrefix_ge_le_exp X hInd hM n (u := u) hz.1 hC.le
    (fun j => hInt j z hz) (fun j => hMGF j z hz)
  rw [Nat.cast_add, Nat.cast_one] at hBound
  exact hExp.trans (Real.exp_le_exp.mpr hBound)

/-- The two-sided maximal Bernstein estimate (5.3). -/
theorem measure_max_centeredPrefix_abs_ge_le_bernstein (X : ℕ → Ω → ℝ)
    (hInd : iIndepFun X μ) (hM : ∀ j, Measurable (X j)) (n : ℕ)
    {C z0 u : ℝ} (hC : 0 < C) (hZ : 0 < z0) (hu : 0 ≤ u)
    (hInt : ∀ j z, |z| ≤ z0 → Integrable (fun ω => Real.exp (z * X j ω)) μ)
    (hMGF : ∀ j z, |z| ≤ z0 → mgf (X j) μ z ≤ Real.exp (C * z ^ 2)) :
    μ.real {ω | ∃ j ≤ n, u ≤ |centeredPrefix X (j + 1) ω|} ≤
      2 * Real.exp (-(min (1 / (4 * C)) (z0 / 2)) * min (u ^ 2 / (n + 1 : ℝ)) u) := by
  let W := fun i => -(X i)
  have hIndW : iIndepFun W μ := hInd.comp (fun _ x => -x) fun _ => measurable_neg
  have hMW (i : ℕ) : Measurable (W i) := (hM i).neg
  have hUpper := measure_max_centeredPrefix_ge_le_bernstein X hInd hM n hC hZ hu
    (fun j z hz => hInt j z (by rw [abs_of_nonneg hz.1]; exact hz.2))
    (fun j z hz => hMGF j z (by rw [abs_of_nonneg hz.1]; exact hz.2))
  have hLower := measure_max_centeredPrefix_ge_le_bernstein W hIndW hMW n hC hZ hu
    (fun j z hz => by
      simpa only [W, Pi.neg_apply, mul_neg, neg_mul] using
        hInt j (-z) (by rw [abs_neg, abs_of_nonneg hz.1]; exact hz.2))
    (fun j z hz => by
      simpa only [W, mgf_neg, neg_sq] using
        hMGF j (-z) (by rw [abs_neg, abs_of_nonneg hz.1]; exact hz.2))
  have hSet : {ω | ∃ j ≤ n, u ≤ |centeredPrefix X (j + 1) ω|} =
      {ω | ∃ j ≤ n, u ≤ centeredPrefix X (j + 1) ω} ∪
      {ω | ∃ j ≤ n, u ≤ centeredPrefix W (j + 1) ω} := by
    have hW (j : ℕ) (ω : Ω) : centeredPrefix W j ω = -centeredPrefix X j ω := by
      unfold centeredPrefix W
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union, abs_eq_max_neg, le_max_iff, hW]
    constructor
    · rintro ⟨j, hj, h | h⟩
      · exact Or.inl ⟨j, hj, h⟩
      · exact Or.inr ⟨j, hj, h⟩
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, hj, Or.inl h⟩
      · exact ⟨j, hj, Or.inr h⟩
  rw [hSet, two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add hUpper hLower)

/-- The centered real sequence associated with a probe path with inhomogeneous tilts. -/
def centeredSteps (W : Weights) (lam : ℕ → ℝ) (X : ℕ → Ω → ℕ) (j : ℕ) (ω : Ω) : ℝ :=
  (X j ω : ℝ) - stepMean W (lam j)

/-- Estimate (5.3) for the actual uncapped zero-inflated geometric increments,
uniform over arbitrary inhomogeneous tilts in the given compact set. -/
theorem exists_measure_max_probeAbs_le_bernstein (W : Weights) {Theta : Set ℝ}
    (hTheta : IsCompact Theta) (hPos : Theta ⊆ Ioi 0) :
    ∃ c > 0, ∀ (lam : ℕ → ℝ) (hLam : ∀ j, lam j ∈ Theta) (X : ℕ → Ω → ℕ),
      (∀ j, Measurable (X j)) → iIndepFun X μ →
      (∀ j, IdentDistrib (X j) id μ (stepPMF W (hPos (hLam j))).toMeasure) →
      ∀ (n : ℕ) (u : ℝ), 0 ≤ u →
      μ.real {ω | ∃ j ≤ n, u ≤ |centeredPrefix (centeredSteps W lam X) (j + 1) ω|} ≤
        2 * Real.exp (-c * min (u ^ 2 / (n + 1 : ℝ)) u) := by
  obtain ⟨C, hC, z0, hz0, hBounds⟩ := exists_stepCenteredLogMGF_bound_compact W hTheta hPos
  refine ⟨min (1 / (4 * C)) (z0 / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro lam hLam X hM hInd hLaw n u hu
  let f := fun (j : ℕ) (d : ℕ) => (d : ℝ) - stepMean W (lam j)
  have hf (j : ℕ) : Measurable (f j) := measurable_of_countable _
  have hInd' : iIndepFun (centeredSteps W lam X) μ := hInd.comp f hf
  have hM' (j : ℕ) : Measurable (centeredSteps W lam X j) := (hf j).comp (hM j)
  have hLaw' (j : ℕ) : IdentDistrib (centeredSteps W lam X j) (f j) μ
      (stepPMF W (hPos (hLam j))).toMeasure := (hLaw j).comp (hf j)
  apply measure_max_centeredPrefix_abs_ge_le_bernstein _ hInd' hM' n hC hz0 hu
  · intro j z hz
    have hE := (hLaw' j).comp (measurable_const_mul z).exp
    exact hE.integrable_iff.mpr (integrable_centeredExp_stepPMF W (hPos (hLam j))
      (hBounds _ (hLam j) _ hz).1)
  · intro j z hz
    rw [mgf_congr_of_identDistrib _ _ (hLaw' j),
      mgf_centered_stepPMF W (hPos (hLam j)) (hBounds _ (hLam j) _ hz).1]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hBounds _ (hLam j) _ hz).2)

/-- Extend a finite sequence by zero increments. -/
def zeroPadded {N : ℕ} (X : Fin N → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  if hj : j < N then X ⟨j, hj⟩ ω else 0

omit [MeasurableSpace Ω] in
private theorem zeroPadded_eq_of_lt {N : ℕ} (X : Fin N → Ω → ℝ) {j : ℕ} (hj : j < N) :
    zeroPadded X j = X ⟨j, hj⟩ := by
  funext ω
  simp only [zeroPadded, dif_pos hj]

omit [MeasurableSpace Ω] in
private theorem zeroPadded_eq_of_not_lt {N : ℕ} (X : Fin N → Ω → ℝ) {j : ℕ} (hj : ¬ j < N) :
    zeroPadded X j = 0 := by
  funext ω
  simp only [zeroPadded, dif_neg hj, Pi.zero_apply]

theorem measurable_zeroPadded {N : ℕ} (X : Fin N → Ω → ℝ)
    (hM : ∀ j, Measurable (X j)) (j : ℕ) : Measurable (zeroPadded X j) := by
  by_cases hj : j < N
  · rw [zeroPadded_eq_of_lt X hj]
    exact hM ⟨j, hj⟩
  · rw [zeroPadded_eq_of_not_lt X hj]
    exact measurable_const

theorem iIndepFun_zeroPadded {N : ℕ} (X : Fin N → Ω → ℝ) (hInd : iIndepFun X μ) :
    iIndepFun (zeroPadded X) μ := by
  letI : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hSets
  by_cases hBad : ∃ j ∈ S, ¬ j < N ∧ (0 : ℝ) ∉ sets j
  · obtain ⟨j, hj, hNo, hZero⟩ := hBad
    have hEmpty : zeroPadded X j ⁻¹' sets j = ∅ := by
      ext ω
      simp [zeroPadded, hNo, hZero]
    have hLeft : (⋂ i ∈ S, zeroPadded X i ⁻¹' sets i) = ∅ := by
      apply Set.eq_empty_of_subset_empty
      rw [← hEmpty]
      exact iInter₂_subset j hj
    rw [hLeft, measure_empty, Finset.prod_eq_zero hj (by rw [hEmpty, measure_empty])]
  · have hUniv (j : ℕ) (hj : j ∈ S) (hNo : ¬ j < N) : zeroPadded X j ⁻¹' sets j = univ := by
      have hZero : (0 : ℝ) ∈ sets j := by by_contra h; exact hBad ⟨j, hj, hNo, h⟩
      ext ω
      simp [zeroPadded, hNo, hZero]
    let T : Finset (Fin N) := Finset.univ.filter (fun i => i.val ∈ S)
    let e : Fin N ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have hMap : T.map e = S.filter (· < N) := by
      ext j
      simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, e,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, i.isLt⟩
      · rintro ⟨hj, hN⟩
        exact ⟨⟨j, hN⟩, hj, rfl⟩
    have hLeft : (⋂ j ∈ S, zeroPadded X j ⁻¹' sets j) = ⋂ i ∈ T, X i ⁻¹' sets i.val := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h j hj
        have hj' : j.val ∈ S := (Finset.mem_filter.mp hj).2
        simpa only [zeroPadded, dif_pos j.isLt] using h j.val hj'
      · intro h j hj
        by_cases hJ : j < N
        · have hJT : (⟨j, hJ⟩ : Fin N) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          simpa only [zeroPadded, dif_pos hJ] using h ⟨j, hJ⟩ hJT
        · change ω ∈ zeroPadded X j ⁻¹' sets j
          rw [hUniv j hj hJ]
          exact Set.mem_univ _
    rw [hLeft, hInd.measure_inter_preimage_eq_mul T (fun i hi => hSets _ (Finset.mem_filter.mp hi).2)]
    have hProd : ∏ j ∈ S, μ (zeroPadded X j ⁻¹' sets j) =
        ∏ i ∈ T, μ (zeroPadded X (e i) ⁻¹' sets (e i)) := by
      let F := fun j => μ (zeroPadded X j ⁻¹' sets j)
      change ∏ j ∈ S, F j = ∏ i ∈ T, F (e i)
      rw [← Finset.prod_map (f := F), hMap]
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro j hj hNo
      change μ (zeroPadded X j ⁻¹' sets j) = 1
      rw [hUniv j hj (fun h => hNo (Finset.mem_filter.mpr ⟨hj, h⟩)), measure_univ]
    rw [hProd]
    apply Finset.prod_congr rfl
    intro i _
    change μ (X i ⁻¹' sets i.val) = μ (zeroPadded X i.val ⁻¹' sets i.val)
    rw [zeroPadded_eq_of_lt X i.isLt]

/-- Center the increments of a finite inhomogeneous probe and extend them by zeros. -/
def finiteCenteredSteps (W : Weights) {N : ℕ} (lam : Fin N → ℝ)
    (X : Fin N → Ω → ℕ) : ℕ → Ω → ℝ :=
  zeroPadded fun j ω => (X j ω : ℝ) - stepMean W (lam j)

theorem iIndepFun_finiteCenteredSteps (W : Weights) {N : ℕ} (lam : Fin N → ℝ)
    (X : Fin N → Ω → ℕ) (hInd : iIndepFun X μ) : iIndepFun (finiteCenteredSteps W lam X) μ :=
  iIndepFun_zeroPadded _ (hInd.comp (fun j d => (d : ℝ) - stepMean W (lam j))
    (fun _ => measurable_of_countable _))

theorem measurable_finiteCenteredSteps (W : Weights) {N : ℕ} (lam : Fin N → ℝ)
    (X : Fin N → Ω → ℕ) (hM : ∀ j, Measurable (X j)) (j : ℕ) :
    Measurable (finiteCenteredSteps W lam X j) :=
  measurable_zeroPadded _ (fun i => (measurable_of_countable (fun d : ℕ => (d : ℝ) -
    stepMean W (lam i))).comp (hM i)) j

theorem finiteCenteredSteps_mgf_bound (W : Weights) {Theta : Set ℝ} (hPos : Theta ⊆ Ioi 0)
    {C z0 : ℝ} (hC : 0 ≤ C)
    (hBounds : ∀ lam ∈ Theta, ∀ z : ℝ, |z| ≤ z0 →
      0 < lam - z ∧ |stepCenteredLogMGF W lam z| ≤ C * z ^ 2)
    {N : ℕ} (lam : Fin N → ℝ) (hLam : ∀ j, lam j ∈ Theta) (X : Fin N → Ω → ℕ)
    (hμ : IsProbabilityMeasure μ)
    (hLaw : ∀ j, IdentDistrib (X j) id μ (stepPMF W (hPos (hLam j))).toMeasure)
    (j : ℕ) (z : ℝ) (hz : |z| ≤ z0) :
    Integrable (fun ω => Real.exp (z * finiteCenteredSteps W lam X j ω)) μ ∧
      mgf (finiteCenteredSteps W lam X j) μ z ≤ Real.exp (C * z ^ 2) := by
  letI : IsProbabilityMeasure μ := hμ
  by_cases hJ : j < N
  · let i : Fin N := ⟨j, hJ⟩
    let f : ℕ → ℝ := fun d => (d : ℝ) - stepMean W (lam i)
    have hLaw' : IdentDistrib (finiteCenteredSteps W lam X j) f μ
        (stepPMF W (hPos (hLam i))).toMeasure := by
      rw [finiteCenteredSteps, zeroPadded_eq_of_lt _ hJ]
      exact (hLaw i).comp (measurable_of_countable f)
    have hE := hLaw'.comp (measurable_const_mul z).exp
    have hSub := (hBounds _ (hLam i) _ hz).1
    refine ⟨hE.integrable_iff.mpr (integrable_centeredExp_stepPMF W (hPos (hLam i)) hSub), ?_⟩
    rw [mgf_congr_of_identDistrib _ _ hLaw', mgf_centered_stepPMF W (hPos (hLam i)) hSub]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hBounds _ (hLam i) _ hz).2)
  · have h0 : finiteCenteredSteps W lam X j = 0 := by
      funext ω
      simp [finiteCenteredSteps, zeroPadded, hJ]
    rw [h0, mgf]
    simp only [Pi.zero_apply, mul_zero, Real.exp_zero, integrable_const, integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul, true_and, Real.one_le_exp_iff]
    positivity

/-- A single pair of log-MGF constants controls the centered increments of every
finite probe whose tilts lie in the same compact positive set. -/
theorem exists_finiteCenteredSteps_mgf_bound (W : Weights) {Theta : Set ℝ}
    (hTheta : IsCompact Theta) (hPos : Theta ⊆ Ioi 0) :
    ∃ C > 0, ∃ z0 > 0, ∀ {N : ℕ} (lam : Fin N → ℝ) (hLam : ∀ j, lam j ∈ Theta)
      (X : Fin N → Ω → ℕ), IsProbabilityMeasure μ →
      (∀ j, IdentDistrib (X j) id μ (stepPMF W (hPos (hLam j))).toMeasure) →
      ∀ (j : ℕ) (z : ℝ), |z| ≤ z0 →
      Integrable (fun ω => Real.exp (z * finiteCenteredSteps W lam X j ω)) μ ∧
      mgf (finiteCenteredSteps W lam X j) μ z ≤ Real.exp (C * z ^ 2) := by
  obtain ⟨C, hC, z0, hz0, hBounds⟩ := exists_stepCenteredLogMGF_bound_compact W hTheta hPos
  exact ⟨C, hC, z0, hz0, finiteCenteredSteps_mgf_bound W hPos hC.le hBounds⟩

end

end SixVertexJams.Probe
