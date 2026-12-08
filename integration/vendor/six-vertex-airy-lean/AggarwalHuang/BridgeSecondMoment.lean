import AggarwalHuang.FreeBridgeLowerEnvelope
import AggarwalHuang.UnitBridgeHeightCoupling

/-!
# Uniform L² moment bounds for free and wall-constrained ordered bridges

Using the Hermitian-bridge spectrum excess tail and pathwise height
monotonicity, we establish explicit polynomial second-moment bounds
and `MemLp · 2` integrability for both free ordered bridges and
lower-wall-constrained bridges.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

private theorem tsum_inv_sq_succ_le_two :
    (∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 : ℤ)) ≤ 2 := by
  have hSumm : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-2 : ℤ)) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    have hShift := (summable_nat_add_iff 1).mpr h
    refine hShift.congr fun k => ?_
    simp only [Nat.cast_add, Nat.cast_one, zpow_neg, zpow_two, sq]
  have hBound (N : ℕ) :
      (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-2 : ℤ)) ≤ 2 := by
    cases N with
    | zero => norm_num
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, one_zpow]
      have hTail :
          (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) + 1) ^ (-2 : ℤ)) ≤ 1 := by
        have hTerm (k : ℕ) :
            (((k + 1 : ℕ) : ℝ) + 1) ^ (-2 : ℤ) ≤
              1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have hCast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
          rw [hCast, zpow_neg, zpow_two, ← one_div]
          rw [div_sub_div _ _ hk1.ne' hk2.ne']
          have hSub : 1 * ((k : ℝ) + 2) - ((k : ℝ) + 1) * 1 = 1 := by ring
          rw [hSub]
          apply div_le_div_of_nonneg_left zero_le_one (mul_pos hk1 hk2)
          nlinarith only [hk1]
        refine (Finset.sum_le_sum fun k _ => hTerm k).trans ?_
        have hTele :
            (∑ k ∈ Finset.range M, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
              1 - 1 / ((M : ℝ) + 1) := by
          induction M with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        rw [hTele]
        have hNonneg : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
        linarith only [hNonneg]
      linarith only [hTail]
  exact hSumm.tsum_le_of_sum_range_le hBound

private theorem exp_neg_half_sq_mul_sq_le (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 * Real.exp (-(((k : ℝ) + 1) ^ 2 / 2)) ≤
      8 * ((k : ℝ) + 1) ^ (-2 : ℤ) := by
  have hx : 0 ≤ ((k : ℝ) + 1) ^ 2 / 2 := by positivity
  have hExp := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hExp
  have hLower : ((k : ℝ) + 1) ^ 4 / 8 ≤ Real.exp (((k : ℝ) + 1) ^ 2 / 2) := by
    have hEq : (((k : ℝ) + 1) ^ 2 / 2) ^ 2 / 2 = ((k : ℝ) + 1) ^ 4 / 8 := by ring
    linarith only [hExp, hEq, hx]
  have hPos : 0 < ((k : ℝ) + 1) ^ 4 / 8 := by positivity
  have hInv : Real.exp (-(((k : ℝ) + 1) ^ 2 / 2)) ≤ 8 / ((k : ℝ) + 1) ^ 4 := by
    rw [Real.exp_neg]
    refine (inv_anti₀ hPos hLower).trans_eq ?_
    field_simp
  refine (mul_le_mul_of_nonneg_left hInv (by positivity)).trans_eq ?_
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [zpow_neg, zpow_two]
  field_simp [hk]

private lemma ae_smul_of_ae {α : Type*} [MeasurableSpace α] {ν : Measure α} {p : α → Prop}
    (h : ∀ᵐ x ∂ν, p x) (c : ℝ≥0∞) : ∀ᵐ x ∂(c • ν), p x := by
  rw [ae_iff] at h ⊢
  rw [Measure.smul_apply, smul_eq_mul, h, mul_zero]

private lemma ennreal_tsum_le_zero_add (g : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, g k) ≤ g 0 + ∑' k : ℕ, g (k + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', add_comm]
    exact add_le_add_right (ENNReal.sum_le_tsum (Finset.range m)) (g 0)

/-- Any measurable real function with a Gaussian tail above threshold `A₀ ≥ 0`
lies in `L²(μ)` with an explicit quadratic second-moment bound. -/
theorem memLp_two_and_integral_sq_of_gaussian_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {A₀ C : ℝ} (hA₀ : 0 ≤ A₀) (hC : 0 ≤ C)
    (hTail : ∀ s : ℝ, 0 ≤ s →
      μ {ω | A₀ + s < |f ω|} ≤ ENNReal.ofReal (C * Real.exp (-(s ^ 2 / 2)))) :
    MemLp f 2 μ ∧
      (∫ ω, (f ω) ^ 2 ∂μ) ≤ (A₀ + 1) ^ 2 + 32 * C * ((A₀ + 1) ^ 2 + 1) := by
  let S : ℕ → Set Ω := fun k =>
    match k with
    | 0 => {ω | |f ω| ≤ A₀ + 1}
    | k + 1 => {ω | A₀ + ((k : ℝ) + 1) < |f ω| ∧ |f ω| ≤ A₀ + ((k : ℝ) + 2)}
  have hSMeas : ∀ k, MeasurableSet (S k) := by
    intro k
    cases k with
    | zero => exact measurableSet_le hf.abs measurable_const
    | succ k =>
      exact (measurableSet_lt measurable_const hf.abs).inter
        (measurableSet_le hf.abs measurable_const)
  have hUnion : (⋃ k : ℕ, S k) = univ := by
    ext ω
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h0 : |f ω| ≤ A₀ + 1
    · exact ⟨0, h0⟩
    · push_neg at h0
      have hPos : 0 < |f ω| - (A₀ + 1) := by linarith only [h0]
      have hCeilPos : 0 < ⌈|f ω| - (A₀ + 1)⌉₊ := Nat.ceil_pos.mpr hPos
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hCeilPos.ne'
      have hHi : |f ω| - (A₀ + 1) ≤ (m : ℝ) + 1 := by
        have h := Nat.le_ceil (|f ω| - (A₀ + 1))
        rw [hm] at h
        push_cast at h
        exact h
      have hLo : (m : ℝ) < |f ω| - (A₀ + 1) := by
        have hlt : m < ⌈|f ω| - (A₀ + 1)⌉₊ := by omega
        exact Nat.lt_ceil.mp hlt
      refine ⟨m + 1, ?_, ?_⟩
      · linarith only [hLo]
      · linarith only [hHi]
  have hLintBound :
      (∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂μ) ≤
        ENNReal.ofReal ((A₀ + 1) ^ 2 + 32 * C * ((A₀ + 1) ^ 2 + 1)) := by
    have hSplit :
        (∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂μ) ≤
          ∑' k : ℕ, ∫⁻ ω in S k, ENNReal.ofReal ((f ω) ^ 2) ∂μ := by
      rw [← setLIntegral_univ, ← hUnion]
      exact lintegral_iUnion_le S (fun ω => ENNReal.ofReal ((f ω) ^ 2))
    refine hSplit.trans ((ennreal_tsum_le_zero_add (fun k : ℕ =>
      ∫⁻ ω in S k, ENNReal.ofReal ((f ω) ^ 2) ∂μ)).trans ?_)
    have hZero :
        (∫⁻ ω in S 0, ENNReal.ofReal ((f ω) ^ 2) ∂μ) ≤ ENNReal.ofReal ((A₀ + 1) ^ 2) := by
      calc
        (∫⁻ ω in S 0, ENNReal.ofReal ((f ω) ^ 2) ∂μ)
            ≤ ∫⁻ _ in S 0, ENNReal.ofReal ((A₀ + 1) ^ 2) ∂μ := by
              refine setLIntegral_mono' (hSMeas 0) fun ω hω => ?_
              apply ENNReal.ofReal_le_ofReal
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hω 2
        _ = ENNReal.ofReal ((A₀ + 1) ^ 2) * μ (S 0) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal ((A₀ + 1) ^ 2) * 1 := mul_le_mul_right prob_le_one _
        _ = ENNReal.ofReal ((A₀ + 1) ^ 2) := mul_one _
    have hTerm (k : ℕ) :
        (∫⁻ ω in S (k + 1), ENNReal.ofReal ((f ω) ^ 2) ∂μ) ≤
          ENNReal.ofReal (16 * C * ((A₀ + 1) ^ 2 + 1) * ((k : ℝ) + 1) ^ (-2 : ℤ)) := by
      have hSq (ω : Ω) (hω : ω ∈ S (k + 1)) :
          (f ω) ^ 2 ≤ 2 * (A₀ + 1) ^ 2 + 2 * ((k : ℝ) + 1) ^ 2 := by
        have h1 : |f ω| ≤ (A₀ + 1) + ((k : ℝ) + 1) := by linarith only [hω.2]
        have h2 : (f ω) ^ 2 ≤ ((A₀ + 1) + ((k : ℝ) + 1)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        nlinarith only [h2, sq_nonneg ((A₀ + 1) - ((k : ℝ) + 1))]
      have hMeasLe : μ (S (k + 1)) ≤
          ENNReal.ofReal (C * Real.exp (-(((k : ℝ) + 1) ^ 2 / 2))) := by
        have hSub : S (k+1) ⊆ {ω | A₀ + ((k:ℝ)+1) < |f ω|} := by
          intro ω hω
          exact hω.1
        refine (measure_mono hSub).trans ?_
        exact hTail ((k : ℝ) + 1) (by positivity)
      calc
        (∫⁻ ω in S (k + 1), ENNReal.ofReal ((f ω) ^ 2) ∂μ)
            ≤ ∫⁻ _ in S (k + 1),
                ENNReal.ofReal (2 * (A₀ + 1) ^ 2 + 2 * ((k : ℝ) + 1) ^ 2) ∂μ :=
              setLIntegral_mono' (hSMeas (k + 1)) fun ω hω => ENNReal.ofReal_le_ofReal (hSq ω hω)
        _ = ENNReal.ofReal (2 * (A₀ + 1) ^ 2 + 2 * ((k : ℝ) + 1) ^ 2) * μ (S (k + 1)) :=
              setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (2 * (A₀ + 1) ^ 2 + 2 * ((k : ℝ) + 1) ^ 2) *
              ENNReal.ofReal (C * Real.exp (-(((k : ℝ) + 1) ^ 2 / 2))) :=
              mul_le_mul_right hMeasLe _
        _ = ENNReal.ofReal ((2 * (A₀ + 1) ^ 2 + 2 * ((k : ℝ) + 1) ^ 2) *
              (C * Real.exp (-(((k : ℝ) + 1) ^ 2 / 2)))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (16 * C * ((A₀ + 1) ^ 2 + 1) * ((k : ℝ) + 1) ^ (-2 : ℤ)) := by
              apply ENNReal.ofReal_le_ofReal
              have hE1 := exp_neg_half_sq_mul_sq_le k
              have hK1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
                have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
                nlinarith only [hk]
              have hE0 : Real.exp (-(((k : ℝ) + 1) ^ 2 / 2)) ≤
                  8 * ((k : ℝ) + 1) ^ (-2 : ℤ) := by
                have h := mul_le_mul_of_nonneg_right hK1 (Real.exp_nonneg (-(((k : ℝ) + 1) ^ 2 / 2)))
                rw [one_mul] at h
                exact h.trans hE1
              have hP1 := mul_le_mul_of_nonneg_left hE0 (show 0 ≤ 2 * (A₀ + 1) ^ 2 * C by positivity)
              have hP2 := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ 2 * C by positivity)
              nlinarith only [hP1, hP2]
    have hTailSum :
        (∑' k : ℕ, ∫⁻ ω in S (k + 1), ENNReal.ofReal ((f ω) ^ 2) ∂μ) ≤
          ENNReal.ofReal (32 * C * ((A₀ + 1) ^ 2 + 1)) := by
      refine (ENNReal.tsum_le_tsum hTerm).trans ?_
      have hConst : ∀ k : ℕ,
          ENNReal.ofReal (16 * C * ((A₀ + 1) ^ 2 + 1) * ((k : ℝ) + 1) ^ (-2 : ℤ)) =
            ENNReal.ofReal (16 * C * ((A₀ + 1) ^ 2 + 1)) *
              ENNReal.ofReal (((k : ℝ) + 1) ^ (-2 : ℤ)) := fun k =>
        ENNReal.ofReal_mul (by positivity)
      simp_rw [hConst, ENNReal.tsum_mul_left]
      have hSumm : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-2 : ℤ)) := by
        have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
        refine ((summable_nat_add_iff 1).mpr h).congr fun k => ?_
        simp only [Nat.cast_add, Nat.cast_one, zpow_neg, zpow_two, sq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hSumm,
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hLe := mul_le_mul_of_nonneg_left tsum_inv_sq_succ_le_two
        (show 0 ≤ 16 * C * ((A₀ + 1) ^ 2 + 1) by positivity)
      linarith only [hLe]
    refine (add_le_add hZero hTailSum).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hMemLp : MemLp f 2 μ := by
    apply (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num) hf.aestronglyMeasurable).2
    simp only [ENNReal.toReal_ofNat]
    have hEq : (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂μ := by
      refine lintegral_congr fun ω => ?_
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hEq]
    exact lt_of_le_of_lt hLintBound ENNReal.ofReal_lt_top
  refine ⟨hMemLp, ?_⟩
  have hIntSq : Integrable (fun ω => (f ω) ^ 2) μ := hMemLp.integrable_sq
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg (f ω))
    hIntSq.aestronglyMeasurable]
  exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hLintBound ENNReal.ofReal_lt_top).ne
    ENNReal.ofReal_ne_top |>.mpr hLintBound).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem hermitian_tail_constants :
    ∃ (C₀ u₀ : ℝ), 0 < C₀ ∧ 0 ≤ u₀ ∧
      C₀ * Real.exp (-(u₀ ^ 2 / 2)) ≤ 1 / 8 ∧
      ∀ (n : ℕ) (u : ℝ), 0 ≤ u →
        hermitianBridgeEigenMeasure n {p | 3 * Real.sqrt (n : ℝ) + u < ‖p‖} ≤
          ENNReal.ofReal (C₀ * Real.exp (-(1 / 5 : ℝ) * (n : ℝ) - u ^ 2 / 2)) := by
  obtain ⟨C₀, hC₀, hTail⟩ := exists_hermitianBridgeEigenMeasure_spectrumExcessTail
  let u₀ := Real.sqrt (2 * Real.log (8 * (C₀ + 1)))
  have hLogPos : 0 ≤ Real.log (8 * (C₀ + 1)) := Real.log_nonneg (by linarith only [hC₀])
  have hu₀ : 0 ≤ u₀ := Real.sqrt_nonneg _
  have hu₀Sq : u₀ ^ 2 = 2 * Real.log (8 * (C₀ + 1)) := Real.sq_sqrt (by positivity)
  have hSmall : C₀ * Real.exp (-(u₀ ^ 2 / 2)) ≤ 1 / 8 := by
    rw [hu₀Sq, show -(2 * Real.log (8 * (C₀ + 1)) / 2) = -Real.log (8 * (C₀ + 1)) by ring,
      Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 8 * (C₀ + 1)), ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hC₀]
  exact ⟨C₀, u₀, hC₀, hu₀, hSmall, hTail⟩

/-- Explicit uniform `L²` integrability and second-moment bound for any coordinate
of a free ordered Brownian bridge family. -/
theorem exists_freeOrderedBridge_secondMoment_bound :
    ∃ K_mom > (0 : ℝ), ∀ {N : ℕ} {x y : Fin (N + 1) → ℝ},
      StrictAnti x → StrictAnti y →
      ∀ (i : Fin (N + 1)) (τ : UnitTime),
        let M_end := max (max |x 0| |x (Fin.last N)|) (max |y 0| |y (Fin.last N)|)
        MemLp (fun p : Block N => p i τ) 2 (freeOrderedBridgeMeasure x y) ∧
        (∫ p : Block N, (p i τ) ^ 2 ∂freeOrderedBridgeMeasure x y) ≤
          K_mom * (M_end ^ 2 + (N : ℝ) + 1) := by
  obtain ⟨C₀, u₀, hC₀, hu₀, hSmall, hTail⟩ := hermitian_tail_constants
  let K_mom : ℝ := (1 + 128 * C₀) * (6 * (3 + u₀ + 3) ^ 2 + 1) + 128 * C₀
  have hKpos : 0 < K_mom := by dsimp only [K_mom]; positivity
  refine ⟨K_mom, hKpos, ?_⟩
  intro N x y hx hy i τ M_end
  letI : IsProbabilityMeasure (freeOrderedBridgeMeasure x y) :=
    freeOrderedBridgeMeasure_isProbability hx hy
  have hM_nonneg : 0 ≤ M_end :=
    le_trans (abs_nonneg (x 0)) ((le_max_left _ _).trans (le_max_left _ _))
  have hxUp (j : Fin (N + 1)) : x j ≤ M_end := by
    have h1 : x j ≤ x 0 := hx.antitone (Fin.zero_le j)
    exact h1.trans ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hyUp (j : Fin (N + 1)) : y j ≤ M_end := by
    have h1 : y j ≤ y 0 := hy.antitone (Fin.zero_le j)
    exact h1.trans ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hxLo (j : Fin (N + 1)) : -M_end ≤ x j := by
    have h1 : x (Fin.last N) ≤ x j := hx.antitone (Fin.le_last j)
    have h2 : -|x (Fin.last N)| ≤ x (Fin.last N) := neg_abs_le _
    have h3 : |x (Fin.last N)| ≤ M_end := (le_max_right _ _).trans (le_max_left _ _)
    linarith only [h1, h2, h3]
  have hyLo (j : Fin (N + 1)) : -M_end ≤ y j := by
    have h1 : y (Fin.last N) ≤ y j := hy.antitone (Fin.le_last j)
    have h2 : -|y (Fin.last N)| ≤ y (Fin.last N) := neg_abs_le _
    have h3 : |y (Fin.last N)| ≤ M_end := (le_max_right _ _).trans (le_max_right _ _)
    linarith only [h1, h2, h3]
  let R₀ : ℝ := 3 * Real.sqrt ((N + 1 : ℕ) : ℝ) + u₀ + 2
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  let A₀ : ℝ := M_end + R₀
  have hA₀ : 0 ≤ A₀ := add_nonneg hM_nonneg hR₀
  have hObsTail : ∀ s : ℝ, 0 ≤ s →
      freeOrderedBridgeMeasure x y {p : Block N | A₀ + s < |p i τ|} ≤
        ENNReal.ofReal ((4 * C₀) * Real.exp (-(s ^ 2 / 2))) := by
    intro s hs
    let u := u₀ + s
    have hu : 0 ≤ u := add_nonneg hu₀ hs
    let ε := C₀ * Real.exp (-(1 / 5 : ℝ) * ((N + 1 : ℕ) : ℝ) - u ^ 2 / 2)
    have hεPos : 0 < ε := mul_pos hC₀ (Real.exp_pos _)
    have hExpLe : Real.exp (-(1 / 5 : ℝ) * ((N + 1 : ℕ) : ℝ) - u ^ 2 / 2) ≤
        Real.exp (-(u₀ ^ 2 / 2)) := by
      apply Real.exp_le_exp.mpr
      have hN0 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hUsq : u₀ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hu₀ (by linarith only [hs]) 2
      linarith only [hN0, hUsq]
    have hExpS : Real.exp (-(1 / 5 : ℝ) * ((N + 1 : ℕ) : ℝ) - u ^ 2 / 2) ≤
        Real.exp (-(s ^ 2 / 2)) := by
      apply Real.exp_le_exp.mpr
      have hN0 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hSsq : s ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hs (by linarith only [hu₀]) 2
      linarith only [hN0, hSsq]
    have hεLt : ε < 1 / 4 := by
      have h1 : ε ≤ C₀ * Real.exp (-(u₀ ^ 2 / 2)) := mul_le_mul_of_nonneg_left hExpLe hC₀.le
      linarith only [h1, hSmall]
    let r := 3 * Real.sqrt ((N + 1 : ℕ) : ℝ) + u
    let R := r + 1
    have hEqR : M_end + 1 + R = A₀ + s := by dsimp only [A₀, R₀, R, r, u]; ring
    have hUp := freeBridge_upperEnvelope_tail hx hy hxUp hyUp (show r < R by dsimp [R]; linarith)
      hεPos hεLt (hTail (N + 1) u hu)
    rw [← freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hx hy, hEqR] at hUp
    have hLo := freeBridge_lowerEnvelope_tail hx hy hxLo hyLo (show r < R by dsimp [R]; linarith)
      hεPos hεLt (hTail (N + 1) u hu)
    rw [hEqR] at hLo
    have hOrdAE : ∀ᵐ p ∂freeOrderedBridgeMeasure x y, p ∈ freeBridgeOrdered (N + 1) := by
      rw [freeOrderedBridgeMeasure]
      exact ae_smul_of_ae (ae_restrict_mem (measurableSet_freeBridgeOrdered (N + 1))) _
    let U₁ : Set (Block N) := {p : Block N | ∃ t : UnitTime, A₀ + s < p 0 t}
    let U₂ : Set (Block N) := {p : Block N | ∃ t : UnitTime, p (Fin.last N) t < -(A₀ + s)}
    have hAE : ∀ᵐ p ∂freeOrderedBridgeMeasure x y,
        p ∈ ({p : Block N | A₀ + s < |p i τ|} : Set (Block N)) → p ∈ U₁ ∪ U₂ := by
      filter_upwards [hOrdAE] with p hp hBig
      have hAnti : StrictAnti (fun j : Fin (N + 1) => p j τ) := mem_freeBridgeOrdered.mp hp τ
      have hTop : p i τ ≤ p 0 τ := hAnti.antitone (Fin.zero_le i)
      have hBot : p (Fin.last N) τ ≤ p i τ := hAnti.antitone (Fin.le_last i)
      rcases lt_abs.mp hBig with hPos | hNeg
      · exact Or.inl ⟨τ, hPos.trans_le hTop⟩
      · exact Or.inr ⟨τ, hBot.trans_lt (by linarith only [hNeg])⟩
    refine (measure_mono_ae hAE).trans ((measure_union_le U₁ U₂).trans ((add_le_add hUp hLo).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hLe := mul_le_mul_of_nonneg_left hExpS hC₀.le
    dsimp only [ε] at hLe ⊢
    linarith only [hLe]
  have hMeas : Measurable (fun p : Block N => p i τ) :=
    ((continuous_eval_const τ).comp (continuous_apply i)).measurable
  obtain ⟨hMem, hInt⟩ := memLp_two_and_integral_sq_of_gaussian_tail hMeas hA₀ (by positivity) hObsTail
  refine ⟨hMem, hInt.trans ?_⟩
  have hSqrt : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) := by
    push_cast; exact le_rfl
  have hA1Sq : (A₀ + 1) ^ 2 ≤ 6 * (3 + u₀ + 3) ^ 2 * (M_end ^ 2 + (N : ℝ) + 1) := by
    have hA1 : A₀ + 1 ≤ M_end + (3 + u₀ + 3) * Real.sqrt ((N : ℝ) + 1) := by
      have hOne : (1 : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) :=
        Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg N))
      dsimp only [A₀, R₀]
      push_cast
      nlinarith only [hOne, hu₀]
    have hSq1 : (A₀ + 1) ^ 2 ≤ (M_end + (3 + u₀ + 3) * Real.sqrt ((N : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA1 2
    have hSq2 : (M_end + (3 + u₀ + 3) * Real.sqrt ((N : ℝ) + 1)) ^ 2 ≤
        2 * M_end ^ 2 + 2 * (3 + u₀ + 3) ^ 2 * ((N : ℝ) + 1) := by
      have hSqR : (Real.sqrt ((N : ℝ) + 1)) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hCross := sq_nonneg (M_end - (3 + u₀ + 3) * Real.sqrt ((N : ℝ) + 1))
      nlinarith only [hSqR, hCross]
    have hC1 : (1 : ℝ) ≤ (3 + u₀ + 3) ^ 2 := by nlinarith only [hu₀]
    have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    nlinarith only [hSq1, hSq2, hC1, hN1, sq_nonneg M_end]
  have hOneLe : (1 : ℝ) ≤ M_end ^ 2 + (N : ℝ) + 1 := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith only [hN0, sq_nonneg M_end]
  dsimp only [K_mom]
  nlinarith only [hA1Sq, hOneLe, hC₀, sq_nonneg (A₀ + 1)]

/-- Explicit uniform `L²` integrability and second-moment bound for any coordinate
of a lower-wall-constrained ordered Brownian bridge family. -/
theorem exists_wallBridge_secondMoment_bound :
    ∃ K_mom > (0 : ℝ), ∀ {N : ℕ} {x y : Fin (N + 1) → ℝ},
      StrictAnti x → StrictAnti y →
      ∀ (f : UnitPath),
        0 < independentUnitBridges x y
          (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) →
      let μ := normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
      ∀ (i : Fin (N + 1)) (τ : UnitTime),
        let M_end := max (max |x 0| |x (Fin.last N)|) (max |y 0| |y (Fin.last N)|)
        MemLp (fun p : Block N => p i τ) 2 μ ∧
        (∫ p : Block N, (p i τ) ^ 2 ∂μ) ≤
          K_mom * ((M_end + ‖f‖ + (N : ℝ) + 1) ^ 2) := by
  obtain ⟨C₀, u₀, hC₀, hu₀, hSmall, hTail⟩ := hermitian_tail_constants
  let B₀ : ℝ := 6 + 2 * u₀ + 9
  let K_mom : ℝ := (1 + 128 * C₀) * B₀ ^ 2 + 128 * C₀
  have hKpos : 0 < K_mom := by dsimp only [K_mom, B₀]; positivity
  refine ⟨K_mom, hKpos, ?_⟩
  intro N x y hx hy f hP μ i τ M_end
  have hEmeas : MeasurableSet (unitBridgeAvoidanceEvent (n := N + 1)
      (fun t => (f t : EReal)) (fun _ => ⊤)) :=
    measurableSet_unitBridgeAvoidanceEvent
      (continuous_coe_real_ereal.comp f.continuous) continuous_const
  haveI : IsProbabilityMeasure μ := by
    constructor
    dsimp only [μ, normalizedRestriction]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hP.ne' (measure_ne_top _ _)]
  have hM_nonneg : 0 ≤ M_end :=
    le_trans (abs_nonneg (x 0)) ((le_max_left _ _).trans (le_max_left _ _))
  have hMf : 0 ≤ ‖f‖ := norm_nonneg f
  let R₀ : ℝ := 3 * Real.sqrt ((N + 1 : ℕ) : ℝ) + u₀ + 2
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  let M₀ : ℝ := max ‖f‖ M_end + R₀ + 2
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  let xHi : Fin (N + 1) → ℝ := fun j => M₀ + ((N - j.val : ℕ) : ℝ)
  have hxHi : StrictAnti xHi := by
    intro a b hab
    dsimp only [xHi]
    have hlt : N - b.val < N - a.val := by omega
    have hcast : ((N - b.val : ℕ) : ℝ) < ((N - a.val : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith only [hcast]
  have hxLe : x ≤ xHi := by
    intro j
    have h1 : x j ≤ M_end := (hx.antitone (Fin.zero_le j)).trans
      ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have h2 : M_end ≤ M₀ := (le_max_right ‖f‖ M_end).trans (by dsimp only [M₀]; linarith only [hR₀])
    dsimp only [xHi]
    linarith only [h1, h2, Nat.cast_nonneg (α := ℝ) (N - j.val)]
  have hyLe : y ≤ xHi := by
    intro j
    have h1 : y j ≤ M_end := (hy.antitone (Fin.zero_le j)).trans
      ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    have h2 : M_end ≤ M₀ := (le_max_right ‖f‖ M_end).trans (by dsimp only [M₀]; linarith only [hR₀])
    dsimp only [xHi]
    linarith only [h1, h2, Nat.cast_nonneg (α := ℝ) (N - j.val)]
  let fHi : UnitPath := ContinuousMap.const UnitTime ‖f‖
  have hfLe : ∀ t : UnitTime, f t ≤ fHi t := fun t => by
    have h := ContinuousMap.norm_coe_le_norm f t
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  -- Under `QHi := freeOrderedBridgeMeasure xHi xHi`, the bottom curve stays strictly above `‖f‖`
  -- with probability at least `1/2`.
  let QHi := freeOrderedBridgeMeasure xHi xHi
  haveI : IsProbabilityMeasure QHi := freeOrderedBridgeMeasure_isProbability hxHi hxHi
  let EHi := unitBridgeAvoidanceEvent (n := N + 1) (fun t => (fHi t : EReal)) (fun _ => ⊤)
  have hEHiMeas : MeasurableSet EHi :=
    measurableSet_unitBridgeAvoidanceEvent
      (continuous_coe_real_ereal.comp fHi.continuous) continuous_const
  have hQHiAvoid : (1 / 2 : ℝ≥0∞) ≤ QHi EHi := by
    let ε₀ := C₀ * Real.exp (-(1 / 5 : ℝ) * ((N + 1 : ℕ) : ℝ) - u₀ ^ 2 / 2)
    have hε₀Pos : 0 < ε₀ := mul_pos hC₀ (Real.exp_pos _)
    have hε₀Le : ε₀ ≤ 1 / 8 := by
      have h1 : Real.exp (-(1 / 5 : ℝ) * ((N + 1 : ℕ) : ℝ) - u₀ ^ 2 / 2) ≤
          Real.exp (-(u₀ ^ 2 / 2)) := by
        apply Real.exp_le_exp.mpr
        have hN0 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith only [hN0]
      exact (mul_le_mul_of_nonneg_left h1 hC₀.le).trans hSmall
    have hε₀Lt : ε₀ < 1 / 4 := by linarith only [hε₀Le]
    have hLowX (j : Fin (N + 1)) : -(-M₀) ≤ xHi j := by
      rw [neg_neg]
      dsimp only [xHi]
      linarith only [Nat.cast_nonneg (α := ℝ) (N - j.val)]
    have hLo := freeBridge_lowerEnvelope_tail hxHi hxHi (M := -M₀)
      (r := 3 * Real.sqrt ((N + 1 : ℕ) : ℝ) + u₀) (R := R₀ - 1)
      hLowX hLowX (by dsimp only [R₀]; linarith) hε₀Pos hε₀Lt (hTail (N + 1) u₀ hu₀)
    have hThresh : -(-M₀ + 1 + (R₀ - 1)) = max ‖f‖ M_end + 2 := by
      dsimp only [M₀]; ring
    rw [hThresh] at hLo
    have hOrdAE : ∀ᵐ p ∂QHi, p ∈ freeBridgeOrdered (N + 1) := by
      dsimp only [QHi, freeOrderedBridgeMeasure]
      exact ae_smul_of_ae (ae_restrict_mem (measurableSet_freeBridgeOrdered (N + 1))) _
    have hComplSub : EHiᶜ ≤ᵐ[QHi] {p : Block N | ∃ t : UnitTime, p (Fin.last N) t < max ‖f‖ M_end + 2} := by
      filter_upwards [hOrdAE] with p hp hNot
      change ∃ t : UnitTime, p (Fin.last N) t < max ‖f‖ M_end + 2
      by_contra! hAll
      apply hNot
      intro t
      have hOrd : StrictAnti (fun j : Fin (N + 1) => p j t) := mem_freeBridgeOrdered.mp hp t
      refine ⟨hOrd, fun j => ⟨?_, EReal.coe_lt_top _⟩⟩
      have hBot : max ‖f‖ M_end + 2 ≤ p (Fin.last N) t := hAll t
      have hJ : p (Fin.last N) t ≤ p j t := hOrd.antitone (Fin.le_last j)
      have hF : (fHi t : ℝ) < p j t := by
        change ‖f‖ < p j t
        have h1 : ‖f‖ ≤ max ‖f‖ M_end := le_max_left _ _
        linarith only [h1, hBot, hJ]
      exact EReal.coe_lt_coe_iff.mpr hF
    have hBad : QHi EHiᶜ ≤ ENNReal.ofReal (1 / 4) := by
      refine (measure_mono_ae hComplSub).trans (hLo.trans ?_)
      apply ENNReal.ofReal_le_ofReal
      linarith only [hε₀Le]
    have hSum := prob_compl_eq_one_sub (μ := QHi) hEHiMeas
    have hHalf : (1 / 2 : ℝ≥0∞) ≤ 1 - ENNReal.ofReal (1 / 4) := by
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [h12, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      norm_num
    refine hHalf.trans ?_
    have hComplLe : 1 - QHi EHi ≤ ENNReal.ofReal (1 / 4) := by rwa [← hSum]
    have h1 := tsub_le_tsub_left hComplLe (1 : ℝ≥0∞)
    have h2 : 1 - (1 - QHi EHi) = QHi EHi := by
      have hLe1 : QHi EHi ≤ 1 := prob_le_one
      exact ENNReal.sub_sub_cancel ENNReal.one_ne_top hLe1
    rwa [h2] at h1
  have hEHiSub : EHi ⊆ freeBridgeOrdered (N + 1) :=
    fun p hp => mem_freeBridgeOrdered.mpr fun t => (hp t).1
  have hFreeMass : 0 < independentUnitBridges xHi xHi (freeBridgeOrdered (N + 1)) :=
    freeBridgeOrdered_mass_pos hxHi hxHi
  have hQHiRatio (A : Set (Block N)) (hA : MeasurableSet A) :
      QHi A = independentUnitBridges xHi xHi (A ∩ freeBridgeOrdered (N + 1)) /
        independentUnitBridges xHi xHi (freeBridgeOrdered (N + 1)) := by
    dsimp only [QHi, freeOrderedBridgeMeasure]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA,
      Measure.restrict_apply_univ, div_eq_mul_inv, mul_comm]
  have hPHi : 0 < independentUnitBridges xHi xHi EHi := by
    have h1 := hQHiAvoid
    rw [hQHiRatio EHi hEHiMeas, inter_eq_left.mpr hEHiSub] at h1
    by_contra! hZero
    have hZ : independentUnitBridges xHi xHi EHi = 0 := nonpos_iff_eq_zero.mp hZero
    rw [hZ, ENNReal.zero_div] at h1
    norm_num at h1
  let κHi := normalizedRestriction (independentUnitBridges xHi xHi) EHi
  have hκHiLeQHi (A : Set (Block N)) (hA : MeasurableSet A) : κHi A ≤ 2 * QHi A := by
    have hMassGe : (1 / 2 : ℝ≥0∞) * independentUnitBridges xHi xHi (freeBridgeOrdered (N + 1)) ≤
        independentUnitBridges xHi xHi EHi := by
      have h1 := hQHiAvoid
      rw [hQHiRatio EHi hEHiMeas, inter_eq_left.mpr hEHiSub] at h1
      exact (ENNReal.le_div_iff_mul_le (Or.inl hFreeMass.ne')
        (Or.inl (measure_ne_top _ _))).mp h1
    have hInvLe : (independentUnitBridges xHi xHi EHi)⁻¹ ≤
        2 * (independentUnitBridges xHi xHi (freeBridgeOrdered (N + 1)))⁻¹ := by
      have hInv := ENNReal.inv_le_inv.mpr hMassGe
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))] at hInv
      have hInvHalf : ((1 / 2 : ℝ≥0∞))⁻¹ = 2 := by
        rw [one_div, inv_inv]
      rwa [hInvHalf] at hInv
    dsimp only [κHi, normalizedRestriction]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA, hQHiRatio A hA, div_eq_mul_inv]
    calc
      (independentUnitBridges xHi xHi EHi)⁻¹ * independentUnitBridges xHi xHi (A ∩ EHi)
          ≤ (2 * (independentUnitBridges xHi xHi (freeBridgeOrdered (N + 1)))⁻¹) *
              independentUnitBridges xHi xHi (A ∩ freeBridgeOrdered (N + 1)) := by
            exact mul_le_mul' hInvLe (measure_mono (inter_subset_inter_right A hEHiSub))
      _ = 2 * (independentUnitBridges xHi xHi (A ∩ freeBridgeOrdered (N + 1)) *
            (independentUnitBridges xHi xHi (freeBridgeOrdered (N + 1)))⁻¹) := by ring
  obtain ⟨π, hπL, hπR, hπOrd⟩ :=
    exists_unitBridgeHeightCoupling hx hy hxHi hxHi hxLe hyLe f fHi hfLe hP hPHi
  let A₀ : ℝ := M₀ + (N : ℝ) + R₀
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hObsTail : ∀ s : ℝ, 0 ≤ s →
      μ {p : Block N | A₀ + s < |p i τ|} ≤
        ENNReal.ofReal ((4 * C₀) * Real.exp (-(s ^ 2 / 2))) := by
    intro s hs
    have hFloorAE : ∀ᵐ p ∂μ, ∀ j : Fin (N + 1), f τ < p j τ := by
      dsimp only [μ, normalizedRestriction]
      refine ae_smul_of_ae ?_ _
      filter_upwards [ae_restrict_mem hEmeas] with p hp j
      exact EReal.coe_lt_coe_iff.mp ((hp τ).2 j).1
    have hNoNeg : {p : Block N | A₀ + s < |p i τ|} ≤ᵐ[μ]
        {p : Block N | A₀ + s < p i τ} := by
      filter_upwards [hFloorAE] with p hp hBig
      have hF : -‖f‖ ≤ f τ := by
        have h := ContinuousMap.norm_coe_le_norm f τ
        rw [Real.norm_eq_abs] at h
        exact (abs_le.mp h).1
      have hLow : -(A₀ + s) ≤ p i τ := by
        have h1 : ‖f‖ ≤ M₀ := (le_max_left _ _).trans (by dsimp only [M₀]; linarith only [hR₀])
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        dsimp only [A₀]
        linarith only [hF, hp i, h1, hN0, hR₀, hs]
      rcases lt_abs.mp hBig with hPos | hNeg
      · exact hPos
      · exfalso; linarith only [hNeg, hLow]
    have hMeasSet : MeasurableSet {p : Block N | A₀ + s < p i τ} :=
      measurableSet_lt measurable_const ((continuous_eval_const τ).comp (continuous_apply i)).measurable
    have hStep1 : μ {p : Block N | A₀ + s < p i τ} ≤ κHi {p : Block N | A₀ + s < p i τ} := by
      dsimp only [μ, κHi, EHi]
      rw [← hπL, Measure.fst, Measure.map_apply measurable_fst hMeasSet,
        ← hπR, Measure.snd, Measure.map_apply measurable_snd hMeasSet]
      apply measure_mono_ae
      filter_upwards [hπOrd] with p hp hBig
      exact hBig.trans_le (hp i τ)
    have hStep2 := hκHiLeQHi {p : Block N | A₀ + s < p i τ} hMeasSet
    -- Apply `freeBridge_upperEnvelope_tail` to `QHi` with `M := M₀ + N`.
    let u := u₀ + s
    have hu : 0 ≤ u := add_nonneg hu₀ hs
    let ε := C₀ * Real.exp (-(1 / 5 : ℝ) * ((N + 1 : ℕ) : ℝ) - u ^ 2 / 2)
    have hεPos : 0 < ε := mul_pos hC₀ (Real.exp_pos _)
    have hExpLe : Real.exp (-(1 / 5 : ℝ) * ((N + 1 : ℕ) : ℝ) - u ^ 2 / 2) ≤
        Real.exp (-(u₀ ^ 2 / 2)) := by
      apply Real.exp_le_exp.mpr
      have hN0 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hUsq : u₀ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hu₀ (by linarith only [hs]) 2
      linarith only [hN0, hUsq]
    have hExpS : Real.exp (-(1 / 5 : ℝ) * ((N + 1 : ℕ) : ℝ) - u ^ 2 / 2) ≤
        Real.exp (-(s ^ 2 / 2)) := by
      apply Real.exp_le_exp.mpr
      have hN0 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hSsq : s ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hs (by linarith only [hu₀]) 2
      linarith only [hN0, hSsq]
    have hεLt : ε < 1 / 4 := by
      have h1 : ε ≤ C₀ * Real.exp (-(u₀ ^ 2 / 2)) := mul_le_mul_of_nonneg_left hExpLe hC₀.le
      linarith only [h1, hSmall]
    let r := 3 * Real.sqrt ((N + 1 : ℕ) : ℝ) + u
    let R := r + 1
    have hEqR : (M₀ + (N : ℝ)) + 1 + R = A₀ + s := by dsimp only [A₀, R₀, R, r, u]; ring
    have hxHiUp (j : Fin (N + 1)) : xHi j ≤ M₀ + (N : ℝ) := by
      dsimp only [xHi]
      have hLe : ((N - j.val : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N j.val
      linarith only [hLe]
    have hUp := freeBridge_upperEnvelope_tail hxHi hxHi hxHiUp hxHiUp
      (show r < R by dsimp [R]; linarith) hεPos hεLt (hTail (N + 1) u hu)
    rw [← freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hxHi hxHi, hEqR] at hUp
    have hOrdQHi : ∀ᵐ p ∂QHi, p ∈ freeBridgeOrdered (N + 1) := by
      dsimp only [QHi, freeOrderedBridgeMeasure]
      exact ae_smul_of_ae (ae_restrict_mem (measurableSet_freeBridgeOrdered (N + 1))) _
    have hSubTop : {p : Block N | A₀ + s < p i τ} ≤ᵐ[QHi]
        {p : Block N | ∃ t : UnitTime, A₀ + s < p 0 t} := by
      filter_upwards [hOrdQHi] with p hp hBig
      have hAnti : StrictAnti (fun j : Fin (N + 1) => p j τ) := mem_freeBridgeOrdered.mp hp τ
      exact ⟨τ, hBig.trans_le (hAnti.antitone (Fin.zero_le i))⟩
    have hQHiBound : QHi {p : Block N | A₀ + s < p i τ} ≤ ENNReal.ofReal (2 * ε) :=
      (measure_mono_ae hSubTop).trans hUp
    refine (measure_mono_ae hNoNeg).trans (hStep1.trans (hStep2.trans ?_))
    refine (mul_le_mul_right hQHiBound 2).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hLe := mul_le_mul_of_nonneg_left hExpS hC₀.le
    dsimp only [ε] at hLe ⊢
    linarith only [hLe]
  have hMeas : Measurable (fun p : Block N => p i τ) :=
    ((continuous_eval_const τ).comp (continuous_apply i)).measurable
  obtain ⟨hMem, hInt⟩ := memLp_two_and_integral_sq_of_gaussian_tail hMeas hA₀ (by positivity) hObsTail
  refine ⟨hMem, hInt.trans ?_⟩
  let S_tot := M_end + ‖f‖ + (N : ℝ) + 1
  have hS1 : 1 ≤ S_tot := by
    dsimp only [S_tot]
    linarith only [hM_nonneg, hMf, Nat.cast_nonneg (α := ℝ) N]
  have hSqrt : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have h2 : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      have hSq := Real.sq_sqrt (zero_le_one.trans h1)
      nlinarith only [h1, hSq, Real.sqrt_nonneg ((N + 1 : ℕ) : ℝ)]
    simpa only [Nat.cast_add, Nat.cast_one] using h2
  have hA1 : A₀ + 1 ≤ B₀ * S_tot := by
    have hMax : max ‖f‖ M_end ≤ M_end + ‖f‖ := max_le (by linarith only [hM_nonneg]) (by linarith only [hMf])
    dsimp only [A₀, M₀, R₀, B₀, S_tot]
    nlinarith only [hMax, hSqrt, hu₀, hM_nonneg, hMf, Nat.cast_nonneg (α := ℝ) N]
  have hA1Sq : (A₀ + 1) ^ 2 ≤ B₀ ^ 2 * S_tot ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hA1 2
  have hS1Sq : 1 ≤ S_tot ^ 2 := one_le_pow₀ hS1
  dsimp only [K_mom]
  nlinarith only [hA1Sq, hS1Sq, hC₀]

end

end AggarwalHuang
