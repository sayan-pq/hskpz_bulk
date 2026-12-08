import AHMeasureCompat
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import AggarwalHuang.DysonPasturContinuumStep
import AggarwalHuang.DysonMotionSemigroup
import AggarwalHuang.DysonSourceMixtureScale
import AggarwalHuang.TallRectangleEndpointNet

/-!
# Discrete-Time Hydrodynamic LDP Lower Bound for Dyson Brownian Motion

Proves the unconditional Matytsin hydrodynamic large-deviation lower bound
(`dysonMotion_ldp_lower`) for `dysonMotionMeasure 1 x₀` along any smooth compactly
supported hydrodynamic flow `flow : SmoothHydroFlow M R₀`:

1. **Part 0 — Elementary helpers**: diagonal Hermitian coordinate inner-product identities,
   3-line Markov `L¹`-to-`TallTailApprox` transfer (`tallTailApprox_of_l1_le`),
   measurability of `TallTailApprox` sets for continuous target tails, and exact GUE
   one-step & scaling identifications of `dysonMotionMeasure`.
2. **Part 1 — One-step GUE `L¹` quantile concentration (`gue_oneStep_l1_concentration`)**:
   combines `gue_opNorm_tail`, `gue_resolvent_pastur_bound`, `smoothHydroFlow_pastur_oneStep`,
   `densityQuantile_props`, Tonelli + AM–GM (`x ≤ (c + x²/c)/2`), `tallTailApprox_of_stieltjes_im_L1_close`,
   and `l1_monotone_le_of_tallTailApprox` to show `(1/k) ∑ |Z_ref W i - q_{t+dt} i| ≤ C_step * dt²`
   with probability `≥ 1 - p_fail`.
3. **Part 2 — Snoc GUE chain, exact triangular Cameron–Martin, and martingale `L²` bound**:
   identifies the `N`-step GUE chain with `dysonMotionMeasure (N * dt / k) x₀`, proves
   the exact triangular Cameron–Martin change of measure, and bounds `E[M_N²] ≤ N * C_Q`.
4. **Part 3 — Discrete Gronwall, action discretization, and `dysonMotion_ldp_lower`**:
   combines `l1_weyl_coordinates_diagonal` contraction + discrete Gronwall + martingale
   Chebyshev for the exact quantile start `q₀`, and transfers to any `x₀ : closedChamber n`
   with initial tolerance `δ₀ = (η / 4)² / (4 (M + R₀ + 1))` (independent of `flow`!) via
   one-step GUE Weyl coupling.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory Matrix
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology BigOperators Matrix.Norms.L2Operator

noncomputable section

/-! ### Part 0: Elementary Helpers -/

theorem diagonalHermitianCoordinates_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    (∑ c : HermitianCoordinate n, (diagonalHermitianCoordinates x c) ^ 2) =
      ∑ i : Fin n, (x i) ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp [diagonalHermitianCoordinates]

theorem diagonalHermitianCoordinates_inner {n : ℕ} (x : Fin n → ℝ)
    (W : HermitianCoordinate n → ℝ) :
    (∑ c : HermitianCoordinate n, diagonalHermitianCoordinates x c * W c) =
      ∑ i : Fin n, x i * W (.inl i) := by
  rw [Fintype.sum_sum_type]
  simp [diagonalHermitianCoordinates]

theorem diagonalHermitianCoordinates_add {n : ℕ} (x y : Fin n → ℝ) :
    diagonalHermitianCoordinates x + diagonalHermitianCoordinates y =
      diagonalHermitianCoordinates (fun i => x i + y i) := by
  funext c
  cases c <;> simp [diagonalHermitianCoordinates]

theorem diagonalHermitianCoordinates_smul {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    r • diagonalHermitianCoordinates x =
      diagonalHermitianCoordinates (fun i => r * x i) := by
  funext c
  cases c <;> simp [diagonalHermitianCoordinates]

/-- Elementary Markov transfer from `L¹` particle distance to `TallTailApprox`:
if `(1 / k) * ∑ i, |x i - y i| ≤ α²` (`α > 0`), then
`TallTailApprox α (tallEmpiricalTail k x) (tallEmpiricalTail k y)`. -/
theorem tallTailApprox_of_l1_le {n k : ℕ} (hk : 0 < k) {x y : Fin n → ℝ} {α : ℝ}
    (hα : 0 < α) (hL1 : (1 / (k : ℝ)) * (∑ i : Fin n, |x i - y i|) ≤ α ^ 2) :
    TallTailApprox α (tallEmpiricalTail k x) (tallEmpiricalTail k y) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hTailEq (v : Fin n → ℝ) (z : ℝ) :
      tallEmpiricalTail k v z = (1 / (k : ℝ)) * ∑ i : Fin n, if z ≤ v i then (1 : ℝ) else 0 := by
    unfold tallEmpiricalTail
    rw [one_div, inv_mul_eq_div, Finset.sum_boole]
  have hOneSide (u v : Fin n → ℝ) (hUV : (1 / (k : ℝ)) * (∑ i : Fin n, |u i - v i|) ≤ α ^ 2)
      (z : ℝ) : tallEmpiricalTail k u z ≤ tallEmpiricalTail k v (z - α) + α := by
    rw [hTailEq u z, hTailEq v (z - α)]
    have hPt (i : Fin n) :
        (if z ≤ u i then (1 : ℝ) else 0) ≤
          (if z - α ≤ v i then (1 : ℝ) else 0) + |u i - v i| / α := by
      by_cases hu : z ≤ u i
      · rw [if_pos hu]
        by_cases hv : z - α ≤ v i
        · rw [if_pos hv]; linarith [div_nonneg (abs_nonneg (u i - v i)) hα.le]
        · rw [if_neg hv, zero_add]
          push_neg at hv
          have hDiff : α ≤ |u i - v i| := le_trans (by linarith) (le_abs_self (u i - v i))
          exact (one_le_div hα).mpr hDiff
      · rw [if_neg hu]
        have h1 : (0 : ℝ) ≤ if z - α ≤ v i then 1 else 0 := by split_ifs <;> norm_num
        linarith [div_nonneg (abs_nonneg (u i - v i)) hα.le]
    calc (1 / (k : ℝ)) * ∑ i : Fin n, (if z ≤ u i then (1 : ℝ) else 0)
        ≤ (1 / (k : ℝ)) * ∑ i : Fin n, ((if z - α ≤ v i then (1 : ℝ) else 0) + |u i - v i| / α) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hPt i) (by positivity)
      _ = (1 / (k : ℝ)) * ∑ i : Fin n, (if z - α ≤ v i then (1 : ℝ) else 0) +
            ((1 / (k : ℝ)) * ∑ i : Fin n, |u i - v i|) / α := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div]; ring
      _ ≤ (1 / (k : ℝ)) * ∑ i : Fin n, (if z - α ≤ v i then (1 : ℝ) else 0) + α ^ 2 / α := by
          gcongr
      _ = (1 / (k : ℝ)) * ∑ i : Fin n, (if z - α ≤ v i then (1 : ℝ) else 0) + α := by
          rw [sq, mul_div_cancel_right₀ α hα.ne']
  intro z
  refine ⟨?_, hOneSide x y hL1 z⟩
  have hSwap : (1 / (k : ℝ)) * (∑ i : Fin n, |y i - x i|) ≤ α ^ 2 := by
    simpa [abs_sub_comm] using hL1
  have h2 := hOneSide y x hSwap (z + α)
  rw [add_sub_cancel_right] at h2
  linarith

/-- Measurability of `{y : Fin n → ℝ | TallTailApprox η (tallEmpiricalTail k y) F}` whenever
the reference tail `F : ℝ → ℝ` is continuous. -/
theorem measurableSet_tallTailApprox_of_continuous {n k : ℕ} {η : ℝ} {F : ℝ → ℝ}
    (hF : Continuous F) :
    MeasurableSet {y : Fin n → ℝ | TallTailApprox η (tallEmpiricalTail k y) F} := by
  have hMeasTail (r : ℝ) : Measurable (fun y : Fin n → ℝ => tallEmpiricalTail k y r) := by
    have hEq : (fun y : Fin n → ℝ => tallEmpiricalTail k y r) =
        fun y => (1 / (k : ℝ)) * ∑ i : Fin n, if r ≤ y i then (1 : ℝ) else 0 := by
      funext y; unfold tallEmpiricalTail
      rw [one_div, inv_mul_eq_div, Finset.sum_boole]
    rw [hEq]
    have hTerm (i : Fin n) : Measurable (fun y : Fin n → ℝ => if r ≤ y i then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) measurable_const measurable_const
    exact ((measurable_const (a := 1 / (k : ℝ))).mul
      (Finset.measurable_sum Finset.univ fun i _ => hTerm i))
  have hRatEq : {y : Fin n → ℝ | TallTailApprox η (tallEmpiricalTail k y) F} =
      ⋂ q : ℚ, {y : Fin n → ℝ |
        F ((q : ℝ) + η) - η ≤ tallEmpiricalTail k y (q : ℝ) ∧
        tallEmpiricalTail k y (q : ℝ) ≤ F ((q : ℝ) - η) + η} := by
    ext y
    simp only [mem_setOf_eq, mem_iInter]
    refine ⟨fun h q => h (q : ℝ), fun h z => ?_⟩
    -- Pick rationals `q m ∈ (z - 1 / (m + 1), z)` converging to `z` from below
    have hEx (m : ℕ) : ∃ q : ℚ, z - 1 / ((m : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < z :=
      exists_rat_btwn (by have hPos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
                          linarith)
    choose q hqL hqR using hEx
    have hqLim : Tendsto (fun m : ℕ => (q m : ℝ)) atTop (𝓝 z) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun m : ℕ => z - 1 / ((m : ℝ) + 1)) (h := fun _ => z) ?_ tendsto_const_nhds
        (fun m => (hqL m).le) (fun m => (hqR m).le)
      have hInv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub hInv
    have hTailEv : ∀ᶠ m in atTop, tallEmpiricalTail k y (q m : ℝ) = tallEmpiricalTail k y z := by
      let S := Finset.univ.filter (fun i : Fin n => y i < z)
      have hEach (i : Fin n) (hi : i ∈ S) : ∀ᶠ m in atTop, y i < (q m : ℝ) := by
        have hyz : y i < z := (Finset.mem_filter.mp hi).2
        exact hqLim.eventually (Ioi_mem_nhds hyz)
      have hAll : ∀ᶠ m in atTop, ∀ i ∈ S, y i < (q m : ℝ) :=
        Filter.eventually_all_finset S |>.mpr hEach
      filter_upwards [hAll] with m hm
      unfold tallEmpiricalTail
      congr 1
      apply congrArg Nat.cast
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hqi
        by_contra! hlt
        exact not_lt_of_ge hqi (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
      · intro hzi
        exact (hqR m).le.trans hzi
    have hLimT : Tendsto (fun m : ℕ => tallEmpiricalTail k y (q m : ℝ)) atTop (𝓝 (tallEmpiricalTail k y z)) :=
      tendsto_const_nhds.congr' (hTailEv.mono fun _ h => h.symm)
    have hLimL : Tendsto (fun m : ℕ => F ((q m : ℝ) + η) - η) atTop (𝓝 (F (z + η) - η)) :=
      ((hF.continuousAt.tendsto.comp (hqLim.add tendsto_const_nhds)).sub tendsto_const_nhds)
    have hLimU : Tendsto (fun m : ℕ => F ((q m : ℝ) - η) + η) atTop (𝓝 (F (z - η) + η)) :=
      ((hF.continuousAt.tendsto.comp (hqLim.sub tendsto_const_nhds)).add tendsto_const_nhds)
    exact ⟨le_of_tendsto_of_tendsto hLimL hLimT (Eventually.of_forall fun m => (h (q m)).1),
      le_of_tendsto_of_tendsto hLimT hLimU (Eventually.of_forall fun m => (h (q m)).2)⟩
  rw [hRatEq]
  apply MeasurableSet.iInter
  intro q
  change MeasurableSet ({y : Fin n → ℝ | F ((q : ℝ) + η) - η ≤ tallEmpiricalTail k y (q : ℝ)} ∩
    {y : Fin n → ℝ | tallEmpiricalTail k y (q : ℝ) ≤ F ((q : ℝ) - η) + η})
  exact (measurableSet_le measurable_const (hMeasTail (q : ℝ))).inter
    (measurableSet_le (hMeasTail (q : ℝ)) measurable_const)

set_option maxHeartbeats 1000000 in
/-- Exact 1-step GUE pushforward law for `dysonMotionMeasure t x` (valid for ALL `x : closedChamber n`). -/
theorem dysonMotionMeasure_eq_gue_map {n : ℕ} {t : ℝ} (ht : 0 < t) (x : closedChamber n) :
    (standardGaussianVectorMeasure (HermitianCoordinate n)).map
      (fun W => finiteIncreasingEigenvalues (gueDeformedHermitian x.val (Real.sqrt t) W)) =
      dysonMotionMeasure t x := by
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hr2 : r ^ 2 = t := Real.sq_sqrt ht.le
  rw [← hr2, ← hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure (sq_pos_of_pos hr) x,
    hermitianGaussianSpectralMeasure_eq_centered_map]
  have hScale : (Measure.pi fun _ : HermitianCoordinate n => gaussianReal 0 (r ^ 2).toNNReal) =
      (standardGaussianVectorMeasure (HermitianCoordinate n)).map (fun z : HermitianCoordinate n → ℝ => r • z) := by
    unfold standardGaussianVectorMeasure
    have hEach : gaussianReal 0 (r ^ 2).toNNReal = (gaussianReal 0 1).map (fun u : ℝ => r * u) := by
      rw [gaussianReal_map_const_mul]
      simp only [mul_zero, mul_one]
      congr 1; ext; exact Real.coe_toNNReal _ (sq_nonneg r)
    simp_rw [hEach]
    exact (Measure.pi_map_pi fun _ => (measurable_const_mul r).aemeasurable).symm
  rw [hScale, Measure.map_map]
  · apply congrArg (fun f : (HermitianCoordinate n → ℝ) → (Fin n → ℝ) =>
      (standardGaussianVectorMeasure (HermitianCoordinate n)).map f)
    funext W
    simp [Function.comp_def, gueDeformedHermitian, r, Real.sqrt_sq hr.le]
  · exact (continuous_finiteIncreasingEigenvalues.comp
      (continuous_hermitianOfCoordinates.comp (continuous_const.add continuous_id))).measurable
  · exact ((continuous_id : Continuous (id : (HermitianCoordinate n → ℝ) → _)).const_smul r).measurable

/-- Rescaling `dysonMotionMeasure 1 x₀` by `(√k)⁻¹` gives `dysonMotionMeasure (1 / k) (x₀ / √k)`. -/
theorem dysonMotionMeasure_scaled_eq {n k : ℕ} (hk : 0 < k) (x₀ : closedChamber n) :
    (dysonMotionMeasure 1 x₀).map (fun y i => (Real.sqrt (k : ℝ))⁻¹ * y i) =
      dysonMotionMeasure (1 / (k : ℝ))
        (scaleChamberPoint (Real.sqrt (k : ℝ))⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _)) x₀) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < (Real.sqrt (k : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hkR)
  have hEq := dysonMotionMeasure_map_mul hc zero_lt_one x₀
  have hTime : ((Real.sqrt (k : ℝ))⁻¹) ^ 2 * 1 = 1 / (k : ℝ) := by
    rw [mul_one, inv_pow, Real.sq_sqrt hkR.le, one_div]
  rwa [hTime] at hEq

/-! ### Part 1: One-Step GUE `L¹` Quantile Concentration -/

/-- Shorthand for the normalized GUE resolvent trace `m_H(a + i b, W)` (opaque to kernel `whnf`). -/
private irreducible_def gueStieltjesTrace {n : ℕ} (d : Fin n → ℝ) (s : ℝ) (k : ℕ) (a b : ℝ)
    (W : HermitianCoordinate n → ℝ) : ℂ :=
  ((1 / (k : ℝ)) : ℂ) * (gueResolvent d s ((a : ℂ) + (b : ℂ) * Complex.I) W).trace

set_option maxHeartbeats 1200000 in
/-- Continuity and integrated `L¹` fluctuation tail bound for `gueStieltjesTrace`
with arbitrary diagonal reference `d` (factored out so `d` stays opaque to kernel `whnf`). -/
private theorem gueStieltjesTrace_fluc_props {n k : ℕ} (hkPos : 0 < k)
    {dt b : ℝ} (hdt : 0 < dt) (hbPos : 0 < b) (d : Fin n → ℝ) :
    let γ := standardGaussianVectorMeasure (HermitianCoordinate n)
    let s : ℝ := Real.sqrt (dt / (k : ℝ))
    let mH (a : ℝ) (W : HermitianCoordinate n → ℝ) : ℂ := gueStieltjesTrace d s k a b W
    let mBar (a : ℝ) : ℂ := ∫ W, mH a W ∂γ
    (∀ a W, mH a W = ((1 / (k : ℝ)) : ℂ) * ∑ i : Fin n,
        (((a : ℂ) + (b : ℂ) * Complex.I) -
          (finiteIncreasingEigenvalues (gueDeformedHermitian d s W) i : ℂ))⁻¹) ∧
    Continuous (fun p : (HermitianCoordinate n → ℝ) × ℝ => mH p.2 p.1) ∧
    Continuous mBar ∧
    (∀ A_lo A_hi L_win p_fail : ℝ, A_lo ≤ A_hi → A_hi - A_lo ≤ L_win → 0 < L_win → 0 < p_fail →
      4 * L_win * Real.sqrt (dt * ((n : ℝ) / (k : ℝ))) ≤ p_fail * (k : ℝ) * b ^ 2 * dt ^ 2 →
      γ {W | (1 / 2 : ℝ) * dt ^ 2 < ∫ a in A_lo..A_hi, ‖mH a W - mBar a‖} ≤
        ENNReal.ofReal (p_fail / 2)) := by
  intro γ s mH mBar
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkPos
  let M : ℝ := (n : ℝ) / (k : ℝ)
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  let Z_ref (W : HermitianCoordinate n → ℝ) : Fin n → ℝ :=
    finiteIncreasingEigenvalues (gueDeformedHermitian d s W)
  have hzIm (a : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
  have hzImPos (a : ℝ) : 0 < ((a : ℂ) + (b : ℂ) * Complex.I).im := by rw [hzIm]; exact hbPos
  have hmH_eq (a : ℝ) (W : HermitianCoordinate n → ℝ) :
      mH a W = ((1 / (k : ℝ)) : ℂ) *
        ∑ i : Fin n, (((a : ℂ) + (b : ℂ) * Complex.I) - (Z_ref W i : ℂ))⁻¹ := by
    dsimp only [mH, Z_ref]; rw [gueStieltjesTrace_def, trace_gueResolvent_eq d s (hzImPos a) W]
  have hmH_norm (a : ℝ) (W : HermitianCoordinate n → ℝ) : ‖mH a W‖ ≤ M / b := by
    rw [hmH_eq, norm_mul, show ((1 / (k : ℝ)) : ℂ) = (((1 / (k : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hkR)]
    have hSum : ‖∑ i : Fin n, (((a : ℂ) + (b : ℂ) * Complex.I) - (Z_ref W i : ℂ))⁻¹‖ ≤
        (n : ℝ) * (1 / b) := by
      calc _ ≤ ∑ i : Fin n, ‖(((a : ℂ) + (b : ℂ) * Complex.I) - (Z_ref W i : ℂ))⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, (1 / b) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_inv, one_div]
            refine inv_anti₀ hbPos ?_
            have hI : (((a : ℂ) + (b : ℂ) * Complex.I) - (Z_ref W i : ℂ)).im = b := by simp
            calc b = |(((a : ℂ) + (b : ℂ) * Complex.I) - (Z_ref W i : ℂ)).im| := by rw [hI, abs_of_pos hbPos]
              _ ≤ _ := Complex.abs_im_le_norm _
        _ = (n : ℝ) * (1 / b) := by simp
    calc (1 / (k : ℝ)) * _ ≤ (1 / (k : ℝ)) * ((n : ℝ) * (1 / b)) :=
          mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = M / b := by dsimp only [M]; ring
  have hContZ : Continuous Z_ref :=
    (continuous_finiteIncreasingEigenvalues (n := n)).comp
      ((continuous_hermitianOfCoordinates (n := n)).comp
        (((continuous_id : Continuous (id : (HermitianCoordinate n → ℝ) → _)).const_smul s).const_add
        (diagonalHermitianCoordinates d)))
  have hContMH : Continuous (fun p : (HermitianCoordinate n → ℝ) × ℝ => mH p.2 p.1) := by
    have hEq : (fun p : (HermitianCoordinate n → ℝ) × ℝ => mH p.2 p.1) =
        fun p => ((1 / (k : ℝ)) : ℂ) * ∑ i : Fin n,
          (((p.2 : ℂ) + (b : ℂ) * Complex.I) - (Z_ref p.1 i : ℂ))⁻¹ :=
      funext fun p => hmH_eq p.2 p.1
    rw [hEq]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => Continuous.inv₀ ?_ fun p h => ?_)
    · exact ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const).sub
        (Complex.continuous_ofReal.comp ((continuous_apply i).comp (hContZ.comp continuous_fst)))
    · have := congrArg Complex.im h; simp at this; linarith
  have hContMHa (W : HermitianCoordinate n → ℝ) : Continuous (fun a : ℝ => mH a W) :=
    hContMH.comp (continuous_const.prodMk continuous_id)
  have hContMHW (a : ℝ) : Continuous (fun W : HermitianCoordinate n → ℝ => mH a W) :=
    hContMH.comp (continuous_id.prodMk continuous_const)
  have hContMBar : Continuous mBar := by
    refine continuous_of_dominated (F := mH) (bound := fun _ => M / b)
      (fun a => (hContMHW a).aestronglyMeasurable)
      (fun a => ae_of_all _ fun W => hmH_norm a W)
      (integrable_const (M / b))
      (ae_of_all _ fun W => hContMHa W)
  refine ⟨hmH_eq, hContMH, hContMBar, ?_⟩
  intro A_lo A_hi L_win p_fail hALe hALen hLwin0 hp_fail hRandBnd
  let fluc (W : HermitianCoordinate n → ℝ) (a : ℝ) : ℝ := ‖mH a W - mBar a‖
  have hContFluc : Continuous (fun p : (HermitianCoordinate n → ℝ) × ℝ => fluc p.1 p.2) :=
    (hContMH.sub (hContMBar.comp continuous_snd)).norm
  by_cases hn0 : n = 0
  · subst hn0
    have hEmpty : {W : HermitianCoordinate 0 → ℝ | (1 / 2 : ℝ) * dt ^ 2 < ∫ a in A_lo..A_hi, fluc W a} = ∅ := by
      ext W; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      have h0 : ∀ a, fluc W a = 0 := fun a => by
        have hm0 : ∀ W', mH a W' = 0 := fun W' => by rw [hmH_eq]; simp
        dsimp only [fluc, mBar]; simp [hm0]
      simp [h0]; positivity
    rw [hEmpty, measure_empty]; exact bot_le
  have hM : 0 < M := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0) hkR
  let c_fluc : ℝ := Real.sqrt (dt * M) / ((k : ℝ) * b ^ 2)
  have hcFlucPos : 0 < c_fluc := by dsimp only [c_fluc]; positivity
  have hSliceBound (a : ℝ) : (∫⁻ W, ENNReal.ofReal (fluc W a) ∂γ) ≤ ENNReal.ofReal c_fluc := by
    have hPast := gue_resolvent_pastur_bound hkPos hdt d (hzImPos a)
    have hVar : (∫ W, (fluc W a) ^ 2 ∂γ) ≤ c_fluc ^ 2 := by
      have h1 := hPast.2.1
      rw [hzIm a] at h1
      have hEqSq : c_fluc ^ 2 = dt * M / ((k : ℝ) ^ 2 * b ^ 4) := by
        dsimp only [c_fluc]
        rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul]
      rw [hEqSq]
      simpa only [fluc, mBar, mH, gueStieltjesTrace_def, s, M] using h1
    have hIntFluc : Integrable (fun W => fluc W a) γ :=
      (integrable_const (2 * (M / b))).mono'
        (hContFluc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun W => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have hNormMBar : ‖mBar a‖ ≤ M / b := by
            calc ‖∫ W', mH a W' ∂γ‖ ≤ ∫ W', ‖mH a W'‖ ∂γ := norm_integral_le_integral_norm _
              _ ≤ ∫ _ : HermitianCoordinate n → ℝ, (M / b) ∂γ :=
                  integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                    (integrable_const _) (ae_of_all _ fun W' => hmH_norm a W')
              _ = M / b := by simp
          calc ‖mH a W - mBar a‖ ≤ ‖mH a W‖ + ‖mBar a‖ := norm_sub_le _ _
            _ ≤ M / b + M / b := add_le_add (hmH_norm a W) hNormMBar
            _ = 2 * (M / b) := by ring)
    have hIntSq : Integrable (fun W => (fluc W a) ^ 2) γ :=
      (integrable_const ((2 * (M / b)) ^ 2)).mono'
        ((hContFluc.comp (continuous_id.prodMk continuous_const)).pow 2).aestronglyMeasurable
        (ae_of_all _ fun W => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hNormMBar : ‖mBar a‖ ≤ M / b := by
            calc ‖∫ W', mH a W' ∂γ‖ ≤ ∫ W', ‖mH a W'‖ ∂γ := norm_integral_le_integral_norm _
              _ ≤ ∫ _ : HermitianCoordinate n → ℝ, (M / b) ∂γ :=
                  integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                    (integrable_const _) (ae_of_all _ fun W' => hmH_norm a W')
              _ = M / b := by simp
          have hB : fluc W a ≤ 2 * (M / b) := by
            calc ‖mH a W - mBar a‖ ≤ ‖mH a W‖ + ‖mBar a‖ := norm_sub_le _ _
              _ ≤ M / b + M / b := add_le_add (hmH_norm a W) hNormMBar
              _ = 2 * (M / b) := by ring
          exact pow_le_pow_left₀ (norm_nonneg _) hB 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hIntFluc (ae_of_all _ fun _ => norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hAMGM (W : HermitianCoordinate n → ℝ) :
        fluc W a ≤ (c_fluc + (fluc W a) ^ 2 / c_fluc) / 2 := by
      have hSq := sq_nonneg (fluc W a - c_fluc)
      have hMul : 2 * c_fluc * fluc W a ≤ c_fluc ^ 2 + (fluc W a) ^ 2 := by nlinarith
      have hDiv := (div_le_div_iff_of_pos_right (show 0 < 2 * c_fluc by positivity)).mpr hMul
      calc fluc W a = 2 * c_fluc * fluc W a / (2 * c_fluc) := by field_simp [hcFlucPos.ne']
        _ ≤ (c_fluc ^ 2 + (fluc W a) ^ 2) / (2 * c_fluc) := hDiv
        _ = (c_fluc + (fluc W a) ^ 2 / c_fluc) / 2 := by field_simp [hcFlucPos.ne']
    have hIntRHS : Integrable (fun W => (c_fluc + (fluc W a) ^ 2 / c_fluc) / 2) γ :=
      ((integrable_const c_fluc).add (hIntSq.div_const c_fluc)).div_const 2
    calc ∫ W, fluc W a ∂γ
        ≤ ∫ W, (c_fluc + (fluc W a) ^ 2 / c_fluc) / 2 ∂γ :=
          integral_mono hIntFluc hIntRHS hAMGM
      _ = (c_fluc + (∫ W, (fluc W a) ^ 2 ∂γ) / c_fluc) / 2 := by
          rw [integral_div, integral_add (integrable_const c_fluc) (hIntSq.div_const c_fluc),
            integral_const, measureReal_univ_eq_one, one_smul, integral_div]
      _ ≤ (c_fluc + c_fluc ^ 2 / c_fluc) / 2 := by gcongr
      _ = c_fluc := by field_simp [hcFlucPos.ne']; ring
  let X_fluc (W : HermitianCoordinate n → ℝ) : ℝ := ∫ a in A_lo..A_hi, fluc W a
  have hXEq (W : HermitianCoordinate n → ℝ) :
      ENNReal.ofReal (X_fluc W) = ∫⁻ a in Ioc A_lo A_hi, ENNReal.ofReal (fluc W a) := by
    dsimp only [X_fluc]
    have hIntFlucSlice : IntegrableOn (fun a => fluc W a) (Ioc A_lo A_hi) volume :=
      (hContFluc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le hALe,
      ofReal_integral_eq_lintegral_ofReal hIntFlucSlice (ae_of_all _ fun _ => norm_nonneg _)]
  have hLIntX : (∫⁻ W, ENNReal.ofReal (X_fluc W) ∂γ) ≤ ENNReal.ofReal (L_win * c_fluc) := by
    simp_rw [hXEq]
    have hMeasJoint : AEMeasurable (Function.uncurry fun W a => ENNReal.ofReal (fluc W a))
        (γ.prod (volume.restrict (Ioc A_lo A_hi))) :=
      (ENNReal.continuous_ofReal.comp hContFluc).measurable.aemeasurable
    rw [lintegral_lintegral_swap hMeasJoint]
    calc ∫⁻ a in Ioc A_lo A_hi, ∫⁻ W, ENNReal.ofReal (fluc W a) ∂γ
        ≤ ∫⁻ _ in Ioc A_lo A_hi, ENNReal.ofReal c_fluc :=
          lintegral_mono fun a => hSliceBound a
      _ = ENNReal.ofReal c_fluc * volume (Ioc A_lo A_hi) := by rw [setLIntegral_const]
      _ = ENNReal.ofReal c_fluc * ENNReal.ofReal (A_hi - A_lo) := by rw [Real.volume_Ioc]
      _ = ENNReal.ofReal ((A_hi - A_lo) * c_fluc) := by
          rw [← ENNReal.ofReal_mul hcFlucPos.le, mul_comm]
      _ ≤ ENNReal.ofReal (L_win * c_fluc) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hALen hcFlucPos.le)
  have hSub : {W | (1 / 2 : ℝ) * dt ^ 2 < X_fluc W} ⊆
      {W | ENNReal.ofReal ((1 / 2 : ℝ) * dt ^ 2) ≤ ENNReal.ofReal (X_fluc W)} :=
    fun W hW => ENNReal.ofReal_le_ofReal (le_of_lt hW)
  have hAEM : AEMeasurable (fun W => ENNReal.ofReal (X_fluc W)) γ := by
    have hEq : (fun W => ENNReal.ofReal (X_fluc W)) =
        fun W => ∫⁻ a in Ioc A_lo A_hi, ENNReal.ofReal (fluc W a) := funext hXEq
    rw [hEq]
    exact (ENNReal.continuous_ofReal.comp hContFluc).measurable.lintegral_prod_right'.aemeasurable
  have hMark := mul_meas_ge_le_lintegral₀ hAEM (ENNReal.ofReal ((1 / 2 : ℝ) * dt ^ 2))
  have hTpos : (0 : ℝ) < (1 / 2 : ℝ) * dt ^ 2 := by positivity
  have hTne0 : ENNReal.ofReal ((1 / 2 : ℝ) * dt ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hTpos).ne'
  have hTneTop : ENNReal.ofReal ((1 / 2 : ℝ) * dt ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hDiv : γ {W | ENNReal.ofReal ((1 / 2 : ℝ) * dt ^ 2) ≤ ENNReal.ofReal (X_fluc W)} ≤
      ENNReal.ofReal (L_win * c_fluc) / ENNReal.ofReal ((1 / 2 : ℝ) * dt ^ 2) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hTne0) (Or.inl hTneTop)).mpr
      (by rw [mul_comm]; exact hMark.trans hLIntX)
  refine (measure_mono hSub).trans (hDiv.trans ?_)
  rw [← ENNReal.ofReal_div_of_pos hTpos]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [c_fluc]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  have hEqL : L_win * (Real.sqrt (dt * M) / ((k : ℝ) * b ^ 2)) * 2 =
      (4 * L_win * Real.sqrt (dt * M)) / (2 * (k : ℝ) * b ^ 2) := by
    field_simp [hkR.ne', hbPos.ne']; ring
  rw [hEqL, div_le_iff₀ (by positivity)]
  change 4 * L_win * Real.sqrt (dt * M) ≤ p_fail * (k : ℝ) * b ^ 2 * dt ^ 2 at hRandBnd
  nlinarith [hRandBnd, hp_fail, hdt, hbPos, hkR]

set_option maxHeartbeats 1200000 in
/-- **One-Step GUE `L¹` Quantile Concentration (`gue_oneStep_l1_concentration`)**:
starting from the exact quantile vector `q_t = densityQuantile (flow.ρ t) k` pushed forward by
`transportMap dt (dysonFlowDrift flow t)`, a single GUE step of variance `dt / k` lands within
`L¹` distance `C_step * dt²` of `q_{t + dt}` with probability `≥ 1 - p_fail`, uniformly in
`t ∈ [0, 1 - dt]`, with `dt₁` and `C_step` depending ONLY on `flow`. -/
theorem gue_oneStep_l1_concentration {M R₀ : ℝ} (flow : SmoothHydroFlow M R₀) :
    ∃ L₀ L₁ dt₀ dt₁ C_flow C_step : ℝ,
      0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 < dt₁ ∧ dt₁ ≤ dt₀ ∧ dt₀ ≤ 1 ∧ dt₀ * L₁ ≤ 1 / 2 ∧
      0 ≤ C_flow ∧ 0 ≤ C_step ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
        |dysonFlowDrift flow t x| ≤ L₀ ∧ |deriv (dysonFlowDrift flow t) x| ≤ L₁) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℝ (dysonFlowDrift flow t)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
        |dysonFlowDrift flow t₁ x - dysonFlowDrift flow t₂ x| ≤ C_flow * |t₁ - t₂| ∧
        |flow.ρ t₁ x - flow.ρ t₂ x| ≤ C_flow * |t₁ - t₂|) ∧
      (∀ dt : ℝ, 0 < dt → dt ≤ dt₁ → ∀ p_fail : ℝ, 0 < p_fail →
        ∃ K₁ : ℕ, ∀ k ≥ K₁, 0 < k → ∀ n : ℕ, (n : ℝ) = M * (k : ℝ) →
          ∀ t ∈ Icc (0 : ℝ) (1 - dt),
            let q_t := densityQuantile (flow.ρ t) k (n := n)
            let q_next := densityQuantile (flow.ρ (t + dt)) k (n := n)
            let d_ref : Fin n → ℝ := fun i => transportMap dt (dysonFlowDrift flow t) (q_t i)
            let Z_ref (W : HermitianCoordinate n → ℝ) : Fin n → ℝ :=
              finiteIncreasingEigenvalues (gueDeformedHermitian d_ref (Real.sqrt (dt / (k : ℝ))) W)
            standardGaussianVectorMeasure (HermitianCoordinate n)
              {W | C_step * dt ^ 2 < (1 / (k : ℝ)) * ∑ i : Fin n, |Z_ref W i - q_next i|} ≤
                ENNReal.ofReal p_fail) := by
  obtain ⟨L₀, L₁, dt₀, C_flow, hL₀, hL₁, hdt₀, hdt₀1, hdt₀L₁, hCflow,
    hvBnd, hvDiff, hvTimeLip, hPastur⟩ := smoothHydroFlow_pastur_oneStep flow
  have hR₀0 : 0 ≤ R₀ := le_trans zero_le_one flow.hR₀
  have hM : 0 < M := flow.hM
  let R_big : ℝ := R₀ + L₀ + 4 * Real.sqrt M + 1
  have hRbig0 : 0 ≤ R_big := by dsimp only [R_big]; positivity
  let L_win : ℝ := 2 * R_big + 3
  have hLwin0 : 0 < L_win := by dsimp only [L_win]; linarith
  let C_η : ℝ := 4 * L_win * C_flow + 2
  have hCηPos : 0 < C_η := by dsimp only [C_η]; positivity
  let dt₁ : ℝ := min dt₀ (1 / Real.sqrt (C_η + 1))
  have hdt₁Pos : 0 < dt₁ := lt_min hdt₀ (by positivity)
  have hdt₁Le : dt₁ ≤ dt₀ := min_le_left _ _
  let C_step : ℝ := 4 * (M + R_big) * C_η
  have hCstep0 : 0 ≤ C_step := by dsimp only [C_step]; positivity
  refine ⟨L₀, L₁, dt₀, dt₁, C_flow, C_step, hL₀, hL₁, hdt₁Pos, hdt₁Le, hdt₀1, hdt₀L₁,
    hCflow, hCstep0, hvBnd, hvDiff, hvTimeLip, ?_⟩
  intro dt hdt hdtLe p_fail hp_fail
  have hdtLe₀ : dt ≤ dt₀ := hdtLe.trans hdt₁Le
  have hdt1 : dt ≤ 1 := hdtLe₀.trans hdt₀1
  have hdtL₁ : dt * L₁ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hdtLe₀ hL₁).trans hdt₀L₁
  let η_step : ℝ := C_η * dt ^ 2
  have hηPos : 0 < η_step := mul_pos hCηPos (sq_pos_of_pos hdt)
  have hηLe1 : η_step ≤ 1 := by
    have hdtSq : dt ^ 2 ≤ 1 / (C_η + 1) := by
      have h1 : dt ≤ 1 / Real.sqrt (C_η + 1) := hdtLe.trans (min_le_right _ _)
      have h2 := pow_le_pow_left₀ hdt.le h1 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h2
    dsimp only [η_step]
    calc C_η * dt ^ 2 ≤ C_η * (1 / (C_η + 1)) := mul_le_mul_of_nonneg_left hdtSq hCηPos.le
      _ = C_η / (C_η + 1) := by ring
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let b : ℝ := min (dt ^ 2) (η_step ^ 2 / (4 * (M + 1)))
  have hbPos : 0 < b := lt_min (sq_pos_of_pos hdt) (by positivity)
  have hbLeDt2 : b ≤ dt ^ 2 := min_le_left _ _
  have hbLeEta : b ≤ η_step ^ 2 / (4 * (M + 1)) := min_le_right _ _
  -- Explicit `K₁` depending only on `flow, dt, p_fail` (independent of `t`!)
  let C_det : ℝ := 2 * (dt * M * Real.sqrt (dt * M) / b ^ 4 + 3 * R₀ / b ^ 2)
  have hCdet0 : 0 ≤ C_det := by dsimp only [C_det]; positivity
  let K_op : ℕ := Nat.ceil (Real.log (4 / p_fail) / ((761 / 800 : ℝ) * M)) + 1
  let K_det : ℕ := Nat.ceil (2 * L_win * C_det / dt ^ 2) + 1
  let K_rand : ℕ := Nat.ceil (4 * L_win * Real.sqrt (dt * M) / (p_fail * b ^ 2 * dt ^ 2)) + 1
  let K_q : ℕ := Nat.ceil (1 / η_step) + 1
  refine ⟨max (max K_op K_det) (max K_rand K_q), ?_⟩
  intro k hk hkPos n hnM t ht
  intro q_t q_next d_ref Z_ref
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkPos
  have hMassEq : (n : ℝ) / (k : ℝ) = M := by rw [hnM, mul_div_cancel_right₀ M hkR.ne']
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2, hdt]⟩
  have htNext01 : t + dt ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hdt], by linarith [ht.2]⟩
  let γ := standardGaussianVectorMeasure (HermitianCoordinate n)
  let s : ℝ := Real.sqrt (dt / (k : ℝ))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  -- Properties of `q_t` and `q_next`
  have hCont_t : Continuous (flow.ρ t) :=
    (flow.hρ_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hCont_next : Continuous (flow.ρ (t + dt)) :=
    (flow.hρ_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hInt_next : Integrable (flow.ρ (t + dt)) volume :=
    integrable_of_continuous_supp hR₀0 hCont_next (flow.hρ_supp (t + dt))
  obtain ⟨_, hqtBnd, _, _, hqtRS⟩ := densityQuantile_props hR₀0 hkPos hCont_t
    (flow.hρ_nonneg t) (flow.hρ_supp t) (by rw [flow.hρ_mass t ht01, hMassEq])
  obtain ⟨hqNextMono, hqNextBnd, _, hqNextTail, _⟩ := densityQuantile_props.{0} hR₀0 hkPos hCont_next
    (flow.hρ_nonneg (t + dt)) (flow.hρ_supp (t + dt)) (by rw [flow.hρ_mass (t + dt) htNext01, hMassEq])
  -- Bound on `d_ref`
  have hdRefBnd (i : Fin n) : |d_ref i| ≤ R₀ + L₀ := by
    dsimp only [d_ref, transportMap]
    have h1 := hqtBnd i
    have h2 := (hvBnd t ht01 (q_t i)).1
    calc |q_t i + dt * dysonFlowDrift flow t (q_t i)|
        ≤ |q_t i| + |dt * dysonFlowDrift flow t (q_t i)| := abs_add_le _ _
      _ = |q_t i| + dt * |dysonFlowDrift flow t (q_t i)| := by rw [abs_mul, abs_of_pos hdt]
      _ ≤ R₀ + 1 * L₀ := add_le_add h1 (mul_le_mul hdt1 h2 (abs_nonneg _) zero_le_one)
      _ = R₀ + L₀ := by ring
  -- Event 1: Operator-norm bad event `B_op` has `γ B_op ≤ ofReal (p_fail / 2)`
  let B_op : Set (HermitianCoordinate n → ℝ) :=
    {W | (15 / 4 : ℝ) * Real.sqrt (n : ℝ) < ‖(hermitianOfCoordinates W).val‖}
  have hBopMeas : γ B_op ≤ ENNReal.ofReal (p_fail / 2) := by
    refine (gue_opNorm_tail n).trans (ENNReal.ofReal_le_ofReal ?_)
    have hkOp : (K_op : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left K_op K_det) (le_max_left _ _)) hk
    have hExpArg : Real.log (4 / p_fail) ≤ (761 / 800 : ℝ) * (n : ℝ) := by
      rw [hnM]
      have h1 : Real.log (4 / p_fail) / ((761 / 800 : ℝ) * M) ≤ (k : ℝ) := by
        have hCeil := Nat.le_ceil (Real.log (4 / p_fail) / ((761 / 800 : ℝ) * M))
        have hK : (Nat.ceil (Real.log (4 / p_fail) / ((761 / 800 : ℝ) * M)) : ℝ) ≤ (K_op : ℝ) := by
          dsimp only [K_op]; push_cast; linarith
        exact hCeil.trans (hK.trans hkOp)
      have hPos : 0 < (761 / 800 : ℝ) * M := by positivity
      have h2 := (div_le_iff₀ hPos).mp h1
      linarith
    have hExp : Real.exp (-(761 / 800 : ℝ) * (n : ℝ)) ≤ p_fail / 4 := by
      rw [show -(761 / 800 : ℝ) * (n : ℝ) = -((761 / 800 : ℝ) * (n : ℝ)) by ring,
        Real.exp_neg, ← inv_div (4 : ℝ) p_fail, ← Real.exp_log (show 0 < 4 / p_fail by positivity)]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hExpArg)
    linarith
  -- Event 2: Random Stieltjes `L¹` fluctuation on `[A_lo, A_hi]`
  let A_lo : ℝ := -(R_big + η_step)
  let A_hi : ℝ := R_big + 1 + η_step
  have hALe : A_lo ≤ A_hi := by dsimp only [A_lo, A_hi]; linarith
  have hALen : A_hi - A_lo ≤ L_win := by dsimp only [A_lo, A_hi, L_win]; linarith
  let mH (a : ℝ) (W : HermitianCoordinate n → ℝ) : ℂ := gueStieltjesTrace d_ref s k a b W
  let mBar (a : ℝ) : ℂ := ∫ W, mH a W ∂γ
  have hzIm (a : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
  have hzImPos (a : ℝ) : 0 < ((a : ℂ) + (b : ℂ) * Complex.I).im := by rw [hzIm]; exact hbPos
  obtain ⟨hmH_eq, hContMH, hContMBar, hFlucTail⟩ :=
    gueStieltjesTrace_fluc_props hkPos hdt hbPos d_ref
  let fluc (W : HermitianCoordinate n → ℝ) (a : ℝ) : ℝ := ‖mH a W - mBar a‖
  have hContFluc : Continuous (fun p : (HermitianCoordinate n → ℝ) × ℝ => fluc p.1 p.2) :=
    (hContMH.sub (hContMBar.comp continuous_snd)).norm
  let X_fluc (W : HermitianCoordinate n → ℝ) : ℝ := ∫ a in A_lo..A_hi, fluc W a
  let B_fluc : Set (HermitianCoordinate n → ℝ) := {W | (1 / 2 : ℝ) * dt ^ 2 < X_fluc W}
  have hBflucMeas : γ B_fluc ≤ ENNReal.ofReal (p_fail / 2) := by
    have hRandBnd : 4 * L_win * Real.sqrt (dt * ((n : ℝ) / (k : ℝ))) ≤ p_fail * (k : ℝ) * b ^ 2 * dt ^ 2 := by
      rw [hMassEq]
      have hkRand : (K_rand : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_left K_rand K_q) (le_max_right _ _)) hk
      have hCeil := Nat.le_ceil (4 * L_win * Real.sqrt (dt * M) / (p_fail * b ^ 2 * dt ^ 2))
      have hK : (Nat.ceil (4 * L_win * Real.sqrt (dt * M) / (p_fail * b ^ 2 * dt ^ 2)) : ℝ) ≤ (K_rand : ℝ) := by
        dsimp only [K_rand]; push_cast; linarith
      have hBnd := (div_le_iff₀ (show 0 < p_fail * b ^ 2 * dt ^ 2 by positivity)).mp (hCeil.trans (hK.trans hkRand))
      linarith [show (k : ℝ) * (p_fail * b ^ 2 * dt ^ 2) = p_fail * (k : ℝ) * b ^ 2 * dt ^ 2 by ring]
    exact hFlucTail A_lo A_hi L_win p_fail hALe hALen hLwin0 hp_fail hRandBnd
  -- Deterministic pointwise bound on `‖mBar a - wStar a‖` and `|-(1/π) Im(wStar a) - ρ(t+dt, a)|`
  have hDetPt (a : ℝ) :
      |-(1 / Real.pi) * (mBar a).im - flow.ρ (t + dt) a| ≤
        C_det / (k : ℝ) + 2 * C_flow * dt ^ 2 := by
    let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
    have hPastD := gue_resolvent_pastur_bound hkPos hdt d_ref (hzImPos a)
    have hmBarIm : (mBar a).im ≤ 0 := by
      simpa only [mBar, mH, gueStieltjesTrace_def, s, z] using hPastD.1
    obtain ⟨wStar, _, _, hStab, hAcc⟩ := hPastur dt hdt hdtLe₀ t ht z (hzImPos a)
    -- Riemann–Stieltjes error on `q_t` for `g x = ((z - dt * mBar a) - T x)⁻¹`
    let u : ℂ := z - (dt : ℂ) * mBar a
    have huIm : b ≤ u.im := by
      have huEq : u.im = b - dt * (mBar a).im := by
        dsimp only [u, z]
        simp
      rw [huEq]
      nlinarith [hdt, hmBarIm]
    have huImPos : 0 < u.im := lt_of_lt_of_le hbPos huIm
    let g (x : ℝ) : ℂ := (u - (transportMap dt (dysonFlowDrift flow t) x : ℂ))⁻¹
    have hgLip (x : ℝ) (_ : x ∈ Icc (-R₀) R₀) (y : ℝ) (_ : y ∈ Icc (-R₀) R₀) :
        ‖g x - g y‖ ≤ ((3 / 2 : ℝ) / b ^ 2) * |x - y| := by
      have hNe (r : ℝ) : u - (r : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hNormGe (r : ℝ) : b ≤ ‖u - (r : ℂ)‖ := by
        have hI : (u - (r : ℂ)).im = u.im := by simp
        calc b ≤ u.im := huIm
          _ = |(u - (r : ℂ)).im| := by rw [hI, abs_of_pos huImPos]
          _ ≤ ‖u - (r : ℂ)‖ := Complex.abs_im_le_norm _
      have hSubEq : g x - g y =
          ((transportMap dt (dysonFlowDrift flow t) x - transportMap dt (dysonFlowDrift flow t) y : ℝ) : ℂ) /
          ((u - (transportMap dt (dysonFlowDrift flow t) x : ℂ)) *
           (u - (transportMap dt (dysonFlowDrift flow t) y : ℂ))) := by
        dsimp only [g]
        rw [inv_sub_inv (hNe _) (hNe _), Complex.ofReal_sub]
        ring
      have hTLip : |transportMap dt (dysonFlowDrift flow t) x - transportMap dt (dysonFlowDrift flow t) y| ≤
          (3 / 2 : ℝ) * |x - y| := by
        dsimp only [transportMap]
        have hV : |dysonFlowDrift flow t x - dysonFlowDrift flow t y| ≤ L₁ * |x - y| := by
          have hMV := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
            (fun r _ => hvDiff t ht01 r)
            (fun r _ => by rw [Real.norm_eq_abs]; exact (hvBnd t ht01 r).2)
            convex_univ (mem_univ y) (mem_univ x)
          simpa [Real.norm_eq_abs] using hMV
        have hEq : (x + dt * dysonFlowDrift flow t x) - (y + dt * dysonFlowDrift flow t y) =
            (x - y) + dt * (dysonFlowDrift flow t x - dysonFlowDrift flow t y) := by ring
        rw [hEq]
        calc _ ≤ |x - y| + |dt * (dysonFlowDrift flow t x - dysonFlowDrift flow t y)| := abs_add_le _ _
          _ = |x - y| + dt * |dysonFlowDrift flow t x - dysonFlowDrift flow t y| := by
              rw [abs_mul, abs_of_pos hdt]
          _ ≤ |x - y| + dt * (L₁ * |x - y|) := by gcongr
          _ = (1 + dt * L₁) * |x - y| := by ring
          _ ≤ (3 / 2 : ℝ) * |x - y| := by nlinarith [hdtL₁, abs_nonneg (x - y)]
      rw [hSubEq, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul]
      calc |transportMap dt (dysonFlowDrift flow t) x - transportMap dt (dysonFlowDrift flow t) y| /
            (‖u - (transportMap dt (dysonFlowDrift flow t) x : ℂ)‖ *
             ‖u - (transportMap dt (dysonFlowDrift flow t) y : ℂ)‖)
          ≤ ((3 / 2 : ℝ) * |x - y|) / (b * b) :=
            div_le_div₀ (by positivity) hTLip (mul_pos hbPos hbPos)
              (mul_le_mul (hNormGe _) (hNormGe _) hbPos.le (norm_nonneg _))
        _ = ((3 / 2 : ℝ) / b ^ 2) * |x - y| := by ring
    have hRS := hqtRS g (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) / b ^ 2) hgLip
    have hRSEq1 : ((1 / (k : ℝ)) • ∑ i : Fin n, g (q_t i)) =
        ((1 / (k : ℝ)) : ℂ) * ∑ i : Fin n, (z - (d_ref i : ℂ) - (dt : ℂ) * mBar a)⁻¹ := by
      rw [Complex.real_smul]
      have hCast : (((1 / (k : ℝ) : ℝ) : ℂ)) = ((1 / (k : ℝ)) : ℂ) := by push_cast; rfl
      rw [hCast]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [g, u, d_ref]; congr 1; ring
    have hRSEq2 : (∫ x : ℝ, (flow.ρ t x) • g x) =
        ∫ x : ℝ, (flow.ρ t x : ℂ) / ((z - (dt : ℂ) * mBar a) - (transportMap dt (dysonFlowDrift flow t) x : ℂ)) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [g, u]
      rw [Complex.real_smul, div_eq_mul_inv]
    rw [hRSEq1, hRSEq2] at hRS
    have hPastD2 : ‖mBar a - ((1 / (k : ℝ)) : ℂ) * ∑ i : Fin n, (z - (d_ref i : ℂ) - (dt : ℂ) * mBar a)⁻¹‖ ≤
        dt * M * Real.sqrt (dt * M) / ((k : ℝ) * b ^ 4) := by
      have h1 := hPastD.2.2
      rw [hMassEq, hzIm a] at h1
      simpa only [mBar, mH, gueStieltjesTrace_def, s, z] using h1
    have hDistStar : ‖mBar a - wStar‖ ≤ C_det / (k : ℝ) := by
      refine (hStab (mBar a) hmBarIm).trans ?_
      have hTri := norm_sub_le_norm_sub_add_norm_sub (mBar a)
        (((1 / (k : ℝ)) : ℂ) * ∑ i : Fin n, (z - (d_ref i : ℂ) - (dt : ℂ) * mBar a)⁻¹)
        (∫ x : ℝ, (flow.ρ t x : ℂ) / ((z - (dt : ℂ) * mBar a) - (transportMap dt (dysonFlowDrift flow t) x : ℂ)))
      have hSum : ‖mBar a - ∫ x : ℝ, (flow.ρ t x : ℂ) / ((z - (dt : ℂ) * mBar a) - (transportMap dt (dysonFlowDrift flow t) x : ℂ))‖ ≤
          dt * M * Real.sqrt (dt * M) / ((k : ℝ) * b ^ 4) + 2 * R₀ * ((3 / 2 : ℝ) / b ^ 2) / (k : ℝ) :=
        hTri.trans (add_le_add hPastD2 hRS)
      calc 2 * _ ≤ 2 * (dt * M * Real.sqrt (dt * M) / ((k : ℝ) * b ^ 4) + 2 * R₀ * ((3 / 2 : ℝ) / b ^ 2) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hSum (by norm_num)
        _ = C_det / (k : ℝ) := by dsimp only [C_det]; ring
    have hAcc' : |-(1 / Real.pi) * wStar.im - flow.ρ (t + dt) a| ≤ 2 * C_flow * dt ^ 2 := by
      have hzRe : z.re = a := by simp [z]
      rw [hzRe, hzIm a] at hAcc
      calc |-(1 / Real.pi) * wStar.im - flow.ρ (t + dt) a|
          ≤ C_flow * (dt ^ 2 + b) := hAcc
        _ ≤ C_flow * (dt ^ 2 + dt ^ 2) := mul_le_mul_of_nonneg_left (add_le_add_right hbLeDt2 _) hCflow
        _ = 2 * C_flow * dt ^ 2 := by ring
    have hImDiff : |-(1 / Real.pi) * (mBar a).im - (-(1 / Real.pi) * wStar.im)| ≤ C_det / (k : ℝ) := by
      rw [show -(1 / Real.pi) * (mBar a).im - (-(1 / Real.pi) * wStar.im) =
        -(1 / Real.pi) * (mBar a - wStar).im by simp; ring,
        abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
      have hPi1 : 1 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
      calc (1 / Real.pi) * |(mBar a - wStar).im|
          ≤ 1 * ‖mBar a - wStar‖ := mul_le_mul hPi1 (Complex.abs_im_le_norm _) (abs_nonneg _) zero_le_one
        _ = ‖mBar a - wStar‖ := one_mul _
        _ ≤ C_det / (k : ℝ) := hDistStar
    have hTri := abs_sub_le (-(1 / Real.pi) * (mBar a).im) (-(1 / Real.pi) * wStar.im) (flow.ρ (t + dt) a)
    linarith only [hTri, hImDiff, hAcc']
  -- Combine `B_op` and `B_fluc`: outside `B_op ∪ B_fluc`, `(1/k) ∑ |Z_ref W i - q_next i| ≤ C_step * dt²`!
  have hSubBad :
      {W | C_step * dt ^ 2 < (1 / (k : ℝ)) * ∑ i : Fin n, |Z_ref W i - q_next i|} ⊆
        B_op ∪ B_fluc := by
    intro W hW
    by_contra hGood
    rw [mem_union, not_or] at hGood
    have hOp : ‖(hermitianOfCoordinates W).val‖ ≤ (15 / 4 : ℝ) * Real.sqrt (n : ℝ) :=
      not_lt.mp hGood.1
    have hFluc : X_fluc W ≤ (1 / 2 : ℝ) * dt ^ 2 := not_lt.mp hGood.2
    -- 1. Spectral support bound `|Z_ref W i| ≤ R_big`
    have hZBnd (i : Fin n) : |Z_ref W i| ≤ R_big := by
      have h1 := abs_finiteIncreasingEigenvalues_diag_add_le d_ref s hs0 W
        (by positivity : 0 ≤ R₀ + L₀) hdRefBnd hOp i
      have hSProd : s * ((15 / 4 : ℝ) * Real.sqrt (n : ℝ)) ≤ 4 * Real.sqrt M := by
        have hEq : s * Real.sqrt (n : ℝ) = Real.sqrt (dt * M) := by
          dsimp only [s]
          rw [← Real.sqrt_mul (by positivity), hnM]
          congr 1; field_simp [hkR.ne']
        have hSqrtLe : Real.sqrt (dt * M) ≤ Real.sqrt M :=
          Real.sqrt_le_sqrt (by nlinarith [hdt1, hM])
        calc s * ((15 / 4 : ℝ) * Real.sqrt (n : ℝ))
            = (15 / 4 : ℝ) * (s * Real.sqrt (n : ℝ)) := by ring
          _ = (15 / 4 : ℝ) * Real.sqrt (dt * M) := by rw [hEq]
          _ ≤ 4 * Real.sqrt M := by nlinarith [hSqrtLe, Real.sqrt_nonneg M]
      have h1' : |Z_ref W i| ≤ R₀ + L₀ + s * ((15 / 4 : ℝ) * Real.sqrt (n : ℝ)) := by
        simpa only [Z_ref, gueDeformedHermitian] using! h1
      dsimp only [R_big]
      linarith only [h1', hSProd]
    -- 2. Stieltjes `L¹` integral bound `≤ η_step / 2`
    have hStieltjesL1 :
        (∫ a in A_lo..A_hi,
          |-(1 / Real.pi) *
            (((1 / (k : ℝ) : ℂ) * ∑ i : Fin n,
              (((a : ℂ) + (b : ℂ) * Complex.I) - (Z_ref W i : ℂ))⁻¹).im) -
            flow.ρ (t + dt) a|) ≤ η_step / 2 := by
      have hPt (a : ℝ) :
          |-(1 / Real.pi) *
            (((1 / (k : ℝ) : ℂ) * ∑ i : Fin n,
              (((a : ℂ) + (b : ℂ) * Complex.I) - (Z_ref W i : ℂ))⁻¹).im) -
            flow.ρ (t + dt) a| ≤
            fluc W a + (C_det / (k : ℝ) + 2 * C_flow * dt ^ 2) := by
        rw [← hmH_eq a W]
        have h1 : |-(1 / Real.pi) * (mH a W).im - (-(1 / Real.pi) * (mBar a).im)| ≤ fluc W a := by
          rw [show -(1 / Real.pi) * (mH a W).im - (-(1 / Real.pi) * (mBar a).im) =
            -(1 / Real.pi) * (mH a W - mBar a).im by simp; ring,
            abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
          have hPi1 : 1 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
          calc (1 / Real.pi) * |(mH a W - mBar a).im|
              ≤ 1 * ‖mH a W - mBar a‖ := mul_le_mul hPi1 (Complex.abs_im_le_norm _) (abs_nonneg _) zero_le_one
            _ = fluc W a := one_mul _
        exact (abs_sub_le _ _ _).trans (add_le_add h1 (hDetPt a))
      have hIntL : IntervalIntegrable (fun a : ℝ =>
          |-(1 / Real.pi) *
            (((1 / (k : ℝ) : ℂ) * ∑ i : Fin n,
              (((a : ℂ) + (b : ℂ) * Complex.I) - (Z_ref W i : ℂ))⁻¹).im) -
            flow.ρ (t + dt) a|) volume A_lo A_hi := by
        have hContL : Continuous (fun a : ℝ =>
            |-(1 / Real.pi) * (mH a W).im - flow.ρ (t + dt) a|) :=
          ((continuous_const.mul (Complex.continuous_im.comp
            (hContMH.comp (continuous_const.prodMk continuous_id)))).sub hCont_next).abs
        have hEqL : (fun a : ℝ => |-(1 / Real.pi) *
            (((1 / (k : ℝ) : ℂ) * ∑ i : Fin n,
              (((a : ℂ) + (b : ℂ) * Complex.I) - (Z_ref W i : ℂ))⁻¹).im) -
            flow.ρ (t + dt) a|) =
            fun a : ℝ => |-(1 / Real.pi) * (mH a W).im - flow.ρ (t + dt) a| :=
          funext fun a => by dsimp only [Z_ref, mH, s]; rw [← hmH_eq a W]
        rw [hEqL]; exact hContL.intervalIntegrable A_lo A_hi
      have hIntF : IntervalIntegrable (fun a => fluc W a) volume A_lo A_hi :=
        (hContFluc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable A_lo A_hi
      have hDetTerm : L_win * (C_det / (k : ℝ)) ≤ (1 / 2 : ℝ) * dt ^ 2 := by
        have hkDet : (K_det : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast le_trans (le_trans (le_max_right K_op K_det) (le_max_left _ _)) hk
        have hCeil := Nat.le_ceil (2 * L_win * C_det / dt ^ 2)
        have hK : (Nat.ceil (2 * L_win * C_det / dt ^ 2) : ℝ) ≤ (K_det : ℝ) := by
          dsimp only [K_det]; push_cast; linarith
        have h1 := (div_le_iff₀ (sq_pos_of_pos hdt)).mp (hCeil.trans (hK.trans hkDet))
        rw [mul_div_assoc', div_le_iff₀ hkR]
        linarith
      calc ∫ a in A_lo..A_hi,
            |-(1 / Real.pi) *
              (((1 / (k : ℝ) : ℂ) * ∑ i : Fin n,
                (((a : ℂ) + (b : ℂ) * Complex.I) - (Z_ref W i : ℂ))⁻¹).im) -
              flow.ρ (t + dt) a|
          ≤ ∫ a in A_lo..A_hi, (fluc W a + (C_det / (k : ℝ) + 2 * C_flow * dt ^ 2)) :=
            intervalIntegral.integral_mono_on hALe hIntL
              (hIntF.add (intervalIntegrable_const (c := C_det / (k : ℝ) + 2 * C_flow * dt ^ 2)))
              fun a _ => hPt a
        _ = X_fluc W + (A_hi - A_lo) * (C_det / (k : ℝ) + 2 * C_flow * dt ^ 2) := by
            rw [intervalIntegral.integral_add hIntF intervalIntegrable_const,
              intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (1 / 2 : ℝ) * dt ^ 2 + L_win * (C_det / (k : ℝ) + 2 * C_flow * dt ^ 2) :=
            add_le_add hFluc (mul_le_mul_of_nonneg_right hALen (by positivity))
        _ = (1 / 2 : ℝ) * dt ^ 2 + L_win * (C_det / (k : ℝ)) + 2 * L_win * C_flow * dt ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * dt ^ 2 + (1 / 2 : ℝ) * dt ^ 2 + 2 * L_win * C_flow * dt ^ 2 := by linarith only [hDetTerm]
        _ = η_step / 2 := by dsimp only [η_step, C_η]; ring
    -- 3. Stieltjes inversion → `TallTailApprox η_step` → `TallTailApprox (2 η_step)` to `q_next` → `L¹` bound!
    have hTol : η_step / 2 + 2 * ((n : ℝ) / (k : ℝ)) * b / (Real.pi * η_step) ≤ η_step := by
      rw [hMassEq]
      have hPi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      have h1 : 2 * M * b / (Real.pi * η_step) ≤ η_step / 2 := by
        rw [div_le_iff₀ (mul_pos Real.pi_pos hηPos)]
        have h2 : 2 * M * b ≤ 2 * (M + 1) * (η_step ^ 2 / (4 * (M + 1))) :=
          mul_le_mul (by linarith) hbLeEta hbPos.le (by positivity)
        have h3 : 2 * (M + 1) * (η_step ^ 2 / (4 * (M + 1))) = η_step ^ 2 / 2 := by
          field_simp [show M + 1 ≠ 0 by linarith]; ring
        rw [h3] at h2
        have h4 : η_step ^ 2 / 2 ≤ η_step / 2 * (Real.pi * η_step) := by
          have : η_step / 2 * (Real.pi * η_step) = Real.pi * (η_step ^ 2 / 2) := by ring
          rw [this]; nlinarith [hPi1, sq_nonneg η_step]
        linarith
      linarith
    have hTailZ := tallTailApprox_of_stieltjes_im_L1_close hkPos hRbig0 hbPos hηPos hZBnd
      (flow.hρ_nonneg (t + dt)) hInt_next
      (fun u hu => flow.hρ_supp (t + dt) u (by dsimp only [R_big] at hu; linarith [Real.sqrt_nonneg M]))
      (by rw [flow.hρ_mass (t + dt) htNext01, hMassEq]) hStieltjesL1 hTol
    have hInvKLe : 1 / (k : ℝ) ≤ η_step := by
      have hkQ : (K_q : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_right K_rand K_q) (le_max_right _ _)) hk
      have hCeil := Nat.le_ceil (1 / η_step)
      have hK : (Nat.ceil (1 / η_step) : ℝ) ≤ (K_q : ℝ) := by dsimp only [K_q]; push_cast; linarith
      have h1 := hCeil.trans (hK.trans hkQ)
      rw [div_le_iff₀ hηPos] at h1
      rw [div_le_iff₀ hkR]; linarith
    have hTailQMono : TallTailApprox η_step (fun z => ∫ u in Ici z, flow.ρ (t + dt) u)
        (tallEmpiricalTail k q_next) := by
      refine (hqNextTail.swap).mono ?_ hInvKLe
      intro u v huv
      unfold tallEmpiricalTail
      refine div_le_div_of_nonneg_right ?_ hkR.le
      exact_mod_cast Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact huv.trans hi)
    have hTailComp : TallTailApprox (2 * η_step) (tallEmpiricalTail k (Z_ref W))
        (tallEmpiricalTail k q_next) := by
      rw [show 2 * η_step = η_step + η_step by ring]
      exact hTailZ.trans hTailQMono
    have hL1Bnd := l1_monotone_le_of_tallTailApprox hkPos hRbig0 (by positivity : 0 ≤ 2 * η_step)
      (monotone_finiteIncreasingEigenvalues _) hqNextMono hZBnd
      (fun i => (hqNextBnd i).trans (by dsimp only [R_big]; linarith [Real.sqrt_nonneg M])) hTailComp
    rw [hMassEq] at hL1Bnd
    have hEqC : 2 * (M + R_big) * (2 * η_step) = C_step * dt ^ 2 := by
      dsimp only [C_step, η_step]; ring
    rw [hEqC] at hL1Bnd
    exact not_lt_of_ge hL1Bnd hW
  calc γ {W | C_step * dt ^ 2 < (1 / (k : ℝ)) * ∑ i : Fin n, |Z_ref W i - q_next i|}
      ≤ γ (B_op ∪ B_fluc) := measure_mono hSubBad
    _ ≤ γ B_op + γ B_fluc := measure_union_le B_op B_fluc
    _ ≤ ENNReal.ofReal (p_fail / 2) + ENNReal.ofReal (p_fail / 2) := add_le_add hBopMeas hBflucMeas
    _ = ENNReal.ofReal p_fail := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-! ### Part 2: Snoc GUE Chain, Exact Triangular Cameron–Martin, and Martingale `L²` Bound -/

/-- One-dimensional exact Cameron–Martin shift on `gaussianReal 0 1`. -/
theorem gaussianReal_cameronMartin (a : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂gaussianReal 0 1) =
      ∫⁻ x, f (x + a) * ENNReal.ofReal (Real.exp (-a * x - a ^ 2 / 2)) ∂gaussianReal 0 1 := by
  have hDens : gaussianReal 0 1 = volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hMeasPDF : Measurable (fun x : ℝ => ENNReal.ofReal (gaussianPDFReal 0 1 x)) :=
    (measurable_gaussianPDFReal 0 1).ennreal_ofReal
  have hMeasRHS : Measurable (fun x : ℝ => f (x + a) * ENNReal.ofReal (Real.exp (-a * x - a ^ 2 / 2))) :=
    (hf.comp (measurable_id.add_const a)).mul
      ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const)).measurable.ennreal_ofReal)
  rw [hDens, lintegral_withDensity_eq_lintegral_mul volume hMeasPDF hf,
    lintegral_withDensity_eq_lintegral_mul volume hMeasPDF hMeasRHS]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_right_eq_self (fun y => ENNReal.ofReal (gaussianPDFReal 0 1 y) * f y) a]
  refine lintegral_congr fun x => ?_
  have hPDFShift : gaussianPDFReal 0 1 (x + a) =
      gaussianPDFReal 0 1 x * Real.exp (-a * x - a ^ 2 / 2) := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, sub_zero, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hPDFShift, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  ring

/-- Single-coordinate Cameron–Martin shift on `standardGaussianVectorMeasure ι`. -/
private theorem standardGaussianVector_cameronMartin_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (c : ℝ) {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂standardGaussianVectorMeasure ι) =
      ∫⁻ x, f (x + Pi.single i c) * ENNReal.ofReal (Real.exp (-c * x i - c ^ 2 / 2))
        ∂standardGaussianVectorMeasure ι := by
  let γ := standardGaussianVectorMeasure ι
  let e : (ι → ℝ) ≃ᵐ ({j : ι // j = i} → ℝ) × ({j : ι // ¬ j = i} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = i)
  let e1 : ({j : ι // j = i} → ℝ) ≃ᵐ ℝ :=
    { toFun := fun u => u ⟨i, rfl⟩
      invFun := fun t _ => t
      left_inv := fun u => by funext ⟨j, hj⟩; subst hj; rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_apply _
      measurable_invFun := Measurable.of_eval fun _ => measurable_id }
  let eFull : (ι → ℝ) ≃ᵐ ℝ × ({j : ι // ¬ j = i} → ℝ) :=
    e.trans (e1.prodCongr (MeasurableEquiv.refl _))
  let γRest : Measure ({j : ι // ¬ j = i} → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  have hMP : MeasurePreserving eFull γ ((gaussianReal 0 1).prod γRest) := by
    have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 1) (fun j => j = i)
    have h2 : MeasurePreserving e1
        (@Measure.pi {j : ι // j = i} (fun _ => ℝ) (Subtype.fintype fun j => j = i) _ (fun _ => gaussianReal 0 1))
        (gaussianReal 0 1) := by
      letI : Fintype {j : ι // j = i} := Subtype.fintype (fun j => j = i)
      exact measurePreserving_eval (fun _ : {j : ι // j = i} => gaussianReal 0 1) ⟨i, rfl⟩
    exact (h2.prod (MeasurePreserving.id γRest)).comp h1
  have hInvApply (t : ℝ) (w : {j : ι // ¬ j = i} → ℝ) (j : ι) :
      eFull.symm (t, w) j = if h : j = i then t else w ⟨j, h⟩ := by
    change (Equiv.piEquivPiSubtypeProd (fun k => k = i) (fun _ : ι => ℝ)).symm (fun _ => t, w) j = _
    by_cases hj : j = i <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]
  have hShift (t : ℝ) (w : {j : ι // ¬ j = i} → ℝ) :
      eFull.symm (t + c, w) = eFull.symm (t, w) + Pi.single i c := by
    funext j; simp only [Pi.add_apply, hInvApply, Pi.single_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hCoord (t : ℝ) (w : {j : ι // ¬ j = i} → ℝ) : eFull.symm (t, w) i = t := by
    rw [hInvApply]; simp
  let gL (p : ℝ × ({j : ι // ¬ j = i} → ℝ)) : ℝ≥0∞ := f (eFull.symm p)
  let gR (p : ℝ × ({j : ι // ¬ j = i} → ℝ)) : ℝ≥0∞ :=
    f (eFull.symm p + Pi.single i c) * ENNReal.ofReal (Real.exp (-c * p.1 - c ^ 2 / 2))
  have hgLMeas : Measurable gL := hf.comp eFull.symm.measurable
  have hgRMeas : Measurable gR :=
    (hf.comp (eFull.symm.measurable.add measurable_const)).mul
      ((Real.continuous_exp.comp ((continuous_const.mul continuous_fst).sub continuous_const)).measurable.ennreal_ofReal)
  have hLHS : (∫⁻ x, f x ∂γ) = ∫⁻ w, ∫⁻ t, f (eFull.symm (t, w)) ∂gaussianReal 0 1 ∂γRest := by
    have hEq : f = fun x => gL (eFull x) := funext fun x => by dsimp only [gL]; rw [eFull.symm_apply_apply]
    conv_lhs => rw [hEq]
    rw [hMP.lintegral_comp_emb eFull.measurableEmbedding gL, lintegral_prod_symm gL hgLMeas.aemeasurable]
  have hRHS : (∫⁻ x, f (x + Pi.single i c) * ENNReal.ofReal (Real.exp (-c * x i - c ^ 2 / 2)) ∂γ) =
      ∫⁻ w, ∫⁻ t, f (eFull.symm (t, w) + Pi.single i c) *
        ENNReal.ofReal (Real.exp (-c * t - c ^ 2 / 2)) ∂gaussianReal 0 1 ∂γRest := by
    have hEq : (fun x => f (x + Pi.single i c) * ENNReal.ofReal (Real.exp (-c * x i - c ^ 2 / 2))) =
        fun x => gR (eFull x) := by
      funext x; dsimp only [gR]; rw [eFull.symm_apply_apply]; rfl
    conv_lhs => rw [hEq]
    rw [hMP.lintegral_comp_emb eFull.measurableEmbedding gR, lintegral_prod_symm gR hgRMeas.aemeasurable]
  rw [hLHS, hRHS]
  refine lintegral_congr fun w => ?_
  have hF1 : Measurable (fun t : ℝ => f (eFull.symm (t, w))) :=
    hf.comp (eFull.symm.measurable.comp (measurable_id.prodMk measurable_const))
  rw [gaussianReal_cameronMartin c hF1]
  refine lintegral_congr fun t => ?_
  rw [hShift t w]

/-- Exact vector Cameron–Martin shift on `standardGaussianVectorMeasure ι`. -/
theorem standardGaussianVector_cameronMartin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂standardGaussianVectorMeasure ι) =
      ∫⁻ x, f (x + a) *
        ENNReal.ofReal (Real.exp (-(∑ i : ι, a i * x i) - (1 / 2 : ℝ) * ∑ i : ι, a i ^ 2))
      ∂standardGaussianVectorMeasure ι := by
  have hSubset (s : Finset ι) :
      (∫⁻ x, f x ∂standardGaussianVectorMeasure ι) =
        ∫⁻ x, f (x + ∑ i ∈ s, Pi.single i (a i)) *
          ENNReal.ofReal (Real.exp (-(∑ i ∈ s, a i * x i) - (1 / 2 : ℝ) * ∑ i ∈ s, a i ^ 2))
        ∂standardGaussianVectorMeasure ι := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, add_zero, neg_zero, mul_zero, sub_self, Real.exp_zero,
        ENNReal.ofReal_one, mul_one]
    | @insert i s hi ih =>
      rw [ih]
      let g (x : ι → ℝ) : ℝ≥0∞ :=
        f (x + ∑ j ∈ s, Pi.single j (a j)) *
          ENNReal.ofReal (Real.exp (-(∑ j ∈ s, a j * x j) - (1 / 2 : ℝ) * ∑ j ∈ s, a j ^ 2))
      have hgMeas : Measurable g :=
        (hf.comp (measurable_id.add measurable_const)).mul
          ((Real.continuous_exp.comp
            ((continuous_finsetSum s fun j _ => continuous_const.mul (continuous_apply j)).neg.sub
              continuous_const)).measurable.ennreal_ofReal)
      change (∫⁻ x, g x ∂standardGaussianVectorMeasure ι) = _
      rw [standardGaussianVector_cameronMartin_single i (a i) hgMeas]
      refine lintegral_congr fun x => ?_
      dsimp only [g]
      have hAdd : x + Pi.single i (a i) + ∑ j ∈ s, Pi.single j (a j) =
          x + ∑ j ∈ insert i s, Pi.single j (a j) := by
        rw [Finset.sum_insert hi]; abel
      have hSumS : (∑ j ∈ s, a j * ((x + Pi.single i (a i) : ι → ℝ) j)) = ∑ j ∈ s, a j * x j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i := fun h => hi (h ▸ hj)
        simp [Pi.add_apply, Pi.single_apply, hne]
      rw [hAdd, hSumS, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp only [Finset.sum_insert hi]
      congr 3; ring
  have hUniv := hSubset Finset.univ
  have hEqA : (∑ i : ι, (Pi.single i (a i) : ι → ℝ)) = a := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rwa [hEqA] at hUniv

/-- One-step GUE eigenvalue transition map. -/
def gueChainStep {n : ℕ} (s : ℝ) (x : Fin n → ℝ) (W : HermitianCoordinate n → ℝ) : Fin n → ℝ :=
  finiteIncreasingEigenvalues (gueDeformedHermitian x s W)

theorem continuous_gueChainStep {n : ℕ} (s : ℝ) :
    Continuous (fun p : (Fin n → ℝ) × (HermitianCoordinate n → ℝ) => gueChainStep s p.1 p.2) := by
  unfold gueChainStep gueDeformedHermitian
  have hDiag : Continuous (fun x : Fin n → ℝ => diagonalHermitianCoordinates x) := by
    refine continuous_pi fun c => ?_
    cases c with
    | inl i => exact continuous_apply i
    | inr _ => exact continuous_const
  exact continuous_finiteIncreasingEigenvalues.comp
    (continuous_hermitianOfCoordinates.comp
      ((hDiag.comp continuous_fst).add (continuous_snd.const_smul s)))

theorem continuous_gueChainStep_apply {α : Type*} [TopologicalSpace α] {n : ℕ} (s : ℝ)
    {f : α → Fin n → ℝ} {g : α → HermitianCoordinate n → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => gueChainStep s (f a) (g a)) :=
  Continuous.comp (g := fun p : (Fin n → ℝ) × (HermitianCoordinate n → ℝ) => gueChainStep s p.1 p.2)
    (f := fun a => (f a, g a)) (continuous_gueChainStep (n := n) s) (hf.prodMk hg)

theorem measurable_gueChainStep {n : ℕ} (s : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (HermitianCoordinate n → ℝ) => gueChainStep s p.1 p.2) :=
  (continuous_gueChainStep (n := n) s).measurable

theorem measurable_gueChainStep_apply {α : Type*} [MeasurableSpace α] {n : ℕ} (s : ℝ)
    {f : α → Fin n → ℝ} {g : α → HermitianCoordinate n → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => gueChainStep s (f a) (g a)) :=
  Measurable.comp (g := fun p : (Fin n → ℝ) × (HermitianCoordinate n → ℝ) => gueChainStep s p.1 p.2)
    (f := fun a => (f a, g a)) (measurable_gueChainStep (n := n) s) (hf.prodMk hg)

/-- Unshifted `m`-step GUE chain (snoc recursion). -/
def gueChainState {n : ℕ} (s : ℝ) (x₀ : Fin n → ℝ) :
    ∀ m : ℕ, (Fin m → HermitianCoordinate n → ℝ) → Fin n → ℝ
  | 0, _ => x₀
  | m + 1, W => gueChainStep s (gueChainState s x₀ m (Fin.init W)) (W (Fin.last m))

private theorem continuous_finInit {α : Type*} [TopologicalSpace α] (m : ℕ) :
    Continuous (Fin.init : (Fin (m + 1) → α) → Fin m → α) :=
  continuous_pi fun j => continuous_apply j.castSucc

private theorem measurable_finInit {α : Type*} [MeasurableSpace α] (m : ℕ) :
    Measurable (Fin.init : (Fin (m + 1) → α) → Fin m → α) :=
  Measurable.of_eval fun j => measurable_pi_apply j.castSucc

theorem continuous_gueChainState {n : ℕ} (s : ℝ) (x₀ : Fin n → ℝ) (m : ℕ) :
    Continuous (gueChainState s x₀ m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    have hEq : gueChainState s x₀ (m + 1) =
        fun W => gueChainStep s (gueChainState s x₀ m (Fin.init W)) (W (Fin.last m)) := rfl
    rw [hEq]
    exact continuous_gueChainStep_apply s (ih.comp (continuous_finInit m)) (continuous_apply (Fin.last m))

theorem monotone_gueChainState {n : ℕ} (s : ℝ) (x₀ : closedChamber n) :
    ∀ m : ℕ, ∀ W, Monotone (gueChainState s x₀.val m W)
  | 0, _ => x₀.property
  | _ + 1, _ => monotone_finiteIncreasingEigenvalues _

/-- Law of the `(m + 1)`-step GUE chain equals `dysonMotionMeasure ((m + 1) * dt / k) x₀`. -/
theorem gueChainState_law {n k : ℕ} (hk : 0 < k) {dt : ℝ} (hdt : 0 < dt)
    (x₀ : closedChamber n) (m : ℕ) :
    let γ := standardGaussianVectorMeasure (HermitianCoordinate n)
    (Measure.pi fun _ : Fin (m + 1) => γ).map
        (gueChainState (Real.sqrt (dt / (k : ℝ))) x₀.val (m + 1)) =
      dysonMotionMeasure (((m + 1 : ℕ) : ℝ) * dt / (k : ℝ)) x₀ := by
  intro γ
  let s := Real.sqrt (dt / (k : ℝ))
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hStepPos : 0 < dt / (k : ℝ) := div_pos hdt hkR
  induction m with
  | zero =>
    have hEq : gueChainState s x₀.val 1 =
        (fun W => gueChainStep s x₀.val W) ∘ (fun W : Fin 1 → HermitianCoordinate n → ℝ => W 0) := by
      funext W; rfl
    have hStepM : Measurable (fun W : HermitianCoordinate n → ℝ => gueChainStep s x₀.val W) :=
      measurable_gueChainStep_apply s measurable_const measurable_id
    rw [hEq, ← Measure.map_map hStepM (measurable_pi_apply (0 : Fin 1))]
    have hEval : (Measure.pi fun _ : Fin 1 => γ).map (fun W : Fin 1 → HermitianCoordinate n → ℝ => W 0) = γ :=
      (measurePreserving_eval (fun _ : Fin 1 => γ) (0 : Fin 1)).map_eq
    rw [hEval]
    have h1 := dysonMotionMeasure_eq_gue_map hStepPos x₀
    simpa [one_mul, gueChainStep, s] using h1
  | succ m ih =>
    let γPi (r : ℕ) : Measure (Fin r → HermitianCoordinate n → ℝ) := Measure.pi fun _ : Fin r => γ
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (m + 2) => HermitianCoordinate n → ℝ) (Fin.last (m + 1))
    have hMP : MeasurePreserving e (γPi (m + 2)) (γ.prod (γPi (m + 1))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => γ) (Fin.last (m + 1))
    have hInit (p : (HermitianCoordinate n → ℝ) × (Fin (m + 1) → HermitianCoordinate n → ℝ)) :
        Fin.init (e.symm p) = p.2 := by
      have h := congrArg Prod.snd (e.apply_symm_apply p)
      funext j
      simpa [e, Fin.init, Fin.succAbove_last] using congrFun h j
    have hLast (p : (HermitianCoordinate n → ℝ) × (Fin (m + 1) → HermitianCoordinate n → ℝ)) :
        e.symm p (Fin.last (m + 1)) = p.1 := by
      simpa [e] using congrArg Prod.fst (e.apply_symm_apply p)
    ext E hE
    rw [Measure.map_apply (continuous_gueChainState s x₀.val (m + 2)).measurable hE,
      ← lintegral_indicator_one ((continuous_gueChainState s x₀.val (m + 2)).measurable hE)]
    let G (p : (HermitianCoordinate n → ℝ) × (Fin (m + 1) → HermitianCoordinate n → ℝ)) : ℝ≥0∞ :=
      E.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) (gueChainStep s (gueChainState s x₀.val (m + 1) p.2) p.1)
    have hGMeas : Measurable G :=
      (measurable_const.indicator hE).comp
        (measurable_gueChainStep_apply s
          ((continuous_gueChainState s x₀.val (m + 1)).measurable.comp measurable_snd) measurable_fst)
    have hComp : (fun W : Fin (m + 2) → HermitianCoordinate n → ℝ =>
        (gueChainState s x₀.val (m + 2) ⁻¹' E).indicator
          (1 : (Fin (m + 2) → HermitianCoordinate n → ℝ) → ℝ≥0∞) W) =
        fun W => G (e W) := by
      funext W
      have hW : gueChainState s x₀.val (m + 2) W =
          gueChainStep s (gueChainState s x₀.val (m + 1) (e W).2) (e W).1 := by
        have h1 : e.symm (e W) = W := e.symm_apply_apply W
        calc gueChainState s x₀.val (m + 2) W
            = gueChainStep s (gueChainState s x₀.val (m + 1) (Fin.init (e.symm (e W))))
                (e.symm (e W) (Fin.last (m + 1))) := by rw [h1]; rfl
          _ = _ := by rw [hInit (e W), hLast (e W)]
      by_cases hMem : gueChainState s x₀.val (m + 2) W ∈ E
      · simp [G, hMem, ← hW]
      · simp [G, hMem, ← hW]
    rw [hComp, hMP.lintegral_comp_emb e.measurableEmbedding G,
      lintegral_prod_symm G hGMeas.aemeasurable]
    have hInner (W' : Fin (m + 1) → HermitianCoordinate n → ℝ) :
        (∫⁻ w, G (w, W') ∂γ) =
          dysonMotionMeasure (dt / (k : ℝ))
            (orderedVector (gueChainState s x₀.val (m + 1) W')) E := by
      let y := gueChainState s x₀.val (m + 1) W'
      have hyM : Monotone y := monotone_gueChainState s x₀ (m + 1) W'
      have hOrd : orderedVector y = ⟨y, hyM⟩ := orderedVector_eq_of_monotone y hyM
      have hStepW : Measurable (fun w : HermitianCoordinate n → ℝ => gueChainStep s y w) :=
        measurable_gueChainStep_apply s measurable_const measurable_id
      rw [hOrd, ← dysonMotionMeasure_eq_gue_map hStepPos ⟨y, hyM⟩]
      change _ = (Measure.map (fun w => gueChainStep s y w) γ) E
      rw [Measure.map_apply hStepW hE, ← lintegral_indicator_one (hStepW hE)]
      refine lintegral_congr fun w => ?_
      dsimp only [G, y, gueChainStep]
      by_cases hMem : finiteIncreasingEigenvalues (gueDeformedHermitian (gueChainState s x₀.val (m + 1) W') s w) ∈ E <;>
        simp [hMem]
    simp_rw [hInner]
    have hMeasD : Measurable (fun y : Fin n → ℝ => dysonMotionMeasure (dt / (k : ℝ)) (orderedVector y) E) :=
      (measurable_dysonMotionMeasure_source_apply hStepPos hE).comp continuous_orderedVector.measurable
    have hMapInt := lintegral_map hMeasD (continuous_gueChainState s x₀.val (m + 1)).measurable (μ := γPi (m + 1))
    rw [← hMapInt, ih]
    have hPrevPos : 0 < ((m + 1 : ℕ) : ℝ) * dt / (k : ℝ) := by positivity
    rw [← dysonMotionMeasure_chapmanKolmogorov hPrevPos hStepPos x₀ hE]
    congr 2; push_cast; ring

/-- Shifted `m`-step GUE chain with adapted drift `a m y`. -/
def shiftedGueChainState {n : ℕ} (s : ℝ) (a : ℕ → (Fin n → ℝ) → (HermitianCoordinate n → ℝ))
    (x₀ : Fin n → ℝ) :
    ∀ m : ℕ, (Fin m → HermitianCoordinate n → ℝ) → Fin n → ℝ
  | 0, _ => x₀
  | m + 1, W =>
    let y := shiftedGueChainState s a x₀ m (Fin.init W)
    gueChainStep s y (W (Fin.last m) + a m y)

/-- Cameron–Martin martingale sum `M_m(W) = ∑_{j < m} ⟨a_j(Y_j), W_j⟩`. -/
def chainMartingaleSum {n : ℕ} (s : ℝ) (a : ℕ → (Fin n → ℝ) → (HermitianCoordinate n → ℝ))
    (x₀ : Fin n → ℝ) :
    ∀ m : ℕ, (Fin m → HermitianCoordinate n → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, W =>
    let y := shiftedGueChainState s a x₀ m (Fin.init W)
    chainMartingaleSum s a x₀ m (Fin.init W) +
      ∑ c : HermitianCoordinate n, a m y c * W (Fin.last m) c

/-- Cameron–Martin quadratic variation `Q_m(W) = ∑_{j < m} ‖a_j(Y_j)‖²`. -/
def chainQuadVarSum {n : ℕ} (s : ℝ) (a : ℕ → (Fin n → ℝ) → (HermitianCoordinate n → ℝ))
    (x₀ : Fin n → ℝ) :
    ∀ m : ℕ, (Fin m → HermitianCoordinate n → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, W =>
    let y := shiftedGueChainState s a x₀ m (Fin.init W)
    chainQuadVarSum s a x₀ m (Fin.init W) +
      ∑ c : HermitianCoordinate n, (a m y c) ^ 2

theorem measurable_shiftedGueChainState {n : ℕ} (s : ℝ)
    {a : ℕ → (Fin n → ℝ) → (HermitianCoordinate n → ℝ)} (ha : ∀ j, Measurable (a j))
    (x₀ : Fin n → ℝ) (m : ℕ) :
    Measurable (shiftedGueChainState s a x₀ m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hEq : shiftedGueChainState s a x₀ (m + 1) =
        fun W : Fin (m + 1) → HermitianCoordinate n → ℝ =>
          gueChainStep s (shiftedGueChainState s a x₀ m (Fin.init W))
            (W (Fin.last m) + a m (shiftedGueChainState s a x₀ m (Fin.init W))) := rfl
    rw [hEq]
    have hY := ih.comp (measurable_finInit m)
    exact measurable_gueChainStep_apply s hY ((measurable_pi_apply (Fin.last m)).add ((ha m).comp hY))

theorem measurable_chainMartingaleSum {n : ℕ} (s : ℝ)
    {a : ℕ → (Fin n → ℝ) → (HermitianCoordinate n → ℝ)} (ha : ∀ j, Measurable (a j))
    (x₀ : Fin n → ℝ) (m : ℕ) :
    Measurable (chainMartingaleSum s a x₀ m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hEq : chainMartingaleSum s a x₀ (m + 1) =
        fun W : Fin (m + 1) → HermitianCoordinate n → ℝ =>
          chainMartingaleSum s a x₀ m (Fin.init W) +
            ∑ c : HermitianCoordinate n, a m (shiftedGueChainState s a x₀ m (Fin.init W)) c * W (Fin.last m) c := rfl
    rw [hEq]
    have hY := (measurable_shiftedGueChainState s ha x₀ m).comp (measurable_finInit m)
    exact (ih.comp (measurable_finInit m)).add
      (Finset.measurable_sum Finset.univ fun c _ =>
        ((measurable_pi_apply c).comp ((ha m).comp hY)).mul
          ((measurable_pi_apply c).comp (measurable_pi_apply (Fin.last m))))

theorem measurable_chainQuadVarSum {n : ℕ} (s : ℝ)
    {a : ℕ → (Fin n → ℝ) → (HermitianCoordinate n → ℝ)} (ha : ∀ j, Measurable (a j))
    (x₀ : Fin n → ℝ) (m : ℕ) :
    Measurable (chainQuadVarSum s a x₀ m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hEq : chainQuadVarSum s a x₀ (m + 1) =
        fun W : Fin (m + 1) → HermitianCoordinate n → ℝ =>
          chainQuadVarSum s a x₀ m (Fin.init W) +
            ∑ c : HermitianCoordinate n, (a m (shiftedGueChainState s a x₀ m (Fin.init W)) c) ^ 2 := rfl
    rw [hEq]
    have hY := (measurable_shiftedGueChainState s ha x₀ m).comp (measurable_finInit m)
    exact (ih.comp (measurable_finInit m)).add
      (Finset.measurable_sum Finset.univ fun c _ =>
        ((measurable_pi_apply c).comp ((ha m).comp hY)).pow_const 2)

set_option maxHeartbeats 800000 in
/-- **Exact Triangular Cameron–Martin Formula** for the `m`-step adapted GUE chain! -/
theorem triangular_cameronMartin {n : ℕ} (s : ℝ)
    {a : ℕ → (Fin n → ℝ) → (HermitianCoordinate n → ℝ)} (ha : ∀ j, Measurable (a j))
    (x₀ : Fin n → ℝ) :
    ∀ (m : ℕ) (F : (Fin n → ℝ) → ℝ≥0∞), Measurable F →
      let γ := standardGaussianVectorMeasure (HermitianCoordinate n)
      (∫⁻ W, F (gueChainState s x₀ m W) ∂Measure.pi fun _ : Fin m => γ) =
        ∫⁻ W, F (shiftedGueChainState s a x₀ m W) *
          ENNReal.ofReal (Real.exp (-chainMartingaleSum s a x₀ m W -
            (1 / 2 : ℝ) * chainQuadVarSum s a x₀ m W))
        ∂Measure.pi fun _ : Fin m => γ
  | 0, F, _ => by
    simp [gueChainState, shiftedGueChainState, chainMartingaleSum, chainQuadVarSum]
  | m + 1, F, hF => by
    intro γ
    let γPi (r : ℕ) : Measure (Fin r → HermitianCoordinate n → ℝ) := Measure.pi fun _ : Fin r => γ
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (m + 1) => HermitianCoordinate n → ℝ) (Fin.last m)
    have hMP : MeasurePreserving e (γPi (m + 1)) (γ.prod (γPi m)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => γ) (Fin.last m)
    have hInit (p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ)) :
        Fin.init (e.symm p) = p.2 := by
      have h := congrArg Prod.snd (e.apply_symm_apply p)
      funext j
      simp [e, Fin.init] at h ⊢
    have hLast (p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ)) :
        e.symm p (Fin.last m) = p.1 :=
      congrArg Prod.fst (e.apply_symm_apply p)
    -- Split LHS via `e`
    let gL (p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ)) : ℝ≥0∞ :=
      F (gueChainStep s (gueChainState s x₀ m p.2) p.1)
    have hgLMeas : Measurable gL :=
      hF.comp (measurable_gueChainStep_apply s ((continuous_gueChainState s x₀ m).measurable.comp measurable_snd) measurable_fst)
    have hLHS : (∫⁻ W, F (gueChainState s x₀ (m + 1) W) ∂γPi (m + 1)) =
        ∫⁻ W', (∫⁻ w, F (gueChainStep s (gueChainState s x₀ m W') w) ∂γ) ∂γPi m := by
      have hEq : (fun W => F (gueChainState s x₀ (m + 1) W)) = fun W => gL (e W) := by
        funext W
        have h1 : e.symm (e W) = W := e.symm_apply_apply W
        change F (gueChainStep s (gueChainState s x₀ m (Fin.init W)) (W (Fin.last m))) = _
        conv_lhs => rw [← h1]
        rw [hInit (e W), hLast (e W)]
      rw [hEq, hMP.lintegral_comp_emb e.measurableEmbedding gL, lintegral_prod_symm gL hgLMeas.aemeasurable]
    -- Apply IH to `F_m y := ∫⁻ w, F (gueChainStep s y w) ∂γ`
    let F_m (y : Fin n → ℝ) : ℝ≥0∞ := ∫⁻ w, F (gueChainStep s y w) ∂γ
    have hFmMeas : Measurable F_m :=
      (hF.comp (measurable_gueChainStep s)).lintegral_prod_right'
    rw [hLHS]
    change (∫⁻ W', F_m (gueChainState s x₀ m W') ∂γPi m) = _
    rw [triangular_cameronMartin s ha x₀ m F_m hFmMeas]
    -- Apply 1-step `standardGaussianVector_cameronMartin` inside `F_m`
    let gR (p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ)) : ℝ≥0∞ :=
      let y := shiftedGueChainState s a x₀ m p.2
      F (gueChainStep s y (p.1 + a m y)) *
        ENNReal.ofReal (Real.exp
          (-(chainMartingaleSum s a x₀ m p.2 + ∑ c, a m y c * p.1 c) -
            (1 / 2 : ℝ) * (chainQuadVarSum s a x₀ m p.2 + ∑ c, (a m y c) ^ 2)))
    have hgRMeas : Measurable gR := by
      have hY : Measurable (fun p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ) =>
          shiftedGueChainState s a x₀ m p.2) :=
        (measurable_shiftedGueChainState s ha x₀ m).comp measurable_snd
      have hA : Measurable (fun p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ) =>
          a m (shiftedGueChainState s a x₀ m p.2)) := (ha m).comp hY
      refine (hF.comp (measurable_gueChainStep_apply s hY (measurable_fst.add hA))).mul ?_
      refine (Real.continuous_exp.measurable.comp ?_).ennreal_ofReal
      have hM : Measurable (fun p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ) =>
          chainMartingaleSum s a x₀ m p.2 + ∑ c, a m (shiftedGueChainState s a x₀ m p.2) c * p.1 c) :=
        ((measurable_chainMartingaleSum s ha x₀ m).comp measurable_snd).add
          (Finset.measurable_sum Finset.univ fun c _ =>
            ((measurable_pi_apply c).comp hA).mul ((measurable_pi_apply c).comp measurable_fst))
      have hQ : Measurable (fun p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ) =>
          chainQuadVarSum s a x₀ m p.2 + ∑ c, (a m (shiftedGueChainState s a x₀ m p.2) c) ^ 2) :=
        ((measurable_chainQuadVarSum s ha x₀ m).comp measurable_snd).add
          (Finset.measurable_sum Finset.univ fun c _ => ((measurable_pi_apply c).comp hA).pow_const 2)
      exact hM.neg.sub (measurable_const.mul hQ)
    have hRHS : (∫⁻ W, F (shiftedGueChainState s a x₀ (m + 1) W) *
          ENNReal.ofReal (Real.exp (-chainMartingaleSum s a x₀ (m + 1) W -
            (1 / 2 : ℝ) * chainQuadVarSum s a x₀ (m + 1) W)) ∂γPi (m + 1)) =
        ∫⁻ W', ∫⁻ w, gR (w, W') ∂γ ∂γPi m := by
      have hEq : (fun W => F (shiftedGueChainState s a x₀ (m + 1) W) *
          ENNReal.ofReal (Real.exp (-chainMartingaleSum s a x₀ (m + 1) W -
            (1 / 2 : ℝ) * chainQuadVarSum s a x₀ (m + 1) W))) = fun W => gR (e W) := by
        funext W
        have h1 : e.symm (e W) = W := e.symm_apply_apply W
        dsimp only [gR, shiftedGueChainState, chainMartingaleSum, chainQuadVarSum]
        conv_lhs => rw [← h1]
        rw [hInit (e W), hLast (e W)]
      rw [hEq, hMP.lintegral_comp_emb e.measurableEmbedding gR, lintegral_prod_symm gR hgRMeas.aemeasurable]
    rw [hRHS]
    refine lintegral_congr fun W' => ?_
    let y := shiftedGueChainState s a x₀ m W'
    have hFwMeas : Measurable (fun w => F (gueChainStep s y w)) :=
      hF.comp (measurable_gueChainStep_apply s measurable_const measurable_id)
    dsimp only [F_m]
    have hIntM : Measurable (fun w : HermitianCoordinate n → ℝ =>
        F (gueChainStep s y (w + a m y)) *
          ENNReal.ofReal (Real.exp (-(∑ c, a m y c * w c) - (1 / 2 : ℝ) * ∑ c, (a m y c) ^ 2))) :=
      (hFwMeas.comp (measurable_id.add measurable_const)).mul
        ((Real.continuous_exp.comp
          ((continuous_finsetSum Finset.univ fun c _ => continuous_const.mul (continuous_apply c)).neg.sub
            continuous_const)).measurable.ennreal_ofReal)
    rw [standardGaussianVector_cameronMartin (a m y) hFwMeas, ← lintegral_mul_const _ hIntM]
    refine lintegral_congr fun w => ?_
    dsimp only [gR, y]
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 3; ring

/-- Standard 1D Gaussian first and second moments on `gaussianReal 0 1`. -/
private theorem gaussianReal_zero_one_moments :
    Integrable (fun t : ℝ => t) (gaussianReal 0 1) ∧
    Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) ∧
    (∫ t : ℝ, t ∂gaussianReal 0 1) = 0 ∧
    (∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1) = 1 := by
  have hMean : (∫ t : ℝ, t ∂gaussianReal 0 1) = 0 := integral_id_gaussianReal
  have hVar : variance id (gaussianReal 0 1) = 1 := by
    simpa using variance_id_gaussianReal (μ := 0) (v := 1)
  have hMem : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hInt1 : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := hMem.integrable one_le_two
  have hInt2 : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := hMem.integrable_sq
  have hSq : (∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1) = 1 := by
    rw [variance_eq_integral hMem.aemeasurable] at hVar
    simpa [hMean] using hVar
  exact ⟨hInt1, hInt2, hMean, hSq⟩

/-- First and second moments of linear functionals on `standardGaussianVectorMeasure ι`. -/
private theorem standardGaussianVector_linear_moments {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) :
    Integrable (fun w : ι → ℝ => ∑ c : ι, u c * w c) (standardGaussianVectorMeasure ι) ∧
    Integrable (fun w : ι → ℝ => (∑ c : ι, u c * w c) ^ 2) (standardGaussianVectorMeasure ι) ∧
    (∫ w : ι → ℝ, (∑ c : ι, u c * w c) ∂standardGaussianVectorMeasure ι) = 0 ∧
    (∫ w : ι → ℝ, (∑ c : ι, u c * w c) ^ 2 ∂standardGaussianVectorMeasure ι) = ∑ c : ι, (u c) ^ 2 := by
  let γ := standardGaussianVectorMeasure ι
  obtain ⟨hInt1, hInt2, hMean1, hSq1⟩ := gaussianReal_zero_one_moments
  have hCoordInt1 (c : ι) : Integrable (fun w : ι → ℝ => w c) γ :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) c).integrable_comp_of_integrable hInt1
  have hCoordInt2 (c : ι) : Integrable (fun w : ι → ℝ => (w c) ^ 2) γ :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) c).integrable_comp_of_integrable hInt2
  have hCoordMean (c : ι) : (∫ w : ι → ℝ, w c ∂γ) = 0 := by
    have hMap : γ.map (fun w : ι → ℝ => w c) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) c).map_eq
    have hI := integral_map (μ := γ) (φ := fun w : ι → ℝ => w c) (f := fun t : ℝ => t)
      (measurable_pi_apply c).aemeasurable measurable_id.aestronglyMeasurable
    rw [hMap, hMean1] at hI
    exact hI.symm
  have hCoordSq (c : ι) : (∫ w : ι → ℝ, (w c) ^ 2 ∂γ) = 1 := by
    have hMap : γ.map (fun w : ι → ℝ => w c) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) c).map_eq
    have hI := integral_map (μ := γ) (φ := fun w : ι → ℝ => w c) (f := fun t : ℝ => t ^ 2)
      (measurable_pi_apply c).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
    rw [hMap, hSq1] at hI
    exact hI.symm
  have hProdInt (c₁ c₂ : ι) : Integrable (fun w : ι → ℝ => w c₁ * w c₂) γ := by
    refine (((hCoordInt2 c₁).add (hCoordInt2 c₂)).div_const 2).mono'
      (((continuous_apply c₁).mul (continuous_apply c₂)).aestronglyMeasurable)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_le]
        dsimp only [Pi.add_apply]
        have h1 := sq_nonneg (w c₁ - w c₂)
        have h2 := sq_nonneg (w c₁ + w c₂)
        constructor <;> nlinarith)
  have hCrossZero (c₁ c₂ : ι) (hne : c₁ ≠ c₂) : (∫ w : ι → ℝ, w c₁ * w c₂ ∂γ) = 0 := by
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = c₁)
    let e1 : ({j : ι // j = c₁} → ℝ) ≃ᵐ ℝ :=
      { toFun := fun v => v ⟨c₁, rfl⟩
        invFun := fun t _ => t
        left_inv := fun v => by funext ⟨j, hj⟩; subst hj; rfl
        right_inv := fun _ => rfl
        measurable_toFun := measurable_pi_apply _
        measurable_invFun := Measurable.of_eval fun _ => measurable_id }
    let eFull := e.trans (e1.prodCongr (MeasurableEquiv.refl _))
    let γRest : Measure ({j : ι // ¬ j = c₁} → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    have hMP : MeasurePreserving eFull γ ((gaussianReal 0 1).prod γRest) := by
      have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 1) (fun j => j = c₁)
      have h2 : MeasurePreserving e1
          (@Measure.pi {j : ι // j = c₁} (fun _ => ℝ) (Subtype.fintype fun j => j = c₁) _ (fun _ => gaussianReal 0 1))
          (gaussianReal 0 1) := by
        letI : Fintype {j : ι // j = c₁} := Subtype.fintype (fun j => j = c₁)
        exact measurePreserving_eval (fun _ : {j : ι // j = c₁} => gaussianReal 0 1) ⟨c₁, rfl⟩
      exact (h2.prod (MeasurePreserving.id γRest)).comp h1
    let g (p : ℝ × ({j : ι // ¬ j = c₁} → ℝ)) : ℝ := p.1 * p.2 ⟨c₂, hne.symm⟩
    have hEq : (fun w : ι → ℝ => w c₁ * w c₂) = fun w => g (eFull w) := by
      funext w; rfl
    have hIntG : Integrable g ((gaussianReal 0 1).prod γRest) := by
      have h1 := hProdInt c₁ c₂
      rw [hEq] at h1
      exact (hMP.integrable_comp_emb eFull.measurableEmbedding).mp h1
    rw [hEq, hMP.integral_comp eFull.measurableEmbedding g, integral_prod_symm g hIntG]
    simp only [g, integral_mul_const, hMean1, zero_mul, integral_zero]
  have hLinInt : Integrable (fun w : ι → ℝ => ∑ c : ι, u c * w c) γ :=
    integrable_finsetSum Finset.univ fun c _ => (hCoordInt1 c).const_mul (u c)
  have hSqExpand (w : ι → ℝ) :
      (∑ c : ι, u c * w c) ^ 2 = ∑ c₁ : ι, ∑ c₂ : ι, (u c₁ * u c₂) * (w c₁ * w c₂) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => by ring
  have hSqInt : Integrable (fun w : ι → ℝ => (∑ c : ι, u c * w c) ^ 2) γ := by
    simp_rw [hSqExpand]
    exact integrable_finsetSum Finset.univ fun c₁ _ =>
      integrable_finsetSum Finset.univ fun c₂ _ => (hProdInt c₁ c₂).const_mul (u c₁ * u c₂)
  refine ⟨hLinInt, hSqInt, ?_, ?_⟩
  · rw [integral_finsetSum Finset.univ fun c _ => (hCoordInt1 c).const_mul (u c)]
    simp [integral_const_mul, hCoordMean]
  · simp_rw [hSqExpand]
    rw [integral_finsetSum Finset.univ fun c₁ _ =>
      integrable_finsetSum Finset.univ fun c₂ _ => (hProdInt c₁ c₂).const_mul (u c₁ * u c₂)]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [integral_finsetSum Finset.univ fun c₂ _ => (hProdInt c₁ c₂).const_mul (u c₁ * u c₂),
      Finset.sum_eq_single c₁]
    · rw [integral_const_mul]
      have hEqSq : (fun w : ι → ℝ => w c₁ * w c₁) = fun w => (w c₁) ^ 2 := funext fun w => (sq _).symm
      rw [hEqSq, hCoordSq c₁]; ring
    · intro c₂ _ hne
      rw [integral_const_mul, hCrossZero c₁ c₂ hne.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ c₁) h

set_option maxHeartbeats 1500000 in
/-- **Martingale `L²` Orthogonality Bound** for `chainMartingaleSum`:
if `∑ c, (a j y c)² ≤ C_Q` uniformly, then `E[(M_m)²] ≤ m * C_Q`. -/
theorem chainMartingaleSum_sq_integral_le {n : ℕ} (s : ℝ)
    {a : ℕ → (Fin n → ℝ) → (HermitianCoordinate n → ℝ)} (ha : ∀ j, Measurable (a j))
    {C_Q : ℝ} (hCQ : 0 ≤ C_Q) (hABnd : ∀ j y, (∑ c : HermitianCoordinate n, (a j y c) ^ 2) ≤ C_Q)
    (x₀ : Fin n → ℝ) :
    ∀ m : ℕ,
      let γ := standardGaussianVectorMeasure (HermitianCoordinate n)
      Integrable (fun W => (chainMartingaleSum s a x₀ m W) ^ 2) (Measure.pi fun _ : Fin m => γ) ∧
      (∫ W, (chainMartingaleSum s a x₀ m W) ^ 2 ∂Measure.pi fun _ : Fin m => γ) ≤ (m : ℝ) * C_Q
  | 0 => by
    intro γ
    simp [chainMartingaleSum]
  | m + 1 => by
    intro γ
    let γPi (r : ℕ) : Measure (Fin r → HermitianCoordinate n → ℝ) := Measure.pi fun _ : Fin r => γ
    obtain ⟨hIntPrev, hBoundPrev⟩ := chainMartingaleSum_sq_integral_le s ha hCQ hABnd x₀ m
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (m + 1) => HermitianCoordinate n → ℝ) (Fin.last m)
    have hMP : MeasurePreserving e (γPi (m + 1)) (γ.prod (γPi m)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => γ) (Fin.last m)
    have hInit (p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ)) :
        Fin.init (e.symm p) = p.2 := by
      have h := congrArg Prod.snd (e.apply_symm_apply p)
      funext j
      simpa [e, Fin.init, Fin.succAbove_last] using congrFun h j
    have hLast (p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ)) :
        e.symm p (Fin.last m) = p.1 := by
      simpa [e] using congrArg Prod.fst (e.apply_symm_apply p)
    let M_p (p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ)) : ℝ :=
      chainMartingaleSum s a x₀ m p.2
    let ξ (p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ)) : ℝ :=
      ∑ c : HermitianCoordinate n, a m (shiftedGueChainState s a x₀ m p.2) c * p.1 c
    have hMeasM : Measurable M_p := (measurable_chainMartingaleSum s ha x₀ m).comp measurable_snd
    have hMeasXi : Measurable ξ :=
      Finset.measurable_sum Finset.univ fun c _ =>
        ((measurable_pi_apply c).comp
          ((ha m).comp ((measurable_shiftedGueChainState s ha x₀ m).comp measurable_snd))).mul
          ((measurable_pi_apply c).comp measurable_fst)
    have hIntM2 : Integrable (fun p => (M_p p) ^ 2) (γ.prod (γPi m)) :=
      hIntPrev.comp_snd γ
    have hIntXi2 : Integrable (fun p => (ξ p) ^ 2) (γ.prod (γPi m)) := by
      have hCoordSqInt (c : HermitianCoordinate n) :
          Integrable (fun w : HermitianCoordinate n → ℝ => (w c) ^ 2) γ :=
        (measurePreserving_eval (fun _ : HermitianCoordinate n => gaussianReal 0 1) c).integrable_comp_of_integrable
          gaussianReal_zero_one_moments.2.1
      have hDom : Integrable (fun p : (HermitianCoordinate n → ℝ) × (Fin m → HermitianCoordinate n → ℝ) =>
          C_Q * ∑ c : HermitianCoordinate n, (p.1 c) ^ 2) (γ.prod (γPi m)) :=
        ((integrable_finsetSum Finset.univ fun c _ => hCoordSqInt c).const_mul C_Q).comp_fst (γPi m)
      refine hDom.mono' (hMeasXi.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun c => a m (shiftedGueChainState s a x₀ m p.2) c) (fun c => p.1 c)
      exact hCS.trans (mul_le_mul_of_nonneg_right (hABnd m _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hIntCross : Integrable (fun p => 2 * M_p p * ξ p) (γ.prod (γPi m)) :=
      (hIntM2.add hIntXi2).mono' ((measurable_const.mul hMeasM).mul hMeasXi).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_le]
          dsimp only [Pi.add_apply]
          have h1 := sq_nonneg (M_p p - ξ p)
          have h2 := sq_nonneg (M_p p + ξ p)
          constructor <;> nlinarith)
    have hIntSum : Integrable (fun p => (M_p p + ξ p) ^ 2) (γ.prod (γPi m)) := by
      have hEq : (fun p => (M_p p + ξ p) ^ 2) = fun p => (M_p p) ^ 2 + 2 * M_p p * ξ p + (ξ p) ^ 2 :=
        funext fun p => by ring
      rw [hEq]; exact (hIntM2.add hIntCross).add hIntXi2
    have hComp : (fun W => (chainMartingaleSum s a x₀ (m + 1) W) ^ 2) =
        fun W => (M_p (e W) + ξ (e W)) ^ 2 := by
      funext W
      have h1 : e.symm (e W) = W := e.symm_apply_apply W
      dsimp only [M_p, ξ, chainMartingaleSum]
      conv_lhs => rw [← h1]
      rw [hInit (e W), hLast (e W)]
    refine ⟨?_, ?_⟩
    · rw [hComp]; exact (hMP.integrable_comp_emb e.measurableEmbedding).mpr hIntSum
    · rw [hComp, hMP.integral_comp e.measurableEmbedding (fun p => (M_p p + ξ p) ^ 2),
        integral_prod_symm _ hIntSum]
      have hSlice (W' : Fin m → HermitianCoordinate n → ℝ) :
          (∫ w, (M_p (w, W') + ξ (w, W')) ^ 2 ∂γ) =
            (chainMartingaleSum s a x₀ m W') ^ 2 +
              ∑ c : HermitianCoordinate n, (a m (shiftedGueChainState s a x₀ m W') c) ^ 2 := by
        obtain ⟨hLInt, hSInt, hL0, hSEq⟩ :=
          standardGaussianVector_linear_moments (a m (shiftedGueChainState s a x₀ m W'))
        let f1 (w : HermitianCoordinate n → ℝ) : ℝ := (chainMartingaleSum s a x₀ m W') ^ 2
        let f2 (w : HermitianCoordinate n → ℝ) : ℝ :=
          (2 * chainMartingaleSum s a x₀ m W') *
            (∑ c, a m (shiftedGueChainState s a x₀ m W') c * w c)
        let f3 (w : HermitianCoordinate n → ℝ) : ℝ :=
          (∑ c, a m (shiftedGueChainState s a x₀ m W') c * w c) ^ 2
        have hEqW : (fun w => (M_p (w, W') + ξ (w, W')) ^ 2) = fun w => (f1 w + f2 w) + f3 w :=
          funext fun w => by dsimp only [M_p, ξ, f1, f2, f3]; ring
        have hf1 : Integrable f1 γ := integrable_const _
        have hf2 : Integrable f2 γ := hLInt.const_mul _
        rw [hEqW, integral_add (f := fun w => f1 w + f2 w) (g := f3) (hf1.add hf2) hSInt,
          integral_add (f := f1) (g := f2) hf1 hf2]
        dsimp only [f1, f2, f3]
        rw [integral_const, measureReal_univ_eq_one, one_smul, integral_const_mul, hL0, mul_zero, add_zero, hSEq]
      simp_rw [hSlice]
      have hIntQ : Integrable (fun W' => ∑ c : HermitianCoordinate n,
          (a m (shiftedGueChainState s a x₀ m W') c) ^ 2) (γPi m) :=
        (integrable_const C_Q).mono'
          (Finset.measurable_sum Finset.univ fun c _ =>
            ((measurable_pi_apply c).comp ((ha m).comp (measurable_shiftedGueChainState s ha x₀ m))).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun W' => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            exact hABnd m _)
      rw [integral_add hIntPrev hIntQ]
      have hQLe : (∫ W', ∑ c : HermitianCoordinate n,
          (a m (shiftedGueChainState s a x₀ m W') c) ^ 2 ∂γPi m) ≤ C_Q := by
        calc _ ≤ ∫ _ : Fin m → HermitianCoordinate n → ℝ, C_Q ∂γPi m :=
              integral_mono hIntQ (integrable_const C_Q) fun W' => hABnd m _
          _ = C_Q := by simp
      push_cast; linarith

/-! ### Part 3: Discrete Gronwall, Action Discretization, and `dysonMotion_ldp_lower` -/

set_option maxHeartbeats 8000000 in
/-- **Unconditional Matytsin Hydrodynamic LDP Lower Bound (`dysonMotion_ldp_lower`)**:
for any smooth compactly supported hydrodynamic flow `flow : SmoothHydroFlow M R₀`, any
terminal Lévy tolerance `η > 0`, and any action slack `ε > 0`, letting
`δ₀ := (η / 4)² / (4 * (M + R₀ + 1))` (depending ONLY on `(η, M, R₀)` and NOT on `flow`!),
for all sufficiently large `k` with `n = M * k` and ANY initial chamber point `x₀` whose
scaled profile `x₀ / √k` lies in `[-(R₀ + 1), R₀ + 1]` and is `δ₀`-close in `TallTailApprox`
to `flow.ρ 0`,
`dysonMotionMeasure 1 x₀ {y | TallTailApprox η (emp (y / √k)) (tail (flow.ρ 1))} ≥ (1/2) exp(-k² (dysonFlowAction flow + ε))`. -/
theorem dysonMotion_ldp_lower {M R₀ : ℝ} (flow : SmoothHydroFlow M R₀)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    let δ₀ : ℝ := (η / 4) ^ 2 / (4 * (M + R₀ + 1))
    ∃ K : ℕ, ∀ k ≥ K, 0 < k → ∀ n : ℕ, (n : ℝ) = M * (k : ℝ) →
      ∀ x₀ : closedChamber n,
        (∀ i : Fin n, |x₀.val i / Real.sqrt (k : ℝ)| ≤ R₀ + 1) →
        TallTailApprox δ₀
          (tallEmpiricalTail k (fun i => x₀.val i / Real.sqrt (k : ℝ)))
          (fun z => ∫ t in Ici z, flow.ρ 0 t) →
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-((k : ℝ) ^ 2) * (dysonFlowAction flow + ε))) ≤
          dysonMotionMeasure 1 x₀
            {y : Fin n → ℝ | TallTailApprox η
              (tallEmpiricalTail k (fun i => y i / Real.sqrt (k : ℝ)))
              (fun z => ∫ t in Ici z, flow.ρ 1 t)} := by
  intro δ₀
  have hM : 0 < M := flow.hM
  have hR₀0 : 0 ≤ R₀ := le_trans zero_le_one flow.hR₀
  have hδ₀Pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  obtain ⟨L₀, L₁, dt₀, dt₁, C_flow, C_step, hL₀, hL₁, hdt₁Pos, hdt₁Le, hdt₀1, hdt₀L₁,
    hCflow, hCstep0, hvBnd, hvDiff, hvTimeLip, hOneStep⟩ := gue_oneStep_l1_concentration flow
  -- Time-Lipschitz constant for the action integrand `F(t) = ∫ x, v(t, x)² * ρ(t, x)`
  let F_act (t : ℝ) : ℝ := ∫ x : ℝ, (dysonFlowDrift flow t x) ^ 2 * flow.ρ t x
  let C_time : ℝ := (2 * L₀ * M + 2 * R₀ * L₀ ^ 2) * C_flow
  have hCtime0 : 0 ≤ C_time := by dsimp only [C_time]; positivity
  have hF_act_lip (t₁ : ℝ) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
      |F_act t₁ - F_act t₂| ≤ C_time * |t₁ - t₂| := by
    have hContV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (dysonFlowDrift flow t) :=
      (hvDiff t ht).continuous
    have hContρ (t : ℝ) : Continuous (flow.ρ t) :=
      (flow.hρ_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous
    have hIntF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        Integrable (fun x : ℝ => (dysonFlowDrift flow t x) ^ 2 * flow.ρ t x) volume :=
      integrable_of_continuous_supp hR₀0 (((hContV t ht).pow 2).mul (hContρ t))
        (fun x hx => by rw [flow.hρ_supp t x hx, mul_zero])
    have hIntρ1 : Integrable (flow.ρ t₁) volume :=
      integrable_of_continuous_supp hR₀0 (hContρ t₁) (flow.hρ_supp t₁)
    have hEqDiff : F_act t₁ - F_act t₂ =
        ∫ x : ℝ, ((dysonFlowDrift flow t₁ x) ^ 2 * flow.ρ t₁ x -
          (dysonFlowDrift flow t₂ x) ^ 2 * flow.ρ t₂ x) :=
      (integral_sub (hIntF t₁ ht₁) (hIntF t₂ ht₂)).symm
    rw [hEqDiff]
    have hPt (x : ℝ) :
        |(dysonFlowDrift flow t₁ x) ^ 2 * flow.ρ t₁ x - (dysonFlowDrift flow t₂ x) ^ 2 * flow.ρ t₂ x| ≤
          (2 * L₀ * C_flow * |t₁ - t₂|) * flow.ρ t₁ x +
            (Icc (-R₀) R₀).indicator (fun _ => L₀ ^ 2 * C_flow * |t₁ - t₂|) x := by
      by_cases hx : x ∈ Icc (-R₀) R₀
      · rw [Set.indicator_of_mem hx]
        have hEq : (dysonFlowDrift flow t₁ x) ^ 2 * flow.ρ t₁ x - (dysonFlowDrift flow t₂ x) ^ 2 * flow.ρ t₂ x =
            (dysonFlowDrift flow t₁ x + dysonFlowDrift flow t₂ x) *
              (dysonFlowDrift flow t₁ x - dysonFlowDrift flow t₂ x) * flow.ρ t₁ x +
            (dysonFlowDrift flow t₂ x) ^ 2 * (flow.ρ t₁ x - flow.ρ t₂ x) := by ring
        rw [hEq]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_nonneg (flow.hρ_nonneg t₁ x)]
          have hSumV : |dysonFlowDrift flow t₁ x + dysonFlowDrift flow t₂ x| ≤ 2 * L₀ :=
            (abs_add_le _ _).trans (by linarith [(hvBnd t₁ ht₁ x).1, (hvBnd t₂ ht₂ x).1])
          have hDiffV := (hvTimeLip t₁ ht₁ t₂ ht₂ x).1
          have hProd : |dysonFlowDrift flow t₁ x + dysonFlowDrift flow t₂ x| *
              |dysonFlowDrift flow t₁ x - dysonFlowDrift flow t₂ x| ≤ 2 * L₀ * (C_flow * |t₁ - t₂|) :=
            mul_le_mul hSumV hDiffV (abs_nonneg _) (by positivity)
          exact (mul_le_mul_of_nonneg_right hProd (flow.hρ_nonneg t₁ x)).trans_eq (by ring)
        · rw [abs_mul, abs_pow]
          have hV2 : |dysonFlowDrift flow t₂ x| ^ 2 ≤ L₀ ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hvBnd t₂ ht₂ x).1 2
          exact (mul_le_mul hV2 (hvTimeLip t₁ ht₁ t₂ ht₂ x).2 (abs_nonneg _) (sq_nonneg L₀)).trans_eq (by ring)
      · have hGt : R₀ < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rw [lt_abs]; rcases hx with h | h
          · exact Or.inr (by linarith)
          · exact Or.inl h
        rw [flow.hρ_supp t₁ x hGt, flow.hρ_supp t₂ x hGt, Set.indicator_of_notMem hx]
        simp
    have hDomInt : Integrable (fun x : ℝ => (2 * L₀ * C_flow * |t₁ - t₂|) * flow.ρ t₁ x +
        (Icc (-R₀) R₀).indicator (fun _ => L₀ ^ 2 * C_flow * |t₁ - t₂|) x) volume :=
      (hIntρ1.const_mul _).add ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
    have hIntAbs : Integrable (fun x : ℝ =>
        |(dysonFlowDrift flow t₁ x) ^ 2 * flow.ρ t₁ x -
          (dysonFlowDrift flow t₂ x) ^ 2 * flow.ρ t₂ x|) volume :=
      ((hIntF t₁ ht₁).sub (hIntF t₂ ht₂)).abs
    calc |∫ x : ℝ, ((dysonFlowDrift flow t₁ x) ^ 2 * flow.ρ t₁ x -
            (dysonFlowDrift flow t₂ x) ^ 2 * flow.ρ t₂ x)|
        ≤ ∫ x : ℝ, |(dysonFlowDrift flow t₁ x) ^ 2 * flow.ρ t₁ x -
            (dysonFlowDrift flow t₂ x) ^ 2 * flow.ρ t₂ x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, ((2 * L₀ * C_flow * |t₁ - t₂|) * flow.ρ t₁ x +
            (Icc (-R₀) R₀).indicator (fun _ => L₀ ^ 2 * C_flow * |t₁ - t₂|) x) :=
          integral_mono hIntAbs hDomInt hPt
      _ = (2 * L₀ * C_flow * |t₁ - t₂|) * (∫ x : ℝ, flow.ρ t₁ x) +
            (2 * R₀) * (L₀ ^ 2 * C_flow * |t₁ - t₂|) := by
          rw [integral_add (hIntρ1.const_mul _)
            ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc),
            integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const,
            smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : -R₀ ≤ R₀)]
          ring
      _ = C_time * |t₁ - t₂| := by
          rw [flow.hρ_mass t₁ ht₁]; dsimp only [C_time]; ring
  -- Choose the number of time steps `N ≥ 1` (depends ONLY on `flow, η, ε`!)
  let C_gron : ℝ := Real.exp L₁ * C_step
  let C_act : ℝ := L₀ * L₁ * C_gron + (1 / 2 : ℝ) * C_time
  have hCgron0 : 0 ≤ C_gron := by dsimp only [C_gron]; positivity
  have hCact0 : 0 ≤ C_act := by dsimp only [C_act]; positivity
  let N : ℕ := max 1 (max (Nat.ceil (1 / dt₁) + 1)
    (max (Nat.ceil (C_gron / (η / 4) ^ 2) + 1) (Nat.ceil (2 * C_act / ε) + 1)))
  have hNPos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNPos
  let dt : ℝ := 1 / (N : ℝ)
  have hdtPos : 0 < dt := one_div_pos.mpr hNR
  have hdtLe₁ : dt ≤ dt₁ := by
    have h1 : (Nat.ceil (1 / dt₁) : ℝ) ≤ (N : ℝ) := by
      have hNat : Nat.ceil (1 / dt₁) ≤ N :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact_mod_cast hNat
    have h2 : 1 / dt₁ ≤ (N : ℝ) := (Nat.le_ceil _).trans h1
    dsimp only [dt]
    exact (div_le_iff₀ hNR).mpr (by rw [mul_comm]; exact (div_le_iff₀ hdt₁Pos).mp h2)
  have hdtL₁ : dt * L₁ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (hdtLe₁.trans hdt₁Le) hL₁).trans hdt₀L₁
  have hGronSmall : C_gron * dt ≤ (η / 4) ^ 2 := by
    have hNat : Nat.ceil (C_gron / (η / 4) ^ 2) ≤ N :=
      le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h1 : C_gron / (η / 4) ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNat)
    have h2 := (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < η / 4))).mp h1
    dsimp only [dt]; rw [mul_one_div, div_le_iff₀ hNR]; linarith
  have hActSmall : C_act * dt ≤ ε / 2 := by
    have hNat : Nat.ceil (2 * C_act / ε) ≤ N :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h1 : 2 * C_act / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNat)
    have h2 := (div_le_iff₀ hε).mp h1
    dsimp only [dt]; rw [mul_one_div, div_le_iff₀ hNR]; linarith
  -- Obtain `K₁` from one-step concentration at `dt = 1 / N`, `p_fail = 1 / (8 * N)`
  obtain ⟨K₁, hK₁⟩ := hOneStep dt hdtPos hdtLe₁ (1 / (8 * (N : ℝ))) (by positivity)
  let K_rs : ℕ := Nat.ceil (8 * R₀ * L₀ * L₁ / ε) + 1
  let K_eta : ℕ := Nat.ceil (4 / η) + 1
  let K_del : ℕ := Nat.ceil (1 / δ₀) + 1
  let K_mart : ℕ := Nat.ceil (8 * Real.sqrt M * L₀ / ε) + 1
  refine ⟨max (max K₁ K_rs) (max K_eta (max K_del K_mart)), ?_⟩
  intro k hk hkPos n hnM x₀ hx₀Bnd hx₀Tail
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkPos
  have hMassEq : (n : ℝ) / (k : ℝ) = M := by rw [hnM, mul_div_cancel_right₀ M hkR.ne']
  have hkK₁ : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hInvK_rs : 2 * R₀ * L₀ * L₁ / (k : ℝ) ≤ ε / 4 := by
    have hNat : Nat.ceil (8 * R₀ * L₀ * L₁ / ε) ≤ k :=
      le_trans (Nat.le_succ _) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk)
    have h1 := (div_le_iff₀ hε).mp ((Nat.le_ceil _).trans (by exact_mod_cast hNat : _ ≤ (k : ℝ)))
    rw [div_le_iff₀ hkR]; linarith
  have hInvK_eta : 1 / (k : ℝ) ≤ η / 4 := by
    have hNat : Nat.ceil (4 / η) ≤ k :=
      le_trans (Nat.le_succ _) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
    have h1 := (div_le_iff₀ hη).mp ((Nat.le_ceil _).trans (by exact_mod_cast hNat : _ ≤ (k : ℝ)))
    rw [div_le_iff₀ hkR]; linarith
  have hInvK_del : 1 / (k : ℝ) ≤ δ₀ := by
    have hNat : Nat.ceil (1 / δ₀) ≤ k :=
      le_trans (Nat.le_succ _) (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hk)
    have h1 := (div_le_iff₀ hδ₀Pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast hNat : _ ≤ (k : ℝ)))
    rw [div_le_iff₀ hkR]; linarith
  have hMartRatio : 16 * M * L₀ ^ 2 / (ε ^ 2 * (k : ℝ) ^ 2) ≤ 1 / 4 := by
    have hNat : Nat.ceil (8 * Real.sqrt M * L₀ / ε) ≤ k :=
      le_trans (Nat.le_succ _) (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hk)
    have h1 : 8 * Real.sqrt M * L₀ / ε ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNat)
    have h2 : 8 * Real.sqrt M * L₀ ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp h1
    have h3 : (8 * Real.sqrt M * L₀) ^ 2 ≤ ((k : ℝ) * ε) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hM.le, mul_pow] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Step 3A: Exact quantile start `q_0` → `TallTailApprox (η / 2)` at `t = 1`
  let q (j : ℕ) : Fin n → ℝ := densityQuantile (flow.ρ ((j : ℝ) * dt)) k (n := n)
  have hContρ (t : ℝ) : Continuous (flow.ρ t) :=
    (flow.hρ_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hqProps (j : ℕ) (hj : j ≤ N) :=
    densityQuantile_props hR₀0 hkPos (hContρ ((j : ℝ) * dt))
      (flow.hρ_nonneg ((j : ℝ) * dt)) (flow.hρ_supp ((j : ℝ) * dt))
      (by
        rw [flow.hρ_mass ((j : ℝ) * dt) ⟨by positivity, by
          dsimp only [dt]; rw [mul_one_div, div_le_one hNR]; exact_mod_cast hj⟩, hMassEq])
  let q₀_ch : closedChamber n := ⟨q 0, (hqProps 0 (Nat.zero_le N)).1⟩
  let s : ℝ := Real.sqrt (dt / (k : ℝ))
  let aSch (j : ℕ) (y : Fin n → ℝ) : HermitianCoordinate n → ℝ :=
    if j < N then
      (Real.sqrt dt * Real.sqrt (k : ℝ)) •
        diagonalHermitianCoordinates (fun i => dysonFlowDrift flow ((j : ℝ) * dt) (y i))
    else 0
  have haSchMeas (j : ℕ) : Measurable (aSch j) := by
    dsimp only [aSch]
    split_ifs with hj
    · have hj01 : (j : ℝ) * dt ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
        dsimp only [dt]; rw [mul_one_div, div_le_one hNR]; exact_mod_cast hj.le⟩
      have hContV : Continuous (dysonFlowDrift flow ((j : ℝ) * dt)) := (hvDiff _ hj01).continuous
      have hDiag : Continuous (fun y : Fin n → ℝ =>
          diagonalHermitianCoordinates (fun i => dysonFlowDrift flow ((j : ℝ) * dt) (y i))) := by
        refine continuous_pi fun c => ?_
        cases c with
        | inl i => exact hContV.comp (continuous_apply i)
        | inr _ => exact continuous_const
      exact (hDiag.const_smul (Real.sqrt dt * Real.sqrt (k : ℝ))).measurable
    · exact measurable_const
  let γ := standardGaussianVectorMeasure (HermitianCoordinate n)
  let γPiN : Measure (Fin N → HermitianCoordinate n → ℝ) := Measure.pi fun _ : Fin N => γ
  -- Quadratic variation uniform bound `∑ c, (aSch j y c)² ≤ dt * k² * M * L₀²`
  let C_Q : ℝ := dt * (k : ℝ) ^ 2 * M * L₀ ^ 2
  have hCQ0 : 0 ≤ C_Q := by dsimp only [C_Q]; positivity
  have haSchBnd (j : ℕ) (y : Fin n → ℝ) :
      (∑ c : HermitianCoordinate n, (aSch j y c) ^ 2) ≤ C_Q := by
    dsimp only [aSch]
    split_ifs with hj
    · have hj01 : (j : ℝ) * dt ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
        dsimp only [dt]; rw [mul_one_div, div_le_one hNR]; exact_mod_cast hj.le⟩
      have hSumEq : (∑ c : HermitianCoordinate n,
          ((Real.sqrt dt * Real.sqrt (k : ℝ)) •
            diagonalHermitianCoordinates (fun i => dysonFlowDrift flow ((j : ℝ) * dt) (y i))) c ^ 2) =
          dt * (k : ℝ) * ∑ i : Fin n, (dysonFlowDrift flow ((j : ℝ) * dt) (y i)) ^ 2 := by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
          diagonalHermitianCoordinates_sum_sq, Real.sq_sqrt hdtPos.le, Real.sq_sqrt hkR.le]
      rw [hSumEq]
      have hSumLe : (∑ i : Fin n, (dysonFlowDrift flow ((j : ℝ) * dt) (y i)) ^ 2) ≤ (n : ℝ) * L₀ ^ 2 := by
        calc _ ≤ ∑ _ : Fin n, L₀ ^ 2 := Finset.sum_le_sum fun i _ =>
                by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hvBnd _ hj01 (y i)).1 2
          _ = (n : ℝ) * L₀ ^ 2 := by simp
      calc dt * (k : ℝ) * _ ≤ dt * (k : ℝ) * ((n : ℝ) * L₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hSumLe (by positivity)
        _ = C_Q := by rw [hnM]; dsimp only [C_Q]; ring
    · simp [hCQ0]
  -- Prefix helper `W_pref m W : Fin m → ...` for `m ≤ N`
  let W_pref (m : ℕ) (hm : m ≤ N) (W : Fin N → HermitianCoordinate n → ℝ) :
      Fin m → HermitianCoordinate n → ℝ :=
    fun j => W ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  -- Good one-step events `G_m` (for each `m : Fin N`)
  let Z_ref_step (m : Fin N) (w : HermitianCoordinate n → ℝ) : Fin n → ℝ :=
    finiteIncreasingEigenvalues (gueDeformedHermitian
      (fun i => transportMap dt (dysonFlowDrift flow ((m.val : ℝ) * dt)) (q m.val i)) s w)
  let Bad_step (m : Fin N) : Set (Fin N → HermitianCoordinate n → ℝ) :=
    {W | C_step * dt ^ 2 < (1 / (k : ℝ)) * ∑ i : Fin n, |Z_ref_step m (W m) i - q (m.val + 1) i|}
  have hBadStepMeas (m : Fin N) : γPiN (Bad_step m) ≤ ENNReal.ofReal (1 / (8 * (N : ℝ))) := by
    let B1 : Set (HermitianCoordinate n → ℝ) :=
      {w | C_step * dt ^ 2 < (1 / (k : ℝ)) * ∑ i : Fin n, |Z_ref_step m w i - q (m.val + 1) i|}
    have hB1Meas : MeasurableSet B1 := by
      have hZ : Continuous (Z_ref_step m) :=
        continuous_gueChainStep_apply s
          (f := fun _ : HermitianCoordinate n → ℝ =>
            fun i => transportMap dt (dysonFlowDrift flow ((m.val : ℝ) * dt)) (q m.val i))
          (g := id) continuous_const continuous_id
      have hTerm (i : Fin n) : Continuous (fun w => |Z_ref_step m w i - q (m.val + 1) i|) :=
        (((continuous_apply i).comp hZ).sub (continuous_const (y := q (m.val + 1) i))).abs
      have hCont := (continuous_finsetSum Finset.univ fun i _ => hTerm i).const_mul (1 / (k : ℝ))
      exact (isOpen_lt continuous_const hCont).measurableSet
    have hPre : Bad_step m = (fun W : Fin N → HermitianCoordinate n → ℝ => W m) ⁻¹' B1 := rfl
    rw [hPre, ← Measure.map_apply (measurable_pi_apply m) hB1Meas,
      (measurePreserving_eval (fun _ : Fin N => γ) m).map_eq]
    have hmIcc : (m.val : ℝ) * dt ∈ Icc (0 : ℝ) (1 - dt) := by
      refine ⟨by positivity, ?_⟩
      dsimp only [dt]
      have hm1 : ((m.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast m.isLt
      have h1 : ((m.val : ℝ) + 1) / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr hm1
      linarith [show (m.val : ℝ) * (1 / (N : ℝ)) + 1 / (N : ℝ) = ((m.val : ℝ) + 1) / (N : ℝ) by ring]
    have hEqNext : ((m.val + 1 : ℕ) : ℝ) * dt = (m.val : ℝ) * dt + dt := by push_cast; ring
    have h1 := hK₁ k hkK₁ hkPos n hnM ((m.val : ℝ) * dt) hmIcc
    simpa only [B1, Z_ref_step, q, s, hEqNext] using h1
  -- Bad martingale event `Bad_mart` has `γPiN Bad_mart ≤ ofReal (1 / 4)`
  let Bad_mart : Set (Fin N → HermitianCoordinate n → ℝ) :=
    {W | (ε / 4) * (k : ℝ) ^ 2 < |chainMartingaleSum s aSch q₀_ch.val N W|}
  have hBadMartMeas : γPiN Bad_mart ≤ ENNReal.ofReal (1 / 4) := by
    obtain ⟨hIntM2, hBoundM2⟩ := chainMartingaleSum_sq_integral_le s haSchMeas hCQ0 haSchBnd q₀_ch.val N
    have hBoundN : (∫ W, (chainMartingaleSum s aSch q₀_ch.val N W) ^ 2 ∂γPiN) ≤
        (k : ℝ) ^ 2 * M * L₀ ^ 2 := by
      refine hBoundM2.trans_eq ?_
      dsimp only [C_Q, dt]; field_simp [hNR.ne']
    have hTpos : 0 < ((ε / 4) * (k : ℝ) ^ 2) ^ 2 := by positivity
    have hSub : Bad_mart ⊆ {W | ENNReal.ofReal (((ε / 4) * (k : ℝ) ^ 2) ^ 2) ≤
        ENNReal.ofReal ((chainMartingaleSum s aSch q₀_ch.val N W) ^ 2)} := fun W hW => by
      refine ENNReal.ofReal_le_ofReal ?_
      conv_rhs => rw [← sq_abs]
      exact pow_le_pow_left₀ (by positivity) (le_of_lt hW) 2
    have hAEM : AEMeasurable (fun W => ENNReal.ofReal ((chainMartingaleSum s aSch q₀_ch.val N W) ^ 2)) γPiN :=
      ((measurable_chainMartingaleSum s haSchMeas q₀_ch.val N).pow_const 2).ennreal_ofReal.aemeasurable
    have hMark := mul_meas_ge_le_lintegral₀ hAEM (ENNReal.ofReal (((ε / 4) * (k : ℝ) ^ 2) ^ 2))
    have hLInt : (∫⁻ W, ENNReal.ofReal ((chainMartingaleSum s aSch q₀_ch.val N W) ^ 2) ∂γPiN) ≤
        ENNReal.ofReal ((k : ℝ) ^ 2 * M * L₀ ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hIntM2 (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hBoundN
    have hDiv : γPiN {x | ENNReal.ofReal (((ε / 4) * (k : ℝ) ^ 2) ^ 2) ≤
          ENNReal.ofReal ((chainMartingaleSum s aSch q₀_ch.val N x) ^ 2)} ≤
        ENNReal.ofReal ((k : ℝ) ^ 2 * M * L₀ ^ 2) /
          ENNReal.ofReal (((ε / 4) * (k : ℝ) ^ 2) ^ 2) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hTpos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact hMark.trans hLInt)
    refine (measure_mono hSub).trans (hDiv.trans ?_)
    rw [← ENNReal.ofReal_div_of_pos hTpos]
    refine ENNReal.ofReal_le_ofReal ?_
    have hEq : (k : ℝ) ^ 2 * M * L₀ ^ 2 / ((ε / 4) * (k : ℝ) ^ 2) ^ 2 =
        16 * M * L₀ ^ 2 / (ε ^ 2 * (k : ℝ) ^ 2) := by
      field_simp [hε.ne', hkR.ne']; ring
    rw [hEq]; exact hMartRatio
  -- Good event `E_good := (⋃ m, Bad_step m ∪ Bad_mart)ᶜ` has `γPiN E_good ≥ ofReal (1 / 2)`!
  let Bad_all : Set (Fin N → HermitianCoordinate n → ℝ) := (⋃ m : Fin N, Bad_step m) ∪ Bad_mart
  have hBadAllLe : γPiN Bad_all ≤ ENNReal.ofReal (1 / 2) := by
    have hU : γPiN (⋃ m : Fin N, Bad_step m) ≤ ENNReal.ofReal (1 / 8) := by
      calc γPiN (⋃ m : Fin N, Bad_step m)
          ≤ ∑ m : Fin N, γPiN (Bad_step m) := measure_iUnion_fintype_le γPiN Bad_step
        _ ≤ ∑ _ : Fin N, ENNReal.ofReal (1 / (8 * (N : ℝ))) := Finset.sum_le_sum fun m _ => hBadStepMeas m
        _ = (N : ℝ≥0∞) * ENNReal.ofReal (1 / (8 * (N : ℝ))) := by simp
        _ = ENNReal.ofReal ((N : ℝ) * (1 / (8 * (N : ℝ)))) := by
            rw [← ENNReal.ofReal_natCast N, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        _ = ENNReal.ofReal (1 / 8) := by congr 1; field_simp [hNR.ne']
    calc γPiN Bad_all
        ≤ γPiN (⋃ m : Fin N, Bad_step m) + γPiN Bad_mart := measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 4) := add_le_add hU hBadMartMeas
      _ = ENNReal.ofReal (3 / 8) := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 1; norm_num
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal (by norm_num)
  let E_good : Set (Fin N → HermitianCoordinate n → ℝ) := Bad_allᶜ
  have hGoodGe : ENNReal.ofReal (1 / 2) ≤ γPiN E_good := by
    have hProb : γPiN univ = 1 := measure_univ
    have hSub : 1 - γPiN Bad_all ≤ γPiN E_good := by
      have h1 : 1 ≤ γPiN Bad_all + γPiN E_good := by
        rw [← hProb, show (univ : Set _) = Bad_all ∪ E_good by exact (union_compl_self Bad_all).symm]
        exact measure_union_le Bad_all E_good
      exact tsub_le_iff_left.mpr h1
    refine le_trans ?_ hSub
    calc ENNReal.ofReal (1 / 2)
        = ENNReal.ofReal (1 - 1 / 2) := by norm_num
      _ = ENNReal.ofReal 1 - ENNReal.ofReal (1 / 2) := ENNReal.ofReal_sub 1 (by norm_num)
      _ ≤ 1 - γPiN Bad_all := by rw [ENNReal.ofReal_one]; exact tsub_le_tsub_left hBadAllLe 1
  -- On `E_good`, prove discrete Gronwall `e_m ≤ m * dt * exp(m * dt * L₁) * C_step * dt`
  have hGronwall (W : Fin N → HermitianCoordinate n → ℝ) (hW : W ∈ E_good) :
      ∀ (m : ℕ) (hm : m ≤ N),
        (1 / (k : ℝ)) * ∑ i : Fin n,
          |shiftedGueChainState s aSch q₀_ch.val m (W_pref m hm W) i - q m i| ≤
          (m : ℝ) * dt * Real.exp ((m : ℝ) * dt * L₁) * C_step * dt := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [shiftedGueChainState, q₀_ch]
    | succ m ih =>
      intro hm
      have hmLt : m < N := Nat.lt_of_succ_le hm
      let mFin : Fin N := ⟨m, hmLt⟩
      have hInitEq : Fin.init (W_pref (m + 1) hm W) = W_pref m hmLt.le W := rfl
      have hLastEq : W_pref (m + 1) hm W (Fin.last m) = W mFin := rfl
      let y_m := shiftedGueChainState s aSch q₀_ch.val m (W_pref m hmLt.le W)
      -- Rewrite shifted step as `gueDeformedHermitian (transportMap dt v y_m) s (W mFin)`!
      have hStepEq : shiftedGueChainState s aSch q₀_ch.val (m + 1) (W_pref (m + 1) hm W) =
          finiteIncreasingEigenvalues (gueDeformedHermitian
            (fun i => transportMap dt (dysonFlowDrift flow ((m : ℝ) * dt)) (y_m i)) s (W mFin)) := by
        dsimp only [shiftedGueChainState, y_m]
        rw [hInitEq, hLastEq]
        dsimp only [gueChainStep, gueDeformedHermitian, aSch]
        rw [if_pos hmLt]
        congr 2
        rw [smul_add, smul_smul,
          show s * (Real.sqrt dt * Real.sqrt (k : ℝ)) = dt by
            dsimp only [s]
            rw [Real.sqrt_div hdtPos.le, div_mul_eq_mul_div,
              show Real.sqrt dt * (Real.sqrt dt * Real.sqrt (k : ℝ)) =
                (Real.sqrt dt * Real.sqrt dt) * Real.sqrt (k : ℝ) by ring,
              Real.mul_self_sqrt hdtPos.le, mul_div_cancel_right₀ dt (Real.sqrt_pos.mpr hkR).ne'],
          ← add_assoc, add_right_comm,
          diagonalHermitianCoordinates_smul, diagonalHermitianCoordinates_add]
        rfl
      -- Weyl `L¹` contraction against `Z_ref_step mFin (W mFin)`
      have hWeyl : (1 / (k : ℝ)) * ∑ i : Fin n,
          |shiftedGueChainState s aSch q₀_ch.val (m + 1) (W_pref (m + 1) hm W) i -
            Z_ref_step mFin (W mFin) i| ≤
          (1 + dt * L₁) * ((1 / (k : ℝ)) * ∑ i : Fin n, |y_m i - q m i|) := by
        rw [hStepEq]
        have hW1 := l1_weyl_coordinates_diagonal
          (fun i => transportMap dt (dysonFlowDrift flow ((m : ℝ) * dt)) (y_m i))
          (fun i => transportMap dt (dysonFlowDrift flow ((m : ℝ) * dt)) (q m i))
          (s • W mFin)
        have hm01 : (m : ℝ) * dt ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
          dsimp only [dt]; rw [mul_one_div, div_le_one hNR]; exact_mod_cast hmLt.le⟩
        have hTLip (i : Fin n) :
            |transportMap dt (dysonFlowDrift flow ((m : ℝ) * dt)) (y_m i) -
              transportMap dt (dysonFlowDrift flow ((m : ℝ) * dt)) (q m i)| ≤
            (1 + dt * L₁) * |y_m i - q m i| := by
          dsimp only [transportMap]
          have hV := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
            (fun r _ => hvDiff _ hm01 r)
            (fun r _ => by rw [Real.norm_eq_abs]; exact (hvBnd _ hm01 r).2)
            convex_univ (mem_univ (q m i)) (mem_univ (y_m i))
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hV
          have hEq : (y_m i + dt * dysonFlowDrift flow ((m : ℝ) * dt) (y_m i)) -
              (q m i + dt * dysonFlowDrift flow ((m : ℝ) * dt) (q m i)) =
              (y_m i - q m i) + dt * (dysonFlowDrift flow ((m : ℝ) * dt) (y_m i) -
                dysonFlowDrift flow ((m : ℝ) * dt) (q m i)) := by ring
          rw [hEq]
          calc _ ≤ |y_m i - q m i| + |dt * (dysonFlowDrift flow ((m : ℝ) * dt) (y_m i) -
                  dysonFlowDrift flow ((m : ℝ) * dt) (q m i))| := abs_add_le _ _
            _ = |y_m i - q m i| + dt * |dysonFlowDrift flow ((m : ℝ) * dt) (y_m i) -
                  dysonFlowDrift flow ((m : ℝ) * dt) (q m i)| := by rw [abs_mul, abs_of_pos hdtPos]
            _ ≤ |y_m i - q m i| + dt * (L₁ * |y_m i - q m i|) := by gcongr
            _ = (1 + dt * L₁) * |y_m i - q m i| := by ring
        calc (1 / (k : ℝ)) * _
            ≤ (1 / (k : ℝ)) * ∑ i : Fin n,
                |transportMap dt (dysonFlowDrift flow ((m : ℝ) * dt)) (y_m i) -
                  transportMap dt (dysonFlowDrift flow ((m : ℝ) * dt)) (q m i)| :=
              mul_le_mul_of_nonneg_left hW1 (by positivity)
          _ ≤ (1 / (k : ℝ)) * ∑ i : Fin n, ((1 + dt * L₁) * |y_m i - q m i|) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hTLip i) (by positivity)
          _ = (1 + dt * L₁) * ((1 / (k : ℝ)) * ∑ i : Fin n, |y_m i - q m i|) := by
              rw [← Finset.mul_sum]; ring
      -- Good step bound on `Z_ref_step mFin (W mFin)` vs `q (m + 1)`
      have hStepGood : (1 / (k : ℝ)) * ∑ i : Fin n, |Z_ref_step mFin (W mFin) i - q (m + 1) i| ≤
          C_step * dt ^ 2 := by
        have hNotBad : W ∉ Bad_step mFin := fun hBad =>
          hW (Or.inl (mem_iUnion.mpr ⟨mFin, hBad⟩))
        exact not_lt.mp hNotBad
      -- Triangle + induction step
      have hTri : (1 / (k : ℝ)) * ∑ i : Fin n,
          |shiftedGueChainState s aSch q₀_ch.val (m + 1) (W_pref (m + 1) hm W) i - q (m + 1) i| ≤
          (1 / (k : ℝ)) * ∑ i : Fin n,
            |shiftedGueChainState s aSch q₀_ch.val (m + 1) (W_pref (m + 1) hm W) i -
              Z_ref_step mFin (W mFin) i| +
          (1 / (k : ℝ)) * ∑ i : Fin n, |Z_ref_step mFin (W mFin) i - q (m + 1) i| := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => abs_sub_le _ _ _) (by positivity)
      have hExpStep : 1 + dt * L₁ ≤ Real.exp (dt * L₁) := by linarith [Real.add_one_le_exp (dt * L₁)]
      have hExp1 : 1 ≤ Real.exp (((m + 1 : ℕ) : ℝ) * dt * L₁) :=
        Real.one_le_exp (by positivity)
      calc _ ≤ (1 + dt * L₁) * ((m : ℝ) * dt * Real.exp ((m : ℝ) * dt * L₁) * C_step * dt) +
              C_step * dt ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left (ih hmLt.le) (by positivity : 0 ≤ 1 + dt * L₁)
            linarith only [hTri, hWeyl, hStepGood, h1]
        _ ≤ Real.exp (dt * L₁) * ((m : ℝ) * dt * Real.exp ((m : ℝ) * dt * L₁) * C_step * dt) +
              Real.exp (((m + 1 : ℕ) : ℝ) * dt * L₁) * (C_step * dt ^ 2) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_right hExpStep (by positivity)
            · exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hExp1 (by positivity))
        _ = ((m + 1 : ℕ) : ℝ) * dt * Real.exp (((m + 1 : ℕ) : ℝ) * dt * L₁) * C_step * dt := by
            have hMulExp : Real.exp (dt * L₁) * Real.exp ((m : ℝ) * dt * L₁) =
                Real.exp (((m + 1 : ℕ) : ℝ) * dt * L₁) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            calc Real.exp (dt * L₁) * ((m : ℝ) * dt * Real.exp ((m : ℝ) * dt * L₁) * C_step * dt) +
                  Real.exp (((m + 1 : ℕ) : ℝ) * dt * L₁) * (C_step * dt ^ 2)
                = (m : ℝ) * dt * (Real.exp (dt * L₁) * Real.exp ((m : ℝ) * dt * L₁)) * C_step * dt +
                  Real.exp (((m + 1 : ℕ) : ℝ) * dt * L₁) * (C_step * dt ^ 2) := by ring
              _ = (m : ℝ) * dt * Real.exp (((m + 1 : ℕ) : ℝ) * dt * L₁) * C_step * dt +
                  Real.exp (((m + 1 : ℕ) : ℝ) * dt * L₁) * (C_step * dt ^ 2) := by rw [hMulExp]
              _ = ((m + 1 : ℕ) : ℝ) * dt * Real.exp (((m + 1 : ℕ) : ℝ) * dt * L₁) * C_step * dt := by
                  push_cast; ring
  -- Helper: expand `chainQuadVarSum` on `W` as explicit sum over `m : Fin N`
  have hQSumEq (W : Fin N → HermitianCoordinate n → ℝ) :
      ∀ (r : ℕ) (hr : r ≤ N),
        chainQuadVarSum s aSch q₀_ch.val r (W_pref r hr W) =
          (k : ℝ) ^ 2 * ∑ j : Fin r, dt *
            ((1 / (k : ℝ)) * ∑ i : Fin n,
              (dysonFlowDrift flow ((j.val : ℝ) * dt)
                (shiftedGueChainState s aSch q₀_ch.val j.val (W_pref j.val (lt_of_lt_of_le j.isLt hr).le W) i)) ^ 2) := by
    intro r
    induction r with
    | zero => intro _; simp [chainQuadVarSum]
    | succ r ih =>
      intro hr
      have hrLt : r < N := Nat.lt_of_succ_le hr
      have hInitEq : Fin.init (W_pref (r + 1) hr W) = W_pref r hrLt.le W := rfl
      dsimp only [chainQuadVarSum]
      rw [hInitEq, ih hrLt.le, Fin.sum_univ_castSucc, mul_add]
      congr 1
      dsimp only [aSch]
      rw [if_pos hrLt]
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
        diagonalHermitianCoordinates_sum_sq, Real.sq_sqrt hdtPos.le, Real.sq_sqrt hkR.le]
      simp only [Fin.val_last]
      field_simp [hkR.ne']
  -- On `E_good`, bound `(1/2) * Q_N W ≤ k² * (dysonFlowAction flow + 3 * ε / 4)` AND terminal `TallTailApprox (η / 2)`!
  have hGoodProps (W : Fin N → HermitianCoordinate n → ℝ) (hW : W ∈ E_good) :
      TallTailApprox (η / 2)
        (tallEmpiricalTail k (shiftedGueChainState s aSch q₀_ch.val N W))
        (fun z => ∫ x in Ici z, flow.ρ 1 x) ∧
      -chainMartingaleSum s aSch q₀_ch.val N W - (1 / 2 : ℝ) * chainQuadVarSum s aSch q₀_ch.val N W ≥
        -((k : ℝ) ^ 2) * (dysonFlowAction flow + ε) := by
    have hPrefN : W_pref N le_rfl W = W := by funext j; rfl
    have hGronAll (m : ℕ) (hm : m ≤ N) :
        (1 / (k : ℝ)) * ∑ i : Fin n,
          |shiftedGueChainState s aSch q₀_ch.val m (W_pref m hm W) i - q m i| ≤ C_gron * dt := by
      have h1 := hGronwall W hW m hm
      have hmdt : (m : ℝ) * dt ≤ 1 := by
        dsimp only [dt]; rw [mul_one_div, div_le_one hNR]; exact_mod_cast hm
      have hExpLe : Real.exp ((m : ℝ) * dt * L₁) ≤ Real.exp L₁ :=
        Real.exp_le_exp.mpr (by nlinarith [hmdt, hL₁])
      calc _ ≤ (m : ℝ) * dt * Real.exp ((m : ℝ) * dt * L₁) * C_step * dt := h1
        _ ≤ 1 * Real.exp L₁ * C_step * dt := by
            have hA : (m : ℝ) * dt * Real.exp ((m : ℝ) * dt * L₁) ≤ 1 * Real.exp L₁ :=
              mul_le_mul hmdt hExpLe (Real.exp_nonneg _) zero_le_one
            have hB : ((m : ℝ) * dt * Real.exp ((m : ℝ) * dt * L₁)) * C_step ≤ (1 * Real.exp L₁) * C_step :=
              mul_le_mul_of_nonneg_right hA hCstep0
            exact mul_le_mul_of_nonneg_right hB hdtPos.le
        _ = C_gron * dt := by dsimp only [C_gron]; ring
    constructor
    · -- Terminal `TallTailApprox (η / 2)`
      have hEN : (1 / (k : ℝ)) * ∑ i : Fin n,
          |shiftedGueChainState s aSch q₀_ch.val N W i - q N i| ≤ (η / 4) ^ 2 := by
        have h1 := hGronAll N le_rfl
        rw [hPrefN] at h1
        exact h1.trans hGronSmall
      have hTail1 := tallTailApprox_of_l1_le hkPos (show 0 < η / 4 by linarith) hEN
      have hNdt : (N : ℝ) * dt = 1 := by dsimp only [dt]; exact mul_one_div_cancel hNR.ne'
      have hTailQ : TallTailApprox (η / 4) (tallEmpiricalTail k (q N))
          (fun z => ∫ x in Ici z, flow.ρ 1 x) := by
        have h1 := (hqProps N le_rfl).2.2.2.1
        have hQEq : q N = densityQuantile (flow.ρ 1) k := by dsimp only [q]; rw [hNdt]
        rw [hNdt] at h1
        rw [hQEq]
        refine h1.mono (fun u v huv => setIntegral_mono_set
          (integrable_of_continuous_supp hR₀0 (hContρ 1) (flow.hρ_supp 1)).integrableOn
          (ae_of_all _ (flow.hρ_nonneg 1)) (Filter.Eventually.of_forall (Ici_subset_Ici.mpr huv))) hInvK_eta
      have hTrans := hTail1.trans hTailQ
      rwa [show η / 4 + η / 4 = η / 2 by ring] at hTrans
    · -- Action bound + martingale bound
      have hNotMart : |chainMartingaleSum s aSch q₀_ch.val N W| ≤ (ε / 4) * (k : ℝ) ^ 2 :=
        not_lt.mp fun hBad => hW (Or.inr hBad)
      have hMartLo : -((ε / 4) * (k : ℝ) ^ 2) ≤ -chainMartingaleSum s aSch q₀_ch.val N W := by
        have h1 := (abs_le.mp hNotMart).2; linarith
      -- Bound `(1/2) * Q_N W / k² - dysonFlowAction flow ≤ 3 * ε / 4`
      have hQDiff : (1 / 2 : ℝ) * ∑ j : Fin N, dt *
            ((1 / (k : ℝ)) * ∑ i : Fin n,
              (dysonFlowDrift flow ((j.val : ℝ) * dt)
                (shiftedGueChainState s aSch q₀_ch.val j.val (W_pref j.val j.isLt.le W) i)) ^ 2) -
          dysonFlowAction flow ≤ 3 * ε / 4 := by
        -- Split into Piece A (`y_j` vs `q_j`), Piece B (`q_j` vs `F_act (j * dt)`), Piece C (time Riemann sum)
        have hPieceA (j : Fin N) :
            (1 / (k : ℝ)) * ∑ i : Fin n,
              (dysonFlowDrift flow ((j.val : ℝ) * dt)
                (shiftedGueChainState s aSch q₀_ch.val j.val (W_pref j.val j.isLt.le W) i)) ^ 2 -
            (1 / (k : ℝ)) * ∑ i : Fin n,
              (dysonFlowDrift flow ((j.val : ℝ) * dt) (q j.val i)) ^ 2 ≤
            2 * L₀ * L₁ * (C_gron * dt) := by
          have hj01 : (j.val : ℝ) * dt ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
            dsimp only [dt]; rw [mul_one_div, div_le_one hNR]; exact_mod_cast j.isLt.le⟩
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          have hPt (i : Fin n) :
              (dysonFlowDrift flow ((j.val : ℝ) * dt)
                (shiftedGueChainState s aSch q₀_ch.val j.val (W_pref j.val j.isLt.le W) i)) ^ 2 -
              (dysonFlowDrift flow ((j.val : ℝ) * dt) (q j.val i)) ^ 2 ≤
              2 * L₀ * L₁ * |shiftedGueChainState s aSch q₀_ch.val j.val (W_pref j.val j.isLt.le W) i - q j.val i| := by
            let u := shiftedGueChainState s aSch q₀_ch.val j.val (W_pref j.val j.isLt.le W) i
            let v := dysonFlowDrift flow ((j.val : ℝ) * dt)
            have hMV := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
              (fun r _ => hvDiff _ hj01 r)
              (fun r _ => by rw [Real.norm_eq_abs]; exact (hvBnd _ hj01 r).2)
              convex_univ (mem_univ (q j.val i)) (mem_univ u)
            rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMV
            have hSumV : |v u + v (q j.val i)| ≤ 2 * L₀ :=
              (abs_add_le _ _).trans (by linarith [(hvBnd _ hj01 u).1, (hvBnd _ hj01 (q j.val i)).1])
            calc (v u) ^ 2 - (v (q j.val i)) ^ 2
                ≤ |(v u) ^ 2 - (v (q j.val i)) ^ 2| := le_abs_self _
              _ = |v u + v (q j.val i)| * |v u - v (q j.val i)| := by rw [← abs_mul]; congr 1; ring
              _ ≤ (2 * L₀) * (L₁ * |u - q j.val i|) := mul_le_mul hSumV hMV (abs_nonneg _) (by positivity)
              _ = 2 * L₀ * L₁ * |u - q j.val i| := by ring
          calc (1 / (k : ℝ)) * _
              ≤ (1 / (k : ℝ)) * ∑ i : Fin n, (2 * L₀ * L₁ *
                  |shiftedGueChainState s aSch q₀_ch.val j.val (W_pref j.val j.isLt.le W) i - q j.val i|) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hPt i) (by positivity)
            _ = 2 * L₀ * L₁ * ((1 / (k : ℝ)) * ∑ i : Fin n,
                  |shiftedGueChainState s aSch q₀_ch.val j.val (W_pref j.val j.isLt.le W) i - q j.val i|) := by
                rw [← Finset.mul_sum]; ring
            _ ≤ 2 * L₀ * L₁ * (C_gron * dt) :=
                mul_le_mul_of_nonneg_left (hGronAll j.val j.isLt.le) (by positivity)
        have hPieceB (j : Fin N) :
            (1 / (k : ℝ)) * ∑ i : Fin n, (dysonFlowDrift flow ((j.val : ℝ) * dt) (q j.val i)) ^ 2 -
            F_act ((j.val : ℝ) * dt) ≤ 4 * R₀ * L₀ * L₁ / (k : ℝ) := by
          have hj01 : (j.val : ℝ) * dt ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
            dsimp only [dt]; rw [mul_one_div, div_le_one hNR]; exact_mod_cast j.isLt.le⟩
          have hRS := (hqProps j.val j.isLt.le).2.2.2.2
            (fun x : ℝ => (dysonFlowDrift flow ((j.val : ℝ) * dt) x) ^ 2)
            (show 0 ≤ 2 * L₀ * L₁ by positivity)
            (fun x _ y _ => by
              rw [Real.norm_eq_abs, show (dysonFlowDrift flow ((j.val : ℝ) * dt) x) ^ 2 -
                (dysonFlowDrift flow ((j.val : ℝ) * dt) y) ^ 2 =
                (dysonFlowDrift flow ((j.val : ℝ) * dt) x + dysonFlowDrift flow ((j.val : ℝ) * dt) y) *
                (dysonFlowDrift flow ((j.val : ℝ) * dt) x - dysonFlowDrift flow ((j.val : ℝ) * dt) y) by ring,
                abs_mul]
              have hMV := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
                (fun r _ => hvDiff _ hj01 r)
                (fun r _ => by rw [Real.norm_eq_abs]; exact (hvBnd _ hj01 r).2)
                convex_univ (mem_univ y) (mem_univ x)
              rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMV
              have hSumV : |dysonFlowDrift flow ((j.val : ℝ) * dt) x + dysonFlowDrift flow ((j.val : ℝ) * dt) y| ≤ 2 * L₀ :=
                (abs_add_le _ _).trans (by linarith [(hvBnd _ hj01 x).1, (hvBnd _ hj01 y).1])
              exact (mul_le_mul hSumV hMV (abs_nonneg _) (by positivity)).trans_eq (by ring))
          rw [Real.norm_eq_abs, smul_eq_mul] at hRS
          have hIntEq : (∫ x : ℝ, (flow.ρ ((j.val : ℝ) * dt) x) •
              (dysonFlowDrift flow ((j.val : ℝ) * dt) x) ^ 2) = F_act ((j.val : ℝ) * dt) := by
            dsimp only [F_act]; congr 1; funext x; rw [smul_eq_mul, mul_comm]
          rw [hIntEq] at hRS
          exact (le_abs_self _).trans (hRS.trans_eq (by ring))
        -- Piece C: `∑ j : Fin N, dt * F_act (j * dt) - ∫ t in 0..1, F_act t ≤ C_time * dt`
        have hFContOn : ContinuousOn F_act (Icc (0 : ℝ) 1) := by
          rw [Metric.continuousOn_iff]
          intro t₁ ht₁ ε' hε'
          refine ⟨ε' / (C_time + 1), by positivity, fun t₂ ht₂ hdist => ?_⟩
          rw [Real.dist_eq] at hdist ⊢
          refine (hF_act_lip t₂ ht₂ t₁ ht₁).trans_lt ?_
          have h1 : C_time * |t₂ - t₁| < (C_time + 1) * (ε' / (C_time + 1)) := by
            rcases eq_or_lt_of_le hCtime0 with h0 | hPos
            · rw [← h0, zero_mul]; positivity
            · calc C_time * |t₂ - t₁| < C_time * (ε' / (C_time + 1)) := mul_lt_mul_of_pos_left hdist hPos
                _ ≤ (C_time + 1) * (ε' / (C_time + 1)) :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          rwa [mul_div_cancel₀ _ (by linarith : C_time + 1 ≠ 0)] at h1
        have hSplitAct : ∀ r : ℕ, r ≤ N →
            (∫ t in (0 : ℝ)..((r : ℝ) * dt), F_act t) =
              ∑ j : Fin r, ∫ t in ((j.val : ℝ) * dt)..(((j.val + 1 : ℕ) : ℝ) * dt), F_act t := by
          intro r
          induction r with
          | zero => intro _; simp
          | succ r ih =>
            intro hr
            have h1 : (∫ t in (0 : ℝ)..(((r + 1 : ℕ) : ℝ) * dt), F_act t) =
                (∫ t in (0 : ℝ)..((r : ℝ) * dt), F_act t) +
                (∫ t in ((r : ℝ) * dt)..(((r + 1 : ℕ) : ℝ) * dt), F_act t) := by
              refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
              · refine (hFContOn.mono (Icc_subset_Icc le_rfl ?_)).intervalIntegrable_of_Icc (by positivity)
                dsimp only [dt]; rw [mul_one_div, div_le_one hNR]; exact_mod_cast (Nat.le_of_succ_le hr)
              · refine (hFContOn.mono (Icc_subset_Icc (by positivity) ?_)).intervalIntegrable_of_Icc
                  (by push_cast; nlinarith [hdtPos])
                dsimp only [dt]; rw [mul_one_div, div_le_one hNR]; exact_mod_cast hr
            rw [h1, ih (Nat.le_of_succ_le hr), Fin.sum_univ_castSucc]; rfl
        have hPieceC : (∑ j : Fin N, dt * F_act ((j.val : ℝ) * dt)) - (∫ t in (0 : ℝ)..1, F_act t) ≤
            C_time * dt := by
          have hNdt : (N : ℝ) * dt = 1 := by dsimp only [dt]; exact mul_one_div_cancel hNR.ne'
          rw [← hNdt, hSplitAct N le_rfl, ← Finset.sum_sub_distrib]
          have hCell (j : Fin N) :
              dt * F_act ((j.val : ℝ) * dt) -
                (∫ t in ((j.val : ℝ) * dt)..(((j.val + 1 : ℕ) : ℝ) * dt), F_act t) ≤
              C_time * dt ^ 2 := by
            have hLen : (((j.val + 1 : ℕ) : ℝ) * dt) - ((j.val : ℝ) * dt) = dt := by push_cast; ring
            have hle : (j.val : ℝ) * dt ≤ ((j.val + 1 : ℕ) : ℝ) * dt := by linarith [hLen, hdtPos]
            have hIntJ : IntervalIntegrable F_act volume ((j.val : ℝ) * dt) (((j.val + 1 : ℕ) : ℝ) * dt) := by
              refine (hFContOn.mono (Icc_subset_Icc (by positivity) ?_)).intervalIntegrable_of_Icc hle
              dsimp only [dt]; rw [mul_one_div, div_le_one hNR]; exact_mod_cast j.isLt
            have hConst : dt * F_act ((j.val : ℝ) * dt) =
                ∫ _ in ((j.val : ℝ) * dt)..(((j.val + 1 : ℕ) : ℝ) * dt), F_act ((j.val : ℝ) * dt) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hLen]
            rw [hConst, ← intervalIntegral.integral_sub intervalIntegrable_const hIntJ]
            calc ∫ t in ((j.val : ℝ) * dt)..(((j.val + 1 : ℕ) : ℝ) * dt), (F_act ((j.val : ℝ) * dt) - F_act t)
                ≤ ∫ _ in ((j.val : ℝ) * dt)..(((j.val + 1 : ℕ) : ℝ) * dt), (C_time * dt) := by
                  refine intervalIntegral.integral_mono_on hle
                    (IntervalIntegrable.sub intervalIntegrable_const hIntJ)
                    intervalIntegrable_const fun t ht => ?_
                  have hj01 : (j.val : ℝ) * dt ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
                    dsimp only [dt]; rw [mul_one_div, div_le_one hNR]; exact_mod_cast j.isLt.le⟩
                  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, show (0 : ℝ) ≤ (j.val : ℝ) * dt by positivity],
                    ht.2.trans (by dsimp only [dt]; rw [mul_one_div, div_le_one hNR]; exact_mod_cast j.isLt)⟩
                  have hLip := hF_act_lip ((j.val : ℝ) * dt) hj01 t ht01
                  have hAbs : |(j.val : ℝ) * dt - t| ≤ dt := by
                    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2, hLen]
                  exact (le_abs_self _).trans (hLip.trans (mul_le_mul_of_nonneg_left hAbs hCtime0))
              _ = C_time * dt ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul, hLen]; ring
          calc ∑ j : Fin N, _ ≤ ∑ _ : Fin N, (C_time * dt ^ 2) := Finset.sum_le_sum fun j _ => hCell j
            _ = (N : ℝ) * dt * (C_time * dt) := by simp; ring
            _ = C_time * dt := by rw [hNdt, one_mul]
        -- Combine Pieces A, B, C!
        have hNdt : (N : ℝ) * dt = 1 := by dsimp only [dt]; exact mul_one_div_cancel hNR.ne'
        have hAB : (∑ j : Fin N, dt * ((1 / (k : ℝ)) * ∑ i : Fin n,
              (dysonFlowDrift flow ((j.val : ℝ) * dt)
                (shiftedGueChainState s aSch q₀_ch.val j.val (W_pref j.val j.isLt.le W) i)) ^ 2)) -
            (∑ j : Fin N, dt * F_act ((j.val : ℝ) * dt)) ≤
            2 * L₀ * L₁ * C_gron * dt + 4 * R₀ * L₀ * L₁ / (k : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ j : Fin N, (dt * _ - dt * F_act ((j.val : ℝ) * dt))
              ≤ ∑ _ : Fin N, (dt * (2 * L₀ * L₁ * (C_gron * dt) + 4 * R₀ * L₀ * L₁ / (k : ℝ))) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [← mul_sub]
                exact mul_le_mul_of_nonneg_left (by linarith [hPieceA j, hPieceB j]) hdtPos.le
            _ = (N : ℝ) * dt * (2 * L₀ * L₁ * C_gron * dt + 4 * R₀ * L₀ * L₁ / (k : ℝ)) := by simp; ring
            _ = 2 * L₀ * L₁ * C_gron * dt + 4 * R₀ * L₀ * L₁ / (k : ℝ) := by rw [hNdt, one_mul]
        have hActEq : dysonFlowAction flow = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, F_act t := rfl
        rw [hActEq]
        have hTot : (1 / 2 : ℝ) *
            (∑ j : Fin N, dt * ((1 / (k : ℝ)) * ∑ i : Fin n,
              (dysonFlowDrift flow ((j.val : ℝ) * dt)
                (shiftedGueChainState s aSch q₀_ch.val j.val (W_pref j.val j.isLt.le W) i)) ^ 2)) -
            (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, F_act t ≤
            C_act * dt + 2 * R₀ * L₀ * L₁ / (k : ℝ) := by
          have hExp : C_act * dt = L₀ * L₁ * C_gron * dt + (1 / 2 : ℝ) * (C_time * dt) := by
            dsimp only [C_act]; ring
          have hMul2 : 2 * L₀ * L₁ * C_gron * dt = 2 * (L₀ * L₁ * C_gron * dt) := by ring
          have hDiv4 : 4 * R₀ * L₀ * L₁ / (k : ℝ) = 2 * (2 * R₀ * L₀ * L₁ / (k : ℝ)) := by ring
          linarith only [hAB, hPieceC, hExp, hMul2, hDiv4]
        linarith only [hTot, hActSmall, hInvK_rs]
      have hQN := hQSumEq W N le_rfl
      rw [hPrefN] at hQN
      have hQLo : -((k : ℝ) ^ 2 * (dysonFlowAction flow + 3 * ε / 4)) ≤
          -(1 / 2 : ℝ) * chainQuadVarSum s aSch q₀_ch.val N W := by
        rw [hQN]
        have hMul := mul_le_mul_of_nonneg_left hQDiff (sq_nonneg (k : ℝ))
        linarith only [hMul]
      linarith only [hMartLo, hQLo]
  -- Exact-start lower bound on `A_half`!
  let tail₁ (z : ℝ) : ℝ := ∫ x in Ici z, flow.ρ 1 x
  have hTail₁Cont : Continuous tail₁ := by
    obtain ⟨hContF, _, _, _, _⟩ := densityCDF_continuous_mono hR₀0 (hContρ 1)
      (flow.hρ_nonneg 1) (flow.hρ_supp 1) (flow.hρ_mass 1 ⟨zero_le_one, le_rfl⟩)
    have hEq : tail₁ = fun z => M - densityCDF (flow.ρ 1) z := by
      funext z; dsimp only [tail₁, densityCDF]
      have hInt1 := integrable_of_continuous_supp hR₀0 (hContρ 1) (flow.hρ_supp 1)
      have hAdd := integral_add_compl (s := Iic z) measurableSet_Iic hInt1
      have hCompl : (∫ x in (Iic z)ᶜ, flow.ρ 1 x) = ∫ x in Ici z, flow.ρ 1 x := by
        rw [compl_Iic]; exact setIntegral_congr_set Ioi_ae_eq_Ici
      rw [hCompl, flow.hρ_mass 1 ⟨zero_le_one, le_rfl⟩] at hAdd; linarith
    rw [hEq]; exact continuous_const.sub hContF
  let A_half : Set (Fin n → ℝ) := {y | TallTailApprox (η / 2) (tallEmpiricalTail k y) tail₁}
  have hAhalfMeas : MeasurableSet A_half := measurableSet_tallTailApprox_of_continuous hTail₁Cont
  have hExactStart :
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-((k : ℝ) ^ 2) * (dysonFlowAction flow + ε))) ≤
        dysonMotionMeasure (1 / (k : ℝ)) q₀_ch A_half := by
    have hLawGen (m : ℕ) (hm : 0 < m) :
        (Measure.pi fun _ : Fin m => γ).map (gueChainState s q₀_ch.val m) =
          dysonMotionMeasure ((m : ℝ) * dt / (k : ℝ)) q₀_ch := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact gueChainState_law hkPos hdtPos q₀_ch m'
    have hLaw : γPiN.map (gueChainState s q₀_ch.val N) = dysonMotionMeasure (1 / (k : ℝ)) q₀_ch := by
      have h1 := hLawGen N hNPos
      have hTime : ((N : ℝ) * dt / (k : ℝ)) = 1 / (k : ℝ) := by
        dsimp only [dt]; field_simp [hNR.ne', hkR.ne']
      rwa [hTime] at h1
    rw [← hLaw, Measure.map_apply (continuous_gueChainState s q₀_ch.val N).measurable hAhalfMeas,
      ← lintegral_indicator_one ((continuous_gueChainState s q₀_ch.val N).measurable hAhalfMeas)]
    have hPreEq : (gueChainState s q₀_ch.val N ⁻¹' A_half).indicator
          (1 : (Fin N → HermitianCoordinate n → ℝ) → ℝ≥0∞) =
        fun W => A_half.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) (gueChainState s q₀_ch.val N W) := by
      funext W; by_cases h : gueChainState s q₀_ch.val N W ∈ A_half <;> simp [h]
    rw [hPreEq, triangular_cameronMartin s haSchMeas q₀_ch.val N (A_half.indicator (1 : (Fin n → ℝ) → ℝ≥0∞))
      (measurable_const.indicator hAhalfMeas)]
    let c_exp : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2) * (dysonFlowAction flow + ε)))
    calc ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-((k : ℝ) ^ 2) * (dysonFlowAction flow + ε)))
        = c_exp * ENNReal.ofReal (1 / 2) := by
          dsimp only [c_exp]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
      _ ≤ c_exp * γPiN E_good := mul_le_mul_right hGoodGe c_exp
      _ = ∫⁻ _ in E_good, c_exp ∂γPiN := (setLIntegral_const E_good c_exp).symm
      _ ≤ ∫⁻ W in E_good, A_half.indicator (1 : (Fin n → ℝ) → ℝ≥0∞)
            (shiftedGueChainState s aSch q₀_ch.val N W) *
            ENNReal.ofReal (Real.exp (-chainMartingaleSum s aSch q₀_ch.val N W -
              (1 / 2 : ℝ) * chainQuadVarSum s aSch q₀_ch.val N W)) ∂γPiN := by
          refine setLIntegral_mono_ae ?_ (ae_of_all _ fun W hW => ?_)
          · exact (((measurable_const.indicator hAhalfMeas).comp
              (measurable_shiftedGueChainState s haSchMeas q₀_ch.val N)).mul
              ((Real.continuous_exp.measurable.comp
                ((measurable_chainMartingaleSum s haSchMeas q₀_ch.val N).neg.sub
                  (measurable_const.mul (measurable_chainQuadVarSum s haSchMeas q₀_ch.val N)))).ennreal_ofReal)).aemeasurable
          · obtain ⟨hMem, hExp⟩ := hGoodProps W hW
            rw [indicator_of_mem hMem, Pi.one_apply, one_mul]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExp)
      _ ≤ ∫⁻ W, A_half.indicator (1 : (Fin n → ℝ) → ℝ≥0∞)
            (shiftedGueChainState s aSch q₀_ch.val N W) *
            ENNReal.ofReal (Real.exp (-chainMartingaleSum s aSch q₀_ch.val N W -
              (1 / 2 : ℝ) * chainQuadVarSum s aSch q₀_ch.val N W)) ∂γPiN :=
          setLIntegral_le_lintegral E_good _
  -- Step 3B: Transfer from exact start `q₀_ch` to arbitrary `x₀` via 1-step GUE Weyl coupling!
  let A_full : Set (Fin n → ℝ) := {y | TallTailApprox η (tallEmpiricalTail k y) tail₁}
  have hAfullMeas : MeasurableSet A_full := measurableSet_tallTailApprox_of_continuous hTail₁Cont
  let x₀_sc : closedChamber n :=
    scaleChamberPoint (Real.sqrt (k : ℝ))⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _)) x₀
  have hx₀scVal (i : Fin n) : x₀_sc.val i = x₀.val i / Real.sqrt (k : ℝ) := by
    change (Real.sqrt (k : ℝ))⁻¹ * x₀.val i = x₀.val i / Real.sqrt (k : ℝ)
    rw [inv_mul_eq_div]
  have hScalePull : dysonMotionMeasure (1 / (k : ℝ)) x₀_sc A_full =
      dysonMotionMeasure 1 x₀
        {y : Fin n → ℝ | TallTailApprox η
          (tallEmpiricalTail k (fun i => y i / Real.sqrt (k : ℝ))) tail₁} := by
    have hScaleMeas : Measurable (fun y : Fin n → ℝ => fun i : Fin n => (Real.sqrt (k : ℝ))⁻¹ * y i) := by
      apply measurable_pi_lambda
      intro i
      have hEval : Measurable (fun y : Fin n → ℝ => y i) := measurable_pi_apply i
      exact (measurable_const_mul (Real.sqrt (k : ℝ))⁻¹).comp hEval
    rw [← dysonMotionMeasure_scaled_eq hkPos x₀, Measure.map_apply hScaleMeas hAfullMeas]
    apply congrArg (dysonMotionMeasure 1 x₀)
    ext y
    simp only [mem_preimage, A_full, mem_setOf_eq, inv_mul_eq_div]
  rw [← hScalePull]
  refine hExactStart.trans ?_
  -- Initial `L¹` distance `(1 / k) ∑ |x₀_sc i - q₀ i| ≤ (η / 2)²`
  have hInitL1 : (1 / (k : ℝ)) * ∑ i : Fin n, |x₀_sc.val i - q₀_ch.val i| ≤ (η / 2) ^ 2 := by
    have hTailQ0 := (hqProps 0 (Nat.zero_le N)).2.2.2.1
    have hQ0Eq : q₀_ch.val = densityQuantile (flow.ρ 0) k := by
      dsimp only [q₀_ch, q]; rw [Nat.cast_zero, zero_mul]
    rw [Nat.cast_zero, zero_mul] at hTailQ0
    have hTailQ0Swap : TallTailApprox δ₀ (fun z => ∫ t in Ici z, flow.ρ 0 t)
        (tallEmpiricalTail k q₀_ch.val) := by
      rw [hQ0Eq]
      refine hTailQ0.swap.mono ?_ hInvK_del
      intro u v huv; unfold tallEmpiricalTail
      refine div_le_div_of_nonneg_right ?_ hkR.le
      exact_mod_cast Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact huv.trans hi)
    have hTailX0 : TallTailApprox δ₀ (tallEmpiricalTail k x₀_sc.val)
        (fun z => ∫ t in Ici z, flow.ρ 0 t) := by
      simpa only [← hx₀scVal] using hx₀Tail
    have hComp : TallTailApprox (2 * δ₀) (tallEmpiricalTail k x₀_sc.val)
        (tallEmpiricalTail k q₀_ch.val) := by
      rw [show 2 * δ₀ = δ₀ + δ₀ by ring]; exact hTailX0.trans hTailQ0Swap
    have hL1 := l1_monotone_le_of_tallTailApprox hkPos (by linarith : 0 ≤ R₀ + 1)
      (by positivity : 0 ≤ 2 * δ₀) x₀_sc.property q₀_ch.property
      (fun i => by rw [hx₀scVal]; exact hx₀Bnd i)
      (fun i => ((hqProps 0 (Nat.zero_le N)).2.1 i).trans (by linarith)) hComp
    rw [hMassEq] at hL1
    have hEqD : 2 * (M + (R₀ + 1)) * (2 * δ₀) = (η / 4) ^ 2 := by
      dsimp only [δ₀]; field_simp [show M + R₀ + 1 ≠ 0 by linarith]; ring
    rw [hEqD] at hL1
    exact hL1.trans (by nlinarith [hη])
  -- 1-step GUE coupling at time `1 / k`!
  let s₁ := Real.sqrt (1 / (k : ℝ))
  have hMapQ := dysonMotionMeasure_eq_gue_map (one_div_pos.mpr hkR) q₀_ch
  have hMapX := dysonMotionMeasure_eq_gue_map (one_div_pos.mpr hkR) x₀_sc
  have hMstep (v : Fin n → ℝ) : Measurable (fun W : HermitianCoordinate n → ℝ =>
      finiteIncreasingEigenvalues (gueDeformedHermitian v s₁ W)) :=
    measurable_gueChainStep_apply s₁ measurable_const measurable_id
  rw [← hMapQ, ← hMapX, Measure.map_apply (hMstep _) hAhalfMeas, Measure.map_apply (hMstep _) hAfullMeas]
  refine measure_mono fun W hW => ?_
  change TallTailApprox η (tallEmpiricalTail k (gueChainStep s₁ x₀_sc.val W)) tail₁
  have hWeyl1 := l1_weyl_coordinates_diagonal x₀_sc.val q₀_ch.val (s₁ • W)
  have hL1Out : (1 / (k : ℝ)) * ∑ i : Fin n,
      |gueChainStep s₁ x₀_sc.val W i - gueChainStep s₁ q₀_ch.val W i| ≤ (η / 2) ^ 2 :=
    (mul_le_mul_of_nonneg_left hWeyl1 (by positivity)).trans hInitL1
  have hStepTail := tallTailApprox_of_l1_le hkPos (half_pos hη) hL1Out
  have hTrans := hStepTail.trans hW
  rwa [show η / 2 + η / 2 = η by ring] at hTrans

end

end AggarwalHuang
