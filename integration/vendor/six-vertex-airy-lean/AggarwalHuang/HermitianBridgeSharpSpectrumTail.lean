import AggarwalHuang.HermitianRayleighNet
import AggarwalHuang.HermitianRayleighBridge
import AggarwalHuang.BridgeSharpTail
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# An exponential bound for the pinned Hermitian spectrum

A finite net of the complex unit sphere reduces the spectral supremum
to scalar Brownian bridge suprema. The nearly sharp scalar exponent
dominates the size of the net at spectral radius three times the square
root of the number of paths.
-/

namespace AggarwalHuang

open Set Filter Metric Matrix MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem exists_complex_unit_net (n : ℕ) :
    ∃ F : Finset (EuclideanSpace ℂ (Fin n)),
      (∀ v ∈ F, ‖v‖ = 1) ∧
      (∀ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 → ∃ v ∈ F, dist u v < 1 / 5) ∧
      (F.card : ℝ) ≤ 11 ^ (2 * n) := by
  let E := EuclideanSpace ℂ (Fin n)
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let S : Set E := {v | ‖v‖ = 1}
  have hS : S ⊆ closedBall (0 : E) 1 := by
    intro v hv
    change ‖v‖ = 1 at hv
    rw [mem_closedBall, dist_zero_right, hv]
  have hDim : Module.finrank ℝ E = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    change 2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = 2 * n
    rw [finrank_euclideanSpace_fin]
  obtain ⟨F, hF, hCover, hCard⟩ := exists_finset_net_card_le
    ((Module.finBasis ℝ E).addHaar) (r := 1) (δ := 1 / 5) zero_le_one
    (by norm_num) S hS
  refine ⟨F, fun v hv => hF hv, fun u hu => hCover u hu, ?_⟩
  rw [hDim] at hCard
  norm_num at hCard ⊢
  exact hCard

theorem eleven_le_exp_five_halves : (11 : ℝ) ≤ Real.exp (5 / 2) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (5 / 2 : ℝ)) 6)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

private theorem net_card_weight_le (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    {N u : ℝ} (hN : N ≤ 11 ^ (2 * n)) (hu : 0 ≤ u) :
    N * (C * Real.exp (-2 * (1 - (1 / 10 : ℝ)) ^ 2 *
        ((3 / 5) * (3 * Real.sqrt (n : ℝ) + u)) ^ 2)) ≤
      C * Real.exp (-(1 / 5) * (n : ℝ) - u^2/2) := by
  let e : ℝ := -2 * (1 - (1 / 10 : ℝ)) ^ 2 *
    ((3 / 5) * (3 * Real.sqrt (n : ℝ) + u)) ^ 2
  have hPower : (11 : ℝ) ^ (2 * n) ≤ Real.exp (5 * (n : ℝ)) := by
    calc
      _ ≤ Real.exp (5 / 2 : ℝ) ^ (2 * n) :=
        pow_le_pow_left₀ (by norm_num) eleven_le_exp_five_halves _
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hSqrt : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn
  have hExponent : 5 * (n : ℝ) + e ≤ -(1 / 5) * (n : ℝ) - u^2/2 := by
    dsimp only [e]
    nlinarith only [hn,hSqrt,sq_nonneg u,mul_nonneg (Real.sqrt_nonneg (n:ℝ)) hu]
  change N * (C * Real.exp e) ≤ _
  calc
    _ ≤ Real.exp (5 * (n : ℝ)) * (C * Real.exp e) :=
      mul_le_mul_of_nonneg_right (hN.trans hPower) (mul_nonneg hC (Real.exp_nonneg _))
    _ = C * Real.exp (5 * (n : ℝ) + e) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) hC

private theorem exists_time_eigenvalue_exceeds {n : ℕ} (f : HermitianBridgeDrivers n)
    {R : ℝ} (hR : 0 ≤ R) (h : R < ‖hermitianBridgeEigenPath f‖) :
    ∃ t : UnitTime, ∃ i : Fin n, R < |(hermitianBridgeAt f t).property.eigenvalues i| := by
  have hTime : ∃ t : UnitTime, R < ‖hermitianBridgeEigenPath f t‖ := by
    by_contra! hAll
    exact h.not_ge ((ContinuousMap.norm_le (hermitianBridgeEigenPath f) hR).mpr hAll)
  obtain ⟨t, ht⟩ := hTime
  have hIdx : ∃ i : Fin (Fintype.card (Fin n)), R < ‖hermitianBridgeEigenPath f t i‖ := by
    by_contra! hAll
    exact ht.not_ge ((pi_norm_le_iff_of_nonneg hR).mpr hAll)
  obtain ⟨i, hi⟩ := hIdx
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨t, e i, ?_⟩
  simpa [Matrix.IsHermitian.eigenvalues, e, hermitianBridgeEigenPath, sortedEigenvalues,
    Real.norm_eq_abs] using hi

private theorem exists_rayleighPath_norm_exceeds {n : ℕ} (f : HermitianBridgeDrivers n)
    {R : ℝ} (hR : 0 ≤ R)
    {F : Finset (EuclideanSpace ℂ (Fin n))}
    (hUnit : ∀ v ∈ F, ‖v‖ = 1)
    (hCover : ∀ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 → ∃ v ∈ F, dist u v < 1 / 5)
    (h : R < ‖hermitianBridgeEigenPath f‖) :
    ∃ v ∈ F, (3 / 5 : ℝ) * R < ‖hermitianRayleighPath v f‖ := by
  obtain ⟨t, hSpec⟩ := exists_time_eigenvalue_exceeds f hR h
  obtain ⟨v, hv, ht⟩ := exists_rayleigh_exceeds_of_eigenvalue_exceeds (hermitianBridgeAt f t)
    (δ := 1 / 5) (by norm_num) (by norm_num) hUnit hCover hSpec
  refine ⟨v, hv, ?_⟩
  have hEval := ContinuousMap.norm_coe_le_norm (hermitianRayleighPath v f) t
  rw [Real.norm_eq_abs, hermitianRayleighPath_apply] at hEval
  have hRayleigh : |hermitianRayleighValue (hermitianBridgeAt f t) v| ≤
      ‖hermitianRayleighPath v f‖ := hEval
  norm_num at ht ⊢
  exact ht.trans_le hRayleigh

/-- The path spectral norm has Gaussian excess above three times
the square root of the matrix size. -/
theorem exists_hermitianBridgeEigenMeasure_spectrumExcessTail :
    ∃ C > 0, ∀ (n : ℕ) (u : ℝ), 0 ≤ u →
      hermitianBridgeEigenMeasure n {p | 3 * Real.sqrt (n : ℝ) + u < ‖p‖} ≤
        ENNReal.ofReal (C * Real.exp (-(1 / 5) * (n : ℝ) - u^2/2)) := by
  obtain ⟨C, hC, hScalar⟩ :=
    exists_brownianUnitBridgeMeasure_nearSharpTail (η := 1 / 10) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro n u hu
  obtain ⟨F, hUnit, hCover, hCard⟩ := exists_complex_unit_net n
  let R := 3 * Real.sqrt (n : ℝ) + u
  let T := (3 / 5 : ℝ) * R
  have hR : 0 ≤ R := by unfold R; positivity
  have hT : 0 ≤ T := mul_nonneg (by norm_num) hR
  let A : Set (HermitianEigenPath n) := {p | R < ‖p‖}
  let B : Set UnitPath := {p | T < ‖p‖}
  let E (v : EuclideanSpace ℂ (Fin n)) : Set (HermitianBridgeDrivers n) :=
    hermitianRayleighPath v ⁻¹' B
  have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_norm.measurable
  have hB : MeasurableSet B := measurableSet_lt measurable_const continuous_norm.measurable
  have hCoverEvent : hermitianBridgeEigenPath ⁻¹' A ⊆ ⋃ v ∈ F, E v := by
    intro f hf
    obtain ⟨v, hv, hLarge⟩ := exists_rayleighPath_norm_exceeds f hR hUnit hCover hf
    exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, hLarge⟩⟩
  have hEach (v) (hv : v ∈ F) : hermitianBridgeDriverMeasure n (E v) ≤
      ENNReal.ofReal (C * Real.exp (-2 * (1 - (1 / 10 : ℝ)) ^ 2 * T ^ 2)) := by
    change hermitianBridgeDriverMeasure n (hermitianRayleighPath v ⁻¹' B) ≤ _
    rw [← Measure.map_apply (continuous_hermitianRayleighPath v).measurable hB,
      map_hermitianRayleighPath_of_norm_one v (hUnit v hv)]
    exact hScalar T hT
  change hermitianBridgeEigenMeasure n A ≤ _
  rw [hermitianBridgeEigenMeasure, Measure.map_apply continuous_hermitianBridgeEigenPath.measurable hA]
  refine (measure_mono hCoverEvent).trans ((measure_biUnion_finset_le F E).trans
    ((Finset.sum_le_sum hEach).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (net_card_weight_le n hC.le hCard hu)

/-- Uniform in the matrix size, with an explicit exponent in the
path-supremum bound. -/
theorem exists_hermitianBridgeEigenMeasure_sharpSpectrumTail_explicit :
    ∃ C > 0, ∀ n : ℕ,
      hermitianBridgeEigenMeasure n {p | 3 * Real.sqrt (n : ℝ) < ‖p‖} ≤
        ENNReal.ofReal (C * Real.exp (-(1 / 5) * (n : ℝ))) := by
  obtain ⟨C,hC,h⟩ := exists_hermitianBridgeEigenMeasure_spectrumExcessTail
  exact ⟨C,hC,fun n => by simpa using h n 0 le_rfl⟩

/-- The probability in the normalized Hermitian bridge estimate used in
Section 6.3. -/
theorem exists_hermitianBridgeEigenMeasure_sharpSpectrumTail :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
      hermitianBridgeEigenMeasure n {p | 3 * Real.sqrt (n : ℝ) < ‖p‖} ≤
        ENNReal.ofReal (C * Real.exp (-c * (n : ℝ))) := by
  obtain ⟨C, hC, h⟩ := exists_hermitianBridgeEigenMeasure_sharpSpectrumTail_explicit
  exact ⟨C, 1 / 5, hC, by norm_num, h⟩

end

end AggarwalHuang
