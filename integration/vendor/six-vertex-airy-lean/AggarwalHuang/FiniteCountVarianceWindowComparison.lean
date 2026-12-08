import AggarwalHuang.DeformedDysonVarianceWindowComparison

/-!
# An unconditional count-window variance comparison

The coarse second-moment bound costs the number of particles. It holds
for every finite-particle probability law, including repeated sources.
-/
namespace AggarwalHuang
open Set MeasureTheory ProbabilityTheory
noncomputable section

theorem variance_dysonCountIn_le_card_mul_mean {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {S : Set ℝ} (hS : MeasurableSet S) :
    variance (fun y => (dysonCountIn S y:ℝ)) μ ≤
      (n:ℝ)*(∫ y,(dysonCountIn S y:ℝ) ∂μ) := by
  let N (y : Fin n → ℝ) := (dysonCountIn S y:ℝ)
  have hN : MemLp N 2 μ := memLp_real_dysonCountIn μ hS
  have hInt : Integrable N μ := hN.integrable (by norm_num)
  have hSqInt : Integrable (fun y => N y^2) μ := by
    simpa only [pow_two,Pi.mul_def] using hN.integrable_mul hN
  have hUpper (y : Fin n → ℝ) : N y^2 ≤ (n:ℝ)*N y := by
    have hLow : 0 ≤ N y := Nat.cast_nonneg _
    have hHigh : N y ≤ (n:ℝ) := by
      dsimp only [N]
      exact_mod_cast (show dysonCountIn S y ≤ n by simpa using dysonCountIn_le_card S y)
    nlinarith
  have hVar := variance_le_expectation_sq hN.aestronglyMeasurable
  have hBound := integral_mono hSqInt (hInt.const_mul (n:ℝ)) hUpper
  rw [integral_const_mul] at hBound
  exact hVar.trans hBound

/-- No determinant or spectral premise is needed for this comparison. -/
theorem variance_gueCountAbove_le_separated_covariance_add_card_window_mean
    {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {b s a : ℝ} (hbs : b ≤ s) (hsa : s ≤ a) :
    variance (fun y => (gueCountAbove s y:ℝ)) μ ≤
      2*|covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ)) μ|+
      6*(n:ℝ)*(∫ y,(dysonCountIn (Ioc b a) y:ℝ) ∂μ) := by
  let Ns (y : Fin n → ℝ) := (gueCountAbove s y:ℝ)
  let Na (y : Fin n → ℝ) := (gueCountAbove a y:ℝ)
  let Nb (y : Fin n → ℝ) := (gueCountAbove b y:ℝ)
  let U (y : Fin n → ℝ) := (dysonCountIn (Ioc s a) y:ℝ)
  let V (y : Fin n → ℝ) := (dysonCountIn (Ioc b s) y:ℝ)
  let M (y : Fin n → ℝ) := (dysonCountIn (Ioc b a) y:ℝ)
  have hNs : MemLp Ns 2 μ := by
    simpa only [Ns,dysonCountIn_Ioi] using memLp_real_dysonCountIn μ (measurableSet_Ioi (a := s))
  have hNa : MemLp Na 2 μ := by
    simpa only [Na,dysonCountIn_Ioi] using memLp_real_dysonCountIn μ (measurableSet_Ioi (a := a))
  have hNb : MemLp Nb 2 μ := by
    simpa only [Nb,dysonCountIn_Ioi] using memLp_real_dysonCountIn μ (measurableSet_Ioi (a := b))
  have hU : MemLp U 2 μ := memLp_real_dysonCountIn μ measurableSet_Ioc
  have hV : MemLp V 2 μ := memLp_real_dysonCountIn μ measurableSet_Ioc
  have hM : MemLp M 2 μ := memLp_real_dysonCountIn μ measurableSet_Ioc
  have hUM : ∀ y,U y ≤ M y := by
    intro y
    dsimp only [U,M]
    exact_mod_cast dysonCountIn_mono_set (show Ioc s a ⊆ Ioc b a from fun _ h => ⟨hbs.trans_lt h.1,h.2⟩) y
  have hVM : ∀ y,V y ≤ M y := by
    intro y
    dsimp only [V,M]
    exact_mod_cast dysonCountIn_mono_set (show Ioc b s ⊆ Ioc b a from fun _ h => ⟨h.1,h.2.trans hsa⟩) y
  have hUpper : variance U μ ≤ (n:ℝ)*(∫ y,M y ∂μ) :=
    (variance_dysonCountIn_le_card_mul_mean μ measurableSet_Ioc).trans
      (mul_le_mul_of_nonneg_left
        (integral_mono (hU.integrable (by norm_num)) (hM.integrable (by norm_num)) hUM) (Nat.cast_nonneg _))
  have hLower : variance V μ ≤ (n:ℝ)*(∫ y,M y ∂μ) :=
    (variance_dysonCountIn_le_card_mul_mean μ measurableSet_Ioc).trans
      (mul_le_mul_of_nonneg_left
        (integral_mono (hV.integrable (by norm_num)) (hM.integrable (by norm_num)) hVM) (Nat.cast_nonneg _))
  have hEqU : Ns-Na=U := funext (real_gueCountAbove_sub_eq_window_count hsa)
  have hEqV : Nb-Ns=V := funext (real_gueCountAbove_sub_eq_window_count hbs)
  have hC : 0 ≤ (n:ℝ)*(∫ y,M y ∂μ) :=
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun _ => Nat.cast_nonneg _))
  have h := variance_middle_le_two_abs_covariance_add_six_window_bound μ hNs hNa hNb hC
    (hEqU ▸ hUpper) (hEqV ▸ hLower)
  simpa only [mul_assoc] using h

end
end AggarwalHuang
