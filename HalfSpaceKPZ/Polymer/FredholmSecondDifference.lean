module

public import HalfSpaceKPZ.Polymer.FredholmGramSeries

/-! # Quadratic bound for the second difference in the deletion rate -/

public section

open MeasureTheory Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem fredholmTerm_scale_observation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    fredholmTerm (ENNReal.ofReal c • μ) K n = c^n*fredholmTerm μ K n := by
  let _ : SigmaFinite (ENNReal.ofReal c • μ) := SMul.sigmaFinite c.toNNReal
  have hPi : Measure.pi (fun _ : Fin n ↦ ENNReal.ofReal c • μ) =
      (ENNReal.ofReal c)^n • Measure.pi (fun _ : Fin n ↦ μ) := by
    apply Measure.pi_eq
    intro s _
    simp only [smul_apply,smul_eq_mul,Measure.pi_pi,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [fredholmTerm,fredholmTerm,hPi,integral_smul_measure,← ENNReal.ofReal_pow hc.le,
    ENNReal.toReal_ofReal (pow_nonneg hc.le _),smul_eq_mul]
  ring

/-- The second difference between full, half, and zero deletion cancels
the constant and linear Fredholm coefficients. A geometric bound on
the remaining coefficients bounds the whole difference. -/
theorem gramFredholmDet_secondDifference_le_of_tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ) {M C : ℝ} (hM : 0 ≤ M)
    (hTrace : M < 1) (hTail : ∀ n : ℕ, ‖fredholmTerm μ K (n+2)‖ ≤ C*M^n) :
    1-2*gramFredholmDet (ENNReal.ofReal (1/2) • μ) K+gramFredholmDet μ K ≤ C/(1-M) := by
  let ν := ENNReal.ofReal (1/2) • μ
  let f := fredholmTerm μ K
  let u := fredholmTerm ν K
  let w (n : ℕ) := f n-2*u n
  have hGeom : Summable (fun n : ℕ ↦ M^n) := summable_geometric_of_lt_one hM hTrace
  have hAbsTail : Summable (fun n : ℕ ↦ ‖f (n+2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hTail (hGeom.mul_left C)
  have hAbs : Summable (fun n : ℕ ↦ ‖f n‖) := by
    rw [← summable_nat_add_iff 2]
    exact hAbsTail
  have hf : Summable f := hAbs.of_norm
  have huEq (n : ℕ) : u n = (1/2:ℝ)^n*f n :=
    fredholmTerm_scale_observation μ K (by norm_num) n
  have hu : Summable u := Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
    rw [huEq,norm_mul,Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))) hAbs)
  have hw : Summable w := hf.sub (hu.mul_left 2)
  have hw₁ : Summable (fun n ↦ w (n+1)) := hw.comp_injective Nat.succ_injective
  have hw₂ : Summable (fun n ↦ w (n+2)) := hw₁.comp_injective Nat.succ_injective
  have hC (n : ℕ) : w n = (1-2*(1/2:ℝ)^n)*f n := by
    dsimp only [w]
    rw [huEq]
    ring
  have h₀ : w 0 = -1 := by simp only [w,f,u,fredholmTerm_zero]; norm_num
  have h₁ : w 1 = 0 := by rw [hC]; norm_num
  have hS : 1-2*gramFredholmDet ν K+gramFredholmDet μ K = ∑' n, w (n+2) := by
    have h := calc
      (∑' n, w n) = (∑' n, f n)-2*(∑' n, u n) := by
        rw [Summable.tsum_sub hf (hu.mul_left 2),tsum_mul_left]
      _ = gramFredholmDet μ K-2*gramFredholmDet ν K := rfl
    rw [hw.tsum_eq_zero_add,h₀,hw₁.tsum_eq_zero_add,h₁,zero_add] at h
    linarith
  change 1-2*gramFredholmDet ν K+gramFredholmDet μ K ≤ C/(1-M)
  rw [hS]
  calc
    _ ≤ ∑' n : ℕ, C*M^n := hw₂.tsum_le_tsum (fun n ↦ ?_) (hGeom.mul_left _)
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hM hTrace,div_eq_mul_inv]
  have hPow : (1/2:ℝ)^(n+2) ≤ 1/4 := by
    rw [pow_add]
    norm_num
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have h₀' : 0 ≤ 1-2*(1/2:ℝ)^(n+2) := by linarith
  have h₁' : 1-2*(1/2:ℝ)^(n+2) ≤ 1 := sub_le_self _ (by positivity)
  rw [hC]
  calc
    _ ≤ ‖f (n+2)‖ := (mul_le_mul_of_nonneg_left (le_norm_self _) h₀').trans
      (mul_le_of_le_one_left (norm_nonneg _) h₁')
    _ ≤ _ := hTail n


/-- The second coefficient bounds the deletion second difference from
below when the higher coefficients are small. -/
theorem gramFredholmDet_secondDifference_ge_term_two_sub_tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ) {M C : ℝ} (hM : 0 ≤ M)
    (hTrace : M < 1) (hTail : ∀ n : ℕ, ‖fredholmTerm μ K (n+3)‖ ≤ C*M^n) :
    fredholmTerm μ K 2 / 2 - C/(1-M) ≤
      1-2*gramFredholmDet (ENNReal.ofReal (1/2) • μ) K+gramFredholmDet μ K := by
  let f := fredholmTerm μ K
  let ν := ENNReal.ofReal (1/2) • μ
  let u := fredholmTerm ν K
  let w (n : ℕ) := (1-2*(1/2:ℝ)^n)*f n
  have hGeom : Summable (fun n : ℕ ↦ M^n) := summable_geometric_of_lt_one hM hTrace
  have hAbs : Summable (fun n ↦ ‖f n‖) := by
    rw [← summable_nat_add_iff 3]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hTail (hGeom.mul_left C)
  have hf : Summable f := hAbs.of_norm
  have hU (n : ℕ) : u n = (1/2:ℝ)^n*f n := fredholmTerm_scale_observation μ K (by norm_num) n
  have hu : Summable u := Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
    rw [hU,norm_mul,Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))) hAbs)
  have hW (n : ℕ) : w n = f n-2*u n := by dsimp only [w]; rw [hU]; ring
  have hw : Summable w := (hf.sub (hu.mul_left 2)).congr fun n ↦ (hW n).symm
  have hw₁ : Summable (fun n ↦ w (n+1)) := (summable_nat_add_iff 1).mpr hw
  have hw₂ : Summable (fun n ↦ w (n+2)) := (summable_nat_add_iff 2).mpr hw
  have hw₃ : Summable (fun n ↦ w (n+3)) := (summable_nat_add_iff 3).mpr hw
  have h₀ : w 0 = -1 := by rw [hW]; simp only [f,u,fredholmTerm_zero]; norm_num
  have h₁ : w 1 = 0 := by norm_num [w]
  have h2 : w 2 = f 2/2 := by norm_num [w]; ring
  have hS : 1-2*gramFredholmDet ν K+gramFredholmDet μ K = f 2/2+∑' n, w (n+3) := by
    have h := calc
      (∑' n, w n) = (∑' n, f n)-2*(∑' n, u n) := by
        simp_rw [hW]
        rw [Summable.tsum_sub hf (hu.mul_left 2),tsum_mul_left]
      _ = gramFredholmDet μ K-2*gramFredholmDet ν K := rfl
    rw [hw.tsum_eq_zero_add,h₀,hw₁.tsum_eq_zero_add,h₁,zero_add,hw₂.tsum_eq_zero_add,h2] at h
    linarith
  have hB (n : ℕ) : -(C*M^n) ≤ w (n+3) := by
    have hpow : (1/2:ℝ)^(n+3) ≤ 1/8 := by
      rw [pow_add]
      norm_num
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have h₀' : 0 ≤ 1-2*(1/2:ℝ)^(n+3) := by linarith
    have h₁' : 1-2*(1/2:ℝ)^(n+3) ≤ 1 := sub_le_self _ (by positivity)
    have hh : ‖w (n+3)‖ ≤ C*M^n := by
      dsimp only [w]
      rw [norm_mul, Real.norm_of_nonneg h₀']
      exact (mul_le_of_le_one_left (norm_nonneg _) h₁').trans (hTail n)
    rw [Real.norm_eq_abs] at hh
    exact (abs_le.mp hh).1
  have hL := (hGeom.mul_left C).neg.tsum_le_tsum hB hw₃
  rw [tsum_neg,tsum_mul_left,tsum_geometric_of_lt_one hM hTrace] at hL
  change f 2/2-C/(1-M) ≤ 1-2*gramFredholmDet ν K+gramFredholmDet μ K
  rw [hS]
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using add_le_add (le_refl (f 2 * (2:ℝ)⁻¹)) hL

end HalfSpaceKPZ.Polymer
