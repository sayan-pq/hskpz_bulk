module

public import HalfSpaceKPZ.Polymer.FredholmGramSeries
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Exponential

/-! # Absolute Fredholm convergence for nonsymmetric kernels -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped BigOperators InnerProductSpace Matrix Nat Topology

namespace HalfSpaceKPZ.Polymer

/-- A determinant bound by the product of Euclidean row norms. -/
theorem abs_det_le_prod_euclidean_row_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| ≤ ∏ i, ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℝ (Fin n))‖ := by
  let v (i : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M i)
  have hm : Matrix.gram ℝ v = M * Mᵀ := by
    ext i j
    rw [Matrix.gram_apply]
    rw [inner_matrix_row_row]
    simp [Matrix.mul_apply,Matrix.transpose_apply,mul_comm]
  have h := det_realGram_le_prod_sq_norm v
  rw [hm,Matrix.det_mul,Matrix.det_transpose,← pow_two,Finset.prod_pow] at h
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])

/-- A pointwise exponential-series majorant for the Hadamard factors. -/
theorem sqrt_nat_pow_div_factorial_le (A : ℝ) (hA : 0 ≤ A) (n : ℕ) :
    (A*√(n:ℝ))^n/(n ! : ℝ) ≤ (A*Real.exp (1/2))^n/√(n ! : ℝ) := by
  have hF : 0 < (n !:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n) n
  have hsq : (√(n:ℝ)^n / √(n !:ℝ))^2 ≤ (Real.exp (1/2)^n)^2 := by
    rw [div_pow,pow_right_comm _ n 2,Real.sq_sqrt (Nat.cast_nonneg n),Real.sq_sqrt hF.le,
      ← pow_mul,← Real.exp_natCast_mul]
    convert h using 2
    push_cast
    ring
  have hs := (sq_le_sq₀ (by positivity : 0 ≤ √(n:ℝ)^n / √(n !:ℝ)) (by positivity)).mp hsq
  have hden : n ! = √(n !:ℝ)*√(n !:ℝ) := by rw [← pow_two,Real.sq_sqrt hF.le]
  simp only [mul_pow,mul_div_assoc]
  have he : (√(n:ℝ))^n/(n !:ℝ) = (√(n:ℝ)^n / √(n !:ℝ))/√(n !:ℝ) := by
    rw [div_div,← hden]
  rw [he]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (by positivity)) (by positivity)

theorem summable_pow_div_sqrt_factorial (D : ℝ) (hD : 0 ≤ D) :
    Summable (fun n : ℕ => D^n/√(n !:ℝ)) := by
  refine summable_of_ratio_norm_eventually_le (r := (1/2:ℝ)) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop ⌈4*D^2⌉₊] with n hn
  have hF : 0 < (n !:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hn' : 4*D^2 ≤ (n:ℝ)+1 := (Nat.le_ceil (4*D^2)).trans (by exact_mod_cast Nat.le_succ_of_le hn)
  have hroot : 2*D ≤ √((n:ℝ)+1) :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith)
  have hL : 0 < √((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have hR : 0 < √(n !:ℝ) := Real.sqrt_pos.2 hF
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.sqrt_mul (by positivity),pow_succ]
  apply (div_le_iff₀ (mul_pos hL hR)).2
  rw [show (1/2)*(D^n/√(n !:ℝ))*(√((n:ℝ)+1)*√(n !:ℝ)) =
      D^n*(√((n:ℝ)+1)/2) by field_simp [hR.ne']]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem norm_kernelDet_le_rowEnvelope {X : Type*} (K : X → X → ℝ)
    {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) {S : Set X} (hK : ∀ x ∈ S, ∀ y ∈ S, ‖K x y‖ ≤ g x)
    {n : ℕ} (x : Fin n → X) (hx : ∀ i, x i ∈ S) :
    ‖(Matrix.of fun i j => K (x i) (x j)).det‖ ≤ ∏ i, (√(n:ℝ)*g (x i)) := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => K (x i) (x j)
  have hrow (i : Fin n) :
      ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℝ (Fin n))‖ ≤ √(n:ℝ)*g (x i) := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hg (x i)))).mp ?_
    rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    calc
      _ ≤ ∑ _ : Fin n, g (x i)^2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hK (x i) (hx i) (x j) (hx j)) 2
      _ = _ := by simp [nsmul_eq_mul]
  rw [Real.norm_eq_abs]
  exact (abs_det_le_prod_euclidean_row_norm M).trans
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hrow i))

/-- Finite kernel determinants are measurable on the product space. -/
theorem measurable_fredholmKernelDet {X : Type*} [MeasurableSpace X] {K : X → X → ℝ}
    (mK : Measurable (Function.uncurry K)) (n : ℕ) :
    Measurable (fun x : Fin n → X => (Matrix.of fun i j => K (x i) (x j)).det) := by
  have hCont : Continuous (fun A : Fin n → Fin n → ℝ => (Matrix.of A).det) :=
    Continuous.matrix_det continuous_id
  apply hCont.measurable.comp
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (Function.uncurry K ∘ fun c : Fin n → X => (c i,c j))
  exact mK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

/-- An integrable bound on every matrix row of a measurable kernel is
enough for a factorial bound on its Fredholm coefficients. -/
theorem norm_fredholmTerm_le_of_rowEnvelope {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ)
    (mK : Measurable (Function.uncurry K)) {g : X → ℝ} (hi : Integrable g μ)
    (hg : ∀ x, 0 ≤ g x) {S : Set X} (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ‖K x y‖ ≤ g x) (n : ℕ) :
    ‖fredholmTerm μ K n‖ ≤ (((∫ x, g x ∂μ)*Real.exp (1/2))^n)/√(n !:ℝ) := by
  let A := ∫ x, g x ∂μ
  have hA : 0 ≤ A := integral_nonneg hg
  apply le_trans ?_ (sqrt_nat_pow_div_factorial_le A hA n)
  let ρ : Measure (Fin n → X) := Measure.pi fun _ => μ
  let M (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => K (x i) (x j)
  let B (x : Fin n → X) := ∏ i, (√(n:ℝ)*g (x i))
  have hρ : ∀ᵐ x ∂ρ, ∀ i, x i ∈ S := ae_all_iff.mpr fun i =>
    (Measure.tendsto_eval_ae_ae (i := i)).eventually hS
  have hdet : ∀ᵐ x ∂ρ, ‖(M x).det‖ ≤ B x := by
    filter_upwards [hρ] with x hx
    exact norm_kernelDet_le_rowEnvelope K hg hK x hx
  have mD : Measurable (fun x => (M x).det) := measurable_fredholmKernelDet mK n
  have hiB : Integrable B ρ := Integrable.fintype_prod fun _ => hi.const_mul _
  have hiD : Integrable (fun x => (M x).det) ρ :=
    hiB.mono' mD.aestronglyMeasurable hdet
  have hh := (norm_integral_le_integral_norm (fun x => (M x).det) (μ := ρ)).trans
    (integral_mono_ae hiD.norm hiB hdet)
  have hBint : (∫ x, B x ∂ρ) = (√(n:ℝ)*A)^n := by
    simpa only [Fintype.card_fin,integral_const_mul] using
      integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) (fun z => √(n:ℝ)*g z)
  rw [hBint] at hh
  change ‖((-1:ℝ)^n/(n !))*∫ x, (M x).det ∂ρ‖ ≤ _
  rw [norm_mul,norm_div,norm_pow,norm_neg,norm_one,one_pow,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n !:ℝ)),one_div,mul_comm,← div_eq_mul_inv]
  rw [mul_comm A]
  exact div_le_div_of_nonneg_right hh (by positivity)

/-- Absolute Fredholm convergence from an integrable row envelope. -/
theorem summable_norm_fredholmTerm_of_rowEnvelope {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ)
    (mK : Measurable (Function.uncurry K)) {g : X → ℝ} (hi : Integrable g μ)
    (hg : ∀ x, 0 ≤ g x) {S : Set X} (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ‖K x y‖ ≤ g x) :
    Summable (fun n => ‖fredholmTerm μ K n‖) := by
  have hA : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg
  refine (summable_pow_div_sqrt_factorial ((∫ x, g x ∂μ)*Real.exp (1/2)) (by positivity)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_fredholmTerm_le_of_rowEnvelope μ K mK hi hg hS hK)

/-- Fredholm limits under a common integrable row envelope. -/
theorem tendsto_fredholmDet_of_rowEnvelope {X J : Type*} [MeasurableSpace X]
    {l : Filter J} [l.IsCountablyGenerated] (μ : Measure X) [SigmaFinite μ]
    (K : J → X → X → ℝ) (L : X → X → ℝ)
    (mK : ∀ᶠ j in l, Measurable (Function.uncurry (K j))) {g : X → ℝ}
    (hi : Integrable g μ) (hg : ∀ x, 0 ≤ g x) {S : Set X} (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hK : ∀ᶠ j in l, ∀ x ∈ S, ∀ y ∈ S, ‖K j x y‖ ≤ g x)
    (hL : ∀ x ∈ S, ∀ y ∈ S, Tendsto (fun j => K j x y) l (𝓝 (L x y))) :
    Tendsto (fun j => gramFredholmDet μ (K j)) l (𝓝 (gramFredholmDet μ L)) := by
  have hA : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg
  unfold gramFredholmDet
  refine tendsto_tsum_of_dominated_convergence
    (summable_pow_div_sqrt_factorial ((∫ x, g x ∂μ)*Real.exp (1/2)) (by positivity)) ?_ ?_
  · intro n
    let ρ : Measure (Fin n → X) := Measure.pi fun _ => μ
    let B (x : Fin n → X) := ∏ i, (√(n:ℝ)*g (x i))
    have hρ : ∀ᵐ x ∂ρ, ∀ i, x i ∈ S := ae_all_iff.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (i := i)).eventually hS
    unfold fredholmTerm
    apply Tendsto.const_mul
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact mK.mono fun j hm => (measurable_fredholmKernelDet hm n).aestronglyMeasurable
    · exact hK.mono fun j hj => hρ.mono (fun x hx => norm_kernelDet_le_rowEnvelope (K j) hg hj x hx)
    · exact Integrable.fintype_prod fun _ => hi.const_mul _
    · apply hρ.mono
      intro x hx
      have hd : Continuous (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det) :=
        Continuous.matrix_det continuous_id
      apply hd.continuousAt.tendsto.comp
      exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hL (x i) (hx i) (x j) (hx j)
  · filter_upwards [mK,hK] with j hm hj n
    exact norm_fredholmTerm_le_of_rowEnvelope μ (K j) hm hi hg hS hj n

end HalfSpaceKPZ.Polymer
