module

public import HalfSpaceKPZ.Polymer.FredholmRowEnvelope
public import HalfSpaceKPZ.Polymer.FredholmFiniteRank
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Integrable column bounds for complex Fredholm determinants -/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Topology

namespace HalfSpaceKPZ.Polymer

private theorem norm_det_le_one_of_row_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i, ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℂ (Fin n))‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp
  let v (i : Fin n) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (M i)
  let A := Matrix.gram ℂ v
  have hA : A.PosSemidef := Matrix.posSemidef_gram ℂ v
  let eigen := hA.isHermitian.eigenvalues
  have heigen (i : Fin n) : 0 ≤ eigen i := hA.eigenvalues_nonneg i
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hTrace : ∑ i, eigen i ≤ (n:ℝ) := by
    have h := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
    change Complex.re (∑ i, ⟪v i,v i⟫_ℂ) = Complex.re (∑ i, (eigen i:ℂ)) at h
    have hRe (i : Fin n) : (⟪v i,v i⟫_ℂ).re = ‖v i‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (v i)
    have he : (∑ i, ‖v i‖^2) = ∑ i, eigen i := by
      simpa only [Complex.re_sum,hRe,Complex.ofReal_re] using h
    rw [← he,← show ∑ _i : Fin n, (1:ℝ) = n from by simp]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [norm_nonneg (v i),hM i]
  have hAM := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n ↦ 1) eigen
    (fun _ _ ↦ zero_le_one) (by simpa using hn') (fun i _ ↦ heigen i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,rpow_one,one_mul] at hAM
  have hProd : ∏ i, eigen i ≤ 1 :=
    (rpow_le_rpow_iff (Finset.prod_nonneg fun i _ ↦ heigen i) zero_le_one (inv_pos.mpr hn')).mp
      (by rw [one_rpow]; exact hAM.trans ((div_le_one hn').mpr hTrace))
  have hDet : A.det = ((∏ i, eigen i : ℝ):ℂ) := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues,Complex.ofReal_prod]
    rfl
  have hMGram : A = (M*Mᴴ)ᵀ := by
    ext i j
    change ⟪v i,v j⟫_ℂ = (M*Mᴴ) j i
    exact inner_matrix_row_row M M i j
  have hMDet : ‖A.det‖ = ‖M.det‖^2 := by
    rw [hMGram,Matrix.det_transpose,Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,Complex.star_def,Complex.norm_conj,pow_two]
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow,← hMDet,hDet,Complex.norm_real,Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ heigen i)]
  exact hProd

/-- Complex Hadamard bound from a bound on each column entry. -/
theorem norm_det_le_prod_sqrt_mul_of_column {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (g : Fin n → ℝ) (hg : ∀ j, 0 ≤ g j) (hM : ∀ i j, ‖M i j‖ ≤ g j) :
    ‖M.det‖ ≤ ∏ j, (√(n:ℝ)*g j) := by
  by_cases hn : n = 0
  · subst n
    simp
  let D (i : Fin n) := √(n:ℝ)*g i
  have hD₀ (i : Fin n) : 0 ≤ D i := mul_nonneg (Real.sqrt_nonneg _) (hg i)
  by_cases hZero : ∃ i, g i = 0
  · obtain ⟨i,hi⟩ := hZero
    have hZ (j : Fin n) : M j i = 0 := norm_le_zero_iff.mp (hi ▸ hM j i)
    rw [Matrix.det_eq_zero_of_column_eq_zero i hZ,norm_zero]
    exact Finset.prod_nonneg fun i _ ↦ hD₀ i
  push Not at hZero
  let W : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ M j i/(D i:ℂ)
  have hD (i : Fin n) : 0 < D i :=
    mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)) ((hg i).lt_of_ne (hZero i).symm)
  have hW (i : Fin n) : ‖(WithLp.toLp 2 (W i) : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq,one_pow]
    have hS : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hEntry (j : Fin n) : ‖W i j‖ ≤ (√(n:ℝ))⁻¹ := by
      change ‖M j i/(D i:ℂ)‖ ≤ _
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (hD i).le]
      apply (div_le_iff₀ (hD i)).2
      rw [show (√(n:ℝ))⁻¹*D i = g i by dsimp only [D]; rw [← mul_assoc,inv_mul_cancel₀ hS.ne',one_mul]]
      exact hM j i
    calc
      _ ≤ ∑ _ : Fin n, ((√(n:ℝ))⁻¹)^2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hEntry j) 2
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n),
          mul_inv_cancel₀ (by exact_mod_cast hn)]
  have hEq : Mᵀ = Matrix.diagonal (fun i ↦ (D i:ℂ))*W := by
    ext i j
    rw [Matrix.diagonal_mul]
    change M j i = (D i:ℂ)*(M j i/(D i:ℂ))
    rw [mul_div_cancel₀ _ (by exact_mod_cast (hD i).ne')]
  rw [← Matrix.det_transpose M,hEq,Matrix.det_mul,norm_mul,Matrix.det_diagonal,norm_prod]
  simp_rw [Complex.norm_real,Real.norm_of_nonneg (hD₀ _)]
  exact (mul_le_mul_of_nonneg_left (norm_det_le_one_of_row_norm W hW)
    (Finset.prod_nonneg fun i _ ↦ hD₀ i)).trans_eq (mul_one _)

private theorem measurable_fredholmPlusKernelDet {X : Type*} [MeasurableSpace X]
    {K : X → X → ℂ} (mK : Measurable (Function.uncurry K)) (n : ℕ) :
    Measurable (fun x : Fin n → X ↦ (Matrix.of fun i j ↦ K (x i) (x j)).det) := by
  have h : Continuous (fun A : Fin n → Fin n → ℂ ↦ (Matrix.of A).det) :=
    Continuous.matrix_det continuous_id
  apply h.measurable.comp
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (Function.uncurry K ∘ fun c : Fin n → X ↦ (c i,c j))
  exact mK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

/-- An integrable column envelope yields an absolutely summable
Hadamard majorant for the complex Fredholm coefficients. -/
theorem norm_fredholmPlusTerm_le_of_columnEnvelope {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℂ)
    (mK : Measurable (Function.uncurry K)) {g : X → ℝ} (ig : Integrable g μ)
    (g₀ : ∀ x, 0 ≤ g x) {S : Set X} (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ‖K x y‖ ≤ g y) (n : ℕ) :
    ‖fredholmPlusTerm μ K n‖ ≤ (((∫ x, g x ∂μ)*Real.exp (1/2))^n)/√(n.factorial:ℝ) := by
  let A := ∫ x, g x ∂μ
  have hA : 0 ≤ A := integral_nonneg g₀
  apply le_trans ?_ (sqrt_nat_pow_div_factorial_le A hA n)
  let ρ : Measure (Fin n → X) := Measure.pi fun _ ↦ μ
  let M (x : Fin n → X) := Matrix.of fun i j ↦ K (x i) (x j)
  let B (x : Fin n → X) := ∏ j, (√(n:ℝ)*g (x j))
  have hρ : ∀ᵐ x ∂ρ, ∀ i, x i ∈ S := ae_all_iff.mpr fun i ↦
    (Measure.tendsto_eval_ae_ae (i := i)).eventually hS
  have hDet : ∀ᵐ x ∂ρ, ‖(M x).det‖ ≤ B x := hρ.mono fun x hx ↦
    norm_det_le_prod_sqrt_mul_of_column _ _ (fun j ↦ g₀ (x j)) (fun i j ↦ hK (x i) (hx i) (x j) (hx j))
  have mD : Measurable (fun x ↦ (M x).det) := measurable_fredholmPlusKernelDet mK n
  have iB : Integrable B ρ := Integrable.fintype_prod fun _ ↦ ig.const_mul _
  have iD : Integrable (fun x ↦ (M x).det) ρ := iB.mono' mD.aestronglyMeasurable hDet
  have hi := (norm_integral_le_integral_norm (fun x ↦ (M x).det) (μ := ρ)).trans
    (integral_mono_ae iD.norm iB hDet)
  have hB : (∫ x, B x ∂ρ) = (√(n:ℝ)*A)^n := by
    simpa only [Fintype.card_fin,integral_const_mul] using
      integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) (fun z ↦ √(n:ℝ)*g z)
  rw [hB] at hi
  change ‖(n.factorial:ℂ)⁻¹*(∫ x, (M x).det ∂ρ)‖ ≤ _
  rw [norm_mul,norm_inv,Complex.norm_natCast,mul_comm,← div_eq_mul_inv,mul_comm A]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)

/-- Limits under a common integrable column envelope commute with the
entire complex Fredholm series. -/
theorem tendsto_fredholmPlusDet_of_columnEnvelope {X J : Type*} [MeasurableSpace X]
    {l : Filter J} [l.IsCountablyGenerated] (μ : Measure X) [SigmaFinite μ]
    (K : J → X → X → ℂ) (L : X → X → ℂ)
    (mK : ∀ᶠ j in l, Measurable (Function.uncurry (K j))) {g : X → ℝ}
    (ig : Integrable g μ) (g₀ : ∀ x, 0 ≤ g x) {S : Set X} (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hK : ∀ᶠ j in l, ∀ x ∈ S, ∀ y ∈ S, ‖K j x y‖ ≤ g y)
    (hL : ∀ x ∈ S, ∀ y ∈ S, Tendsto (fun j ↦ K j x y) l (𝓝 (L x y))) :
    Tendsto (fun j ↦ fredholmPlusDet μ (K j)) l (𝓝 (fredholmPlusDet μ L)) := by
  have hA : 0 ≤ ∫ x, g x ∂μ := integral_nonneg g₀
  unfold fredholmPlusDet
  refine tendsto_tsum_of_dominated_convergence
    (summable_pow_div_sqrt_factorial ((∫ x, g x ∂μ)*Real.exp (1/2)) (by positivity)) ?_ ?_
  · intro n
    let ρ : Measure (Fin n → X) := Measure.pi fun _ ↦ μ
    let B (x : Fin n → X) := ∏ i, (√(n:ℝ)*g (x i))
    have hρ : ∀ᵐ x ∂ρ, ∀ i, x i ∈ S := ae_all_iff.mpr fun i ↦
      (Measure.tendsto_eval_ae_ae (i := i)).eventually hS
    unfold fredholmPlusTerm
    apply Tendsto.const_mul
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact mK.mono fun _ hm ↦ (measurable_fredholmPlusKernelDet hm n).aestronglyMeasurable
    · exact hK.mono fun j hj ↦ hρ.mono fun x hx ↦ norm_det_le_prod_sqrt_mul_of_column
        (Matrix.of fun i k ↦ K j (x i) (x k)) (fun i ↦ g (x i)) (fun _ ↦ g₀ _)
        (fun i k ↦ hj (x i) (hx i) (x k) (hx k))
    · exact Integrable.fintype_prod fun _ ↦ ig.const_mul _
    · apply hρ.mono
      intro x hx
      have hd : Continuous (fun M : Fin n → Fin n → ℂ ↦ (Matrix.of M).det) :=
        Continuous.matrix_det continuous_id
      apply hd.continuousAt.tendsto.comp
      exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hL (x i) (hx i) (x j) (hx j)
  · filter_upwards [mK,hK] with j hm hj n
    exact norm_fredholmPlusTerm_le_of_columnEnvelope μ (K j) hm ig g₀ hS hj n

end HalfSpaceKPZ.Polymer
