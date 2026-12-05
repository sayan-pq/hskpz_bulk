module

public import HalfSpaceKPZ.Polymer.AiryFeatureLipschitz
public import HalfSpaceKPZ.Polymer.AiryRankedLowerTail

/-! # Airy determinants for two or more points in a short interval -/

noncomputable section
public section

open Filter Finset Matrix MeasureTheory Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

private theorem det_gram_update_sub_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (v : Fin n → E) {p q : Fin n} (hpq : p ≠ q) :
    (Matrix.gram ℝ (Function.update v p (v p-v q))).det = (Matrix.gram ℝ v).det := by
  let G := Matrix.gram ℝ v
  let R := G.updateRow p (G p + (-1:ℝ) • G q)
  let D := R.updateCol p (R.col p + (-1:ℝ) • R.col q)
  have hR : R.det = G.det := det_updateRow_add_smul_self G hpq _
  have hD : D.det = R.det := det_updateCol_add_smul_self R hpq _
  suffices h : Matrix.gram ℝ (Function.update v p (v p-v q)) = D by
    rw [h,hD,hR]
  ext a b
  by_cases ha : a = p
  · subst a
    by_cases hb : b = p
    · subst b
      simp [D,R,G,Matrix.gram_apply,Matrix.col,Matrix.updateRow_apply,
        Function.update,Pi.add_apply]
      rw [← real_inner_self_eq_norm_sq (v p-v q),inner_sub_left,inner_sub_right,inner_sub_right,
        real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
      ring
    · simp [D,R,G,Matrix.gram_apply,Matrix.col,Matrix.updateRow_apply,
        Function.update,Pi.add_apply,hb,inner_sub_left]
      ring
  · by_cases hb : b = p
    · subst b
      simp [D,R,G,Matrix.gram_apply,Matrix.col,Matrix.updateRow_apply,
        Function.update,Pi.add_apply,ha,inner_sub_right]
      ring
    · simp [D,R,G,Matrix.gram_apply,Matrix.col,Matrix.updateRow_apply,Function.update,ha,hb]

/-- Subtracting a second vector before applying Gram's determinant bound
retains the squared separation of the two selected vectors. -/
theorem det_realGram_le_sq_sub_mul_prod_sq_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (v : Fin n → E) {p q : Fin n} (hpq : p ≠ q) :
    (Matrix.gram ℝ v).det ≤ ‖v p-v q‖^2 * ∏ a ∈ univ \ {p}, ‖v a‖^2 := by
  let w := Function.update v p (v p-v q)
  rw [← det_gram_update_sub_self v hpq]
  refine (det_realGram_le_prod_sq_norm w).trans_eq ?_
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ p)]
  simp only [w,Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (by simpa using (mem_sdiff.mp hj).2)]

/-- A short interval forces a squared spatial separation in every Airy
kernel determinant having two or more arguments in that interval. -/
theorem exists_airyKernelDet_short_interval_bound (L : ℝ) : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
    ∀ (n : ℕ) (a b : ℝ), L ≤ a → a ≤ b → ∀ x : Fin (n+2) → ℝ,
      (∀ i, x i ∈ Ioc a b) →
      ‖(Matrix.of fun i j ↦ airyKernel (x i) (x j)).det‖ ≤ C*(b-a)^2*B^(n+1) := by
  obtain ⟨C,hC,hLip⟩ := exists_norm_airyFeature_sub_le L
  let B := airyDiagonalBound L
  have hB : 0 ≤ B := by unfold B airyDiagonalBound; positivity
  refine ⟨C^2,B,sq_nonneg _,hB,?_⟩
  intro n a b hLa hab x hx
  let v := airyFeature ∘ x
  have hG : Matrix.of (fun i j ↦ airyKernel (x i) (x j)) = Matrix.gram ℝ v := by
    ext i j
    exact airyKernel_eq_inner (x i) (x j)
  rw [hG,Real.norm_of_nonneg (Matrix.posSemidef_gram ℝ v).det_nonneg]
  have hD := det_realGram_le_sq_sub_mul_prod_sq_norm v (p := 0) (q := 1) (by simp)
  have hLx (j : Fin (n+2)) : L ≤ x j := hLa.trans (hx j).1.le
  have hDiff : ‖v 0-v 1‖^2 ≤ C^2*(b-a)^2 := by
    have ha : |x 0-x 1| ≤ b-a := abs_le.mpr ⟨by linarith [(hx 0).1,(hx 1).2],
      by linarith [(hx 1).1,(hx 0).2]⟩
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hLip _ _ (hLx 0) (hLx 1)).trans
      (mul_le_mul_of_nonneg_left ha hC)) _
  have hElem (j : Fin (n+2)) : ‖v j‖^2 ≤ B := by
    apply (norm_airyFeature_sq_le _).trans
    unfold B airyDiagonalBound
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hLx j]))
      (sq_nonneg _)) (by norm_num)
  have hProd : (∏ j ∈ univ \ {0}, ‖v j‖^2) ≤ B^(n+1) := by
    calc
      _ ≤ ∏ _j ∈ (univ \ {0} : Finset (Fin (n+2))), B :=
        Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) (fun j _ ↦ hElem j)
      _ = _ := by rw [Finset.prod_const,Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
  exact hD.trans (mul_le_mul hDiff hProd (Finset.prod_nonneg (fun _ _ ↦ sq_nonneg _)) (by positivity))

/-- Fredholm coefficients at order two or higher have two additional
powers of interval length from the Airy determinant's diagonal zero. -/
theorem exists_fredholmTerm_airy_short_interval_bound (L : ℝ) : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
    ∀ (n : ℕ) (a b : ℝ), L ≤ a → a ≤ b →
      ‖fredholmTerm (volume.restrict (Ioc a b)) airyKernel (n+2)‖ ≤
        C*B^(n+1)*(b-a)^(n+4)/((n+2).factorial:ℝ) := by
  obtain ⟨C,B,hC,hB,hD⟩ := exists_airyKernelDet_short_interval_bound L
  refine ⟨C,B,hC,hB,fun n a b hLa hab ↦ ?_⟩
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ρ : Measure (Fin (n+2) → ℝ) := Measure.pi (fun _ ↦ μ)
  let D (x : Fin (n+2) → ℝ) := (Matrix.of fun i j ↦ airyKernel (x i) (x j)).det
  let G := C*(b-a)^2*B^(n+1)
  have mD : Measurable D := measurable_fredholmKernelDet measurable_airyKernel _
  have hG : ∀ᵐ x ∂ρ, ‖D x‖ ≤ G := by
    have hI : ∀ᵐ x ∂ρ, ∀ i, x i ∈ Ioc a b := ae_all_iff.mpr fun i ↦
      (Measure.tendsto_eval_ae_ae (i := i)).eventually (ae_restrict_mem measurableSet_Ioc)
    exact hI.mono fun x hx ↦ hD n a b hLa hab x hx
  have iG : Integrable (fun _ ↦ G) ρ := integrable_const _
  have iD : Integrable D ρ := iG.mono' mD.aestronglyMeasurable hG
  have hBound := (norm_integral_le_integral_norm D (μ := ρ)).trans (integral_mono_ae iD.norm iG hG)
  have hvol : ρ.real univ = (b-a)^(n+2) := by
    unfold Measure.real ρ
    rw [Measure.pi_univ]
    simp only [prod_const,card_univ,Fintype.card_fin,μ,Measure.restrict_apply_univ,Real.volume_Ioc,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [integral_const,hvol] at hBound
  change ‖((-1:ℝ)^(n+2)/((n+2).factorial:ℝ))*(∫ x, D x ∂ρ)‖ ≤ _
  rw [norm_mul,norm_div,norm_pow,norm_neg,norm_one,one_pow,Real.norm_of_nonneg (by positivity :
    0 ≤ ((n+2).factorial:ℝ))]
  refine (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq ?_
  dsimp only [G,smul_eq_mul]
  rw [show n+4 = (n+2)+2 by omega,pow_add]
  ring

end HalfSpaceKPZ.Polymer
