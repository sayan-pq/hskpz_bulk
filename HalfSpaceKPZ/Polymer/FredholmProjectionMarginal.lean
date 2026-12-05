module

public import HalfSpaceKPZ.Polymer.FredholmFiniteGram
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Marginals of finite projection determinant densities -/

noncomputable section
public section

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace

namespace HalfSpaceKPZ.Polymer

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]

private theorem integral_feature_quadratic (μ : Measure X) (f : ι → X → ℝ)
    (hf : ∀ i j, Integrable (fun x ↦ f i x * f j x) μ)
    (hCov : finiteFeatureCovariance μ f = 1) (A : Matrix ι ι ℝ) :
    let row (x : X) : Matrix Unit ι ℝ := Matrix.of fun _ i ↦ f i x
    (∫ x, (row x * A * (row x)ᵀ) () () ∂μ) = A.trace := by
  intro row
  have eq (x : X) : (row x * A * (row x)ᵀ) () () =
      ∑ j, ∑ i, A i j * (f i x * f j x) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, row, Matrix.of_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have cov (i j : ι) : ∫ x, f i x * f j x ∂μ = (1 : Matrix ι ι ℝ) i j := by
    exact congrArg (fun B : Matrix ι ι ℝ ↦ B i j) hCov
  have integrable (i j : ι) : Integrable (fun x ↦ A i j * (f i x * f j x)) μ :=
    (hf i j).const_mul _
  simp_rw [eq]
  rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun i _ ↦ integrable i j))]
  simp_rw [integral_finsetSum _ (fun i _ ↦ integrable i _), integral_const_mul, cov]
  simp [Matrix.trace, Matrix.diag, Matrix.one_apply]

/-- Integrating a coordinate out of the determinant of an orthogonal
projection kernel multiplies the smaller determinant by the remaining rank. -/
theorem integral_finiteFeatureKernel_det_one_more (μ : Measure X) (f : ι → X → ℝ)
    (hf : ∀ i j, Integrable (fun x ↦ f i x * f j x) μ)
    (hCov : finiteFeatureCovariance μ f = 1) (m : ℕ) (y : Fin m → X) :
    let K := finiteFeatureKernel f
    (∫ x, (Matrix.of fun i j : Fin (m+1) ↦ K (Fin.cons (α := fun _ ↦ X) x y i) (Fin.cons (α := fun _ ↦ X) x y j)).det ∂μ) =
      ((Fintype.card ι : ℝ) - (m : ℝ)) * (Matrix.of fun i j ↦ K (y i) (y j)).det := by
  intro K
  let F : Matrix (Fin m) ι ℝ := Matrix.of fun i j ↦ f j (y i)
  let D := F * Fᵀ
  let row (x : X) : Matrix Unit ι ℝ := Matrix.of fun _ i ↦ f i x
  let blocks (x : X) := Matrix.fromBlocks (row x * (row x)ᵀ) (row x * Fᵀ) (F * (row x)ᵀ) D
  let e : Unit ⊕ Fin m ≃ Fin (m+1) :=
    Equiv.ofBijective (Sum.elim (fun _ : Unit ↦ 0) Fin.succ) (by
      constructor
      · intro a b h
        cases a <;> cases b <;> simp_all [eq_comm]
      · intro i
        refine Fin.cases ⟨Sum.inl (), rfl⟩ (fun j ↦ ⟨Sum.inr j, rfl⟩) i)
  have hInl (u : Unit) : e (Sum.inl u) = 0 := rfl
  have hInr (i : Fin m) : e (Sum.inr i) = i.succ := rfl
  have hBlocks (x : X) : blocks x =
      (Matrix.of fun i j : Fin (m+1) ↦ K (Fin.cons (α := fun _ ↦ X) x y i) (Fin.cons (α := fun _ ↦ X) x y j)).submatrix e e := by
    ext i j
    cases i <;> cases j <;>
      simp [blocks, hInl, hInr, F, D, row, K, finiteFeatureKernel,
        Matrix.mul_apply, Function.swap]
  have hD : (Matrix.of fun i j ↦ K (y i) (y j)) = D := by
    ext i j
    simp [K, D, F, finiteFeatureKernel, Matrix.mul_apply]
  simp_rw [← Matrix.det_submatrix_equiv_self e, ← hBlocks]
  rw [hD]
  by_cases hUnit : IsUnit D.det
  · let : Invertible D := ((Matrix.isUnit_iff_isUnit_det D).2 hUnit).invertible
    let P : Matrix ι ι ℝ := 1 - Fᵀ * ⅟D * F
    have hSchur (x : X) : (blocks x).det = D.det * (row x * P * (row x)ᵀ) () () := by
      unfold blocks
      rw [Matrix.det_fromBlocks₂₂]
      congr 1
      rw [Matrix.det_unique]
      simp only [P, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
    simp_rw [hSchur]
    rw [integral_const_mul, integral_feature_quadratic μ f hf hCov P, mul_comm]
    congr 1
    unfold P
    rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_mul_comm (Fᵀ * ⅟D) F,
      ← Matrix.mul_assoc, show F * Fᵀ = D from rfl, mul_invOf_self, Matrix.trace_one, Fintype.card_fin]
  · have hzero : D.det = 0 := not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr hUnit)
    have hNot : ¬ Function.Injective D.mulVec := by
      intro h
      exact hUnit ((Matrix.isUnit_iff_isUnit_det D).mp (Matrix.mulVec_injective_iff_isUnit.mp h))
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hNot
    let v := a-b
    have hv : v ≠ 0 := sub_ne_zero.mpr hne
    have hDv : D *ᵥ v = 0 := by simp [v, Matrix.mulVec_sub, hab]
    have hFv : Fᵀ *ᵥ v = 0 := by
      apply dotProduct_self_eq_zero.mp
      rw [Matrix.dotProduct_transpose_mulVec F (Fᵀ *ᵥ v) v, Matrix.mulVec_mulVec]
      rw [show F * Fᵀ = D from rfl, hDv, dotProduct_zero]
    let w : Unit ⊕ Fin m → ℝ := Sum.elim 0 v
    have hw : w ≠ 0 := by
      intro h
      apply hv
      exact congrArg (fun u : Unit ⊕ Fin m → ℝ ↦ u ∘ Sum.inr) h
    have hBlock0 (x : X) : (blocks x).det = 0 := by
      by_contra h
      have hInj := Matrix.mulVec_injective_of_det_ne_zero h
      apply hw
      apply hInj
      rw [Matrix.mulVec_zero]
      unfold blocks
      rw [Matrix.fromBlocks_mulVec]
      simp [w, ← Matrix.mulVec_mulVec, hFv, hDv]
    simp [hBlock0, hzero]

/-- The determinant density for an ordered tuple of points. -/
@[expose] def kernelDetMeasure (μ : Measure X) (K : X → X → ℝ) (n : ℕ) :
    Measure (Fin n → X) :=
  (Measure.pi fun _ ↦ μ).withDensity fun x ↦
    ENNReal.ofReal (Matrix.of fun i j ↦ K (x i) (x j)).det

omit [DecidableEq ι] in
theorem measurable_finiteFeatureKernelDet (f : ι → X → ℝ)
    (mf : ∀ i, Measurable (f i)) (m : ℕ) :
    Measurable (fun x : Fin m → X ↦ (Matrix.of fun i j ↦ finiteFeatureKernel f (x i) (x j)).det) := by
  apply Continuous.measurable (f := fun A : Fin m → Fin m → ℝ ↦ (Matrix.of A).det)
    (by fun_prop) |>.comp
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact Finset.measurable_fun_sum _ fun a _ ↦
    ((mf a).comp (measurable_pi_apply i)).mul ((mf a).comp (measurable_pi_apply j))

omit [MeasurableSpace X] [DecidableEq ι] in
theorem finiteFeatureKernelDet_bounds (f : ι → X → ℝ) {m : ℕ} (z : Fin m → X) :
    let det := (Matrix.of fun i j ↦ finiteFeatureKernel f (z i) (z j)).det
    0 ≤ det ∧ det ≤ ∏ j, ∑ i, f i (z j)^2 := by
  intro det
  let v (x : X) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ f i x)
  have hGram : (Matrix.of fun i j ↦ finiteFeatureKernel f (z i) (z j)) = Matrix.gram ℝ (v ∘ z) := by
    ext i j
    simp [finiteFeatureKernel, Matrix.gram_apply, v, PiLp.inner_apply, mul_comm]
  change 0 ≤ (Matrix.of _).det ∧ (Matrix.of _).det ≤ _
  rw [hGram]
  refine ⟨(Matrix.posSemidef_gram ℝ (v ∘ z)).det_nonneg,
    (det_realGram_le_prod_sq_norm (v ∘ z)).trans_eq ?_⟩
  apply Finset.prod_congr rfl
  intro j _
  rw [PiLp.norm_sq_eq_of_L2]
  simp [v, Real.norm_eq_abs, sq_abs]

private theorem lintegral_finiteFeatureKernel_det_one_more (μ : Measure X) (f : ι → X → ℝ)
    (mf : ∀ i, Measurable (f i))
    (hf : ∀ i j, Integrable (fun x ↦ f i x * f j x) μ)
    (hCov : finiteFeatureCovariance μ f = 1) {m : ℕ} (hm : m ≤ Fintype.card ι)
    (y : Fin m → X) :
    let K := finiteFeatureKernel f
    (∫⁻ x, ENNReal.ofReal (Matrix.of fun i j : Fin (m+1) ↦
        K (Fin.cons (α := fun _ ↦ X) x y i) (Fin.cons (α := fun _ ↦ X) x y j)).det ∂μ) =
      (↑(Fintype.card ι - m) : ℝ≥0∞) * ENNReal.ofReal (Matrix.of fun i j ↦ K (y i) (y j)).det := by
  intro K
  let insert (x : X) := Fin.cons (α := fun _ ↦ X) x y
  have mi : Measurable insert := Measurable.of_eval fun i ↦
    Fin.cases (by change Measurable (@id X); exact measurable_id)
      (fun j ↦ by simp [insert]) i
  let G (x : X) := (Matrix.of fun i j ↦ K (insert x i) (insert x j)).det
  change (∫⁻ x, ENNReal.ofReal (G x) ∂μ) = _
  let L (x : X) := ∑ i, f i x ^ 2
  have hL : Integrable L μ := integrable_finsetSum _ fun i _ ↦ by simpa only [pow_two] using hf i i
  have hInt : Integrable G μ := by
    refine (hL.mul_const (∏ j, L (y j))).mono'
      ((measurable_finiteFeatureKernelDet f mf (m+1)).comp mi).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have h := finiteFeatureKernelDet_bounds f (insert x)
    simp only [Fin.prod_univ_succ, insert, Fin.cons_zero, Fin.cons_succ] at h
    rw [show ‖G x‖ = G x from Real.norm_of_nonneg h.1]
    exact h.2
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun x ↦
    (finiteFeatureKernelDet_bounds f (insert x)).1)]
  have eq : (∫ x, G x ∂μ) = ((Fintype.card ι : ℝ) - (m : ℝ)) *
      (Matrix.of fun i j ↦ K (y i) (y j)).det :=
    integral_finiteFeatureKernel_det_one_more μ f hf hCov m y
  rw [eq, ← Nat.cast_sub hm, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private theorem map_kernelDetMeasure_tail (μ : Measure X) [SigmaFinite μ] (f : ι → X → ℝ)
    (mf : ∀ i, Measurable (f i)) (hf : ∀ i j, Integrable (fun x ↦ f i x * f j x) μ)
    (hCov : finiteFeatureCovariance μ f = 1) {m : ℕ} (hm : m ≤ Fintype.card ι) :
    (kernelDetMeasure μ (finiteFeatureKernel f) (m+1)).map Fin.tail =
      (↑(Fintype.card ι - m) : ℝ≥0∞) • kernelDetMeasure μ (finiteFeatureKernel f) m := by
  let D (k : ℕ) (x : Fin k → X) := ENNReal.ofReal
    (Matrix.of fun i j ↦ finiteFeatureKernel f (x i) (x j)).det
  have mD (k : ℕ) : Measurable (D k) := (measurable_finiteFeatureKernelDet f mf k).ennreal_ofReal
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ X) 0
  have he : MeasurePreserving e (Measure.pi fun _ ↦ μ) (μ.prod (Measure.pi fun _ : Fin m ↦ μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) ↦ μ) 0
  have hCons (p : X × (Fin m → X)) : e.symm p = Fin.cons (α := fun _ ↦ X) p.1 p.2 := by
    ext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    · rw [show i.succ = (0 : Fin (m+1)).succAbove i from (congrFun Fin.succAbove_zero i).symm]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have mTail : Measurable (Fin.tail (α := fun _ : Fin (m+1) ↦ X)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.succ
  ext S mS
  rw [Measure.map_apply mTail mS, smul_apply]
  change ((Measure.pi fun _ ↦ μ).withDensity (D (m+1))) (Fin.tail ⁻¹' S) =
    _ * ((Measure.pi fun _ ↦ μ).withDensity (D m)) S
  rw [withDensity_apply _ (mTail mS), withDensity_apply _ mS, ← lintegral_indicator (mTail mS),
    ← lintegral_indicator mS, ← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  have hFun (p : X × (Fin m → X)) :
      (Fin.tail ⁻¹' S).indicator (D (m+1)) (e.symm p) =
        S.indicator (fun y ↦ D (m+1) (Fin.cons (α := fun _ ↦ X) p.1 y)) p.2 := by
    rw [hCons]
    by_cases hp : p.2 ∈ S <;> simp [hp, Fin.tail_cons]
  simp_rw [hFun]
  have mF : Measurable (fun p : X × (Fin m → X) ↦
      S.indicator (fun y ↦ D (m+1) (Fin.cons (α := fun _ ↦ X) p.1 y)) p.2) := by
    simpa only [Function.comp_def, hFun] using
      (((mD (m+1)).indicator (mTail mS)).comp e.symm.measurable)
  rw [lintegral_prod_symm _ mF.aemeasurable]
  rw [← lintegral_const_mul _ ((mD m).indicator mS)]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ S
  · simp only [Set.indicator_of_mem hy]
    exact lintegral_finiteFeatureKernel_det_one_more μ f mf hf hCov hm y
  · simp [Set.indicator_of_notMem hy]

private theorem map_kernelDetMeasure_perm (μ : Measure X) [SigmaFinite μ]
    (K : X → X → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (kernelDetMeasure μ K n).map (fun x ↦ x ∘ σ) = kernelDetMeasure μ K n := by
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ X) σ.symm
  have he : MeasurePreserving e ν ν := measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm
  have eq : (fun x : Fin n → X ↦ x ∘ σ) = e := by
    ext x i
    simpa only [e, Function.comp_def, Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ X) σ.symm x (σ i)).symm
  rw [eq]
  let D (x : Fin n → X) := ENNReal.ofReal (Matrix.of fun i j ↦ K (x i) (x j)).det
  have hD (x : Fin n → X) : D (e x) = D x := by
    unfold D
    congr 1
    rw [← eq]
    exact Matrix.det_submatrix_equiv_self σ (Matrix.of fun i j ↦ K (x i) (x j))
  ext S mS
  rw [kernelDetMeasure, Measure.map_apply e.measurable mS, withDensity_apply _ (e.measurable mS),
    withDensity_apply _ mS, ← lintegral_indicator (e.measurable mS), ← lintegral_indicator mS]
  rw [← he.lintegral_comp_emb e.measurableEmbedding (S.indicator D)]
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ S <;> simp [hx, hD, D]

private theorem map_kernelDetMeasure_embedding (μ : Measure X) [SigmaFinite μ]
    (f : ι → X → ℝ) (mf : ∀ i, Measurable (f i))
    (hf : ∀ i j, Integrable (fun x ↦ f i x * f j x) μ)
    (hCov : finiteFeatureCovariance μ f = 1) {m n : ℕ} (hn : n ≤ Fintype.card ι)
    (j : Fin m ↪ Fin n) :
    let r := Fintype.card ι
    let ρ := kernelDetMeasure μ (finiteFeatureKernel f)
    (↑(r-n).factorial : ℝ≥0∞) • (ρ n).map (fun x ↦ x ∘ j) =
      (↑(r-m).factorial : ℝ≥0∞) • ρ m := by
  intro r ρ
  have hm : m ≤ n := by simpa using Fintype.card_le_of_embedding j
  induction n generalizing m with
  | zero =>
    have hm' : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    have e : (fun x : Fin 0 → X ↦ x ∘ j) = id := by
      ext x i
      exact i.elim0
    simp [e]
  | succ n ih =>
    by_cases hm' : m = n+1
    · subst m
      let σ := Equiv.ofBijective j (Finite.injective_iff_bijective.mp j.injective)
      rw [show (fun x : Fin (n+1) → X ↦ x ∘ j) = (fun x ↦ x ∘ σ) from rfl]
      exact congrArg _ (map_kernelDetMeasure_perm μ _ σ)
    have hmn : m ≤ n := by omega
    let j' := Fin.castLEEmb hmn
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.succ ∘ j') j
      (Fin.succ_injective _ |>.comp j'.injective) j.injective
    let a (x : Fin (n+1) → X) := x ∘ σ
    let t (x : Fin (n+1) → X) := Fin.tail (α := fun _ ↦ X) x
    let v (x : Fin n → X) := x ∘ j'
    have ma : Measurable a := Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
    have mt : Measurable t := Measurable.of_eval fun i ↦ measurable_pi_apply i.succ
    have mv : Measurable v := Measurable.of_eval fun i ↦ measurable_pi_apply (j' i)
    have hA : (fun x : Fin (n+1) → X ↦ x ∘ j) = v ∘ t ∘ a := by
      funext x i
      exact congrArg x (hσ i).symm
    have hfac : (↑(r-(n+1)).factorial : ℝ≥0∞) * (↑(r-n) : ℝ≥0∞) =
        ↑(r-n).factorial := by
      rw [← Nat.cast_mul, mul_comm]
      have he : r-n = (r-(n+1))+1 := by change n+1 ≤ r at hn; omega
      have e := Nat.factorial_succ (r-(n+1))
      rw [← he] at e
      rw [← e]
    rw [hA, ← Measure.map_map mv (mt.comp ma), ← Measure.map_map mt ma,
      map_kernelDetMeasure_perm μ _ σ]
    change _ • ((ρ (n+1)).map Fin.tail).map v = _
    rw [map_kernelDetMeasure_tail μ f mf hf hCov (n.le_succ.trans hn),
      Measure.map_smul _ mv.aemeasurable, smul_smul, hfac]
    exact ih (n.le_succ.trans hn) j' hmn

/-- The probability that some ordered tuple of distinct particles lies
in a set is bounded by the projection determinant integral over that set. -/
theorem normalized_kernelDetMeasure_exists_embedding_le (μ : Measure X) [SigmaFinite μ]
    {n m : ℕ} (f : Fin n → X → ℝ) (mf : ∀ i, Measurable (f i))
    (hf : ∀ i j, Integrable (fun x ↦ f i x * f j x) μ)
    (hCov : finiteFeatureCovariance μ f = 1) {S : Set (Fin m → X)} (mS : MeasurableSet S) :
    ((↑n.factorial : ℝ≥0∞)⁻¹ • kernelDetMeasure μ (finiteFeatureKernel f) n)
      {x | ∃ j : Fin m ↪ Fin n, x ∘ j ∈ S} ≤ kernelDetMeasure μ (finiteFeatureKernel f) m S := by
  classical
  let ρ := kernelDetMeasure μ (finiteFeatureKernel f)
  by_cases hmn : m ≤ n
  · let E (j : Fin m ↪ Fin n) : Set (Fin n → X) := (fun x ↦ x ∘ j) ⁻¹' S
    have eq : {x : Fin n → X | ∃ j : Fin m ↪ Fin n, x ∘ j ∈ S} = ⋃ j, E j := by
      ext x
      simp [E]
    have hMass (j : Fin m ↪ Fin n) : ρ n (E j) = ↑(n-m).factorial * ρ m S := by
      have h := congrArg (fun μ : Measure (Fin m → X) ↦ μ S)
        (map_kernelDetMeasure_embedding μ f mf hf hCov (by simp) j)
      have mj : Measurable (fun x : Fin n → X ↦ x ∘ j) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply (j i)
      simpa [ρ, E, smul_apply, Measure.map_apply mj mS] using h
    rw [eq, smul_apply]
    change (↑n.factorial : ℝ≥0∞)⁻¹ * ρ n (⋃ j, E j) ≤ ρ m S
    refine le_trans (b := (↑n.factorial : ℝ≥0∞)⁻¹ * ∑' j, ρ n (E j)) ?_ ?_
    · gcongr
      exact measure_iUnion_le E
    simp_rw [hMass]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin, ← mul_assoc (↑(n.descFactorial m) : ℝ≥0∞),
      mul_comm (↑(n.descFactorial m) : ℝ≥0∞), ← Nat.cast_mul, Nat.factorial_mul_descFactorial hmn,
      ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using n.factorial_ne_zero) (by simp), one_mul]
  · have hEmpty : {x : Fin n → X | ∃ j : Fin m ↪ Fin n, x ∘ j ∈ S} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨j, _⟩
      exact hmn (by simpa using Fintype.card_le_of_embedding j)
    simp [hEmpty]

end HalfSpaceKPZ.Polymer
