module

public import HalfSpaceKPZ.Polymer.FredholmFiniteMatrix
public import HalfSpaceKPZ.Polymer.FredholmFiniteAndreief
public import HalfSpaceKPZ.Polymer.FredholmGramSeries
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The Fredholm determinant of a finite-feature kernel -/

public section

open Filter MeasureTheory Matrix Polynomial Real Set
open scoped BigOperators InnerProductSpace Nat Topology

namespace HalfSpaceKPZ.Polymer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_mul_transpose_eq_sum_principal_minors {n : ℕ}
    (A : Matrix (Fin n) ι ℝ) :
    (A*Aᵀ).det =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard n,
        ((Aᵀ*A).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  have hpoly :
      det (1 + (X : ℝ[X]) • (A*Aᵀ).map C) =
        det (1 + (X : ℝ[X]) • (Aᵀ*A).map C) := by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
    exact Matrix.det_one_add_mul_comm _ _
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff n) hpoly
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors] at hc
  have hset : (Finset.univ : Finset (Fin n)).powersetCard n = {(Finset.univ : Finset (Fin n))} := by
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hset,Finset.sum_singleton] at hc
  let J : Finset (Fin n) := Finset.univ
  have hdiag : ((A*Aᵀ).submatrix (Subtype.val : J → Fin n)
      (Subtype.val : J → Fin n)).det = (A*Aᵀ).det := by
    exact Matrix.det_submatrix_equiv_self
      (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun i ↦ ⟨⟨i,Finset.mem_univ i⟩,rfl⟩⟩) _
  exact hdiag.symm.trans hc

variable {E : Type*} [MeasurableSpace E]

/-- The kernel obtained from finitely many real feature functions. -/
@[expose] def finiteFeatureKernel (f : ι → E → ℝ) (x y : E) : ℝ :=
  ∑ i, f i x * f i y

/-- The finite covariance matrix of the coordinate functions. -/
@[expose] noncomputable def finiteFeatureCovariance (μ : Measure E) (f : ι → E → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ z, f i z * f j z ∂μ

omit [Fintype ι] in
private theorem integral_det_feature_minor (μ : Measure E) [SigmaFinite μ]
    (f : ι → E → ℝ)
    (hf : ∀ i j, Integrable (fun z ↦ f i z * f j z) μ) {n : ℕ}
    (s : Finset ι) (hs : s.card = n) :
    let D (x : Fin n → E) : Matrix (Fin n) ι ℝ := Matrix.of fun a i ↦ f i (x a)
    (∫ x, (((D x)ᵀ * D x).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det
        ∂(Measure.pi fun _ ↦ μ)) =
      (n.factorial : ℝ) * ((finiteFeatureCovariance μ f).submatrix
        (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  intro D
  let e : s ≃ Fin n := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hs)
  let V (y : s → E) : Matrix s s ℝ := Matrix.of fun i j ↦ f i.val (y j)
  let ν : Measure (Fin n → E) := Measure.pi fun _ ↦ μ
  let ρ : Measure (s → E) := Measure.pi fun _ ↦ μ
  let p := MeasurableEquiv.piCongrLeft (fun _ : s ↦ E) e.symm
  have hp : MeasurePreserving p ν ρ := measurePreserving_piCongrLeft (fun _ : s ↦ μ) e.symm
  have hV (x : Fin n → E) :
      ((D x)ᵀ * D x).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι) =
        V (p x) * (V (p x))ᵀ := by
    ext i j
    simp only [D,V,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
    exact Fintype.sum_equiv e.symm _ _ fun k ↦ by
      simp [p,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  simp_rw [hV,Matrix.det_mul,Matrix.det_transpose]
  change (∫ x, (V (p x)).det * (V (p x)).det ∂ν) = _
  rw [hp.integral_comp' (fun y ↦ (V y).det * (V y).det)]
  change (∫ y, (V y).det * (V y).det ∂Measure.pi (fun _ : s ↦ μ)) =
    (n.factorial : ℝ) * (Matrix.of fun i j : s ↦ ∫ z, f i.val z * f j.val z ∂μ).det
  simpa only [Fintype.card_coe,hs,V] using
    integral_det_mul_det_pi μ (fun i : s ↦ f i.val) (fun i : s ↦ f i.val) (fun i j ↦ hf i.val j.val)


/-- The Fredholm coefficients of a finite-feature kernel are those of the
usual characteristic determinant of the feature covariance. -/
theorem fredholmTerm_finiteFeatureKernel_eq_coeff (μ : Measure E) [SigmaFinite μ]
    (f : ι → E → ℝ) (mf : ∀ i, Measurable (f i))
    (hf : ∀ i j, Integrable (fun z ↦ f i z * f j z) μ) (n : ℕ) :
    fredholmTerm μ (finiteFeatureKernel f) n =
      (-1 : ℝ)^n * (det (1 + (X : ℝ[X]) • (finiteFeatureCovariance μ f).map C)).coeff n := by
  let ρ : Measure (Fin n → E) := Measure.pi fun _ ↦ μ
  let D (x : Fin n → E) : Matrix (Fin n) ι ℝ := Matrix.of fun a i ↦ f i (x a)
  let M (x : Fin n → E) := (D x * (D x)ᵀ).det
  let L (s : Finset ι) (x : Fin n → E) :=
    (((D x)ᵀ * D x).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det
  let J := (Finset.univ : Finset ι).powersetCard n
  have hM (x : Fin n → E) : M x = ∑ s ∈ J, L s x := det_mul_transpose_eq_sum_principal_minors _
  have hL (s : Finset ι) (x : Fin n → E) : 0 ≤ L s x := by
    let w (i : ι) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun a ↦ f i (x a))
    have h : (D x)ᵀ * D x = Matrix.gram ℝ w := by
      ext i j
      simp [D,w,Matrix.mul_apply,Matrix.gram_apply,PiLp.inner_apply,mul_comm]
    unfold L
    rw [h]
    exact ((Matrix.posSemidef_gram ℝ w).submatrix Subtype.val).det_nonneg
  let P (x : E) := ∑ i, f i x ^ 2
  let v (x : E) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ f i x)
  have hgram (x : Fin n → E) : D x * (D x)ᵀ = Matrix.gram ℝ (v ∘ x) := by
    ext i j
    simp [D,v,Matrix.mul_apply,Matrix.gram_apply,PiLp.inner_apply,mul_comm]
  have hnorm (x : E) : ‖v x‖ ^ 2 = P x := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [v,P,Real.norm_eq_abs,sq_abs]
  have hMP (x : Fin n → E) : M x ≤ ∏ i, P (x i) := by
    change (D x * (D x)ᵀ).det ≤ _
    rw [hgram]
    exact (det_realGram_le_prod_sq_norm (v ∘ x)).trans_eq (Finset.prod_congr rfl
      fun i _ ↦ hnorm (x i))
  have hP : Integrable P μ := integrable_finsetSum _ fun i _ ↦ by simpa only [pow_two] using hf i i
  have hprod : Integrable (fun x : Fin n → E ↦ ∏ i, P (x i)) ρ :=
    Integrable.fintype_prod fun _ ↦ hP
  have mD : Measurable (fun x : Fin n → E ↦ fun a : Fin n ↦ fun i : ι ↦ f i (x a)) :=
    Measurable.of_eval fun a ↦ Measurable.of_eval fun i ↦ (mf i).comp (measurable_pi_apply a)
  have hiL (s : Finset ι) (hs : s ∈ J) : Integrable (L s) ρ := by
    have mL : Measurable (L s) := by
      have c : Continuous (fun y : Fin n → ι → ℝ ↦
          (((Matrix.of y)ᵀ * Matrix.of y).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det) := by fun_prop
      exact c.measurable.comp mD
    refine hprod.mono' mL.aestronglyMeasurable ?_
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hL s x)]
      exact (Finset.single_le_sum (f := fun r ↦ L r x) (fun r _ ↦ hL r x) hs).trans
        (by rw [← hM]; exact hMP x)
  unfold fredholmTerm
  change ((-1 : ℝ)^n / (n !)) *
      (∫ x : Fin n → E, (Matrix.of fun i j ↦ finiteFeatureKernel f (x i) (x j)).det ∂ρ) = _
  have hK (x : Fin n → E) : (Matrix.of fun i j ↦ finiteFeatureKernel f (x i) (x j)).det = M x := by
    congr 1
  simp_rw [hK,hM]
  rw [integral_finsetSum _ hiL, Matrix.coeff_det_one_add_X_smul_eq_sum_minors, Finset.mul_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hcard : s.card = n := (Finset.mem_powersetCard.mp hs).2
  rw [integral_det_feature_minor μ f hf s hcard]
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- The Fredholm series of finitely many features is the determinant of
identity minus their finite covariance matrix. -/
theorem gramFredholmDet_finiteFeatureKernel (μ : Measure E) [SigmaFinite μ]
    (f : ι → E → ℝ) (mf : ∀ i, Measurable (f i))
    (hf : ∀ i j, Integrable (fun z ↦ f i z * f j z) μ) :
    gramFredholmDet μ (finiteFeatureKernel f) = (1 - finiteFeatureCovariance μ f).det := by
  let A := finiteFeatureCovariance μ f
  let p : ℝ[X] := det (1 + (X : ℝ[X]) • A.map C)
  have hp (n : ℕ) (hn : Fintype.card ι < n) : p.coeff n = 0 := by
    unfold p
    rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_univ,hcard] at hle
    omega
  have hdeg : p.natDegree ≤ Fintype.card ι := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp
  unfold gramFredholmDet
  simp_rw [fredholmTerm_finiteFeatureKernel_eq_coeff μ f mf hf]
  change (∑' n, (-1 : ℝ)^n * p.coeff n) = (1-A).det
  have he : p.eval (-1) = (1-A).det := by
    unfold p
    change (Polynomial.evalRingHom (-1)) (det (1 + X • A.map C)) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [sub_eq_add_neg,hij]
  rw [← he, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [tsum_eq_sum (s := Finset.range (Fintype.card ι+1))]
  · exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  · intro n hn
    rw [hp n (by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn),mul_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem finiteFeatureCovariance_isHermitian (μ : Measure E) (f : ι → E → ℝ) :
    (finiteFeatureCovariance μ f).IsHermitian := by
  ext i j
  simp [finiteFeatureCovariance,mul_comm]

omit [DecidableEq ι] in
private theorem finiteFeatureCovariance_quadratic (μ : Measure E) (f : ι → E → ℝ)
    (hf : ∀ i j, Integrable (fun z ↦ f i z * f j z) μ) (u : ι → ℝ) :
    star u ⬝ᵥ (finiteFeatureCovariance μ f *ᵥ u) =
      ∫ x, (∑ i, u i * f i x)^2 ∂μ := by
  have h (i j : ι) : Integrable (fun x ↦ u i * (f i x * f j x * u j)) μ :=
    ((hf i j).mul_const (u j)).const_mul (u i)
  have hpoint (x : E) : (∑ i, u i * f i x)^2 = ∑ i, ∑ j, u i * (f i x * f j x * u j) := by
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hpoint,integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h i j)]
  simp_rw [integral_finsetSum _ (fun j _ ↦ h _ j),integral_const_mul,integral_mul_const]
  simp [dotProduct,Matrix.mulVec,finiteFeatureCovariance,Finset.mul_sum]

omit [DecidableEq ι] in
theorem finiteFeatureCovariance_posSemidef_sub {μ ν : Measure E} (hμν : μ ≤ ν)
    (f : ι → E → ℝ) (hf : ∀ i j, Integrable (fun z ↦ f i z * f j z) ν) :
    (finiteFeatureCovariance ν f - finiteFeatureCovariance μ f).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((finiteFeatureCovariance_isHermitian ν f).sub (finiteFeatureCovariance_isHermitian μ f))
  intro u
  rw [Matrix.sub_mulVec,dotProduct_sub,sub_nonneg,finiteFeatureCovariance_quadratic ν f hf,
    finiteFeatureCovariance_quadratic μ f (fun i j ↦ (hf i j).mono_measure hμν)]
  refine integral_mono_measure hμν (ae_of_all _ fun _ ↦ sq_nonneg _) ?_
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ by
    convert (((hf i j).mul_const (u j)).const_mul (u i)) using 1
    ext x
    ring

/-- Positivity, ordering under measure restriction, and the trace bound
for a finite-feature Gram kernel of contraction norm at most one. -/
theorem gramFredholmDet_finiteFeatureKernel_bounds {μ ν : Measure E}
    [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≤ ν)
    (f : ι → E → ℝ) (mf : ∀ i, Measurable (f i))
    (hf : ∀ i j, Integrable (fun z ↦ f i z * f j z) ν)
    (hc : ∀ u : ι → ℝ, (∫ x, (∑ i, u i * f i x)^2 ∂ν) ≤ ∑ i, (u i)^2) :
    0 ≤ gramFredholmDet ν (finiteFeatureKernel f) ∧
      gramFredholmDet ν (finiteFeatureKernel f) ≤ gramFredholmDet μ (finiteFeatureKernel f) ∧
      gramFredholmDet ν (finiteFeatureKernel f) ≤
        exp (-(∫ x, ∑ i, (f i x)^2 ∂ν)) := by
  let A := finiteFeatureCovariance ν f
  have hA : A.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (finiteFeatureCovariance_isHermitian ν f)
    intro u
    rw [finiteFeatureCovariance_quadratic ν f hf]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hI : ((1 : Matrix ι ι ℝ)-A).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_one.sub (finiteFeatureCovariance_isHermitian ν f))
    intro u
    rw [Matrix.sub_mulVec,dotProduct_sub,sub_nonneg,Matrix.one_mulVec,
      finiteFeatureCovariance_quadratic ν f hf]
    simpa [dotProduct,pow_two] using hc u
  have htrace : A.trace = ∫ x, ∑ i, (f i x)^2 ∂ν := by
    rw [integral_finsetSum _ (fun i _ ↦ by simpa only [pow_two] using hf i i)]
    simp [A,Matrix.trace,Matrix.diag,finiteFeatureCovariance,pow_two]
  rw [gramFredholmDet_finiteFeatureKernel ν f mf hf,
    gramFredholmDet_finiteFeatureKernel μ f mf (fun i j ↦ (hf i j).mono_measure hμν),← htrace]
  exact ⟨(det_one_sub_nonneg_and_le_exp_neg_trace hA hI).1,
    det_one_sub_le_of_posSemidef_sub hI (finiteFeatureCovariance_posSemidef_sub hμν f hf),
    (det_one_sub_nonneg_and_le_exp_neg_trace hA hI).2⟩

end HalfSpaceKPZ.Polymer
