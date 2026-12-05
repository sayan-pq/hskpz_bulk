module

public import HalfSpaceKPZ.Polymer.FredholmFiniteAndreief
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The plus-sign Fredholm series for a finite-rank kernel -/

public section

open MeasureTheory Matrix Polynomial

namespace HalfSpaceKPZ.Polymer

variable {E ι 𝕜 : Type*} [MeasurableSpace E] [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The positive-sign Fredholm series coefficient for a scalar kernel. -/
@[expose] noncomputable def fredholmPlusTerm (μ : Measure E) (K : E → E → 𝕜) (n : ℕ) : 𝕜 :=
  (n.factorial:𝕜)⁻¹ * ∫ x : Fin n → E, (Matrix.of fun i j ↦ K (x i) (x j)).det
    ∂(Measure.pi fun _ ↦ μ)

/-- The Fredholm series with the sign convention for `I+K`. -/
@[expose] noncomputable def fredholmPlusDet (μ : Measure E) (K : E → E → 𝕜) : 𝕜 :=
  ∑' n, fredholmPlusTerm μ K n

/-- Kernel from two families of a finite number of feature functions. -/
@[expose] noncomputable def finiteRankKernel (f g : ι → E → 𝕜) (x y : E) : 𝕜 :=
  ∑ i, f i x*g i y

/-- Integrated feature products in the finite feature index. -/
@[expose] noncomputable def finiteRankMatrix (μ : Measure E) (f g : ι → E → 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j ↦ ∫ z, g i z*f j z ∂μ

theorem det_mul_eq_sum_rank_minors {n : ℕ}
    (A : Matrix (Fin n) ι 𝕜) (B : Matrix ι (Fin n) 𝕜) :
    (A*B).det = ∑ s ∈ (Finset.univ : Finset ι).powersetCard n,
      ((B*A).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  have hpoly :
      det (1 + (X : 𝕜[X]) • (A*B).map C) =
        det (1 + (X : 𝕜[X]) • (B*A).map C) := by
    rw [Matrix.map_mul,Matrix.map_mul,← Matrix.smul_mul,← Matrix.mul_smul]
    exact Matrix.det_one_add_mul_comm _ _
  have hc := congrArg (fun p : 𝕜[X] ↦ p.coeff n) hpoly
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors] at hc
  have hset : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hset,Finset.sum_singleton] at hc
  let J : Finset (Fin n) := Finset.univ
  have hdiag : ((A*B).submatrix (Subtype.val : J → Fin n) (Subtype.val : J → Fin n)).det = (A*B).det :=
    Matrix.det_submatrix_equiv_self
      (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun i ↦ ⟨⟨i,Finset.mem_univ i⟩,rfl⟩⟩) _
  exact hdiag.symm.trans hc

omit [Fintype ι] in
private theorem integral_finiteRank_minor (μ : Measure E) [SigmaFinite μ]
    (f g : ι → E → 𝕜) (hfg : ∀ i j, Integrable (fun z ↦ f i z*g j z) μ)
    {n : ℕ} (s : Finset ι) (hs : s.card = n) :
    let A (x : Fin n → E) : Matrix (Fin n) ι 𝕜 := Matrix.of fun a i ↦ f i (x a)
    let B (x : Fin n → E) : Matrix ι (Fin n) 𝕜 := Matrix.of fun i a ↦ g i (x a)
    let L (x : Fin n → E) :=
      ((B x*A x).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det
    Integrable L (Measure.pi fun _ ↦ μ) ∧
      (∫ x, L x ∂(Measure.pi fun _ ↦ μ)) =
      (n.factorial:𝕜)*((finiteRankMatrix μ f g).submatrix
        (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  intro A B L
  let e : s ≃ Fin n := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hs)
  let p := MeasurableEquiv.piCongrLeft (fun _ : s ↦ E) e.symm
  let P (y : s → E) : Matrix s s 𝕜 := Matrix.of fun i j ↦ f i.val (y j)
  let Q (y : s → E) : Matrix s s 𝕜 := Matrix.of fun i j ↦ g i.val (y j)
  have hp : MeasurePreserving p (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : s ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : s ↦ μ) e.symm
  have hL (x : Fin n → E) : L x = (P (p x)).det*(Q (p x)).det := by
    have hV : ((B x*A x).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)) =
        Q (p x)*(P (p x))ᵀ := by
      ext i j
      simp only [B,A,Q,P,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
      exact Fintype.sum_equiv e.symm _ _ fun k ↦ by
        simp [p,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    change ((B x*A x).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det = _
    rw [hV,Matrix.det_mul,Matrix.det_transpose,mul_comm]
  have hInt : Integrable (fun y : s → E ↦ (P y).det*(Q y).det) (Measure.pi fun _ : s ↦ μ) :=
    integrable_det_mul_det_pi μ (fun i : s ↦ f i.val) (fun i : s ↦ g i.val)
      (fun i j ↦ hfg i.val j.val)
  constructor
  · rw [funext hL]
    exact hp.integrable_comp_of_integrable hInt
  · simp_rw [hL]
    rw [hp.integral_comp' (fun y ↦ (P y).det*(Q y).det)]
    have hMat : (finiteRankMatrix μ f g).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι) =
        Matrix.of (fun i j : s ↦ ∫ z, g i.val z*f j.val z ∂μ) := by
      ext i j
      rfl
    rw [hMat]
    simpa only [Fintype.card_coe,hs,P,Q] using
      integral_det_mul_det_pi μ (fun i : s ↦ f i.val) (fun i : s ↦ g i.val)
        (fun i j ↦ hfg i.val j.val)

/-- Each finite-rank Fredholm coefficient is the corresponding ordinary
determinant coefficient. -/
theorem fredholmPlusTerm_finiteRankKernel_eq_coeff (μ : Measure E) [SigmaFinite μ]
    (f g : ι → E → 𝕜) (hfg : ∀ i j, Integrable (fun z ↦ f i z*g j z) μ) (n : ℕ) :
    fredholmPlusTerm μ (finiteRankKernel f g) n =
      (det (1 + (X : 𝕜[X]) • (finiteRankMatrix μ f g).map C)).coeff n := by
  let A (x : Fin n → E) : Matrix (Fin n) ι 𝕜 := Matrix.of fun a i ↦ f i (x a)
  let B (x : Fin n → E) : Matrix ι (Fin n) 𝕜 := Matrix.of fun i a ↦ g i (x a)
  let L (s : Finset ι) (x : Fin n → E) :=
    ((B x*A x).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det
  let J := (Finset.univ : Finset ι).powersetCard n
  have hK (x : Fin n → E) : (Matrix.of fun i j ↦ finiteRankKernel f g (x i) (x j)).det =
      ∑ s ∈ J, L s x := by
    change (A x*B x).det = _
    exact det_mul_eq_sum_rank_minors _ _
  have hL (s : Finset ι) (hs : s ∈ J) : Integrable (L s) (Measure.pi fun _ ↦ μ) :=
    (integral_finiteRank_minor μ f g hfg s (Finset.mem_powersetCard.mp hs).2).1
  unfold fredholmPlusTerm
  simp_rw [hK]
  rw [integral_finsetSum _ hL,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(integral_finiteRank_minor μ f g hfg s (Finset.mem_powersetCard.mp hs).2).2]
  have hn : (n.factorial:𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]

/-- Every coefficient above the feature rank vanishes. -/
theorem fredholmPlusTerm_finiteRankKernel_eq_zero_of_card_lt (μ : Measure E) [SigmaFinite μ]
    (f g : ι → E → 𝕜) (hfg : ∀ i j, Integrable (fun z ↦ f i z*g j z) μ)
    {n : ℕ} (hn : Fintype.card ι < n) : fredholmPlusTerm μ (finiteRankKernel f g) n = 0 := by
  rw [fredholmPlusTerm_finiteRankKernel_eq_coeff μ f g hfg,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_univ,hcard] at hle
  omega

/-- A finite-rank Fredholm series equals the ordinary determinant of
identity plus the integrated feature matrix. -/
theorem fredholmPlusDet_finiteRankKernel (μ : Measure E) [SigmaFinite μ]
    (f g : ι → E → 𝕜) (hfg : ∀ i j, Integrable (fun z ↦ f i z*g j z) μ) :
    fredholmPlusDet μ (finiteRankKernel f g) = (1+finiteRankMatrix μ f g).det := by
  let A := finiteRankMatrix μ f g
  let p : 𝕜[X] := det (1 + (X : 𝕜[X]) • A.map C)
  have hp (n : ℕ) (hn : Fintype.card ι < n) : p.coeff n = 0 := by
    rw [← fredholmPlusTerm_finiteRankKernel_eq_coeff μ f g hfg]
    exact fredholmPlusTerm_finiteRankKernel_eq_zero_of_card_lt μ f g hfg hn
  have hdeg : p.natDegree ≤ Fintype.card ι := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp
  have he : p.eval 1 = (1+A).det := by
    unfold p
    change (Polynomial.evalRingHom 1) (det (1 + X • A.map C)) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h]
  unfold fredholmPlusDet
  simp_rw [fredholmPlusTerm_finiteRankKernel_eq_coeff μ f g hfg]
  change (∑' n, p.coeff n) = (1+A).det
  rw [← he,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    tsum_eq_sum (s := Finset.range (Fintype.card ι+1))]
  · simp
  · intro n hn
    exact hp n (by simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hn)

end HalfSpaceKPZ.Polymer
