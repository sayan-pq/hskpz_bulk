module

public import HalfSpaceKPZ.Polymer.GelfandTsetlinInterlacingIntegral
public import HalfSpaceKPZ.Polymer.BrownianKilledDeterminant
import Mathlib.MeasureTheory.Integral.Pi

/-! # Heat determinant intertwining between neighboring ranks -/

noncomputable section
public section

open Matrix MeasureTheory Set
open scoped Matrix NNReal

namespace HalfSpaceKPZ.Polymer

/-- The strict interlacing region of all upper rows over a given lower row. -/
@[expose] def gelfandTsetlinUpperRows {n : ℕ} (z : Fin n → ℝ) : Set (Fin (n+1) → ℝ) :=
  Set.univ.pi (fun j ↦
    Fin.cases univ (fun k ↦ Ioi (z k)) j ∩ Fin.lastCases univ (fun k ↦ Iio (z k)) j)

private theorem integral_det_columns {n : ℕ} (S : Fin n → Set ℝ)
    (f : Fin n → Fin n → ℝ → ℝ) (hf : ∀ i j, Integrable (f i j)) :
    (∫ x in Set.univ.pi S, (Matrix.of fun i j ↦ f i j (x j)).det) =
      (Matrix.of fun i j ↦ ∫ x in S j, f i j x).det := by
  classical
  let μ (i : Fin n) := (volume : Measure ℝ).restrict (S i)
  rw [volume_pi,Measure.restrict_pi_pi]
  change (∫ x, (Matrix.of fun i j ↦ f i j (x j)).det ∂Measure.pi μ) = _
  let P (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :=
    ((Equiv.Perm.sign σ : ℤ) : ℝ)*∏ i, f (σ i) i (x i)
  have hP (σ : Equiv.Perm (Fin n)) : Integrable (P σ) (Measure.pi μ) :=
    (Integrable.fintype_prod fun i ↦ (hf (σ i) i).integrableOn).const_mul _
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  change (∫ x, ∑ σ : Equiv.Perm (Fin n), P σ x ∂Measure.pi μ) = _
  rw [integral_finsetSum _ fun σ _ ↦ hP σ]
  apply Finset.sum_congr rfl
  intro σ _
  unfold P
  rw [integral_const_mul]
  exact congrArg (_ * ·) (integral_fintype_prod_eq_prod (μ := μ) (fun i ↦ f (σ i) i))

private theorem det_firstDifferenceMatrix_one (n : ℕ) : (firstDifferenceMatrix n).det = 1 := by
  have h : (firstDifferenceMatrix n).IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := hij
    simp [firstDifferenceMatrix,(show i ≠ j from (show i < j from hij).ne),
      (show j.val+1 ≠ i.val by omega)]
  rw [det_of_isLowerTriangular _ h]
  simp [firstDifferenceMatrix]

private def cumulativeTailMatrix {n : ℕ} (G : Fin (n+1) → Fin n → ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cons (α := fun _ ↦ ℝ) 1 (G i) j

private theorem cumulativeTailMatrix_mul_last {n : ℕ} (G : Fin (n+1) → Fin n → ℝ) (i : Fin (n+1)) :
    (cumulativeTailMatrix G * firstDifferenceMatrix (n+1)) i (Fin.last n) =
      cumulativeTailMatrix G i (Fin.last n) := by
  simp only [Matrix.mul_apply,firstDifferenceMatrix,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero]
  have h (k : Fin (n+1)) : n+1 ≠ k.val := by omega
  simp [h]

private theorem cumulativeTailMatrix_mul_castSucc {n : ℕ} (G : Fin (n+1) → Fin n → ℝ)
    (i : Fin (n+1)) (j : Fin n) :
    (cumulativeTailMatrix G * firstDifferenceMatrix (n+1)) i j.castSucc =
      cumulativeTailMatrix G i j.castSucc-cumulativeTailMatrix G i j.succ := by
  simp only [Matrix.mul_apply,firstDifferenceMatrix,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero]
  have h (k : Fin (n+1)) : j.castSucc.val+1 = k.val ↔ k = j.succ := by
    constructor
    · intro hk
      exact Fin.ext hk.symm
    · rintro rfl
      rfl
  simp only [h,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem det_cumulativeTailMatrix {n : ℕ} (G : Fin (n+1) → Fin n → ℝ) :
    (cumulativeTailMatrix G).det =
      (Matrix.of fun i j : Fin n ↦ G i.succ j-G i.castSucc j).det := by
  let N := cumulativeTailMatrix G
  let D := firstDifferenceMatrix (n+1)*N
  have hDet : D.det = N.det := by
    rw [show D = firstDifferenceMatrix (n+1)*N from rfl,det_mul,det_firstDifferenceMatrix_one,one_mul]
  have hRow (i : Fin n) (j : Fin (n+1)) : D i.succ j = N i.succ j-N i.castSucc j := by
    change (firstDifferenceMatrix (n+1)).mulVec (fun k ↦ N k j) i.succ = _
    have hi : i.succ.val ≠ 0 := by simp
    rw [firstDifferenceMatrix_mulVec_eval,dite_eq_right hi]
    congr 1
  have hFirst : D 0 0 = 1 := by
    change (firstDifferenceMatrix (n+1)).mulVec (fun k ↦ N k 0) 0 = 1
    simp [firstDifferenceMatrix_mulVec_eval,N,cumulativeTailMatrix]
  have hZero (i : Fin n) : D i.succ 0 = 0 := by
    simp [hRow,N,cumulativeTailMatrix]
  have hMinor : D.submatrix Fin.succ Fin.succ =
      Matrix.of fun i j : Fin n ↦ G i.succ j-G i.castSucc j := by
    ext i j
    simp [hRow,N,cumulativeTailMatrix]
  rw [← hDet,det_succ_column_zero,Fin.sum_univ_succ]
  simp [hFirst,hMinor,hZero]

private theorem integrable_centered_heatKernel (T : ℝ≥0) (a : ℝ) :
    Integrable (fun z : ℝ ↦ heatKernel T (z-a)) := by
  simpa only [Function.comp_def,sub_eq_add_neg] using
    ((measurePreserving_add_right (volume : Measure ℝ) (-a)).integrable_comp_emb
      (MeasurableEquiv.addRight (-a)).measurableEmbedding).mpr (integrable_heatKernel T)

private theorem integral_centered_heatKernel {T : ℝ≥0} (hT : 0 < T) (a : ℝ) :
    (∫ z : ℝ, heatKernel T (z-a)) = 1 := by
  simpa only [Function.comp_def,sub_eq_add_neg,integral_heatKernel hT.ne'] using
    (measurePreserving_add_right (volume : Measure ℝ) (-a)).integral_comp
      (MeasurableEquiv.addRight (-a)).measurableEmbedding (heatKernel T)

private def centeredHeatTail (T : ℝ≥0) (a z : ℝ) : ℝ :=
  ∫ u in Ioi (z-a), heatKernel T u

private theorem centeredHeatTail_eq (T : ℝ≥0) (a z : ℝ) :
    centeredHeatTail T a z = ∫ u in Ioi z, heatKernel T (u-a) := by
  unfold centeredHeatTail
  have hPre : (fun u : ℝ ↦ u+(-a)) ⁻¹' Ioi (z-a) = Ioi z := by
    ext u
    simp only [mem_preimage,mem_Ioi,← sub_eq_add_neg,sub_lt_sub_iff_right]
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-a)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (-a)).measurableEmbedding (heatKernel T) (Ioi (z-a))
  rw [hPre] at h
  simpa only [← sub_eq_add_neg] using h.symm

private theorem integral_centeredHeat_tail_difference (T : ℝ≥0) (a : ℝ) {u v : ℝ} (h : u ≤ v) :
    (∫ y in Ioo u v, heatKernel T (y-a)) = centeredHeatTail T a u-centeredHeatTail T a v := by
  rw [centeredHeatTail_eq,centeredHeatTail_eq,restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le h,intervalIntegral.integral_Ioi_sub_Ioi
      (integrable_centered_heatKernel T a).integrableOn h]

private theorem integral_heat_transposed_tail_difference (T : ℝ≥0) (z : ℝ) {a b : ℝ} (h : a ≤ b) :
    (∫ y in Ioo a b, heatKernel T (z-y)) = centeredHeatTail T b z-centeredHeatTail T a z := by
  rw [restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le h,intervalIntegral.integral_comp_sub_left]
  exact (intervalIntegral.integral_Ioi_sub_Ioi (integrable_heatKernel T).integrableOn
    (sub_le_sub_left h z)).symm

private theorem integral_centeredHeat_Iio {T : ℝ≥0} (hT : 0 < T) (a z : ℝ) :
    (∫ y in Iio z, heatKernel T (y-a)) = 1-centeredHeatTail T a z := by
  have mS : MeasurableSet (Ioi z) := measurableSet_Ioi
  have h := integral_add_compl (μ := volume) mS (integrable_centered_heatKernel T a)
  rw [compl_Ioi,integral_centered_heatKernel hT] at h
  rw [restrict_Iio_eq_restrict_Iic,centeredHeatTail_eq]
  linarith only [h]

private theorem integral_centeredHeat_bin {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {z : Fin n → ℝ} (hz : StrictMono z) (a : ℝ) (j : Fin (n+1)) :
    let G (_ : Fin (n+1)) (k : Fin n) := centeredHeatTail T a (z k)
    (∫ y in Fin.cases univ (fun k ↦ Ioi (z k)) j ∩ Fin.lastCases univ (fun k ↦ Iio (z k)) j,
      heatKernel T (y-a)) = (cumulativeTailMatrix G*firstDifferenceMatrix (n+1)) 0 j := by
  intro G
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · rw [Fin.lastCases_last,inter_univ,cumulativeTailMatrix_mul_last]
    cases n with
    | zero => simpa [cumulativeTailMatrix] using integral_centered_heatKernel hT a
    | succ n =>
        rw [← Fin.succ_last,Fin.cases_succ]
        exact (centeredHeatTail_eq T a _).symm
  · rw [Fin.lastCases_castSucc,cumulativeTailMatrix_mul_castSucc]
    cases n with
    | zero => exact Fin.elim0 k
    | succ n =>
        refine Fin.cases ?_ (fun l ↦ ?_) k
        · simp only [Fin.castSucc_zero,Fin.cases_zero,univ_inter,cumulativeTailMatrix,of_apply,
            Fin.cons_zero,Fin.cons_succ,G]
          exact integral_centeredHeat_Iio hT a _
        · rw [← Fin.succ_castSucc,Fin.cases_succ]
          change (∫ y in Ioo (z l.castSucc) (z l.succ), heatKernel T (y-a)) =
            centeredHeatTail T a (z l.castSucc)-centeredHeatTail T a (z l.succ)
          exact integral_centeredHeat_tail_difference T a (hz (Fin.castSucc_lt_succ (i := l))).le

/-- The unnormalized integral identity underlying the Brownian Dyson
transition's intertwining with the uniform Gelfand–Tsetlin row link. -/
theorem integral_brownianDeterminantTransition_interlacing {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {x : Fin (n+1) → ℝ} {z : Fin n → ℝ} (hx : StrictMono x) (hz : StrictMono z) :
    (∫ y in gelfandTsetlinUpperRows z, brownianDeterminantTransition T x y) =
      ∫ y in gelfandTsetlinInterlacingRow x, brownianDeterminantTransition T y z := by
  let G (i : Fin (n+1)) (j : Fin n) := centeredHeatTail T (x i) (z j)
  unfold gelfandTsetlinUpperRows gelfandTsetlinInterlacingRow brownianDeterminantTransition
  rw [integral_det_columns _ (fun i _ u ↦ heatKernel T (u-x i))
    (fun i _ ↦ integrable_centered_heatKernel T (x i))]
  have hL : Matrix.of (fun i j : Fin (n+1) ↦ ∫ u in
      Fin.cases univ (fun k ↦ Ioi (z k)) j ∩ Fin.lastCases univ (fun k ↦ Iio (z k)) j,
        heatKernel T (u-x i)) = cumulativeTailMatrix G * firstDifferenceMatrix (n+1) := by
    ext i j
    let R (_ : Fin (n+1)) (k : Fin n) := centeredHeatTail T (x i) (z k)
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [Matrix.of_apply]
      calc
        _ = (cumulativeTailMatrix R*firstDifferenceMatrix (n+1)) 0 (Fin.last n) :=
          integral_centeredHeat_bin hT hz (x i) (Fin.last n)
        _ = _ := by rw [cumulativeTailMatrix_mul_last,cumulativeTailMatrix_mul_last]; rfl
    · rw [Matrix.of_apply]
      calc
        _ = (cumulativeTailMatrix R*firstDifferenceMatrix (n+1)) 0 k.castSucc :=
          integral_centeredHeat_bin hT hz (x i) k.castSucc
        _ = _ := by rw [cumulativeTailMatrix_mul_castSucc,cumulativeTailMatrix_mul_castSucc]; rfl
  rw [hL,det_mul,det_firstDifferenceMatrix_one,mul_one,det_cumulativeTailMatrix]
  have hi (j : Fin n) : Integrable (fun u : ℝ ↦ heatKernel T (z j-u)) := by
    convert integrable_centered_heatKernel T (z j) using 1
    funext u
    rw [show z j-u = -(u-z j) by ring,heatKernel_neg]
  conv_rhs =>
    arg 2
    ext y
    rw [← det_transpose]
  simp only [Matrix.transpose_of]
  rw [integral_det_columns _ (fun i _ u ↦ heatKernel T (z i-u)) (fun i _ ↦ hi i),← det_transpose]
  congr 1
  ext i j
  rw [transpose_apply,of_apply,of_apply]
  exact (integral_heat_transposed_tail_difference T (z i) (hx (Fin.castSucc_lt_succ (i := j))).le).symm

theorem measurableSet_gelfandTsetlinUpperRows {n : ℕ} (z : Fin n → ℝ) :
    MeasurableSet (gelfandTsetlinUpperRows z) := by
  refine MeasurableSet.univ_pi fun j ↦ MeasurableSet.inter ?_ ?_
  · exact Fin.cases (by simp) (fun _ ↦ by simp) j
  · exact Fin.lastCases (by simp) (fun _ ↦ by simp) j

theorem mem_gelfandTsetlinUpperRows_iff {n : ℕ} {z : Fin n → ℝ} {y : Fin (n+1) → ℝ} :
    y ∈ gelfandTsetlinUpperRows z ↔ z ∈ gelfandTsetlinInterlacingRow y := by
  constructor
  · intro hy i _
    have hh := (hy i.castSucc (mem_univ _)).2
    have h₁ : y i.castSucc ∈ Iio (z i) := by
      simpa only [Fin.lastCases_castSucc] using hh
    have h₂ : y i.succ ∈ Ioi (z i) := (hy i.succ (mem_univ _)).1
    exact ⟨h₁,h₂⟩
  · intro hz j _
    constructor
    · refine Fin.cases ?_ (fun i ↦ ?_) j
      · exact mem_univ _
      · exact (hz i (mem_univ _)).2
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.lastCases_last]
        exact mem_univ _
      · rw [Fin.lastCases_castSucc]
        exact (hz i (mem_univ _)).1

/-- On ordered rows the Dyson transition is the Vandermonde Doob
transform of the killed heat determinant. -/
@[expose] def brownianDysonTransitionDensity {n : ℕ} (T : ℝ≥0) (x y : Fin n → ℝ) : ℝ :=
  (Matrix.vandermonde y).det/(Matrix.vandermonde x).det*brownianDeterminantTransition T x y

/-- The Gelfand–Tsetlin row link density on its interlacing region. -/
@[expose] def gelfandTsetlinRowDensity {n : ℕ} (x : Fin (n+1) → ℝ) (z : Fin n → ℝ) : ℝ :=
  (n.factorial:ℝ)*(Matrix.vandermonde z).det/(Matrix.vandermonde x).det

end HalfSpaceKPZ.Polymer
