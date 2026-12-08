import AggarwalHuang.HermiteGaussianMeasure
import AggarwalHuang.FredholmFinite
import AggarwalHuang.HermitianGaussianRow
import Mathlib.Probability.Moments.Basic

/-!
# Exponential concentration of finite Hermite eigenvalue counts
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory Matrix
open SixVertexJams.Dyson
open scoped ENNReal Topology BigOperators

noncomputable section

/-- The number of eigenvalues strictly above a threshold, in any labelling. -/
def gueCountAbove {ι : Type*} [Fintype ι] (s : ℝ) (x : ι → ℝ) : ℕ :=
  ∑ i, if s < x i then 1 else 0

theorem gueCountAbove_le_card {ι : Type*} [Fintype ι] (s : ℝ) (x : ι → ℝ) :
    gueCountAbove s x ≤ Fintype.card ι := by
  unfold gueCountAbove
  exact (Finset.sum_le_sum (g := fun _ => 1) fun i _ => by split <;> simp).trans_eq (by simp)

theorem measurable_gueCountAbove {ι : Type*} [Fintype ι] (s : ℝ) :
    Measurable (gueCountAbove (ι := ι) s) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite ((measurable_pi_apply i) measurableSet_Ioi) measurable_const measurable_const

private theorem measurable_real_gueCountAbove {ι : Type*} [Fintype ι] (s : ℝ) :
    Measurable (fun x : ι → ℝ => (gueCountAbove s x : ℝ)) :=
  (show Measurable (fun j : ℕ => (j : ℝ)) from Measurable.of_discrete).comp (measurable_gueCountAbove s)

theorem gueCountAbove_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (s : ℝ) (x : κ → ℝ) : gueCountAbove s (x ∘ e) = gueCountAbove s x := by
  unfold gueCountAbove
  exact Equiv.sum_comp e (fun i => if s < x i then 1 else 0)

/-- Compression of the Gaussian Hermite projection to a half-line. -/
def gueCountGram (n : ℕ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x in Ioi s, gaussianHermite i.val x * gaussianHermite j.val x ∂gaussianReal 0 1

def gueCountVarianceProxy (n : ℕ) (s : ℝ) : ℝ :=
  (gueCountGram n s).trace-(gueCountGram n s * gueCountGram n s).trace

private theorem gaussianHermite_measurable (n : ℕ) : Measurable (gaussianHermite n) :=
  (realHermite n).continuous.measurable.div_const _

private def countWeight (s θ : ℝ) (x : ℝ) : ℝ := if s < x then Real.exp θ else 1

private theorem countWeight_measurable (s θ : ℝ) : Measurable (countWeight s θ) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private theorem prod_countWeight {n : ℕ} (s θ : ℝ) (x : Fin n → ℝ) :
    ∏ j, countWeight s θ (x j) = Real.exp (θ*(gueCountAbove s x : ℝ)) := by
  unfold gueCountAbove
  rw [Nat.cast_sum,Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : s < x j <;> simp [countWeight,h]

private theorem integral_gaussianHermite_countWeight (n : ℕ) (s θ : ℝ) (i j : Fin n) :
    (∫ x, gaussianHermite i.val x*countWeight s θ x*gaussianHermite j.val x ∂gaussianReal 0 1) =
      (1+(Real.exp θ-1) • gueCountGram n s) i j := by
  let f (x : ℝ) := gaussianHermite i.val x*gaussianHermite j.val x
  have hf : Integrable f (gaussianReal 0 1) := integrable_gaussianHermite_mul _ _
  have hW (x : ℝ) : gaussianHermite i.val x*countWeight s θ x*gaussianHermite j.val x =
      f x + (Real.exp θ-1)*((Ioi s).indicator f x) := by
    by_cases hx : x ∈ Ioi s
    · rw [indicator_of_mem hx]
      have h : s < x := hx
      simp only [countWeight,if_pos h,f]
      ring
    · rw [indicator_of_notMem hx]
      have h : ¬ s < x := hx
      simp [countWeight,h,f]
  simp_rw [hW]
  rw [integral_add hf ((hf.indicator measurableSet_Ioi).const_mul _),integral_const_mul,
    integral_indicator measurableSet_Ioi]
  dsimp only [f]
  rw [integral_gaussianHermite_mul]
  simp only [Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,gueCountGram,Matrix.of_apply]
  exact congrArg (fun a : ℝ => a+_) (by simp [Fin.ext_iff])

private theorem integrable_gaussianHermite_countWeight (s θ : ℝ) (i j : ℕ) :
    Integrable (fun x => gaussianHermite i x * countWeight s θ x * gaussianHermite j x) (gaussianReal 0 1) := by
  have hM : Measurable (fun x => gaussianHermite i x*countWeight s θ x*gaussianHermite j x) :=
    ((gaussianHermite_measurable i).mul (countWeight_measurable s θ)).mul (gaussianHermite_measurable j)
  refine ((integrable_gaussianHermite_mul i j).const_mul (max 1 (Real.exp θ))).mono
    hM.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hBound : ‖countWeight s θ x‖ ≤ max 1 (Real.exp θ) := by
    unfold countWeight
    split
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact le_max_right _ _
    · simp only [norm_one]
      exact le_max_left _ _
  rw [show gaussianHermite i x*countWeight s θ x*gaussianHermite j x =
    (gaussianHermite i x*gaussianHermite j x)*countWeight s θ x by ring, norm_mul]
  change ‖gaussianHermite i x*gaussianHermite j x‖*‖countWeight s θ x‖ ≤
    ‖max 1 (Real.exp θ)*(gaussianHermite i x*gaussianHermite j x)‖
  have hMax : 0 ≤ max 1 (Real.exp θ) := zero_le_one.trans (le_max_left _ _)
  simpa only [norm_mul,Real.norm_of_nonneg hMax,mul_comm,mul_left_comm,mul_assoc] using
    mul_le_mul_of_nonneg_right hBound (norm_nonneg (gaussianHermite i x*gaussianHermite j x))

private def hermiteEvaluationDet {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j : Fin n => gaussianHermite i.val (x j)).det

private theorem measurable_hermiteEvaluationDet (n : ℕ) :
    Measurable (hermiteEvaluationDet (n := n)) := by
  apply Continuous.measurable
  unfold hermiteEvaluationDet
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact ((realHermite i.val).continuous.div_const _).comp (continuous_apply j)

private def countWeightedDeterminant {n : ℕ} (s θ : ℝ) (x : Fin n → ℝ) : ℝ :=
  hermiteEvaluationDet x ^ 2 * Real.exp (θ*(gueCountAbove s x : ℝ))

private theorem countWeightedDeterminant_eq_pair {n : ℕ} (s θ : ℝ) (x : Fin n → ℝ) :
    countWeightedDeterminant s θ x =
      (Matrix.of fun i j : Fin n => gaussianHermite i.val (x j)*countWeight s θ (x j)).det *
        (Matrix.of fun i j : Fin n => gaussianHermite i.val (x j)).det := by
  let V := Matrix.of fun i j : Fin n => gaussianHermite i.val (x j)
  have hV : Matrix.of (fun i j : Fin n => gaussianHermite i.val (x j)*countWeight s θ (x j)) =
      V*diagonal (fun j => countWeight s θ (x j)) := by
    ext i j
    simp [V,Matrix.mul_diagonal]
  rw [countWeightedDeterminant,show hermiteEvaluationDet x = V.det from rfl, hV,Matrix.det_mul,
    Matrix.det_diagonal,prod_countWeight]
  ring

private theorem integrable_countWeightedDeterminant (n : ℕ) (s θ : ℝ) :
    Integrable (countWeightedDeterminant (n := n) s θ)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  rw [show countWeightedDeterminant (n := n) s θ = _ from
    funext (countWeightedDeterminant_eq_pair s θ)]
  exact integrable_evalDet_mul_evalDet (fun i : Fin n => fun x =>
    gaussianHermite i.val x*countWeight s θ x) (fun j : Fin n => gaussianHermite j.val)
    (gaussianReal 0 1) (fun i j => integrable_gaussianHermite_countWeight s θ i.val j.val)

private theorem integral_countWeightedDeterminant (n : ℕ) (s θ : ℝ) :
    (∫ x, countWeightedDeterminant (n := n) s θ x ∂Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      (n.factorial : ℝ)*(1+(Real.exp θ-1) • gueCountGram n s).det := by
  simp_rw [countWeightedDeterminant_eq_pair]
  rw [integral_evalDet_mul_evalDet (fun i : Fin n => fun x =>
    gaussianHermite i.val x*countWeight s θ x) (fun j : Fin n => gaussianHermite j.val)
    (gaussianReal 0 1) (fun i j => integrable_gaussianHermite_countWeight s θ i.val j.val)]
  simp only [Fintype.card_fin,integral_gaussianHermite_countWeight]
  rfl

private theorem gaussianProduct_withDensity (n : ℕ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i, heatDensity 1 (x i))) := by
  have hEq : heatDensity 1 = gaussianPDFReal 0 1 := by
    funext x
    rw [heatDensity_eq_gaussianPDFReal (by norm_num : (0:ℝ) ≤ 1),Real.toNNReal_one]
  have hOne : gaussianReal 0 1 =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (heatDensity 1 x)) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    simp_rw [gaussianPDF_def,hEq]
  rw [show (fun _ : Fin n => gaussianReal 0 1) = fun _ => _ from funext fun _ => hOne]
  have hI : Integrable (heatDensity 1) volume := by rw [hEq]; exact integrable_gaussianPDFReal _ _
  exact measure_pi_withRealDensity volume hI
    (fun x => (heatDensity_pos zero_lt_one x).le)

private theorem hermiteEvaluationDet_sq_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    hermiteEvaluationDet (x ∘ σ)^2 = hermiteEvaluationDet x^2 := by
  let V := Matrix.of fun i j : Fin n => gaussianHermite i.val (x j)
  change (V.submatrix id σ).det^2 = V.det^2
  rw [Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem hermiteEvaluationDet_eq_zero_of_collision {n : ℕ} {x : Fin n → ℝ}
    (h : ¬ Function.Injective x) : hermiteEvaluationDet x = 0 := by
  simp only [Function.Injective] at h
  push_neg at h
  obtain ⟨i,j,hij,hn⟩ := h
  unfold hermiteEvaluationDet
  exact Matrix.det_zero_of_column_eq hn (fun k => by simp only [Matrix.of_apply,hij])

/-- The finite GUE count moment is the determinant of a finite Hermite compression. -/
theorem integral_exp_gueCountAbove_dyson (n : ℕ) (s θ : ℝ) :
    (∫ x, Real.exp (θ*(gueCountAbove s x : ℝ))
      ∂dysonMotionMeasure 1 (zeroChamberPoint n)) =
      (1+(Real.exp θ-1) • gueCountGram n s).det := by
  let H (x : Fin n → ℝ) := ∏ i, heatDensity 1 (x i)
  let W := countWeightedDeterminant (n := n) s θ
  let F (x : Fin n → ℝ) := H x * W x
  have hH : Measurable H := by
    apply Finset.measurable_fun_prod
    intro i _
    have hEq : heatDensity 1 = gaussianPDFReal 0 1 := by
      funext a
      rw [heatDensity_eq_gaussianPDFReal (by norm_num : (0:ℝ) ≤ 1),Real.toNNReal_one]
    rw [hEq]
    exact (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  have hH₀ (x : Fin n → ℝ) : 0 ≤ H x :=
    Finset.prod_nonneg fun _ _ => (heatDensity_pos zero_lt_one _).le
  have hWith : Integrable W ((volume : Measure (Fin n → ℝ)).withDensity
      (fun x => ENNReal.ofReal (H x))) := by
    rw [← gaussianProduct_withDensity n]
    exact integrable_countWeightedDeterminant n s θ
  have hFI : Integrable F volume := by
    have h := (integrable_withDensity_iff_integrable_smul' hH.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hWith
    simpa only [ENNReal.toReal_ofReal (hH₀ _),smul_eq_mul] using h
  have hFS (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : F (x ∘ σ) = F x := by
    dsimp only [F,W,countWeightedDeterminant,H]
    rw [show (∏ i, heatDensity 1 ((x ∘ σ) i)) = ∏ i, heatDensity 1 (x i) from
      Equiv.prod_comp σ (fun i => heatDensity 1 (x i)),
      hermiteEvaluationDet_sq_perm,gueCountAbove_reindex]
  have hFZ (x : Fin n → ℝ) (hx : ¬ Function.Injective x) : F x = 0 := by
    simp [F,W,countWeightedDeterminant,hermiteEvaluationDet_eq_zero_of_collision hx]
  have hIntF : (∫ x, F x) = (n.factorial : ℝ)*(1+(Real.exp θ-1) • gueCountGram n s).det := by
    have h := integral_countWeightedDeterminant n s θ
    rw [gaussianProduct_withDensity n,integral_withDensity_eq_integral_toReal_smul
      hH.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
    simpa only [F,W,ENNReal.toReal_ofReal (hH₀ _),smul_eq_mul] using h
  have hIntDyson :
      (∫ x, Real.exp (θ*(gueCountAbove s x : ℝ)) ∂dysonMotionMeasure 1 (zeroChamberPoint n)) =
        ∫ x in strictChamber n, F x := by
    rw [integral_dysonMotionMeasure zero_lt_one]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change chamberHeatDensity 1 (fun _ => 0) x * Real.exp (θ*(gueCountAbove s x : ℝ)) = F x
    rw [chamberHeatDensity_zero_one_eq_gaussianHermite,
      det_gaussianHermiteKernel]
    unfold F W countWeightedDeterminant hermiteEvaluationDet H
    rw [det_gaussianHermite_eval_sq]
    ring
  rw [hIntDyson]
  have h := (integral_eq_factorial_mul_integral_strictChamber F hFI hFS hFZ).symm.trans hIntF
  exact (mul_left_cancel₀ (show (n.factorial:ℝ) ≠ 0 by exact_mod_cast (Nat.factorial_ne_zero n))) h

private def gaussianHermitePairing (n : ℕ) (S : Set ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x in S, gaussianHermite i.val x * gaussianHermite j.val x ∂gaussianReal 0 1

private theorem gaussianHermitePairing_posSemidef (n : ℕ) (S : Set ℝ) :
    (gaussianHermitePairing n S).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.IsHermitian.ext_iff.mpr (fun i j => ?_), fun a => ?_⟩
  · simp only [gaussianHermitePairing,Matrix.of_apply,star_trivial,mul_comm]
  · have hInt (i j : Fin n) : IntegrableOn
        (fun x => (a i*gaussianHermite i.val x)*(a j*gaussianHermite j.val x)) S (gaussianReal 0 1) := by
      refine ((integrable_gaussianHermite_mul i.val j.val).const_mul (a i*a j)).restrict.congr ?_
      filter_upwards with x
      ring
    have hQuad : star a ⬝ᵥ (gaussianHermitePairing n S *ᵥ a) =
        ∫ x in S, (∑ i, a i*gaussianHermite i.val x)^2 ∂gaussianReal 0 1 := by
      calc
        _ = ∑ i, ∑ j, a i*(gaussianHermitePairing n S i j*a j) := by
          simp only [dotProduct,mulVec,Pi.star_apply,star_trivial,Finset.mul_sum]
        _ = ∑ i, ∑ j, ∫ x in S,
            (a i*gaussianHermite i.val x)*(a j*gaussianHermite j.val x) ∂gaussianReal 0 1 := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simp only [gaussianHermitePairing,Matrix.of_apply]
          rw [← integral_mul_const,← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with x
          ring
        _ = ∫ x in S, ∑ i, ∑ j,
            (a i*gaussianHermite i.val x)*(a j*gaussianHermite j.val x) ∂gaussianReal 0 1 := by
          rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt i j))]
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_finsetSum _ (fun j _ => hInt i j)]
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with x
          rw [pow_two,Finset.sum_mul]
          simp_rw [Finset.mul_sum]
    rw [hQuad]
    exact integral_nonneg (fun _ => sq_nonneg _)

theorem gueCountGram_posSemidef (n : ℕ) (s : ℝ) : (gueCountGram n s).PosSemidef :=
  gaussianHermitePairing_posSemidef n (Ioi s)

theorem one_sub_gueCountGram_posSemidef (n : ℕ) (s : ℝ) : (1-gueCountGram n s).PosSemidef := by
  have hEq : 1-gueCountGram n s = gaussianHermitePairing n (Iic s) := by
    ext i j
    apply sub_eq_of_eq_add
    have h := integral_add_compl (measurableSet_Ioi (a := s)) (integrable_gaussianHermite_mul i.val j.val)
    rw [compl_Ioi,integral_gaussianHermite_mul] at h
    change (if i = j then (1 : ℝ) else 0) =
      (∫ x in Iic s, gaussianHermite i.val x * gaussianHermite j.val x ∂gaussianReal 0 1) +
      (∫ x in Ioi s, gaussianHermite i.val x * gaussianHermite j.val x ∂gaussianReal 0 1)
    simpa only [Fin.ext_iff, add_comm] using h.symm
  rw [hEq]
  exact gaussianHermitePairing_posSemidef n (Iic s)

/-- Exponential moments of the centered GUE count have a finite-dimensional variance bound. -/
theorem centered_exp_gueCountAbove_bound (n : ℕ) (s θ : ℝ) (hθ : |θ| ≤ 1) :
    let μ := dysonMotionMeasure 1 (zeroChamberPoint n)
    let N (x : Fin n → ℝ) := (gueCountAbove s x : ℝ)-(gueCountGram n s).trace
    Integrable (fun x => Real.exp (θ*N x)) μ ∧
      (∫ x, Real.exp (θ*N x) ∂μ) ≤ Real.exp (θ^2*gueCountVarianceProxy n s) := by
  dsimp only
  let μ := dysonMotionMeasure 1 (zeroChamberPoint n)
  let C := (gueCountGram n s).trace
  letI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability zero_lt_one _
  have hMeas : Measurable (fun x : Fin n → ℝ => Real.exp (θ*((gueCountAbove s x : ℝ)-C))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_real_gueCountAbove s).sub_const C))
  constructor
  · refine (integrable_const (Real.exp (|θ| * ((n:ℝ)+|C|)))).mono' hMeas.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hN : (gueCountAbove s x : ℝ) ≤ (n:ℝ) := by
      exact_mod_cast (show gueCountAbove s x ≤ n from (gueCountAbove_le_card s x).trans_eq (Fintype.card_fin n))
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_left
      (by rwa [abs_of_nonneg (Nat.cast_nonneg _)]) _)) (abs_nonneg _)
  · have hRearrange :
        (fun x : Fin n → ℝ => Real.exp (θ*((gueCountAbove s x : ℝ)-C))) =
          fun x => Real.exp (-θ*C)*Real.exp (θ*(gueCountAbove s x : ℝ)) := by
      funext x
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hRearrange,integral_const_mul,integral_exp_gueCountAbove_dyson]
    exact centered_det_exp_bound _ (gueCountGram_posSemidef n s) (one_sub_gueCountGram_posSemidef n s) θ hθ

theorem dysonCountAbove_upper_deviation (n : ℕ) (s r : ℝ) :
    dysonMotionMeasure 1 (zeroChamberPoint n)
      {x | r ≤ (gueCountAbove s x : ℝ)-(gueCountGram n s).trace} ≤
      ENNReal.ofReal (Real.exp (gueCountVarianceProxy n s-r)) := by
  let μ := dysonMotionMeasure 1 (zeroChamberPoint n)
  let N (x : Fin n → ℝ) := (gueCountAbove s x : ℝ)-(gueCountGram n s).trace
  letI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability zero_lt_one _
  have h := centered_exp_gueCountAbove_bound n s 1 (by norm_num)
  have hm := measure_ge_le_exp_mul_mgf (X := N) (μ := μ) (t := 1) r zero_le_one h.1
  change μ {x | r ≤ N x} ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-r)*Real.exp (gueCountVarianceProxy n s) := by
      simp only [neg_one_mul] at hm
      refine hm.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
      simpa only [mgf,one_mul,one_pow] using h.2
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem dysonCountAbove_lower_deviation (n : ℕ) (s r : ℝ) :
    dysonMotionMeasure 1 (zeroChamberPoint n)
      {x | (gueCountAbove s x : ℝ)-(gueCountGram n s).trace ≤ -r} ≤
      ENNReal.ofReal (Real.exp (gueCountVarianceProxy n s-r)) := by
  let μ := dysonMotionMeasure 1 (zeroChamberPoint n)
  let N (x : Fin n → ℝ) := (gueCountAbove s x : ℝ)-(gueCountGram n s).trace
  letI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability zero_lt_one _
  have h := centered_exp_gueCountAbove_bound n s (-1) (by norm_num)
  have hm := measure_le_le_exp_mul_mgf (X := N) (μ := μ) (t := -1) (-r) (by norm_num) h.1
  change μ {x | N x ≤ -r} ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-r)*Real.exp (gueCountVarianceProxy n s) := by
      simp only [neg_neg,one_mul] at hm
      refine hm.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
      simpa only [mgf,neg_sq,one_pow,one_mul,N,μ] using h.2
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem standardGUE_map_increasing (n : ℕ) :
    (standardGaussianCoordinates (HermitianCoordinate n)).map
      (fun z => finiteIncreasingEigenvalues (hermitianOfCoordinates z)) =
      dysonMotionMeasure 1 (zeroChamberPoint n) := by
  have h := hermitianGaussianSpectralMeasure_eq_centered_map 1 (zeroChamberPoint n).val
  rw [hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure zero_lt_one] at h
  have h0 : diagonalHermitianCoordinates (zeroChamberPoint n).val = 0 := by
    funext i
    cases i <;> rfl
  rw [h0] at h
  simpa only [standardGaussianCoordinates,Real.toNNReal_one,zero_add] using h.symm

private theorem gueCountAbove_finiteIncreasingEigenvalues (n : ℕ)
    (A : HermitianMatrix (Fin n)) (s : ℝ) :
    gueCountAbove s (finiteIncreasingEigenvalues A) = gueCountAbove s (sortedEigenvalues A) := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (finCongr (Fintype.card_fin n)).symm.trans Fin.revPerm
  exact gueCountAbove_reindex e s (sortedEigenvalues A)

theorem standardGUE_countAbove_upper_deviation (n : ℕ) (s r : ℝ) :
    standardGaussianCoordinates (HermitianCoordinate n)
      {z | r ≤ (gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ)-
        (gueCountGram n s).trace} ≤ ENNReal.ofReal (Real.exp (gueCountVarianceProxy n s-r)) := by
  let G (z : HermitianCoordinate n → ℝ) := finiteIncreasingEigenvalues (hermitianOfCoordinates z)
  let E : Set (Fin n → ℝ) := {x | r ≤ (gueCountAbove s x : ℝ)-(gueCountGram n s).trace}
  have hG : Measurable G := (continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates).measurable
  have hE : MeasurableSet E := measurableSet_le measurable_const
    ((measurable_real_gueCountAbove s).sub_const _)
  have hP : {z : HermitianCoordinate n → ℝ |
      r ≤ (gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ)-(gueCountGram n s).trace} = G ⁻¹' E := by
    ext z
    simp [G,E,gueCountAbove_finiteIncreasingEigenvalues]
  rw [hP,← Measure.map_apply hG hE,standardGUE_map_increasing]
  exact dysonCountAbove_upper_deviation n s r

theorem standardGUE_countAbove_lower_deviation (n : ℕ) (s r : ℝ) :
    standardGaussianCoordinates (HermitianCoordinate n)
      {z | (gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ)-
        (gueCountGram n s).trace ≤ -r} ≤ ENNReal.ofReal (Real.exp (gueCountVarianceProxy n s-r)) := by
  let G (z : HermitianCoordinate n → ℝ) := finiteIncreasingEigenvalues (hermitianOfCoordinates z)
  let E : Set (Fin n → ℝ) := {x | (gueCountAbove s x : ℝ)-(gueCountGram n s).trace ≤ -r}
  have hG : Measurable G := (continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates).measurable
  have hE : MeasurableSet E := measurableSet_le
    ((measurable_real_gueCountAbove s).sub_const _) measurable_const
  have hP : {z : HermitianCoordinate n → ℝ |
      (gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ)-(gueCountGram n s).trace ≤ -r} = G ⁻¹' E := by
    ext z
    simp [G,E,gueCountAbove_finiteIncreasingEigenvalues]
  rw [hP,← Measure.map_apply hG hE,standardGUE_map_increasing]
  exact dysonCountAbove_lower_deviation n s r

end
end AggarwalHuang
