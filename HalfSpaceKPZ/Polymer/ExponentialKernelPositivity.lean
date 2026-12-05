module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-! # Total positivity of the exponential kernel -/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

private theorem integral_det_columns {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    [DecidableEq ι] (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : ι → ι → X → ℝ) (hi : ∀ i j, Integrable (f i j) (μ j)) :
    (∫ x : ι → X, (Matrix.of fun i j ↦ f i j (x j)).det ∂Measure.pi μ) =
      (Matrix.of fun i j ↦ ∫ x, f i j x ∂μ j).det := by
  let P (σ : Equiv.Perm ι) (x : ι → X) := ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f (σ i) i (x i)
  have hP (σ : Equiv.Perm ι) : Integrable (P σ) (Measure.pi μ) :=
    (Integrable.fintype_prod fun i ↦ hi (σ i) i).const_mul _
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  change (∫ x, ∑ σ : Equiv.Perm ι, P σ x ∂Measure.pi μ) = _
  rw [integral_finsetSum _ fun σ _ ↦ hP σ]
  apply Finset.sum_congr rfl
  intro σ _
  unfold P
  rw [integral_const_mul, integral_fintype_prod_eq_prod]

private theorem det_eq_det_columnDifference_minor {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hM : ∀ j, M 0 j = 1) :
    M.det = (Matrix.of fun i j : Fin n ↦ M i.succ j.succ - M i.succ j.castSucc).det := by
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j ↦
    Fin.cases (if i = 0 then 1 else 0)
      (fun k ↦ (if i = k.succ then 1 else 0) - (if i = k.castSucc then 1 else 0)) j
  have hTri : D.IsUpperTriangular := by
    intro i j hij
    refine Fin.cases ?_ (fun k ↦ ?_) j hij
    · intro h
      change 0 < i at h
      simp [D, ne_of_gt h]
    · intro h
      change k.succ < i at h
      have hk : k.castSucc < i := lt_trans Fin.castSucc_lt_succ h
      simp [D, ne_of_gt h, ne_of_gt hk]
  have hDiag (i : Fin (n+1)) : D i i = 1 := by
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [D]
    · simp [D, ne_of_gt (Fin.castSucc_lt_succ (i := k))]
  have hDet : D.det = 1 := by rw [Matrix.det_of_isUpperTriangular hTri]; simp [hDiag]
  let N := M * D
  have hZero (i : Fin (n+1)) : N i 0 = M i 0 := by
    simp [N, D, Matrix.mul_apply]
  have hSucc (i : Fin (n+1)) (j : Fin n) : N i j.succ = M i j.succ - M i j.castSucc := by
    simp [N, D, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]
  have hMinor : N.submatrix Fin.succ Fin.succ =
      Matrix.of fun i j : Fin n ↦ M i.succ j.succ - M i.succ j.castSucc := by
    ext i j
    exact hSucc i.succ j
  calc
    M.det = N.det := by rw [Matrix.det_mul, hDet, mul_one]
    _ = _ := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp [hZero, hSucc, hM, hMinor, Fin.succAbove_zero]

/-- The determinant of the exponential kernel is positive on strictly
ordered configurations of any finite size. -/
theorem det_exp_mul_pos {n : ℕ} (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    0 < (Matrix.of fun i j ↦ exp (x i * y j)).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    let w (i : Fin (n+1)) := x i - x 0
    let M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j ↦ exp (w i * y j)
    have hFactor : (Matrix.of fun i j ↦ exp (x i*y j)).det =
        (∏ j, exp (x 0*y j))*M.det := by
      rw [← Matrix.det_mul_row]
      congr 1
      ext i j
      change exp (x i*y j) = exp (x 0*y j)*exp (w i*y j)
      rw [← exp_add]
      congr 1
      unfold w
      ring
    rw [hFactor]
    apply mul_pos (Finset.prod_pos fun _ _ ↦ exp_pos _)
    rw [det_eq_det_columnDifference_minor M (by intro j; simp [M,w])]
    let a (j : Fin n) := y j.castSucc
    let b (j : Fin n) := y j.succ
    let μ (j : Fin n) : Measure ℝ := volume.restrict (Ioc (a j) (b j))
    let f (i j : Fin n) (t : ℝ) := w i.succ*exp (w i.succ*t)
    have hab (j : Fin n) : a j < b j := hy Fin.castSucc_lt_succ
    have hi (i j : Fin n) : IntervalIntegrable (f i j) volume (a j) (b j) := by
      apply Continuous.intervalIntegrable
      unfold f
      fun_prop
    have hInt (i j : Fin n) : (∫ t, f i j t ∂μ j) = M i.succ j.succ - M i.succ j.castSucc := by
      rw [← intervalIntegral.integral_of_le (hab j).le]
      change (∫ t in a j..b j, f i j t) = exp (w i.succ*b j) - exp (w i.succ*a j)
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ exp (w i.succ*t)) _ (hi i j)
      intro t _
      simpa [f,mul_comm] using ((hasDerivAt_id t).const_mul (w i.succ)).exp
    have hFit : (Matrix.of fun i j : Fin n ↦ M i.succ j.succ - M i.succ j.castSucc) =
        Matrix.of fun i j ↦ ∫ t, f i j t ∂μ j := by
      ext i j
      exact (hInt i j).symm
    have hI (i j : Fin n) : Integrable (f i j) (μ j) := (hi i j).1
    rw [hFit, ← integral_det_columns μ f hI]
    let ρ : Measure (Fin n → ℝ) := Measure.pi μ
    let U : Set (Fin n → ℝ) := Set.pi univ (fun j ↦ Ioc (a j) (b j))
    have hU : ∀ᵐ z ∂ρ, z ∈ U := by
      have H (i : Fin n) : ∀ᵐ z ∂ρ, z i ∈ Ioc (a i) (b i) :=
        (Measure.tendsto_eval_ae_ae (i := i)).eventually (ae_restrict_mem measurableSet_Ioc)
      exact (ae_all_iff.mpr H).mono fun z hz ↦ by simpa [U, Set.mem_pi] using hz
    let F (z : Fin n → ℝ) := (Matrix.of fun i j ↦ f i j (z j)).det
    have hPos (z : Fin n → ℝ) (hz : z ∈ U) : 0 < F z := by
      have hz' (i : Fin n) : z i ∈ Ioc (a i) (b i) := hz i (mem_univ i)
      have hmono : StrictMono z := by
        intro i j hij
        have h : i.succ ≤ j.castSucc := by
          change i.val+1 ≤ j.val
          exact Nat.succ_le_of_lt hij
        exact ((hz' i).2.trans (hy.monotone h)).trans_lt (hz' j).1
      have hw : StrictMono (fun i : Fin n ↦ w i.succ) := by
        intro i j h
        exact sub_lt_sub_right (hx (Fin.succ_lt_succ_iff.mpr h)) _
      have hw₀ (i : Fin n) : 0 < w i.succ := sub_pos.mpr (hx (Fin.succ_pos i))
      let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ exp (w i.succ*z j)
      change 0 < (Matrix.of fun i j ↦ w i.succ * B i j).det
      rw [Matrix.det_mul_column (fun i ↦ w i.succ) B]
      exact mul_pos (Finset.prod_pos fun i _ ↦ hw₀ i) (ih _ _ hw hmono)
    have hIntegrable : Integrable F ρ := by
      unfold F
      simp_rw [Matrix.det_apply', Matrix.of_apply]
      exact integrable_finsetSum _ fun σ _ ↦ (Integrable.fintype_prod fun i ↦ hI (σ i) i).const_mul _
    apply (integral_pos_iff_support_of_nonneg_ae (hU.mono fun z hz ↦ (hPos z hz).le) hIntegrable).mpr
    have hSubset : U ⊆ Function.support F := fun z hz ↦ (hPos z hz).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hSubset)
    rw [Measure.pi_pi]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_self, Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab j))).ne'

end HalfSpaceKPZ.Polymer
