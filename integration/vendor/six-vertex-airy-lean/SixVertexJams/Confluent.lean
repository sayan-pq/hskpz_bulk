import SixVertexJams.FramedHankel
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix

/-!
# Confluent determinants

A Vandermonde change of rows extracts the Taylor coefficients before taking
the determinant. The following finite-matrix lemma isolates the scaling
argument from the Taylor estimates used in the confluent limit.
-/

namespace SixVertexJams.Confluent

open Matrix Filter Set Asymptotics
open scoped Topology BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row scaling by the chosen powers of the common displacement. -/
def powerDiagonal (degree : ι → ℕ) (t : ℝ) : Matrix ι ι ℝ :=
  diagonal fun i => t ^ degree i

def residual (B : ℝ → Matrix ι ι ℝ) (V C : Matrix ι ι ℝ)
    (degree : ι → ℕ) (J : ℕ) (t : ℝ) : Matrix ι ι ℝ :=
  (t ^ J)⁻¹ • (B t - V * powerDiagonal degree t * C)

def recovered (B : ℝ → Matrix ι ι ℝ) (V C : Matrix ι ι ℝ)
    (degree : ι → ℕ) (J : ℕ) (t : ℝ) : Matrix ι ι ℝ :=
  C + powerDiagonal (fun i => J - degree i) t * V⁻¹ * residual B V C degree J t

omit [Fintype ι] in
theorem continuous_powerDiagonal (degree : ι → ℕ) : Continuous (powerDiagonal degree) := by
  apply continuous_matrix
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [powerDiagonal, diagonal_apply_eq] using (continuous_pow (degree i))
  · simpa only [powerDiagonal, diagonal_apply_ne _ hij] using (continuous_const (y := (0 : ℝ)))

theorem reconstruct (B : ℝ → Matrix ι ι ℝ) (V C : Matrix ι ι ℝ)
    (degree : ι → ℕ) (J : ℕ) (hDegree : ∀ i, degree i ≤ J)
    (hV : IsUnit V.det) {t : ℝ} (ht : t ≠ 0) :
    V * powerDiagonal degree t * recovered B V C degree J t = B t := by
  have hd : powerDiagonal degree t * powerDiagonal (fun i => J - degree i) t =
      (t ^ J) • (1 : Matrix ι ι ℝ) := by
    unfold powerDiagonal
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
        ← pow_add, Nat.add_sub_of_le (hDegree i)]
    · simp only [diagonal_apply_ne _ hij, Matrix.smul_apply, one_apply_ne hij, smul_zero]
  have hR : V * ((t ^ J) • (1 : Matrix ι ι ℝ)) * V⁻¹ * residual B V C degree J t =
        (t ^ J) • residual B V C degree J t := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hV,
      Matrix.smul_mul, Matrix.one_mul]
  calc
    V * powerDiagonal degree t * recovered B V C degree J t =
      V * powerDiagonal degree t * C +
      V * (powerDiagonal degree t * powerDiagonal (fun i => J - degree i) t) *
        V⁻¹ * residual B V C degree J t := by
        unfold recovered
        simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = V * powerDiagonal degree t * C + (t ^ J) • residual B V C degree J t := by
      rw [hd, hR]
    _ = _ := by
      unfold residual
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ht), one_smul]
      abel

theorem tendsto_recovered (B : ℝ → Matrix ι ι ℝ) (V C : Matrix ι ι ℝ)
    (degree : ι → ℕ) (J : ℕ)
    (hR : Tendsto (residual B V C degree J) (𝓝[≠] (0 : ℝ)) (𝓝 0)) :
    Tendsto (recovered B V C degree J) (𝓝[≠] (0 : ℝ)) (𝓝 C) := by
  have hD : Tendsto (powerDiagonal (fun i => J - degree i)) (𝓝[≠] (0 : ℝ))
      (𝓝 (powerDiagonal (fun i => J - degree i) 0)) :=
    (continuous_powerDiagonal _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  unfold recovered
  simpa only [Matrix.mul_zero, add_zero] using
    tendsto_const_nhds.add ((hD.mul tendsto_const_nhds).mul hR)

/-- A determinant divided by its Vandermonde and row powers tends to the
determinant of the coefficient matrix when its scaled residual tends to zero. -/
theorem tendsto_det_quotient_of_residual
    (B : ℝ → Matrix ι ι ℝ) (V C : Matrix ι ι ℝ) (degree : ι → ℕ) (J : ℕ)
    (hDegree : ∀ i, degree i ≤ J) (hV : IsUnit V.det)
    (hR : Tendsto (residual B V C degree J) (𝓝[≠] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun t : ℝ => (B t).det / (t ^ (∑ i, degree i) * V.det))
      (𝓝[≠] (0 : ℝ)) (𝓝 C.det) := by
  have hCont : Continuous (fun M : Matrix ι ι ℝ => M.det) := continuous_id.matrix_det
  have hD := hCont.continuousAt.tendsto.comp (tendsto_recovered B V C degree J hR)
  refine hD.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have hRec := congrArg Matrix.det (reconstruct B V C degree J hDegree hV ht')
  rw [Matrix.det_mul, Matrix.det_mul, powerDiagonal, Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum] at hRec
  change (recovered B V C degree J t).det = _
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ ht') hV.ne_zero)).2
  linear_combination hRec

section TaylorRows

variable {n : ℕ}

/-- The values in the sampled rows at the nodes (t,c_i). -/
def sampledRows {κ : Type*} (F : ℝ → κ → ℝ) (c : Fin (n + 1) → ℝ) (t : ℝ) :
    Matrix (Fin (n + 1)) κ ℝ :=
  Matrix.of fun i j => F (t * c i) j

/-- The Taylor coefficients at the common limit of the row parameters. -/
def taylorRows {κ : Type*} (n : ℕ) (F : ℝ → κ → ℝ) : Matrix (Fin (n + 1)) κ ℝ :=
  Matrix.of fun i j => iteratedDeriv i.val (fun x => F x j) 0 / (i.val.factorial : ℝ)

private theorem littleO_taylor_at_zero {f : ℝ → ℝ} (h : ContDiffAt ℝ (n : ℕ) f 0) :
    (fun x => f x - ∑ i : Fin (n + 1),
      iteratedDeriv i.val f 0 / (i.val.factorial : ℝ) * x ^ i.val) =o[𝓝 (0 : ℝ)]
      (fun x : ℝ => x ^ n) := by
  obtain ⟨U, hU, hCU⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hSub⟩ := Metric.mem_nhds_iff.mp hU
  have hBall := taylor_isLittleO (convex_ball (0 : ℝ) r)
    (Metric.mem_ball_self hr) (hCU.mono hSub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds (0 : ℝ) hr)] at hBall
  have hPoly (x : ℝ) : taylorWithinEval f n (Metric.ball 0 r) 0 x =
      ∑ i : Fin (n + 1), iteratedDeriv i.val f 0 / (i.val.factorial : ℝ) * x ^ i.val := by
    rw [taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr)]
    simp only [sub_zero, smul_eq_mul]
    ring
  simpa only [hPoly, sub_zero] using hBall

private theorem sampledRows_expansion {κ : Type*} (F : ℝ → κ → ℝ) (c : Fin (n + 1) → ℝ)
    (t : ℝ) (i : Fin (n + 1)) (j : κ) :
    (sampledRows F c t - vandermonde c * powerDiagonal Fin.val t * taylorRows n F :
      Matrix (Fin (n + 1)) κ ℝ) i j =
      F (t * c i) j - ∑ k : Fin (n + 1),
        iteratedDeriv k.val (fun x => F x j) 0 / (k.val.factorial : ℝ) * (t * c i) ^ k.val := by
  unfold sampledRows taylorRows powerDiagonal
  simp only [Matrix.sub_apply]
  rw [Matrix.mul_apply]
  simp_rw [mul_diagonal, vandermonde_apply, Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow]
  ring

private theorem tendsto_scalarTaylorError {f : ℝ → ℝ} (hf : ContDiffAt ℝ (n : ℕ) f 0) (c : ℝ) :
    Tendsto (fun t : ℝ => (f (t * c) - ∑ i : Fin (n + 1),
      iteratedDeriv i.val f 0 / (i.val.factorial : ℝ) * (t * c) ^ i.val) / t ^ n)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hX : Tendsto (fun t : ℝ => t * c) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using h0.mul_const c
  have hLittle := (littleO_taylor_at_zero hf).comp_tendsto hX
  have hBig : (fun t : ℝ => (t * c) ^ n) =O[𝓝[≠] (0 : ℝ)] (fun t => t ^ n) := by
    simp only [mul_pow]
    simpa only [mul_comm] using
      (isBigO_const_mul_self (c ^ n) (fun t : ℝ => t ^ n) (𝓝[≠] (0 : ℝ)))
  exact (hLittle.trans_isBigO hBig).tendsto_div_nhds_zero

theorem tendsto_taylor_residual (F : ℝ → Fin (n + 1) → ℝ) (c : Fin (n + 1) → ℝ)
    (hF : ∀ j, ContDiffAt ℝ (n : ℕ) (fun x => F x j) 0) :
    Tendsto (residual (sampledRows F c) (vandermonde c) (taylorRows n F) Fin.val n)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  convert tendsto_scalarTaylorError (hF j) (c i) using 1
  · funext t
    simp only [residual, Matrix.smul_apply, sampledRows_expansion,
      smul_eq_mul, div_eq_mul_inv]
    ring
  · rw [Matrix.zero_apply]

/-- The analytic row confluence of a determinant evaluated at distinct linearly collapsing nodes. -/
theorem tendsto_sampledRows_det_div (F : ℝ → Fin (n + 1) → ℝ) (c : Fin (n + 1) → ℝ)
    (hc : Function.Injective c)
    (hF : ∀ j, ContDiffAt ℝ (n : ℕ) (fun x => F x j) 0) :
    Tendsto (fun t : ℝ => (sampledRows F c t).det /
      (t ^ (∑ i : Fin (n + 1), i.val) * (vandermonde c).det))
      (𝓝[≠] (0 : ℝ)) (𝓝 (taylorRows n F).det) :=
  tendsto_det_quotient_of_residual _ _ _ Fin.val n
    (fun i => Nat.le_of_lt_succ i.isLt)
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.2 hc))
    (tendsto_taylor_residual F c hF)

abbrev FramedIndex (n : ℕ) := Fin 1 ⊕ Fin (n + 1)

/-- A fixed row precedes the rows converging to the common spectral shift. -/
def framedSampledRows {κ : Type*} (R : κ → ℝ) (F : ℝ → κ → ℝ)
    (c : Fin (n + 1) → ℝ) (t : ℝ) : Matrix (FramedIndex n) κ ℝ :=
  fromRows (replicateRow (Fin 1) R) (sampledRows F c t)

def framedTaylorRows {κ : Type*} (n : ℕ) (R : κ → ℝ) (F : ℝ → κ → ℝ) :
    Matrix (FramedIndex n) κ ℝ :=
  fromRows (replicateRow (Fin 1) R) (taylorRows n F)

private def framedDegree (n : ℕ) : FramedIndex n → ℕ :=
  Sum.elim (fun _ => 0) Fin.val

private def framedVandermonde (c : Fin (n + 1) → ℝ) :
    Matrix (FramedIndex n) (FramedIndex n) ℝ :=
  fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (vandermonde c)

private theorem framed_powerDiagonal (t : ℝ) :
    powerDiagonal (framedDegree n) t =
      fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        (powerDiagonal (Fin.val : Fin (n + 1) → ℕ) t) := by
  ext (i | i) (j | j) <;>
    simp [powerDiagonal, framedDegree, diagonal_apply, Matrix.one_apply]

private theorem framed_taylor_expansion {κ : Type*} (R : κ → ℝ) (F : ℝ → κ → ℝ)
    (c : Fin (n + 1) → ℝ) (t : ℝ) :
    framedVandermonde c * powerDiagonal (framedDegree n) t * framedTaylorRows n R F =
      fromRows (replicateRow (Fin 1) R) (vandermonde c * powerDiagonal Fin.val t * taylorRows n F) := by
  rw [framedVandermonde, framed_powerDiagonal, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [framedTaylorRows, fromBlocks_mul_fromRows]
  simp

private theorem tendsto_framed_taylor_residual
    (R : FramedIndex n → ℝ) (F : ℝ → FramedIndex n → ℝ) (c : Fin (n + 1) → ℝ)
    (hF : ∀ j, ContDiffAt ℝ (n : ℕ) (fun x => F x j) 0) :
    Tendsto (residual (framedSampledRows R F c) (framedVandermonde c) (framedTaylorRows n R F)
      (framedDegree n) n) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  cases i with
  | inl i =>
    have hEq : (fun t => residual (framedSampledRows R F c) (framedVandermonde c)
        (framedTaylorRows n R F) (framedDegree n) n t (Sum.inl i) j) = fun _ => 0 := by
      funext t
      simp [residual, framed_taylor_expansion, framedSampledRows]
    rw [hEq]
    exact tendsto_const_nhds
  | inr i =>
    convert tendsto_scalarTaylorError (hF j) (c i) using 1
    · funext t
      simp only [residual, framed_taylor_expansion, Matrix.smul_apply, Matrix.sub_apply,
        framedSampledRows, fromRows_apply_inr, smul_eq_mul]
      rw [← Matrix.sub_apply, sampledRows_expansion]
      ring
    · rw [Matrix.zero_apply]

/-- The row confluence when one leading row is held fixed. -/
theorem tendsto_framedSampledRows_det_div
    (R : FramedIndex n → ℝ) (F : ℝ → FramedIndex n → ℝ) (c : Fin (n + 1) → ℝ)
    (hc : Function.Injective c)
    (hF : ∀ j, ContDiffAt ℝ (n : ℕ) (fun x => F x j) 0) :
    Tendsto (fun t : ℝ => (framedSampledRows R F c t).det /
      (t ^ (∑ i : Fin (n + 1), i.val) * (vandermonde c).det))
      (𝓝[≠] (0 : ℝ)) (𝓝 (framedTaylorRows n R F).det) := by
  have hDeg (i : FramedIndex n) : framedDegree n i ≤ n := by
    rcases i with i | i
    · exact Nat.zero_le _
    · exact Nat.le_of_lt_succ i.isLt
  have hSum : (∑ i, framedDegree n i) = ∑ i : Fin (n + 1), i.val := by
    rw [Fintype.sum_sum_type]
    simp [framedDegree]
  have hDet : (framedVandermonde c).det = (vandermonde c).det := by
    rw [framedVandermonde, det_fromBlocks_zero₂₁, det_one, one_mul]
  have hV : IsUnit (framedVandermonde c).det := by
    rw [hDet]
    exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.2 hc)
  have h := tendsto_det_quotient_of_residual _ _ _ _ n hDeg hV
    (tendsto_framed_taylor_residual R F c hF)
  simpa only [hSum, hDet] using h

end TaylorRows

section SineDifferences

open Spectral

/-- The spectral Vandermonde factors in a row or column of (2.28). -/
def sineVandermonde {N : ℕ} (r : Regime) (u : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, sine r (u j - u i)

theorem det_vandermonde_scaled {N : ℕ} (c : Fin N → ℝ) (t : ℝ) :
    (vandermonde fun i => t * c i).det =
      t ^ (∑ i : Fin N, i.val) * (vandermonde c).det := by
  have hM : vandermonde (fun i => t * c i) = vandermonde c * powerDiagonal Fin.val t := by
    ext i j
    rw [powerDiagonal, Matrix.mul_diagonal, vandermonde_apply, vandermonde_apply, mul_pow, mul_comm]
  rw [hM, det_mul, powerDiagonal, det_diagonal, Finset.prod_pow_eq_pow_sum, mul_comm]

private theorem tendsto_scaled_sine_div (r : Regime) {d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun t : ℝ => sine r (t * d) / (t * d)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hAt : HasDerivAt (sine r) 1 0 := by
    have hCos : cosine r 0 = 1 := by cases r <;> simp [cosine]
    simpa only [hCos] using hasDerivAt_sine r 0
  have hSlope : Tendsto (fun t : ℝ => sine r t / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa only [zero_add, sine_zero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hAt.tendsto_slope_zero
  have ht : Tendsto (fun t : ℝ => t * d) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    have hId : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa only [zero_mul] using hId.mul_const d
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero ht hd
  exact hSlope.comp ht

theorem tendsto_sineVandermonde_div {N : ℕ} (r : Regime) (c : Fin N → ℝ)
    (hc : Function.Injective c) :
    Tendsto (fun t : ℝ => sineVandermonde r (fun i => t * c i) /
      (t ^ (∑ i : Fin N, i.val) * (vandermonde c).det)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  simp_rw [← det_vandermonde_scaled, det_vandermonde, sineVandermonde, ← Finset.prod_div_distrib,
    ← mul_sub]
  have h : Tendsto (fun t : ℝ => ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
      sine r (t * (c j - c i)) / (t * (c j - c i)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (1 : ℝ))) := by
    apply tendsto_finsetProd
    intro i _
    apply tendsto_finsetProd
    intro j hj
    have hij : i < j := Finset.mem_Ioi.mp hj
    exact tendsto_scaled_sine_div r (sub_ne_zero.mpr (fun h => hij.ne' (hc h)))
  simpa only [Finset.prod_const_one] using h

private theorem replace_vandermonde_limit {N : ℕ} (r : Regime) (c : Fin N → ℝ)
    (hc : Function.Injective c) {f : ℝ → ℝ} {L : ℝ}
    (hF : Tendsto (fun t => f t / (t ^ (∑ i : Fin N, i.val) * (vandermonde c).det))
      (𝓝[≠] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun t => f t / sineVandermonde r (fun i => t * c i))
      (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
  have h := hF.div (tendsto_sineVandermonde_div r c hc) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_div_div_cancel_right₀ (mul_ne_zero (pow_ne_zero _ ht) (det_vandermonde_ne_zero_iff.2 hc)) _ _

/-- Row confluence with spectral rather than linear Vandermonde factors. -/
theorem tendsto_sampledRows_det_div_sine {n : ℕ} (r : Regime) (F : ℝ → Fin (n + 1) → ℝ)
    (c : Fin (n + 1) → ℝ) (hc : Function.Injective c)
    (hF : ∀ j, ContDiffAt ℝ (n : ℕ) (fun x => F x j) 0) :
    Tendsto (fun t : ℝ => (sampledRows F c t).det / sineVandermonde r (fun i => t * c i))
      (𝓝[≠] (0 : ℝ)) (𝓝 (taylorRows n F).det) :=
  replace_vandermonde_limit r c hc (tendsto_sampledRows_det_div F c hc hF)

theorem tendsto_framedSampledRows_det_div_sine {n : ℕ} (r : Regime)
    (R : FramedIndex n → ℝ) (F : ℝ → FramedIndex n → ℝ) (c : Fin (n + 1) → ℝ)
    (hc : Function.Injective c)
    (hF : ∀ j, ContDiffAt ℝ (n : ℕ) (fun x => F x j) 0) :
    Tendsto (fun t : ℝ => (framedSampledRows R F c t).det / sineVandermonde r (fun i => t * c i))
      (𝓝[≠] (0 : ℝ)) (𝓝 (framedTaylorRows n R F).det) :=
  replace_vandermonde_limit r c hc (tendsto_framedSampledRows_det_div R F c hc hF)

/-- The spectral Vandermonde factors when the leading row is held at ξ. -/
def framedSineVandermonde {N : ℕ} (r : Regime) (ξ : ℝ) (u : Fin N → ℝ) : ℝ :=
  (∏ i, sine r (u i - ξ)) * sineVandermonde r u

theorem tendsto_framedSampledRows_det_div_framedSine {n : ℕ} (r : Regime) (ξ : ℝ)
    (hξ : sine r ξ ≠ 0)
    (R : FramedIndex n → ℝ) (F : ℝ → FramedIndex n → ℝ) (c : Fin (n + 1) → ℝ)
    (hc : Function.Injective c)
    (hF : ∀ j, ContDiffAt ℝ (n : ℕ) (fun x => F x j) 0) :
    Tendsto (fun t : ℝ => (framedSampledRows R F c t).det /
      framedSineVandermonde r ξ (fun i => t * c i))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((framedTaylorRows n R F).det / (-sine r ξ) ^ (n + 1))) := by
  have hCross : Tendsto (fun t : ℝ => ∏ i : Fin (n + 1), sine r (t * c i - ξ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (∏ _i : Fin (n + 1), -sine r ξ)) := by
    apply tendsto_finsetProd
    intro i _
    have hDeriv := (hasDerivAt_sine r (-ξ)).continuousAt.tendsto
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hArg : Tendsto (fun t : ℝ => t * c i - ξ) (𝓝[≠] (0 : ℝ)) (𝓝 (-ξ)) := by
      simpa only [zero_mul, zero_sub] using (h0.mul_const (c i)).sub_const ξ
    simpa only [Function.comp_def, sine_neg] using hDeriv.comp hArg
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hCross
  have h := (tendsto_framedSampledRows_det_div_sine r R F c hc hF).div hCross
    (pow_ne_zero _ (neg_ne_zero.mpr hξ))
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [Pi.div_apply, framedSineVandermonde, div_eq_mul_inv, _root_.mul_inv_rev, mul_assoc]

end SineDifferences

section KernelMatrices

open Spectral

/-- The matrix whose entries are the kernel at sums of row and column shifts. -/
def kernelMatrix {κ : Type*} (M : ℝ → ℝ) (u v : κ → ℝ) : Matrix κ κ ℝ :=
  fun i j => M (u i + v j)

/-- One fixed shift followed by a family of shifts that can collapse to zero. -/
def framedShifts {n : ℕ} (ξ : ℝ) (u : Fin (n + 1) → ℝ) : FramedIndex n → ℝ :=
  Sum.elim (fun _ => ξ) u

def rowConfluentKernel {n : ℕ} (M : ℝ → ℝ) (v : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => iteratedDeriv i.val M (v j) / (i.val.factorial : ℝ)

def framedMomentColumn {n : ℕ} (M : ℝ → ℝ) (ξ z : ℝ) : FramedIndex n → ℝ :=
  Sum.elim (fun _ => M (ξ + z)) (fun i => iteratedDeriv i.val M z / (i.val.factorial : ℝ))

def framedRowConfluentKernel {n : ℕ} (M : ℝ → ℝ) (ξ : ℝ) (v : FramedIndex n → ℝ) :
    Matrix (FramedIndex n) (FramedIndex n) ℝ :=
  fun i j => framedMomentColumn M ξ (v j) i

private theorem contDiffAt_translate {M : ℝ → ℝ} {n : ℕ} {s : ℝ}
    (hM : ContDiffAt ℝ (n : ℕ) M s) :
    ContDiffAt ℝ (n : ℕ) (fun x => M (x + s)) 0 := by
  have h : ContDiffAt ℝ (n : ℕ) M ((fun x : ℝ => x + s) 0) := by simpa using hM
  exact h.comp 0 (contDiffAt_id.add contDiffAt_const)

theorem tendsto_kernelMatrix_row_confluence {n : ℕ} (r : Regime) (M : ℝ → ℝ)
    (c v : Fin (n + 1) → ℝ) (hc : Function.Injective c)
    (hM : ∀ j, ContDiffAt ℝ (n : ℕ) M (v j)) :
    Tendsto (fun t : ℝ => (kernelMatrix M (fun i => t * c i) v).det /
      sineVandermonde r (fun i => t * c i))
      (𝓝[≠] (0 : ℝ)) (𝓝 (rowConfluentKernel M v).det) := by
  have h := tendsto_sampledRows_det_div_sine r (fun x j => M (x + v j)) c hc
    (fun j => contDiffAt_translate (hM j))
  have hEq : taylorRows n (fun x j => M (x + v j)) = rowConfluentKernel M v := by
    ext i j
    simp [taylorRows, rowConfluentKernel, iteratedDeriv_comp_add_const]
  rw [hEq] at h
  exact h

theorem tendsto_framedKernelMatrix_row_confluence {n : ℕ} (r : Regime) (M : ℝ → ℝ)
    (ξ : ℝ) (c : Fin (n + 1) → ℝ) (v : FramedIndex n → ℝ) (hc : Function.Injective c)
    (hξ : sine r ξ ≠ 0) (hM : ∀ j, ContDiffAt ℝ (n : ℕ) M (v j)) :
    Tendsto (fun t : ℝ => (kernelMatrix M (framedShifts ξ (fun i => t * c i)) v).det /
      framedSineVandermonde r ξ (fun i => t * c i))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((framedRowConfluentKernel M ξ v).det / (-sine r ξ) ^ (n + 1))) := by
  have h := tendsto_framedSampledRows_det_div_framedSine r ξ hξ (fun j => M (ξ + v j))
    (fun x j => M (x + v j)) c hc (fun j => contDiffAt_translate (hM j))
  have hEq : framedTaylorRows n (fun j => M (ξ + v j)) (fun x j => M (x + v j)) =
      framedRowConfluentKernel M ξ v := by
    ext (i | i) j <;>
      simp [framedTaylorRows, framedRowConfluentKernel, framedMomentColumn, taylorRows,
        iteratedDeriv_comp_add_const]
  rw [hEq] at h
  have hA (t : ℝ) : framedSampledRows (fun j => M (ξ + v j)) (fun x j => M (x + v j)) c t =
      kernelMatrix M (framedShifts ξ (fun i => t * c i)) v := by
    ext (i | i) j <;> rfl
  simpa only [hA] using h

def confluentKernel {n : ℕ} (M : ℝ → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => iteratedDeriv (i.val + j.val) M 0 / (i.val.factorial : ℝ) / (j.val.factorial : ℝ)

def framedConfluentKernel (n : ℕ) (M : ℝ → ℝ) (ξ ζ : ℝ) :
    Matrix (FramedIndex n) (FramedIndex n) ℝ :=
  fromBlocks (Matrix.of fun _ _ => M (ξ + ζ))
    (Matrix.of fun _ j => iteratedDeriv j.val M ξ / (j.val.factorial : ℝ))
    (Matrix.of fun i _ => iteratedDeriv i.val M ζ / (i.val.factorial : ℝ))
    (confluentKernel M)

private theorem iteratedDeriv_div_const_at_zero {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n : ℕ) f 0) (c : ℝ) :
    iteratedDeriv n (fun x => f x / c) 0 = iteratedDeriv n f 0 / c := by
  have heq : (fun x => f x / c) = (fun x => c⁻¹ * f x) := by
    funext x
    rw [div_eq_mul_inv, mul_comm]
  rw [heq, iteratedDeriv_const_mul c⁻¹ hf, div_eq_mul_inv, mul_comm]

private theorem iteratedDeriv_iteratedDeriv_at_zero (M : ℝ → ℝ) (i j : ℕ) :
    iteratedDeriv j (iteratedDeriv i M) 0 = iteratedDeriv (i + j) M 0 := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, add_comm]

theorem tendsto_kernelMatrix_column_confluence {n : ℕ} (r : Regime) (M : ℝ → ℝ)
    (c : Fin (n + 1) → ℝ) (hc : Function.Injective c)
    (hM : ∀ i : Fin (n + 1), ContDiffAt ℝ (n : ℕ) (iteratedDeriv i.val M) 0) :
    Tendsto (fun t : ℝ => (rowConfluentKernel M (fun i => t * c i)).det /
      sineVandermonde r (fun i => t * c i))
      (𝓝[≠] (0 : ℝ)) (𝓝 (confluentKernel (n := n) M).det) := by
  let D := fun z (i : Fin (n + 1)) => iteratedDeriv i.val M z / (i.val.factorial : ℝ)
  have hD (i : Fin (n + 1)) : ContDiffAt ℝ (n : ℕ) (fun z => D z i) 0 :=
    (hM i).div contDiffAt_const (by exact_mod_cast (Nat.factorial_pos i.val).ne')
  have h := tendsto_sampledRows_det_div_sine r D c hc hD
  have hS (t : ℝ) : sampledRows D c t = (rowConfluentKernel M (fun i => t * c i))ᵀ := rfl
  have hT : taylorRows n D = (confluentKernel (n := n) M)ᵀ := by
    ext j i
    change iteratedDeriv j.val (fun z => iteratedDeriv i.val M z / (i.val.factorial : ℝ)) 0 /
      (j.val.factorial : ℝ) = iteratedDeriv (i.val + j.val) M 0 /
        (i.val.factorial : ℝ) / (j.val.factorial : ℝ)
    have hLocal : ContDiffAt ℝ (j.val : ℕ) (iteratedDeriv i.val M) 0 :=
      (hM i).of_le (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
    rw [iteratedDeriv_div_const_at_zero hLocal, iteratedDeriv_iteratedDeriv_at_zero]
  simpa only [hS, hT, det_transpose] using h

theorem tendsto_framedKernelMatrix_column_confluence {n : ℕ} (r : Regime) (M : ℝ → ℝ)
    (ξ ζ : ℝ) (c : Fin (n + 1) → ℝ) (hc : Function.Injective c)
    (hζ : sine r ζ ≠ 0) (hξ : ContDiffAt ℝ (n : ℕ) M ξ)
    (hM : ∀ i : Fin (n + 1), ContDiffAt ℝ (n : ℕ) (iteratedDeriv i.val M) 0) :
    Tendsto (fun t : ℝ => (framedRowConfluentKernel M ξ (framedShifts ζ (fun i => t * c i))).det /
      framedSineVandermonde r ζ (fun i => t * c i))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((framedConfluentKernel n M ξ ζ).det / (-sine r ζ) ^ (n + 1))) := by
  let D := framedMomentColumn (n := n) M ξ
  have hD (i : FramedIndex n) : ContDiffAt ℝ (n : ℕ) (fun z => D z i) 0 := by
    cases i with
    | inl i =>
      simpa only [D, framedMomentColumn, Sum.elim_inl, add_comm] using contDiffAt_translate hξ
    | inr i =>
      exact (hM i).div contDiffAt_const (by exact_mod_cast (Nat.factorial_pos i.val).ne')
  have h := tendsto_framedSampledRows_det_div_framedSine r ζ hζ (D ζ) D c hc hD
  have hS (t : ℝ) : framedSampledRows (D ζ) D c t =
      (framedRowConfluentKernel M ξ (framedShifts ζ (fun i => t * c i)))ᵀ := by
    ext (i | i) j <;> simp [framedSampledRows, framedRowConfluentKernel, framedShifts, sampledRows, D]
  have hT : framedTaylorRows n (D ζ) D = (framedConfluentKernel n M ξ ζ)ᵀ := by
    ext (j | j) (i | i)
    · rfl
    · rfl
    · simp [framedTaylorRows, framedConfluentKernel, taylorRows, D,
        framedMomentColumn, Matrix.of_apply, iteratedDeriv_comp_const_add]
    · change iteratedDeriv j.val (fun z => iteratedDeriv i.val M z / (i.val.factorial : ℝ)) 0 /
        (j.val.factorial : ℝ) = iteratedDeriv (i.val + j.val) M 0 /
          (i.val.factorial : ℝ) / (j.val.factorial : ℝ)
      have hLocal : ContDiffAt ℝ (j.val : ℕ) (iteratedDeriv i.val M) 0 :=
        (hM i).of_le (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
      rw [iteratedDeriv_div_const_at_zero hLocal, iteratedDeriv_iteratedDeriv_at_zero]
  simpa only [hS, hT, det_transpose] using h

def derivativeHankel {n : ℕ} (M : ℝ → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => iteratedDeriv (i.val + j.val) M 0

def framedDerivativeHankel (n : ℕ) (M : ℝ → ℝ) (ξ ζ : ℝ) :
    Matrix (FramedIndex n) (FramedIndex n) ℝ :=
  FramedHankel.framed (derivativeHankel M) (fun j => iteratedDeriv j.val M ξ)
    (fun j => iteratedDeriv j.val M ζ) (M (ξ + ζ))

private theorem det_rescale (D : Matrix ι ι ℝ) (f : ι → ℝ) :
    (diagonal (fun i => (f i)⁻¹) * D * diagonal (fun i => (f i)⁻¹)).det =
      D.det / ∏ i, (f i) ^ 2 := by
  rw [det_mul, det_mul, det_diagonal, Finset.prod_inv_distrib]
  simp only [pow_two, Finset.prod_mul_distrib]
  ring

theorem det_confluentKernel {n : ℕ} (M : ℝ → ℝ) :
    (confluentKernel (n := n) M).det =
      (derivativeHankel (n := n) M).det / ∏ i : Fin (n + 1), (i.val.factorial : ℝ) ^ 2 := by
  let f : Fin (n + 1) → ℝ := fun i => i.val.factorial
  have heq : confluentKernel (n := n) M =
      diagonal (fun i => (f i)⁻¹) * derivativeHankel (n := n) M * diagonal (fun i => (f i)⁻¹) := by
    ext i j
    simp only [confluentKernel, f, derivativeHankel, mul_diagonal, diagonal_mul, div_eq_mul_inv]
    ring
  rw [heq, det_rescale]

theorem det_framedConfluentKernel (n : ℕ) (M : ℝ → ℝ) (ξ ζ : ℝ) :
    (framedConfluentKernel n M ξ ζ).det =
      (framedDerivativeHankel n M ξ ζ).det / ∏ i : Fin (n + 1), (i.val.factorial : ℝ) ^ 2 := by
  let f : FramedIndex n → ℝ := Sum.elim (fun _ => 1) (fun i => i.val.factorial)
  have hEq : framedConfluentKernel n M ξ ζ =
      diagonal (fun i => (f i)⁻¹) * framedDerivativeHankel n M ξ ζ * diagonal (fun i => (f i)⁻¹) := by
    ext (i | i) (j | j) <;>
      simp only [mul_diagonal, diagonal_mul, framedConfluentKernel, framedDerivativeHankel,
        FramedHankel.framed, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, f, Sum.elim_inl, Sum.elim_inr, inv_one, replicateRow_apply,
        replicateCol_apply, one_mul, mul_one, confluentKernel, derivativeHankel,
        Matrix.of_apply, div_eq_mul_inv] <;> ring
  rw [hEq, det_rescale, Fintype.prod_sum_type]
  simp [f]

end KernelMatrices

/-- A family of shifts collapsing at the same linear rate. -/
def linearShifts {κ : Type*} (c : κ → ℝ) (t : ℝ) : κ → ℝ := fun i => t * c i

@[simp] theorem linearShifts_zero {κ : Type*} (c : κ → ℝ) : linearShifts c 0 = 0 := by
  funext i
  simp [linearShifts]

/-- The finite product of the kernel prefactors before confluence. -/
def interactionProduct {κ χ : Type*} [Fintype κ] [Fintype χ]
    (A : ℝ → ℝ) (u : κ → ℝ) (v : χ → ℝ) : ℝ :=
  ∏ i, ∏ j, A (u i + v j)

private theorem tendsto_interactionProduct {κ χ τ : Type*} [Fintype κ] [Fintype χ]
    {l : Filter τ} (A : ℝ → ℝ) (hA : Continuous A) {u : τ → κ → ℝ} {v : τ → χ → ℝ}
    {u₀ : κ → ℝ} {v₀ : χ → ℝ} (hu : ∀ i, Tendsto (fun t => u t i) l (𝓝 (u₀ i)))
    (hv : ∀ j, Tendsto (fun t => v t j) l (𝓝 (v₀ j))) :
    Tendsto (fun t => interactionProduct A (u t) (v t)) l
      (𝓝 (interactionProduct A u₀ v₀)) := by
  unfold interactionProduct
  refine tendsto_finsetProd _ fun i _ => tendsto_finsetProd _ fun j _ => ?_
  exact hA.continuousAt.tendsto.comp ((hu i).add (hv j))

private theorem tendsto_linearShifts {κ : Type*} (c : κ → ℝ) (i : κ) :
    Tendsto (fun t => linearShifts c t i) (𝓝[≠] (0 : ℝ)) (𝓝 ((0 : κ → ℝ) i)) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  simpa [linearShifts] using h.mul_const (c i)

private theorem tendsto_framedLinearShifts {n : ℕ} (ξ : ℝ) (c : Fin (n + 1) → ℝ)
    (i : FramedIndex n) :
    Tendsto (fun t => framedShifts ξ (linearShifts c t) i) (𝓝[≠] (0 : ℝ))
      (𝓝 (framedShifts ξ 0 i)) := by
  cases i with
  | inl i => exact tendsto_const_nhds
  | inr i => exact tendsto_linearShifts c i

section SingleShift

open Spectral

/-- Index the leading fixed row by zero and the remaining rows in their given order. -/
def leadingIndex (n : ℕ) : FramedIndex n ≃ Fin (n + 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

@[simp] theorem leadingIndex_inl (n : ℕ) (i : Fin 1) :
    leadingIndex n (Sum.inl i) = 0 := by
  apply Fin.ext
  have : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

@[simp] theorem leadingIndex_inr (n : ℕ) (i : Fin (n + 1)) :
    leadingIndex n (Sum.inr i) = i.succ := by
  apply Fin.ext
  change 1 + i.val = i.val + 1
  omega

@[simp] theorem leadingIndex_symm_zero (n : ℕ) :
    (leadingIndex n).symm 0 = Sum.inl 0 := by
  apply (leadingIndex n).injective
  simp

@[simp] theorem leadingIndex_symm_succ (n : ℕ) (i : Fin (n + 1)) :
    (leadingIndex n).symm i.succ = Sum.inr i := by
  apply (leadingIndex n).injective
  simp

/-- One prescribed row shift followed by rows all approaching the common shift. -/
def singleShiftedRows {n : ℕ} (ξ : ℝ) (u : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  framedShifts ξ u ∘ (leadingIndex n).symm

@[simp] theorem singleShiftedRows_zero {n : ℕ} (ξ : ℝ) (u : Fin (n + 1) → ℝ) :
    singleShiftedRows ξ u 0 = ξ := by
  simp [singleShiftedRows, framedShifts]

@[simp] theorem singleShiftedRows_succ {n : ℕ} (ξ : ℝ) (u : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : singleShiftedRows ξ u i.succ = u i := by
  simp [singleShiftedRows, framedShifts]

theorem sineVandermonde_singleShiftedRows {n : ℕ} (r : Regime) (ξ : ℝ) (u : Fin (n + 1) → ℝ) :
    sineVandermonde r (singleShiftedRows ξ u) = framedSineVandermonde r ξ u := by
  unfold sineVandermonde framedSineVandermonde
  rw [Fin.prod_univ_succ]
  simp only [Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, singleShiftedRows_zero, singleShiftedRows_succ]
  rfl

def singleRowConfluentKernel {n : ℕ} (M : ℝ → ℝ) (ξ : ℝ) (v : Fin (n + 2) → ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  fun i j => framedMomentColumn M ξ (v j) ((leadingIndex n).symm i)

def singleConfluentKernel (n : ℕ) (M : ℝ → ℝ) (ξ : ℝ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  fun i j => Sum.elim (fun _ => iteratedDeriv j.val M ξ / (j.val.factorial : ℝ))
    (fun k : Fin (n + 1) => iteratedDeriv (k.val + j.val) M 0 /
      (k.val.factorial : ℝ) / (j.val.factorial : ℝ)) ((leadingIndex n).symm i)

def singleDerivativeHankel (n : ℕ) (M : ℝ → ℝ) (ξ : ℝ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  fun i j => Sum.elim (fun _ => iteratedDeriv j.val M ξ)
    (fun k : Fin (n + 1) => iteratedDeriv (k.val + j.val) M 0) ((leadingIndex n).symm i)

@[simp] theorem singleDerivativeHankel_zero (n : ℕ) (M : ℝ → ℝ) (ξ : ℝ) (j : Fin (n + 2)) :
    singleDerivativeHankel n M ξ 0 j = iteratedDeriv j.val M ξ := by
  simp [singleDerivativeHankel]

@[simp] theorem singleDerivativeHankel_succ (n : ℕ) (M : ℝ → ℝ) (ξ : ℝ)
    (i : Fin (n + 1)) (j : Fin (n + 2)) :
    singleDerivativeHankel n M ξ i.succ j = iteratedDeriv (i.val + j.val) M 0 := by
  simp [singleDerivativeHankel]

theorem tendsto_singleKernelMatrix_row_confluence {n : ℕ} (r : Regime) (M : ℝ → ℝ)
    (ξ : ℝ) (c : Fin (n + 1) → ℝ) (v : Fin (n + 2) → ℝ) (hc : Function.Injective c)
    (hξ : sine r ξ ≠ 0) (hM : ∀ j, ContDiffAt ℝ (n : ℕ) M (v j)) :
    Tendsto (fun t => (kernelMatrix M (singleShiftedRows ξ (linearShifts c t)) v).det /
      framedSineVandermonde r ξ (linearShifts c t))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((singleRowConfluentKernel M ξ v).det / (-sine r ξ) ^ (n + 1))) := by
  let e := leadingIndex n
  have h := tendsto_framedKernelMatrix_row_confluence r M ξ c (v ∘ e) hc hξ (fun j => hM (e j))
  have hLeft (t : ℝ) : reindex e e
      (kernelMatrix M (framedShifts ξ (linearShifts c t)) (v ∘ e)) =
        kernelMatrix M (singleShiftedRows ξ (linearShifts c t)) v := by
    ext i j
    simp [e, kernelMatrix, singleShiftedRows]
  have hRight : reindex e e (framedRowConfluentKernel M ξ (v ∘ e)) =
      singleRowConfluentKernel M ξ v := by
    ext i j
    simp [e, framedRowConfluentKernel, singleRowConfluentKernel]
  simp only [← hLeft, ← hRight, det_reindex_self]
  exact h

theorem tendsto_singleKernelMatrix_column_confluence {n : ℕ} (r : Regime) (M : ℝ → ℝ)
    (ξ : ℝ) (d : Fin (n + 2) → ℝ) (hd : Function.Injective d)
    (hξ : ContDiffAt ℝ (n + 1 : ℕ) M ξ)
    (hM : ∀ i : Fin (n + 1), ContDiffAt ℝ (n + 1 : ℕ) (iteratedDeriv i.val M) 0) :
    Tendsto (fun s => (singleRowConfluentKernel M ξ (linearShifts d s)).det /
      sineVandermonde r (linearShifts d s))
      (𝓝[≠] (0 : ℝ)) (𝓝 (singleConfluentKernel n M ξ).det) := by
  let D := fun z (i : Fin (n + 2)) => framedMomentColumn M ξ z ((leadingIndex n).symm i)
  have hD (i : Fin (n + 2)) : ContDiffAt ℝ (n + 1 : ℕ) (fun z => D z i) 0 := by
    change ContDiffAt ℝ (n + 1 : ℕ) (fun z => framedMomentColumn M ξ z ((leadingIndex n).symm i)) 0
    rcases (leadingIndex n).symm i with j | j
    · simpa only [framedMomentColumn, Sum.elim_inl, add_comm ξ] using contDiffAt_translate hξ
    · exact (hM j).div contDiffAt_const (by exact_mod_cast (Nat.factorial_pos j.val).ne')
  have h := tendsto_sampledRows_det_div_sine r D d hd hD
  have hS (s : ℝ) : sampledRows D d s = (singleRowConfluentKernel M ξ (linearShifts d s))ᵀ := rfl
  have hT : taylorRows (n + 1) D = (singleConfluentKernel n M ξ)ᵀ := by
    ext j i
    change iteratedDeriv j.val (fun z => framedMomentColumn M ξ z ((leadingIndex n).symm i)) 0 /
      (j.val.factorial : ℝ) = singleConfluentKernel n M ξ i j
    unfold singleConfluentKernel
    rcases (leadingIndex n).symm i with k | k
    · simp only [framedMomentColumn, Sum.elim_inl, add_comm ξ, iteratedDeriv_comp_add_const, zero_add]
    · simp only [framedMomentColumn, Sum.elim_inr]
      have hLocal : ContDiffAt ℝ (j.val : ℕ) (iteratedDeriv k.val M) 0 :=
        (hM k).of_le (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
      rw [iteratedDeriv_div_const_at_zero hLocal, iteratedDeriv_iteratedDeriv_at_zero]
  simp only [hS, hT, det_transpose] at h
  exact h

theorem det_singleConfluentKernel (n : ℕ) (M : ℝ → ℝ) (ξ : ℝ) :
    (singleConfluentKernel n M ξ).det = (singleDerivativeHankel n M ξ).det /
      ((∏ i : Fin (n + 1), (i.val.factorial : ℝ)) * ∏ j : Fin (n + 2), (j.val.factorial : ℝ)) := by
  let f : Fin (n + 2) → ℝ := Sum.elim (fun _ => 1) (fun i : Fin (n + 1) => (i.val.factorial : ℝ)) ∘
    (leadingIndex n).symm
  let g : Fin (n + 2) → ℝ := fun j => j.val.factorial
  have hEq : singleConfluentKernel n M ξ =
      diagonal (fun i => (f i)⁻¹) * singleDerivativeHankel n M ξ * diagonal (fun j => (g j)⁻¹) := by
    ext i j
    simp only [mul_diagonal, diagonal_mul, singleConfluentKernel, singleDerivativeHankel,
      f, g, Function.comp_apply]
    rcases (leadingIndex n).symm i with k | k
    · simp only [Sum.elim_inl, inv_one, one_mul, div_eq_mul_inv]
    · simp only [Sum.elim_inr, div_eq_mul_inv]
      ring
  have hProd : ∏ i, f i = ∏ i : Fin (n + 1), (i.val.factorial : ℝ) := by
    rw [← (leadingIndex n).prod_comp, Fintype.prod_sum_type]
    simp [f]
  rw [hEq, det_mul, det_mul, det_diagonal, det_diagonal, Finset.prod_inv_distrib,
    Finset.prod_inv_distrib, hProd]
  simp only [g, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

end SingleShift

section Consequences

open Spectral

/-- Successive row and column confluence for a continuous partition function agreeing locally
with a sine-normalized determinant along the specified shifts. -/
theorem homogeneous_of_local_determinant {n : ℕ} (r : Regime) (M A : ℝ → ℝ)
    (Z : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (c d : Fin (n + 1) → ℝ) (hc : Function.Injective c) (hd : Function.Injective d)
    (hA : Continuous A)
    (hZrow : ∀ v, ContinuousAt (fun t => Z (linearShifts c t) v) 0)
    (hZcol : ContinuousAt (fun s => Z 0 (linearShifts d s)) 0)
    (hMcol : ∀ i : Fin (n + 1), ContDiffAt ℝ (n : ℕ) (iteratedDeriv i.val M) 0)
    (hLocal : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      (∀ j, ContDiffAt ℝ (n : ℕ) M (linearShifts d s j)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        Z (linearShifts c t) (linearShifts d s) =
          interactionProduct A (linearShifts c t) (linearShifts d s) *
          ((kernelMatrix M (linearShifts c t) (linearShifts d s)).det /
            sineVandermonde r (linearShifts c t)) / sineVandermonde r (linearShifts d s)) :
    Z 0 0 = interactionProduct A (0 : Fin (n + 1) → ℝ) (0 : Fin (n + 1) → ℝ) *
      (confluentKernel (n := n) M).det := by
  have hRow : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      Z 0 (linearShifts d s) = interactionProduct A (0 : Fin (n + 1) → ℝ) (linearShifts d s) *
        ((rowConfluentKernel M (linearShifts d s)).det / sineVandermonde r (linearShifts d s)) := by
    filter_upwards [hLocal] with s hs
    let v := linearShifts d s
    have hZ : Tendsto (fun t => Z (linearShifts c t) v) (𝓝[≠] (0 : ℝ)) (𝓝 (Z 0 v)) := by
      simpa only [linearShifts_zero] using
        (hZrow v).tendsto.mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hD := tendsto_kernelMatrix_row_confluence r M c v hc hs.1
    have hP := tendsto_interactionProduct A hA (tendsto_linearShifts c)
      (v := fun _ => v) (v₀ := v) (fun _ => tendsto_const_nhds)
    have hRight := ((hP.mul hD).div_const (sineVandermonde r v)).congr'
      (hs.2.mono fun _ ht => ht.symm)
    simpa only [mul_div_assoc] using tendsto_nhds_unique hZ hRight
  have hZ : Tendsto (fun s => Z 0 (linearShifts d s)) (𝓝[≠] (0 : ℝ)) (𝓝 (Z 0 0)) := by
    simpa only [linearShifts_zero] using
      hZcol.tendsto.mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hD := tendsto_kernelMatrix_column_confluence r M d hd hMcol
  have hP := tendsto_interactionProduct A hA
    (u := fun _ => (0 : Fin (n + 1) → ℝ)) (u₀ := 0)
    (fun _ => tendsto_const_nhds) (tendsto_linearShifts d)
  exact tendsto_nhds_unique hZ ((hP.mul hD).congr' (hRow.mono fun _ hs => hs.symm))

/-- Successive confluence while holding one row and one column fixed. -/
theorem framed_of_local_determinant {n : ℕ} (r : Regime) (M A : ℝ → ℝ)
    (Z : (FramedIndex n → ℝ) → (FramedIndex n → ℝ) → ℝ)
    (ξ ζ : ℝ) (c d : Fin (n + 1) → ℝ) (hc : Function.Injective c) (hd : Function.Injective d)
    (hξ : sine r ξ ≠ 0) (hζ : sine r ζ ≠ 0) (hA : Continuous A)
    (hZrow : ∀ v, ContinuousAt (fun t => Z (framedShifts ξ (linearShifts c t)) v) 0)
    (hZcol : ContinuousAt (fun s => Z (framedShifts ξ 0) (framedShifts ζ (linearShifts d s))) 0)
    (hMAtξ : ContDiffAt ℝ (n : ℕ) M ξ)
    (hMcol : ∀ i : Fin (n + 1), ContDiffAt ℝ (n : ℕ) (iteratedDeriv i.val M) 0)
    (hLocal : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      (∀ j, ContDiffAt ℝ (n : ℕ) M (framedShifts ζ (linearShifts d s) j)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        Z (framedShifts ξ (linearShifts c t)) (framedShifts ζ (linearShifts d s)) =
          interactionProduct A (framedShifts ξ (linearShifts c t)) (framedShifts ζ (linearShifts d s)) *
          ((kernelMatrix M (framedShifts ξ (linearShifts c t))
            (framedShifts ζ (linearShifts d s))).det / framedSineVandermonde r ξ (linearShifts c t)) /
          framedSineVandermonde r ζ (linearShifts d s)) :
    Z (framedShifts ξ 0) (framedShifts ζ 0) =
      (interactionProduct A (framedShifts (n := n) ξ 0) (framedShifts (n := n) ζ 0) /
        (-sine r ξ) ^ (n + 1)) *
        ((framedConfluentKernel n M ξ ζ).det / (-sine r ζ) ^ (n + 1)) := by
  have hRow : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      Z (framedShifts ξ 0) (framedShifts ζ (linearShifts d s)) =
        (interactionProduct A (framedShifts (n := n) ξ 0) (framedShifts ζ (linearShifts d s)) /
            (-sine r ξ) ^ (n + 1)) *
          ((framedRowConfluentKernel M ξ (framedShifts ζ (linearShifts d s))).det /
            framedSineVandermonde r ζ (linearShifts d s)) := by
    filter_upwards [hLocal] with s hs
    let v := framedShifts ζ (linearShifts d s)
    have hZ : Tendsto (fun t => Z (framedShifts ξ (linearShifts c t)) v)
        (𝓝[≠] (0 : ℝ)) (𝓝 (Z (framedShifts ξ 0) v)) := by
      simpa only [linearShifts_zero] using
        (hZrow v).tendsto.mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hD := tendsto_framedKernelMatrix_row_confluence r M ξ c v hc hξ hs.1
    have hP := tendsto_interactionProduct A hA (tendsto_framedLinearShifts ξ c)
      (v := fun _ => v) (v₀ := v) (fun _ => tendsto_const_nhds)
    have hRight := ((hP.mul hD).div_const
      (framedSineVandermonde r ζ (linearShifts d s))).congr' (hs.2.mono fun _ ht => ht.symm)
    convert tendsto_nhds_unique hZ hRight using 1
    ring
  have hZ : Tendsto (fun s => Z (framedShifts ξ 0) (framedShifts ζ (linearShifts d s)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Z (framedShifts ξ 0) (framedShifts ζ 0))) := by
    simpa only [linearShifts_zero] using
      hZcol.tendsto.mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hD := tendsto_framedKernelMatrix_column_confluence r M ξ ζ d hd hζ hMAtξ hMcol
  have hP := tendsto_interactionProduct A hA
    (u := fun _ => framedShifts ξ (0 : Fin (n + 1) → ℝ)) (u₀ := framedShifts ξ 0)
    (fun _ => tendsto_const_nhds) (tendsto_framedLinearShifts ζ d)
  exact tendsto_nhds_unique hZ
    (((hP.div_const ((-sine r ξ) ^ (n + 1))).mul hD).congr' (hRow.mono fun _ hs => hs.symm))

/-- Confluence of a determinant with one leading row shift held fixed and all column shifts
converging to zero. -/
theorem single_of_local_determinant {n : ℕ} (r : Regime) (M A : ℝ → ℝ)
    (Z : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) → ℝ)
    (ξ : ℝ) (c : Fin (n + 1) → ℝ) (d : Fin (n + 2) → ℝ)
    (hc : Function.Injective c) (hd : Function.Injective d)
    (hξ : sine r ξ ≠ 0) (hA : Continuous A)
    (hZrow : ∀ v, ContinuousAt (fun t => Z (singleShiftedRows ξ (linearShifts c t)) v) 0)
    (hZcol : ContinuousAt (fun s => Z (singleShiftedRows ξ (0 : Fin (n + 1) → ℝ)) (linearShifts d s)) 0)
    (hMAtξ : ContDiffAt ℝ (n + 1 : ℕ) M ξ)
    (hMcol : ∀ i : Fin (n + 1), ContDiffAt ℝ (n + 1 : ℕ) (iteratedDeriv i.val M) 0)
    (hLocal : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      (∀ j, ContDiffAt ℝ (n : ℕ) M (linearShifts d s j)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        Z (singleShiftedRows ξ (linearShifts c t)) (linearShifts d s) =
          interactionProduct A (singleShiftedRows ξ (linearShifts c t)) (linearShifts d s) *
          ((kernelMatrix M (singleShiftedRows ξ (linearShifts c t))
            (linearShifts d s)).det / sineVandermonde r (singleShiftedRows ξ (linearShifts c t))) /
          sineVandermonde r (linearShifts d s)) :
    Z (singleShiftedRows ξ (0 : Fin (n + 1) → ℝ)) 0 =
      ((interactionProduct A (singleShiftedRows ξ (0 : Fin (n + 1) → ℝ)) (0 : Fin (n + 2) → ℝ)) /
        (-sine r ξ) ^ (n + 1)) * (singleConfluentKernel n M ξ).det := by
  let u := singleShiftedRows ξ (0 : Fin (n + 1) → ℝ)
  have hShifts (i : Fin (n + 2)) :
      Tendsto (fun t => singleShiftedRows ξ (linearShifts c t) i) (𝓝[≠] (0 : ℝ)) (𝓝 (u i)) :=
    tendsto_framedLinearShifts ξ c ((leadingIndex n).symm i)
  have hRow : ∀ᶠ s in 𝓝[≠] (0 : ℝ), Z u (linearShifts d s) =
      (interactionProduct A u (linearShifts d s) / (-sine r ξ) ^ (n + 1)) *
        ((singleRowConfluentKernel M ξ (linearShifts d s)).det / sineVandermonde r (linearShifts d s)) := by
    filter_upwards [hLocal] with s hs
    let v := linearShifts d s
    have hZ : Tendsto (fun t => Z (singleShiftedRows ξ (linearShifts c t)) v)
        (𝓝[≠] (0 : ℝ)) (𝓝 (Z u v)) := by
      simpa only [linearShifts_zero] using
        (hZrow v).tendsto.mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hD := tendsto_singleKernelMatrix_row_confluence r M ξ c v hc hξ hs.1
    have hP := tendsto_interactionProduct A hA hShifts
      (v := fun _ => v) (v₀ := v) (fun _ => tendsto_const_nhds)
    have hE := hs.2
    simp_rw [sineVandermonde_singleShiftedRows] at hE
    have hRight := ((hP.mul hD).div_const (sineVandermonde r v)).congr' (hE.mono fun _ ht => ht.symm)
    convert tendsto_nhds_unique hZ hRight using 1
    ring
  have hZ : Tendsto (fun s => Z u (linearShifts d s)) (𝓝[≠] (0 : ℝ)) (𝓝 (Z u 0)) := by
    simpa only [linearShifts_zero] using
      hZcol.tendsto.mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hD := tendsto_singleKernelMatrix_column_confluence r M ξ d hd hMAtξ hMcol
  have hP := tendsto_interactionProduct A hA (u := fun _ => u) (u₀ := u)
    (fun _ => tendsto_const_nhds) (tendsto_linearShifts d)
  exact tendsto_nhds_unique hZ
    (((hP.div_const ((-sine r ξ) ^ (n + 1))).mul hD).congr' (hRow.mono fun _ hs => hs.symm))

end Consequences

end

end SixVertexJams.Confluent
