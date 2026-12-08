import AHMeasureCompat
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SixVertexJams.HermitianDysonTransition
import SixVertexJams.HermitianTraceCoordinates
import SixVertexJams.HermitianRadialLaplacian
import SixVertexJams.HermitianOrderedDiagonalization
import SixVertexJams.HermitianUnitaryCoordinates
import SixVertexJams.BridgeInteriorMarginal
import AggarwalHuang.DysonBridgeMixture
import AggarwalHuang.BridgeCutConditional
import AggarwalHuang.FreeBridgeRandomSource
import AggarwalHuang.TallBridgeSubsequentialLimit

/-!
# Discrete-time Matytsin LDP Upper Bound for Dyson Brownian Motion

Proves the exact one-step and multi-step exponential martingale bounds for
`dysonMotionMeasure` (= `hermitianGaussianSpectralMeasure`) tested against
real trigonometric polynomials, using:
1. Hoffman–Wielandt inequality (`hoffman_wielandt_coordinates`) and the `χ²_{n²}`
   Hilbert–Schmidt Gaussian tail (`standardGaussianVector_sq_sum_tail`).
2. Finite-dimensional Gaussian heat equation (`hasDerivAt_gaussianShift_of_C2_bounded`).
3. Global `C²` smoothness and uniform derivative bounds for `z ↦ Tr(exp(i ω H(z)))`
   via the 5-line FTC Duhamel identity.
4. One-step upper AND lower bounds on `log E[exp(k Tr(φ(H/√k) - φ(A/√k)))]` via
   ODE Gronwall on `r ∈ [0, √(Δt)]` + `realCoordinateLaplacian_hermitianSpectralFunction`.
5. Multi-step Dyson Markov chain, exact bridge disintegration with `freeOrderedBridgeMeasure`,
   and backward induction yielding both unconditioned and tilted LDP upper bounds.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory Matrix
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate

noncomputable section

set_option maxHeartbeats 1200000

private theorem continuous_gaussianShift {ι : Type*} [Fintype ι] (x : ι → ℝ) (r : ℝ) :
    Continuous (fun z : ι → ℝ => x + r • z) :=
  ((continuous_id : Continuous (id : (ι → ℝ) → (ι → ℝ))).const_smul r).const_add x

/-! ### Part 1: Hoffman–Wielandt inequality and `χ²` Hilbert–Schmidt Gaussian tail -/

/-- Abel summation rearrangement inequality for any doubly stochastic matrix `p`
and two monotone vectors `a, b : Fin n → ℝ`. -/
theorem abel_doubly_stochastic_rearrangement {n : ℕ} {a b : Fin n → ℝ}
    (ha : Monotone a) (hb : Monotone b) {p : Fin n → Fin n → ℝ}
    (hp0 : ∀ i j, 0 ≤ p i j)
    (hRow : ∀ i, ∑ j : Fin n, p i j = 1)
    (hCol : ∀ j, ∑ i : Fin n, p i j = 1) :
    ∑ i : Fin n, ∑ j : Fin n, p i j * (a i * b j) ≤ ∑ i : Fin n, a i * b i := by
  cases n with
  | zero => simp
  | succ m =>
    -- Express `a i = a 0 + ∑ r : Fin m, if r.val < i.val then a r.succ - a r.castSucc else 0`
    have hDecomp (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
        x i = x 0 + ∑ r : Fin m, if r.val < i.val then x r.succ - x r.castSucc else 0 := by
      rcases i with ⟨k, hk⟩
      induction k with
      | zero =>
        have h0 : (⟨0, hk⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
        rw [h0]; simp
      | succ k ih =>
        have hSplit : ∀ r : Fin m,
            (if r.val < k + 1 then x r.succ - x r.castSucc else 0) =
            (if r.val < k then x r.succ - x r.castSucc else 0) +
            (if r.val = k then x r.succ - x r.castSucc else 0) := fun r => by
          by_cases h1 : r.val < k
          · have h2 : r.val < k + 1 := by omega
            have h3 : r.val ≠ k := by omega
            simp [h1, h2, h3]
          · by_cases h2 : r.val = k
            · have h3 : r.val < k + 1 := by omega
              simp [h1, h2, h3]
            · have h3 : ¬ r.val < k + 1 := by omega
              simp [h1, h2, h3]
        simp_rw [hSplit, Finset.sum_add_distrib]
        have hkLtM : k < m := by omega
        have hSingle : (∑ r : Fin m, if r.val = k then x r.succ - x r.castSucc else 0) =
            x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨k, hkLtM⟩]
          · simp [Fin.succ, Fin.castSucc]
          · intro r _ hrNe
            have : r.val ≠ k := fun h => hrNe (Fin.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hSingle, ← add_assoc, ← ih (by omega)]
        ring
    let da (r : Fin m) : ℝ := a r.succ - a r.castSucc
    let db (s : Fin m) : ℝ := b s.succ - b s.castSucc
    have hda0 (r : Fin m) : 0 ≤ da r := sub_nonneg.mpr (ha (Fin.castSucc_le_succ r))
    have hdb0 (s : Fin m) : 0 ≤ db s := sub_nonneg.mpr (hb (Fin.castSucc_le_succ s))
    have hExpand (w : Fin (m + 1) → Fin (m + 1) → ℝ)
        (hwRow : ∀ i, ∑ j : Fin (m + 1), w i j = 1)
        (hwCol : ∀ j, ∑ i : Fin (m + 1), w i j = 1) :
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), w i j * (a i * b j) =
          ((m + 1 : ℕ) : ℝ) * (a 0 * b 0) +
          a 0 * (∑ s : Fin m, db s * ∑ j : Fin (m + 1), if s.val < j.val then (1 : ℝ) else 0) +
          b 0 * (∑ r : Fin m, da r * ∑ i : Fin (m + 1), if r.val < i.val then (1 : ℝ) else 0) +
          ∑ r : Fin m, ∑ s : Fin m, da r * db s *
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              if r.val < i.val ∧ s.val < j.val then w i j else 0 := by
      have hTerm (i j : Fin (m + 1)) :
          w i j * (a i * b j) =
            w i j * (a 0 * b 0) +
            a 0 * (∑ s : Fin m, db s * if s.val < j.val then w i j else 0) +
            b 0 * (∑ r : Fin m, da r * if r.val < i.val then w i j else 0) +
            ∑ r : Fin m, ∑ s : Fin m, da r * db s *
              (if r.val < i.val ∧ s.val < j.val then w i j else 0) := by
        rw [hDecomp a i, hDecomp b j]
        dsimp only [da, db]
        have h1 : ∑ s : Fin m, (b s.succ - b s.castSucc) * (if s.val < j.val then w i j else 0) =
            w i j * ∑ s : Fin m, (if s.val < j.val then b s.succ - b s.castSucc else 0) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
          split_ifs <;> ring
        have h2 : ∑ r : Fin m, (a r.succ - a r.castSucc) * (if r.val < i.val then w i j else 0) =
            w i j * ∑ r : Fin m, (if r.val < i.val then a r.succ - a r.castSucc else 0) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
          split_ifs <;> ring
        have h3 : ∑ r : Fin m, ∑ s : Fin m, (a r.succ - a r.castSucc) * (b s.succ - b s.castSucc) *
              (if r.val < i.val ∧ s.val < j.val then w i j else 0) =
            w i j * ((∑ r : Fin m, if r.val < i.val then a r.succ - a r.castSucc else 0) *
              (∑ s : Fin m, if s.val < j.val then b s.succ - b s.castSucc else 0)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
          by_cases hr : r.val < i.val <;> by_cases hs : s.val < j.val <;> simp [hr, hs] <;> ring
        rw [h1, h2, h3]; ring
      simp_rw [hTerm, Finset.sum_add_distrib]
      have hS1 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), w i j * (a 0 * b 0)) =
          ((m + 1 : ℕ) : ℝ) * (a 0 * b 0) := by
        have hIn (i : Fin (m + 1)) : (∑ j : Fin (m + 1), w i j * (a 0 * b 0)) = a 0 * b 0 := by
          rw [← Finset.sum_mul, hwRow i, one_mul]
        simp_rw [hIn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hS2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            a 0 * ∑ s : Fin m, db s * if s.val < j.val then w i j else 0) =
          a 0 * ∑ s : Fin m, db s * ∑ j : Fin (m + 1), if s.val < j.val then (1 : ℝ) else 0 := by
        simp_rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        have hJ (j : Fin (m + 1)) :
            (∑ i : Fin (m + 1), ∑ s : Fin m, db s * if s.val < j.val then w i j else 0) =
              ∑ s : Fin m, db s * if s.val < j.val then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          rw [← Finset.mul_sum]; congr 1
          by_cases hs : s.val < j.val
          · simp [hs, hwCol j]
          · simp [hs]
        simp_rw [hJ]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        rw [← Finset.mul_sum]
      have hS3 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            b 0 * ∑ r : Fin m, da r * if r.val < i.val then w i j else 0) =
          b 0 * ∑ r : Fin m, da r * ∑ i : Fin (m + 1), if r.val < i.val then (1 : ℝ) else 0 := by
        simp_rw [← Finset.mul_sum]; congr 1
        have hI (i : Fin (m + 1)) :
            (∑ j : Fin (m + 1), ∑ r : Fin m, da r * if r.val < i.val then w i j else 0) =
              ∑ r : Fin m, da r * if r.val < i.val then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          rw [← Finset.mul_sum]; congr 1
          by_cases hr : r.val < i.val
          · simp [hr, hwRow i]
          · simp [hr]
        simp_rw [hI]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        rw [← Finset.mul_sum]
      have hS4 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            ∑ r : Fin m, ∑ s : Fin m, da r * db s * (if r.val < i.val ∧ s.val < j.val then w i j else 0)) =
          ∑ r : Fin m, ∑ s : Fin m, da r * db s *
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              if r.val < i.val ∧ s.val < j.val then w i j else 0 := by
        have hSwap1 (i : Fin (m + 1)) :
            (∑ j : Fin (m + 1), ∑ r : Fin m, ∑ s : Fin m,
              da r * db s * (if r.val < i.val ∧ s.val < j.val then w i j else 0)) =
            ∑ r : Fin m, ∑ j : Fin (m + 1), ∑ s : Fin m,
              da r * db s * (if r.val < i.val ∧ s.val < j.val then w i j else 0) :=
          Finset.sum_comm
        simp_rw [hSwap1]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        have hSwap2 (i : Fin (m + 1)) :
            (∑ j : Fin (m + 1), ∑ s : Fin m,
              da r * db s * (if r.val < i.val ∧ s.val < j.val then w i j else 0)) =
            ∑ s : Fin m, ∑ j : Fin (m + 1),
              da r * db s * (if r.val < i.val ∧ s.val < j.val then w i j else 0) :=
          Finset.sum_comm
        simp_rw [hSwap2]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        simp_rw [← Finset.mul_sum]
      rw [hS1, hS2, hS3, hS4]
    let idMat (i j : Fin (m + 1)) : ℝ := if i = j then 1 else 0
    have hidRow (i : Fin (m + 1)) : ∑ j : Fin (m + 1), idMat i j = 1 := by simp [idMat]
    have hidCol (j : Fin (m + 1)) : ∑ i : Fin (m + 1), idMat i j = 1 := by simp [idMat]
    have hRHS : ∑ i : Fin (m + 1), a i * b i =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), idMat i j * (a i * b j) := by
      apply Finset.sum_congr rfl; intro i _
      simp [idMat]
    rw [hRHS, hExpand p hRow hCol, hExpand idMat hidRow hidCol]
    refine add_le_add_right (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hda0 r) (hdb0 s))) _
    -- `∑_{i > r, j > s} p i j ≤ min (m - r) (m - s) = ∑_{i > r, i > s} 1`
    have hIdCount : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if r.val < i.val ∧ s.val < j.val then idMat i j else 0) =
        ∑ i : Fin (m + 1), if max r.val s.val < i.val then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · by_cases h : max r.val s.val < i.val
        · have h1 : r.val < i.val ∧ s.val < i.val := max_lt_iff.mp h
          simp [idMat, h, h1]
        · have h1 : ¬ (r.val < i.val ∧ s.val < i.val) := fun hc => h (max_lt hc.1 hc.2)
          simp [idMat, h, h1]
      · intro j _ hji; simp [idMat, hji.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hIdCount]
    rcases le_total r.val s.val with hrs | hsr
    · rw [max_eq_right hrs]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro j _
      by_cases hj : s.val < j.val
      · rw [if_pos hj, ← hCol j]
        apply Finset.sum_le_sum; intro i _
        split_ifs
        · exact le_rfl
        · exact hp0 i j
      · rw [if_neg hj]
        have : ∀ i : Fin (m + 1), (if r.val < i.val ∧ s.val < j.val then p i j else 0) = 0 := fun i => by
          simp [hj]
        simp [this]
    · rw [max_eq_left hsr]
      apply Finset.sum_le_sum; intro i _
      by_cases hi : r.val < i.val
      · rw [if_pos hi, ← hRow i]
        apply Finset.sum_le_sum; intro j _
        split_ifs
        · exact le_rfl
        · exact hp0 i j
      · rw [if_neg hi]
        have : ∀ j : Fin (m + 1), (if r.val < i.val ∧ s.val < j.val then p i j else 0) = 0 := fun j => by
          simp [hi]
        simp [this]

/-- **Hoffman–Wielandt inequality** for Hermitian matrices:
the squared `ℓ²` distance between increasingly ordered eigenvalues is bounded by
`Tr((A - B)²)`. -/
theorem hoffman_wielandt_hermitian {n : ℕ} (A B : HermitianMatrix (Fin n)) :
    ∑ i : Fin n, (finiteIncreasingEigenvalues A i - finiteIncreasingEigenvalues B i) ^ 2 ≤
      ((A.val - B.val) ^ 2).trace.re := by
  obtain ⟨U, hU⟩ := exists_unitary_diagonalize_increasing A
  obtain ⟨V, hV⟩ := exists_unitary_diagonalize_increasing B
  let a : Fin n → ℝ := finiteIncreasingEigenvalues A
  let b : Fin n → ℝ := finiteIncreasingEigenvalues B
  let DA : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (a i : ℂ))
  let DB : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (b i : ℂ))
  let W : Matrix (Fin n) (Fin n) ℂ := star (U : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)
  have hU1 : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Unitary.coe_star]; exact Unitary.coe_mul_star_self U
  have hU2 : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Unitary.coe_star]; exact Unitary.coe_star_mul_self U
  have hV1 : (V : Matrix (Fin n) (Fin n) ℂ) * star (V : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Unitary.coe_star]; exact Unitary.coe_mul_star_self V
  have hV2 : star (V : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Unitary.coe_star]; exact Unitary.coe_star_mul_self V
  have hWStarW : star W * W = 1 := by
    dsimp only [W]
    rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ),
      hU1, Matrix.one_mul, hV2]
  have hWWStar : W * star W = 1 := by
    dsimp only [W]
    rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc (V : Matrix (Fin n) (Fin n) ℂ),
      hV1, Matrix.one_mul, hU2]
  let p (i j : Fin n) : ℝ := Complex.normSq (W i j)
  have hp0 (i j : Fin n) : 0 ≤ p i j := Complex.normSq_nonneg _
  have hRow (i : Fin n) : ∑ j : Fin n, p i j = 1 := by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re) hWWStar
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Matrix.star_apply,
      Complex.re_sum] at h1
    rw [← h1]; apply Finset.sum_congr rfl; intro j _
    change Complex.normSq (W i j) = (W i j * star (W i j)).re
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hCol (j : Fin n) : ∑ i : Fin n, p i j = 1 := by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M j j).re) hWStarW
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Matrix.star_apply,
      Complex.re_sum] at h1
    rw [← h1]; apply Finset.sum_congr rfl; intro i _
    change Complex.normSq (W i j) = (star (W i j) * W i j).re
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hTrSq (X : HermitianMatrix (Fin n)) (Q : Matrix.unitaryGroup (Fin n) ℂ)
      (hX : X.val = (Q : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i => (finiteIncreasingEigenvalues X i : ℂ)) * star (Q : Matrix (Fin n) (Fin n) ℂ)) :
      (X.val * X.val).trace.re = ∑ i : Fin n, finiteIncreasingEigenvalues X i ^ 2 := by
    let DX : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (finiteIncreasingEigenvalues X i : ℂ))
    have hMul : X.val * X.val = (Q : Matrix (Fin n) (Fin n) ℂ) * (DX * DX) *
        star (Q : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hX]
      calc ((Q : Matrix (Fin n) (Fin n) ℂ) * DX * star (Q : Matrix (Fin n) (Fin n) ℂ)) *
            ((Q : Matrix (Fin n) (Fin n) ℂ) * DX * star (Q : Matrix (Fin n) (Fin n) ℂ))
          = (Q : Matrix (Fin n) (Fin n) ℂ) * DX *
            (star (Q : Matrix (Fin n) (Fin n) ℂ) * (Q : Matrix (Fin n) (Fin n) ℂ)) *
            DX * star (Q : Matrix (Fin n) (Fin n) ℂ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Unitary.coe_star_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hMul, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
    dsimp only [DX]
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    norm_cast; rw [sq]
  have hTrAB : (A.val * B.val).trace.re = ∑ i : Fin n, ∑ j : Fin n, p i j * (a i * b j) := by
    rw [hU, hV]
    have hCycle : ((U : Matrix (Fin n) (Fin n) ℂ) * DA * star (U : Matrix (Fin n) (Fin n) ℂ) *
        ((V : Matrix (Fin n) (Fin n) ℂ) * DB * star (V : Matrix (Fin n) (Fin n) ℂ))).trace =
        (DA * W * DB * star W).trace := by
      calc ((U : Matrix (Fin n) (Fin n) ℂ) * DA * star (U : Matrix (Fin n) (Fin n) ℂ) *
              ((V : Matrix (Fin n) (Fin n) ℂ) * DB * star (V : Matrix (Fin n) (Fin n) ℂ))).trace
          = (DA * (star (U : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)) * DB *
              (star (V : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ))).trace := by
            rw [Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ), Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ),
              Matrix.trace_mul_comm (U : Matrix (Fin n) (Fin n) ℂ)]
            simp only [Matrix.mul_assoc]
        _ = (DA * W * DB * star W).trace := by
            congr 2; dsimp only [W]; rw [star_mul, star_star]
    rw [hCycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, DA, DB, Matrix.diagonal_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Matrix.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    change (((a i : ℂ) * W i j * (b j : ℂ)) * star (W i j)).re = Complex.normSq (W i j) * (a i * b j)
    have hPull : ((a i : ℂ) * W i j * (b j : ℂ)) * star (W i j) =
        ((a i * b j : ℝ) : ℂ) * (W i j * conj (W i j)) := by
      rw [Complex.star_def, Complex.ofReal_mul]; ring
    rw [hPull, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hTrBA : (B.val * A.val).trace = (A.val * B.val).trace := Matrix.trace_mul_comm B.val A.val
  have hExpand : ((A.val - B.val) ^ 2).trace.re =
      (A.val * A.val).trace.re + (B.val * B.val).trace.re - 2 * (A.val * B.val).trace.re := by
    rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, hTrBA]
    simp only [Complex.sub_re]; ring
  rw [hExpand, hTrSq A U hU, hTrSq B V hV, hTrAB]
  have hRearr := abel_doubly_stochastic_rearrangement
    (monotone_finiteIncreasingEigenvalues A) (monotone_finiteIncreasingEigenvalues B) hp0 hRow hCol
  have hLHS : ∑ i : Fin n, (a i - b i) ^ 2 =
      ∑ i : Fin n, a i ^ 2 + ∑ i : Fin n, b i ^ 2 - 2 * ∑ i : Fin n, a i * b i := by
    have hTerm (i : Fin n) : (a i - b i) ^ 2 = a i ^ 2 + b i ^ 2 - 2 * (a i * b i) := by ring
    simp_rw [hTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change ∑ i : Fin n, (a i - b i) ^ 2 ≤ _
  rw [hLHS]; linarith only [hRearr]

/-- Hoffman–Wielandt in `HermitianCoordinate n → ℝ` coordinates. -/
theorem hoffman_wielandt_coordinates {n : ℕ} (x z : HermitianCoordinate n → ℝ) :
    ∑ i : Fin n,
      (finiteIncreasingEigenvalues (hermitianOfCoordinates (x + z)) i -
        finiteIncreasingEigenvalues (hermitianOfCoordinates x) i) ^ 2 ≤
      ∑ c : HermitianCoordinate n, z c ^ 2 := by
  have hSub : (hermitianOfCoordinates (x + z)).val - (hermitianOfCoordinates x).val =
      (hermitianOfCoordinates z).val := by
    rw [hermitianOfCoordinates_add]; abel
  refine (hoffman_wielandt_hermitian (hermitianOfCoordinates (x + z)) (hermitianOfCoordinates x)).trans ?_
  rw [hSub, trace_sq_hermitianOfCoordinates z]

/-- Exact 1D Gaussian MGF `∫ exp(t² / 4) dN(0, 1) = √2`. -/
theorem integral_exp_sq_div_four_gaussianReal :
    (∫ t : ℝ, Real.exp (t ^ 2 / 4) ∂gaussianReal 0 1) = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hIntegrand (t : ℝ) :
      gaussianPDFReal 0 1 t • Real.exp (t ^ 2 / 4) =
        Real.sqrt 2 * gaussianPDFReal 0 2 t := by
    rw [smul_eq_mul, gaussianPDFReal, gaussianPDFReal]
    simp only [NNReal.coe_one, NNReal.coe_ofNat, sub_zero, mul_one]
    have hMulExp : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 4) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / (2 * 2)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hMulExp, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) 2, mul_inv]
    have hS2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hS2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hS2, hS2pi]
  simp_rw [hIntegrand, integral_const_mul]
  rw [integral_gaussianPDFReal_eq_one 0 (by norm_num : (2 : ℝ≥0) ≠ 0), mul_one]

/-- Integrability of `t ↦ exp(t² / 4)` under `gaussianReal 0 1`. -/
theorem integrable_exp_sq_div_four_gaussianReal :
    Integrable (fun t : ℝ => Real.exp (t ^ 2 / 4)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have hEq : (fun t : ℝ => Real.exp (t ^ 2 / 4) * (gaussianPDF 0 1 t).toReal) =
      fun t : ℝ => Real.sqrt 2 * gaussianPDFReal 0 2 t := by
    funext t
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t), mul_comm,
      gaussianPDFReal, gaussianPDFReal]
    simp only [NNReal.coe_one, NNReal.coe_ofNat, sub_zero, mul_one]
    have hMulExp : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 4) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / (2 * 2)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hMulExp, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) 2, mul_inv]
    have hS2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hS2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hS2, hS2pi]
  rw [hEq]
  exact (integrable_gaussianPDFReal 0 2).const_mul (Real.sqrt 2)

/-- Integrability and exact bound on `∫ exp((∑ c, z c ^ 2) / 4) dγ ≤ exp(|ι| / 2)`. -/
theorem integrable_exp_sq_sum_div_four (ι : Type*) [Fintype ι] :
    Integrable (fun z : ι → ℝ => Real.exp ((∑ c : ι, z c ^ 2) / 4)) (standardGaussianVectorMeasure ι) := by
  have hProd : (fun z : ι → ℝ => Real.exp ((∑ c : ι, z c ^ 2) / 4)) =
      fun z : ι → ℝ => ∏ c : ι, Real.exp (z c ^ 2 / 4) := by
    funext z; rw [Finset.sum_div, Real.exp_sum]
  rw [hProd]
  unfold standardGaussianVectorMeasure
  exact Integrable.fintype_prod
    (f := fun (_ : ι) (z : ℝ) => Real.exp (z ^ 2 / 4))
    (μ := fun _ : ι => gaussianReal 0 1) (fun _ => integrable_exp_sq_div_four_gaussianReal)

theorem integral_exp_sq_sum_div_four_le (ι : Type*) [Fintype ι] :
    (∫ z : ι → ℝ, Real.exp ((∑ c : ι, z c ^ 2) / 4) ∂standardGaussianVectorMeasure ι) ≤
      Real.exp ((Fintype.card ι : ℝ) / 2) := by
  have hProd : (fun z : ι → ℝ => Real.exp ((∑ c : ι, z c ^ 2) / 4)) =
      fun z : ι → ℝ => ∏ c : ι, Real.exp (z c ^ 2 / 4) := by
    funext z; rw [Finset.sum_div, Real.exp_sum]
  rw [hProd]
  unfold standardGaussianVectorMeasure
  rw [integral_fintype_prod_eq_prod (μ := fun _ : ι => gaussianReal 0 1)
    (fun _ t => Real.exp (t ^ 2 / 4))]
  simp_rw [integral_exp_sq_div_four_gaussianReal]
  rw [Finset.prod_const, Finset.card_univ]
  have hSqrtLe : Real.sqrt 2 ≤ Real.exp (1 / 2) := by
    rw [Real.sqrt_le_left (Real.exp_nonneg _), ← Real.exp_nat_mul]
    norm_num
    have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
  calc (Real.sqrt 2) ^ Fintype.card ι
      ≤ (Real.exp (1 / 2)) ^ Fintype.card ι := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hSqrtLe _
    _ = Real.exp ((Fintype.card ι : ℝ) * (1 / 2)) := (Real.exp_natCast_mul (Fintype.card ι) (1 / 2)).symm
    _ = Real.exp ((Fintype.card ι : ℝ) / 2) := by ring_nf

/-- Exponential `χ²` Hilbert–Schmidt tail for `standardGaussianVectorMeasure ι`:
`P(∑ c, z c ^ 2 > R² * |ι|) ≤ exp(-(R² - 2) / 4 * |ι|)`. -/
theorem standardGaussianVector_sq_sum_tail {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 ≤ R) :
    standardGaussianVectorMeasure ι
      {z : ι → ℝ | R ^ 2 * (Fintype.card ι : ℝ) < ∑ c : ι, z c ^ 2} ≤
      ENNReal.ofReal (Real.exp (-(R ^ 2 - 2) / 4 * (Fintype.card ι : ℝ))) := by
  let S : Set (ι → ℝ) := {z | R ^ 2 * (Fintype.card ι : ℝ) < ∑ c : ι, z c ^ 2}
  let f (z : ι → ℝ) : ℝ := Real.exp ((∑ c : ι, z c ^ 2) / 4)
  have hfInt : Integrable f (standardGaussianVectorMeasure ι) := integrable_exp_sq_sum_div_four ι
  have hfIntegral : (∫ z, f z ∂standardGaussianVectorMeasure ι) ≤
      Real.exp ((Fintype.card ι : ℝ) / 2) := integral_exp_sq_sum_div_four_le ι
  let c : ℝ := Real.exp (R ^ 2 * (Fintype.card ι : ℝ) / 4)
  have hcPos : 0 < c := Real.exp_pos _
  have hSub : S ⊆ {z : ι → ℝ | c ≤ f z} := fun z hz => by
    dsimp only [c, f]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hz.le (by norm_num))
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := standardGaussianVectorMeasure ι)
    (ae_of_all _ fun z => (Real.exp_pos _).le) hfInt c
  have hMono : (standardGaussianVectorMeasure ι).real S ≤
      Real.exp ((Fintype.card ι : ℝ) / 2) / c := by
    rw [le_div_iff₀ hcPos, mul_comm]
    refine (mul_le_mul_of_nonneg_left
      (measureReal_mono hSub (measure_ne_top _ _)) hcPos.le).trans ?_
    exact hMarkov.trans hfIntegral
  have hFinal : (standardGaussianVectorMeasure ι).real S ≤
      Real.exp (-(R ^ 2 - 2) / 4 * (Fintype.card ι : ℝ)) := by
    refine hMono.trans_eq ?_
    dsimp only [c]; rw [← Real.exp_sub]; congr 1; ring
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ S)]
  exact ENNReal.ofReal_le_ofReal hFinal

/-! ### Part 2: Finite-dimensional Gaussian integration by parts and heat equation -/

/-- 1D standard Gaussian integration by parts:
`∫ t, f t * t ∂N(0, 1) = ∫ t, deriv f t ∂N(0, 1)` for any bounded `C¹` function with bounded derivative. -/
theorem gaussianReal_ibp {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfCD : ContDiff ℝ 1 f)
    (hf0 : ∀ t, |f t| ≤ C) (hf1 : ∀ t, |deriv f t| ≤ C) :
    (∫ t : ℝ, f t * t ∂gaussianReal 0 1) = ∫ t : ℝ, deriv f t ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  let p (t : ℝ) : ℝ := gaussianPDFReal 0 1 t
  have hpCont : Continuous p := by
    dsimp only [p]; unfold gaussianPDFReal; fun_prop
  have hpDeriv (t : ℝ) : HasDerivAt p (-t * p t) t := by
    have hEq : p = fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      funext x; dsimp only [p, gaussianPDFReal]; simp
    rw [hEq]
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-t) t := by
      have hd := ((hasDerivAt_pow 2 t).neg).div_const (2 : ℝ)
      convert hd using 1; ring
    have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    convert h2 using 1
    dsimp only [p, gaussianPDFReal]; simp; ring
  have hProdDeriv (t : ℝ) :
      HasDerivAt (fun x => f x * p x) (deriv f t * p t - f t * t * p t) t := by
    have hfd : HasDerivAt f (deriv f t) t := (hfCD.differentiable one_ne_zero t).hasDerivAt
    convert hfd.mul (hpDeriv t) using 1; ring
  have hpPos (t : ℝ) : 0 ≤ p t := gaussianPDFReal_nonneg 0 1 t
  have hInt1 : Integrable (fun t => p t * (f t * t)) volume := by
    have hDom : Integrable (fun t => C * (|t| * p t)) volume := by
      have hT : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) := by
        have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
        simpa only [Real.norm_eq_abs, id_eq] using (h2.integrable one_le_two).norm
      rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
        integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hT
      have hT' : Integrable (fun t : ℝ => |t| * p t) volume :=
        hT.congr (ae_of_all _ fun t => by
          change |t| * (ENNReal.ofReal (gaussianPDFReal 0 1 t)).toReal = |t| * p t
          rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)])
      exact hT'.const_mul C
    refine hDom.mono' ?_ (ae_of_all _ fun t => ?_)
    · exact (hpCont.mul (hfCD.continuous.mul continuous_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hpPos t)]
      calc p t * (|f t| * |t|) ≤ p t * (C * |t|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf0 t) (abs_nonneg t)) (hpPos t)
        _ = C * (|t| * p t) := by ring
  have hInt2 : Integrable (fun t => p t * deriv f t) volume := by
    have hDom : Integrable (fun t => C * p t) volume := (integrable_gaussianPDFReal 0 1).const_mul C
    refine hDom.mono' ?_ (ae_of_all _ fun t => ?_)
    · exact (hpCont.mul (hfCD.continuous_deriv le_rfl)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpPos t), mul_comm]
      exact mul_le_mul_of_nonneg_right (hf1 t) (hpPos t)
  have hIntDiff : Integrable (fun t => deriv f t * p t - f t * t * p t) volume := by
    have h1 : Integrable (fun t => deriv f t * p t) volume :=
      hInt2.congr (ae_of_all _ fun t => mul_comm _ _)
    have h2 : Integrable (fun t => f t * t * p t) volume :=
      hInt1.congr (ae_of_all _ fun t => mul_comm _ _)
    exact h1.sub h2
  have hLimBot : Tendsto (fun t => f t * p t) atBot (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => C * p t) (fun t => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpPos t)]
      exact mul_le_mul_of_nonneg_right (hf0 t) (hpPos t)
    · have hP0 : Tendsto p atBot (𝓝 0) := by
        dsimp only [p, gaussianPDFReal]
        simp only [NNReal.coe_one, sub_zero, mul_one]
        have hSq : Tendsto (fun t : ℝ => -t ^ 2 / 2) atBot atBot := by
          have h1 : Tendsto (fun t : ℝ => t ^ 2) atBot atTop := by
            have hNeg : Tendsto (fun t : ℝ => -t) atBot atTop := Filter.tendsto_neg_atBot_atTop
            simpa only [Function.comp_def, neg_sq] using (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hNeg
          simpa only [Function.comp_def, neg_div] using!
            Filter.tendsto_neg_atTop_atBot.comp (h1.atTop_div_const (by norm_num : (0 : ℝ) < 2))
        simpa only [mul_zero, Function.comp_def] using! (Real.tendsto_exp_atBot.comp hSq).const_mul _
      simpa only [mul_zero] using hP0.const_mul C
  have hLimTop : Tendsto (fun t => f t * p t) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => C * p t) (fun t => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpPos t)]
      exact mul_le_mul_of_nonneg_right (hf0 t) (hpPos t)
    · have hP0 : Tendsto p atTop (𝓝 0) := by
        dsimp only [p, gaussianPDFReal]
        simp only [NNReal.coe_one, sub_zero, mul_one]
        have hSq : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
          have h1 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
            tendsto_pow_atTop (by norm_num : 2 ≠ 0)
          simpa only [Function.comp_def, neg_div] using!
            Filter.tendsto_neg_atTop_atBot.comp (h1.atTop_div_const (by norm_num : (0 : ℝ) < 2))
        simpa only [mul_zero, Function.comp_def] using! (Real.tendsto_exp_atBot.comp hSq).const_mul _
      simpa only [mul_zero] using hP0.const_mul C
  have hZero := integral_of_hasDerivAt_of_tendsto hProdDeriv hIntDiff hLimBot hLimTop
  rw [sub_self] at hZero
  have h1 : Integrable (fun t => deriv f t * p t) volume :=
    hInt2.congr (ae_of_all _ fun t => mul_comm _ _)
  have h2 : Integrable (fun t => f t * t * p t) volume :=
    hInt1.congr (ae_of_all _ fun t => mul_comm _ _)
  rw [integral_sub h1 h2] at hZero
  have hEq : (∫ t, f t * t * p t) = ∫ t, deriv f t * p t := by linarith only [hZero]
  have hL : (∫ t, gaussianPDFReal 0 1 t * (f t * t)) = ∫ t, f t * t * p t :=
    integral_congr_ae (ae_of_all _ fun t => by dsimp only [p]; ring)
  have hR : (∫ t, gaussianPDFReal 0 1 t * deriv f t) = ∫ t, deriv f t * p t :=
    integral_congr_ae (ae_of_all _ fun t => by dsimp only [p]; ring)
  rw [hL, hR]; exact hEq

/-- Finite-dimensional Gaussian heat equation in `r`-scale:
for any `C²` function `G : (ι → ℝ) → ℝ` with globally bounded `0, 1, 2`-th derivatives,
`d/dr ∫ G(x + r • z) dγ(z) = r * ∫ Δ G(x + r • z) dγ(z)`. -/
theorem hasDerivAt_gaussianShift_of_C2_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : (ι → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hCD : ContDiff ℝ 2 G)
    (hB0 : ∀ y, |G y| ≤ C)
    (hB1 : ∀ y, ‖fderiv ℝ G y‖ ≤ C)
    (hB2 : ∀ y, ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ C)
    (x : ι → ℝ) (r : ℝ) :
    HasDerivAt
      (fun q : ℝ => ∫ z : ι → ℝ, G (x + q • z) ∂standardGaussianVectorMeasure ι)
      (r * ∫ z : ι → ℝ, realCoordinateLaplacian G (x + r • z) ∂standardGaussianVectorMeasure ι) r := by
  let γ := standardGaussianVectorMeasure ι
  let F (q : ℝ) (z : ι → ℝ) : ℝ := G (x + q • z)
  let F' (q : ℝ) (z : ι → ℝ) : ℝ := fderiv ℝ G (x + q • z) z
  have hCD1 : ContDiff ℝ 1 (fderiv ℝ G) := ContDiff.fderiv_right (m := 1) hCD (by norm_num)
  have hContD1 : Continuous (fderiv ℝ G) := hCD1.continuous
  have hContD2 : Continuous (fderiv ℝ (fderiv ℝ G)) :=
    (ContDiff.fderiv_right (m := 0) hCD1 (by norm_num)).continuous
  have hNormZ_int : Integrable (fun z : ι → ℝ => ‖z‖) γ := by
    have hEach (i : ι) : Integrable (fun z : ι → ℝ => |z i|) γ := by
      have hEv := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
      have h1 : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) := by
        simpa only [Real.norm_eq_abs, id_eq] using ((memLp_id_gaussianReal 2).integrable one_le_two).norm
      refine ⟨(continuous_abs.comp (continuous_apply i)).aestronglyMeasurable, ?_⟩
      change (∫⁻ z : ι → ℝ, ‖|Function.eval i z|‖ₑ ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) < ⊤
      have hM : Measurable (fun t : ℝ => ‖|t|‖ₑ) := by
        have hEq : (fun t : ℝ => ‖|t|‖ₑ) = fun t : ℝ => ENNReal.ofReal |t| := by
          funext t; rw [Real.enorm_eq_ofReal_abs, abs_abs]
        rw [hEq]; exact continuous_abs.measurable.ennreal_ofReal
      rw [← lintegral_map hM (measurable_pi_apply i), hEv.map_eq]
      exact h1.2
    refine (integrable_finsetSum Finset.univ fun i _ => hEach i).mono'
      continuous_norm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), Pi.norm_def]
    have hSup : (((Finset.univ.sup fun i : ι => ‖z i‖₊) : ℝ≥0) : ℝ) ≤ ∑ i : ι, |z i| := by
      have hNN : (Finset.univ.sup fun i : ι => ‖z i‖₊) ≤ ∑ i : ι, ‖z i‖₊ :=
        Finset.sup_le fun i _ =>
          Finset.single_le_sum (f := fun j : ι => ‖z j‖₊) (fun _ _ => bot_le) (Finset.mem_univ i)
      have hR : (((Finset.univ.sup fun i : ι => ‖z i‖₊) : ℝ≥0) : ℝ) ≤ ((∑ i : ι, ‖z i‖₊ : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mpr hNN
      simpa only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs] using hR
    exact hSup
  have hFDeriv (z : ι → ℝ) (q : ℝ) : HasDerivAt (fun u => F u z) (F' q z) q := by
    have hLin : HasDerivAt (fun u : ℝ => x + u • z) z q := by
      simpa using ((hasDerivAt_id q).smul_const z).const_add x
    have hGD : HasFDerivAt G (fderiv ℝ G (x + q • z)) (x + q • z) :=
      (hCD.differentiable (by norm_num) _).hasFDerivAt
    exact hGD.comp_hasDerivAt q hLin
  have hShift (q : ℝ) : Continuous (fun z : ι → ℝ => x + q • z) :=
    continuous_gaussianShift x q
  have hFM (q : ℝ) : AEStronglyMeasurable (F q) γ :=
    (hCD.continuous.comp (hShift q)).aestronglyMeasurable
  have hFInt : Integrable (F r) γ :=
    (integrable_const C).mono' (hFM r) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact hB0 _)
  have hF'M : AEStronglyMeasurable (F' r) γ :=
    ((hContD1.comp (hShift r)).clm_apply continuous_id).aestronglyMeasurable
  have hBound : ∀ᵐ z ∂γ, ∀ q ∈ Metric.ball r 1, ‖F' q z‖ ≤ C * ‖z‖ := ae_of_all _ fun z q _ => by
    rw [Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ z).trans (mul_le_mul_of_nonneg_right (hB1 _) (norm_nonneg z))
  have hDiffInt : HasDerivAt (fun q : ℝ => ∫ z, F q z ∂γ) (∫ z, F' r z ∂γ) r :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (Metric.ball_mem_nhds r zero_lt_one) (Eventually.of_forall hFM) hFInt hF'M hBound
      (hNormZ_int.const_mul C) (ae_of_all _ fun z q _ => hFDeriv z q)).2
  -- Expand `F' r z = ∑ i, (fderiv ℝ G (x + r • z) (Pi.single i 1)) * z i` and apply 1D Gaussian IBP in each coordinate!
  have hExpandF' (z : ι → ℝ) :
      F' r z = ∑ i : ι, fderiv ℝ G (x + r • z) (Pi.single i (1 : ℝ) : ι → ℝ) * z i := by
    dsimp only [F']
    have hzEq : z = ∑ i : ι, z i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => arg 2; rw [hzEq]
    rw [map_sum]; apply Finset.sum_congr rfl; intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hIntTerm (i : ι) : Integrable (fun z : ι → ℝ => fderiv ℝ G (x + r • z) (Pi.single i (1 : ℝ) : ι → ℝ) * z i) γ := by
    refine (hNormZ_int.const_mul C).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((hContD1.comp (hShift r)).clm_apply
        continuous_const).mul (continuous_apply i)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |fderiv ℝ G (x + r • z) (Pi.single i (1 : ℝ) : ι → ℝ)| ≤ C := by
        have hP1 : ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
          rw [Pi.norm_def]
          have hNN : (Finset.univ.sup fun j : ι => ‖(Pi.single i (1 : ℝ) : ι → ℝ) j‖₊) ≤ 1 :=
            Finset.sup_le fun j _ => by by_cases hj : j = i <;> simp [Pi.single_apply, hj]
          exact_mod_cast hNN
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul_of_nonneg_right (hB1 _) (norm_nonneg _)).trans
            ((mul_le_mul_of_nonneg_left hP1 hC).trans (by rw [mul_one])))
      have h2 : |z i| ≤ ‖z‖ := by
        have := norm_le_pi_norm z i; simpa [Real.norm_eq_abs] using this
      exact mul_le_mul h1 h2 (abs_nonneg _) hC
  have hSecDerivEq (i : ι) (y : ι → ℝ) :
      deriv (deriv (fun h => G (varyRealCoordinate y i h))) 0 =
        fderiv ℝ (fderiv ℝ G) y (Pi.single i (1 : ℝ) : ι → ℝ) (Pi.single i (1 : ℝ) : ι → ℝ) := by
    have hV (h : ℝ) : varyRealCoordinate y i h = y + h • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      funext j; unfold varyRealCoordinate
      by_cases hj : j = i
      · subst hj; simp [Pi.single_apply]
      · simp [Pi.single_apply, hj]
    have hD1 : deriv (fun h => G (varyRealCoordinate y i h)) =
        fun h => fderiv ℝ G (y + h • (Pi.single i (1 : ℝ) : ι → ℝ)) (Pi.single i (1 : ℝ) : ι → ℝ) := by
      funext h
      have hLin : HasDerivAt (fun u : ℝ => y + u • (Pi.single i (1 : ℝ) : ι → ℝ)) (Pi.single i (1 : ℝ) : ι → ℝ) h := by
        simpa using ((hasDerivAt_id h).smul_const (Pi.single i (1 : ℝ) : ι → ℝ)).const_add y
      have hGD := (hCD.differentiable (by norm_num) (y + h • (Pi.single i (1 : ℝ) : ι → ℝ))).hasFDerivAt
      have hEq : (fun u => G (varyRealCoordinate y i u)) = fun u => G (y + u • (Pi.single i (1 : ℝ) : ι → ℝ)) := by
        funext u; rw [hV u]
      rw [hEq]
      exact (hGD.comp_hasDerivAt h hLin).deriv
    rw [hD1]
    have hLin0 : HasDerivAt (fun u : ℝ => y + u • (Pi.single i (1 : ℝ) : ι → ℝ)) (Pi.single i (1 : ℝ) : ι → ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : ι → ℝ)).const_add y
    have hF2 : HasFDerivAt (fun z => fderiv ℝ G z (Pi.single i (1 : ℝ) : ι → ℝ))
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : ι → ℝ)).comp (fderiv ℝ (fderiv ℝ G) y)) y := by
      have hD2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) y) y :=
        (hCD1.differentiable one_ne_zero y).hasFDerivAt
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : ι → ℝ)).hasFDerivAt.comp y hD2
    have hY0 : y + (0 : ℝ) • (Pi.single i (1 : ℝ) : ι → ℝ) = y := by simp
    rw [← hY0] at hF2
    have h0 := hF2.comp_hasDerivAt 0 hLin0
    simpa only [Function.comp_def, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using h0.deriv
  have hIntLap (i : ι) : Integrable (fun z : ι → ℝ =>
      deriv (deriv (fun h => G (varyRealCoordinate (x + r • z) i h))) 0) γ := by
    simp_rw [hSecDerivEq i]
    refine (integrable_const C).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((hContD2.comp (hShift r)).clm_apply
        continuous_const).clm_apply continuous_const).aestronglyMeasurable
    · have hP1 : ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
        rw [Pi.norm_def]
        have hNN : (Finset.univ.sup fun j : ι => ‖(Pi.single i (1 : ℝ) : ι → ℝ) j‖₊) ≤ 1 :=
          Finset.sup_le fun j _ => by by_cases hj : j = i <;> simp [Pi.single_apply, hj]
        exact_mod_cast hNN
      calc ‖fderiv ℝ (fderiv ℝ G) (x + r • z) (Pi.single i (1 : ℝ) : ι → ℝ) (Pi.single i (1 : ℝ) : ι → ℝ)‖
          ≤ ‖fderiv ℝ (fderiv ℝ G) (x + r • z) (Pi.single i (1 : ℝ) : ι → ℝ)‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ G) (x + r • z)‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖) *
              ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (C * 1) * 1 := by gcongr; exact hB2 _
        _ = C := by ring
  have hIBP_coord (i : ι) :
      (∫ z : ι → ℝ, fderiv ℝ G (x + r • z) (Pi.single i (1 : ℝ) : ι → ℝ) * z i ∂γ) =
        r * ∫ z : ι → ℝ, deriv (deriv (fun h => G (varyRealCoordinate (x + r • z) i h))) 0 ∂γ := by
    -- Split `γ = Measure.pi` into coordinate `i` and remaining coordinates `¬ (j = i)` via `MeasurableEquiv.piEquivPiSubtypeProd`
    let e : (ι → ℝ) ≃ᵐ ({j : ι // j = i} → ℝ) × ({j : ι // ¬ j = i} → ℝ) :=
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = i)
    let e1 : ({j : ι // j = i} → ℝ) ≃ᵐ ℝ :=
      { toFun := fun u => u ⟨i, rfl⟩
        invFun := fun t _ => t
        left_inv := fun u => by funext ⟨j, hj⟩; subst hj; rfl
        right_inv := fun _ => rfl
        measurable_toFun := measurable_pi_apply _
        measurable_invFun := Measurable.of_eval fun _ => measurable_id }
    let eFull : (ι → ℝ) ≃ᵐ ℝ × ({j : ι // ¬ j = i} → ℝ) :=
      e.trans (e1.prodCongr (MeasurableEquiv.refl _))
    let γRest : Measure ({j : ι // ¬ j = i} → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    have hMP : MeasurePreserving eFull γ ((gaussianReal 0 1).prod γRest) := by
      have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 1) (fun j => j = i)
      have h2 : MeasurePreserving e1
          (@Measure.pi {j : ι // j = i} (fun _ => ℝ) (Subtype.fintype fun j => j = i) _ (fun _ => gaussianReal 0 1))
          (gaussianReal 0 1) := by
        letI : Fintype {j : ι // j = i} := Subtype.fintype (fun j => j = i)
        exact measurePreserving_eval (fun _ : {j : ι // j = i} => gaussianReal 0 1) ⟨i, rfl⟩
      exact (h2.prod (MeasurePreserving.id γRest)).comp h1
    have hInvApply (t : ℝ) (w : {j : ι // ¬ j = i} → ℝ) (j : ι) :
        eFull.symm (t, w) j = if h : j = i then t else w ⟨j, h⟩ := by
      change (Equiv.piEquivPiSubtypeProd (fun k => k = i) (fun _ : ι => ℝ)).symm (fun _ => t, w) j = _
      by_cases hj : j = i
      · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]
      · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]
    have hSingleEq (t : ℝ) (w : {j : ι // ¬ j = i} → ℝ) (h : ℝ) :
        varyRealCoordinate (x + r • eFull.symm (t, w)) i h =
          x + r • eFull.symm (t, w) + h • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      funext j
      unfold varyRealCoordinate
      by_cases hj : j = i
      · subst hj; simp [Pi.single_apply]
      · simp [Pi.single_apply, hj]
    have hShiftT (t₀ t : ℝ) (w : {j : ι // ¬ j = i} → ℝ) :
        x + r • eFull.symm (t, w) = varyRealCoordinate (x + r • eFull.symm (t₀, w)) i (r * (t - t₀)) := by
      funext j
      unfold varyRealCoordinate
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hInvApply]
      by_cases hj : j = i
      · subst hj; simp; ring
      · simp [hj]
    have hIntLHS_prod : Integrable (fun p : ℝ × ({j : ι // ¬ j = i} → ℝ) =>
        fderiv ℝ G (x + r • eFull.symm p) (Pi.single i (1 : ℝ) : ι → ℝ) * p.1) ((gaussianReal 0 1).prod γRest) := by
      have hEq : (fun z : ι → ℝ => fderiv ℝ G (x + r • z) (Pi.single i (1 : ℝ) : ι → ℝ) * z i) =
          (fun p : ℝ × ({j : ι // ¬ j = i} → ℝ) =>
            fderiv ℝ G (x + r • eFull.symm p) (Pi.single i (1 : ℝ) : ι → ℝ) * p.1) ∘ eFull := by
        funext z
        have hz : eFull.symm (eFull z) = z := eFull.symm_apply_apply z
        have h1 : (eFull z).1 = z i := rfl
        simp [Function.comp_apply, hz, h1]
      have hIt := hIntTerm i
      rw [hEq] at hIt
      exact (hMP.integrable_comp_emb eFull.measurableEmbedding).mp hIt
    have hIntRHS_prod : Integrable (fun p : ℝ × ({j : ι // ¬ j = i} → ℝ) =>
        deriv (deriv (fun h => G (varyRealCoordinate (x + r • eFull.symm p) i h))) 0)
        ((gaussianReal 0 1).prod γRest) := by
      have hEq : (fun z : ι → ℝ => deriv (deriv (fun h => G (varyRealCoordinate (x + r • z) i h))) 0) =
          (fun p : ℝ × ({j : ι // ¬ j = i} → ℝ) =>
            deriv (deriv (fun h => G (varyRealCoordinate (x + r • eFull.symm p) i h))) 0) ∘ eFull := by
        funext z; simp [Function.comp_apply, eFull.symm_apply_apply]
      have hIr := hIntLap i
      rw [hEq] at hIr
      exact (hMP.integrable_comp_emb eFull.measurableEmbedding).mp hIr
    -- Rewrite both integrals via `hMP` and Fubini (`integral_prod_symm`)
    have hL_eq : (∫ z : ι → ℝ, fderiv ℝ G (x + r • z) (Pi.single i (1 : ℝ) : ι → ℝ) * z i ∂γ) =
        ∫ w : {j : ι // ¬ j = i} → ℝ, ∫ t : ℝ,
          fderiv ℝ G (x + r • eFull.symm (t, w)) (Pi.single i (1 : ℝ) : ι → ℝ) * t ∂gaussianReal 0 1 ∂γRest := by
      let gL (p : ℝ × ({j : ι // ¬ j = i} → ℝ)) : ℝ :=
        fderiv ℝ G (x + r • eFull.symm p) (Pi.single i (1 : ℝ) : ι → ℝ) * p.1
      have hEq : (fun z : ι → ℝ => fderiv ℝ G (x + r • z) (Pi.single i (1 : ℝ) : ι → ℝ) * z i) =
          fun z => gL (eFull z) := by
        funext z; dsimp only [gL]; rw [eFull.symm_apply_apply]; rfl
      rw [hEq, hMP.integral_comp eFull.measurableEmbedding gL]
      exact integral_prod_symm gL hIntLHS_prod
    have hR_eq : (∫ z : ι → ℝ, deriv (deriv (fun h => G (varyRealCoordinate (x + r • z) i h))) 0 ∂γ) =
        ∫ w : {j : ι // ¬ j = i} → ℝ, ∫ t : ℝ,
          deriv (deriv (fun h => G (varyRealCoordinate (x + r • eFull.symm (t, w)) i h))) 0
            ∂gaussianReal 0 1 ∂γRest := by
      let gR (p : ℝ × ({j : ι // ¬ j = i} → ℝ)) : ℝ :=
        deriv (deriv (fun h => G (varyRealCoordinate (x + r • eFull.symm p) i h))) 0
      have hEq : (fun z : ι → ℝ => deriv (deriv (fun h => G (varyRealCoordinate (x + r • z) i h))) 0) =
          fun z => gR (eFull z) := by
        funext z; dsimp only [gR]; rw [eFull.symm_apply_apply]
      rw [hEq, hMP.integral_comp eFull.measurableEmbedding gR]
      exact integral_prod_symm gR hIntRHS_prod
    rw [hL_eq, hR_eq, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun w => ?_)
    -- Apply 1D Gaussian IBP to `f_w(t) = fderiv ℝ G (x + r • eFull.symm (t, w)) (Pi.single i 1)`
    let fw (t : ℝ) : ℝ := fderiv ℝ G (x + r • eFull.symm (t, w)) (Pi.single i (1 : ℝ) : ι → ℝ)
    have hAff (t : ℝ) : x + r • eFull.symm (t, w) =
        x + r • eFull.symm (0, w) + (r * t) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      rw [hShiftT 0 t w, hSingleEq 0 w, sub_zero]
    have hfwDeriv (t : ℝ) :
        HasDerivAt fw (r * deriv (deriv (fun h => G (varyRealCoordinate (x + r • eFull.symm (t, w)) i h))) 0) t := by
      rw [hSecDerivEq i]
      have hLin : HasDerivAt (fun u : ℝ => x + r • eFull.symm (u, w)) (r • (Pi.single i (1 : ℝ) : ι → ℝ)) t := by
        have hEq : (fun u : ℝ => x + r • eFull.symm (u, w)) =
            fun u : ℝ => (x + r • eFull.symm (0, w)) + u • (r • (Pi.single i (1 : ℝ) : ι → ℝ)) := by
          funext u; rw [hAff u, smul_smul, mul_comm]
        rw [hEq]
        simpa using ((hasDerivAt_id t).smul_const (r • (Pi.single i (1 : ℝ) : ι → ℝ))).const_add (x + r • eFull.symm (0, w))
      have hD2 : HasFDerivAt (fun z => fderiv ℝ G z (Pi.single i (1 : ℝ) : ι → ℝ))
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : ι → ℝ)).comp
            (fderiv ℝ (fderiv ℝ G) (x + r • eFull.symm (t, w)))) (x + r • eFull.symm (t, w)) :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : ι → ℝ)).hasFDerivAt.comp _
          ((hCD1.differentiable one_ne_zero _).hasFDerivAt)
      have hComp := hD2.comp_hasDerivAt t hLin
      simpa only [fw, Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] using! hComp
    have hfwCD : ContDiff ℝ 1 fw := by
      have hEq : fw = fun t => fderiv ℝ G ((x + r • eFull.symm (0, w)) + t • (r • (Pi.single i (1 : ℝ) : ι → ℝ)))
          (Pi.single i (1 : ℝ) : ι → ℝ) := by
        funext t; dsimp only [fw]; rw [hAff t, smul_smul, mul_comm]
      rw [hEq]
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : ι → ℝ)).contDiff.comp
        (hCD1.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
    have hP1 : ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
      rw [Pi.norm_def]
      have hNN : (Finset.univ.sup fun j : ι => ‖(Pi.single i (1 : ℝ) : ι → ℝ) j‖₊) ≤ 1 :=
        Finset.sup_le fun j _ => by by_cases hj : j = i <;> simp [Pi.single_apply, hj]
      exact_mod_cast hNN
    have hfw0 (t : ℝ) : |fw t| ≤ max C (|r| * C) := by
      refine le_trans ?_ (le_max_left C (|r| * C))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (hB1 _) (norm_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left hP1 hC).trans (by rw [mul_one])))
    have hfw1 (t : ℝ) : |deriv fw t| ≤ max C (|r| * C) := by
      rw [(hfwDeriv t).deriv, hSecDerivEq i, abs_mul]
      refine le_trans ?_ (le_max_right C (|r| * C))
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
      calc ‖fderiv ℝ (fderiv ℝ G) (x + r • eFull.symm (t, w)) (Pi.single i (1 : ℝ) : ι → ℝ) (Pi.single i (1 : ℝ) : ι → ℝ)‖
          ≤ ‖fderiv ℝ (fderiv ℝ G) (x + r • eFull.symm (t, w)) (Pi.single i (1 : ℝ) : ι → ℝ)‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ G) (x + r • eFull.symm (t, w))‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖) *
              ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (C * 1) * 1 := by gcongr; exact hB2 _
        _ = C := by ring
    have h1D := gaussianReal_ibp (le_max_of_le_left hC) hfwCD hfw0 hfw1
    simp_rw [fun t => (hfwDeriv t).deriv, integral_const_mul] at h1D
    exact h1D
  -- Sum over `i : ι`
  have hFinalEq : (∫ z, F' r z ∂γ) =
      r * ∫ z, realCoordinateLaplacian G (x + r • z) ∂γ := by
    simp_rw [hExpandF']
    rw [integral_finsetSum Finset.univ fun i _ => hIntTerm i]
    simp_rw [hIBP_coord, ← Finset.mul_sum]
    congr 1
    rw [← integral_finsetSum Finset.univ fun i _ => hIntLap i]
    rfl
  rwa [hFinalEq] at hDiffInt

/-! ### Part 3: Unitary Laplacian invariance, trigonometric polynomials, and Duhamel `C²` bounds -/

/-- Orthogonal invariance of `realCoordinateLaplacian` for any `C²` function on `ι → ℝ`. -/
theorem realCoordinateLaplacian_comp_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (hOrth : ∀ u v : ι → ℝ, (∑ i : ι, L u i * L v i) = ∑ i : ι, u i * v i)
    {G : (ι → ℝ) → ℝ} (hCD : ContDiff ℝ 2 G) (y : ι → ℝ) :
    realCoordinateLaplacian (G ∘ L) y = realCoordinateLaplacian G (L y) := by
  have hCD1 : ContDiff ℝ 1 (fderiv ℝ G) := ContDiff.fderiv_right (m := 1) hCD (by norm_num)
  let Q : Matrix ι ι ℝ := fun a b => L (Pi.single b (1 : ℝ) : ι → ℝ) a
  have hQTQ : Qᵀ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ k : ι, L (Pi.single i (1 : ℝ)) k * L (Pi.single j (1 : ℝ)) k) = _
    rw [hOrth (Pi.single i (1 : ℝ) : ι → ℝ) (Pi.single j (1 : ℝ) : ι → ℝ)]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.sum_eq_single i]
      · simp [Pi.single_apply]
      · intro k _ hki; simp [Pi.single_apply, hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hij]
      apply Finset.sum_eq_zero; intro k _
      by_cases hki : k = i
      · subst hki; simp [Pi.single_apply, hij]
      · simp [Pi.single_apply, hki]
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  have hRowOrth (a b : ι) : (∑ i : ι, Q a i * Q b i) = if a = b then 1 else 0 := by
    have h1 := congrFun (congrFun hQQT a) b
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
  have hSecLine (z v : ι → ℝ) :
      deriv (deriv (fun h : ℝ => G (z + h • v))) 0 = fderiv ℝ (fderiv ℝ G) z v v := by
    have hD1 : deriv (fun h : ℝ => G (z + h • v)) = fun h => fderiv ℝ G (z + h • v) v := by
      funext h
      have hLin : HasDerivAt (fun u : ℝ => z + u • v) v h := by
        simpa using ((hasDerivAt_id h).smul_const v).const_add z
      exact ((hCD.differentiable (by norm_num) (z + h • v)).hasFDerivAt.comp_hasDerivAt h hLin).deriv
    rw [hD1]
    have hLin0 : HasDerivAt (fun u : ℝ => z + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hF2 : HasFDerivAt (fun w => fderiv ℝ G w v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ G) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z ((hCD1.differentiable one_ne_zero z).hasFDerivAt)
    have hZ0 : z + (0 : ℝ) • v = z := by simp
    rw [← hZ0] at hF2
    simpa only [Function.comp_def, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using! (hF2.comp_hasDerivAt 0 hLin0).deriv
  have hVary (z : ι → ℝ) (i : ι) (h : ℝ) : varyRealCoordinate z i h = z + h • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    funext j; unfold varyRealCoordinate
    by_cases hj : j = i
    · subst hj; simp [Pi.single_apply]
    · simp [Pi.single_apply, hj]
  have hLHS_term (i : ι) :
      deriv (deriv (fun h : ℝ => (G ∘ L) (varyRealCoordinate y i h))) 0 =
        fderiv ℝ (fderiv ℝ G) (L y) (L (Pi.single i (1 : ℝ) : ι → ℝ)) (L (Pi.single i (1 : ℝ) : ι → ℝ)) := by
    have hEq : (fun h : ℝ => (G ∘ L) (varyRealCoordinate y i h)) =
        fun h : ℝ => G (L y + h • L (Pi.single i (1 : ℝ) : ι → ℝ)) := by
      funext h; simp only [Function.comp_apply, hVary, map_add, map_smul]
    rw [hEq]
    exact hSecLine (L y) (L (Pi.single i (1 : ℝ) : ι → ℝ))
  have hRHS_term (a : ι) :
      deriv (deriv (fun h : ℝ => G (varyRealCoordinate (L y) a h))) 0 =
        fderiv ℝ (fderiv ℝ G) (L y) (Pi.single a (1 : ℝ) : ι → ℝ) (Pi.single a (1 : ℝ) : ι → ℝ) := by
    have hEq : (fun h : ℝ => G (varyRealCoordinate (L y) a h)) =
        fun h : ℝ => G (L y + h • (Pi.single a (1 : ℝ) : ι → ℝ)) := by
      funext h; rw [hVary]
    rw [hEq]
    exact hSecLine (L y) (Pi.single a (1 : ℝ) : ι → ℝ)
  unfold realCoordinateLaplacian
  simp_rw [hLHS_term, hRHS_term]
  let H := fderiv ℝ (fderiv ℝ G) (L y)
  have hExpand (i : ι) :
      H (L (Pi.single i (1 : ℝ) : ι → ℝ)) (L (Pi.single i (1 : ℝ) : ι → ℝ)) =
        ∑ a : ι, ∑ b : ι, (Q a i * Q b i) * H (Pi.single a (1 : ℝ) : ι → ℝ) (Pi.single b (1 : ℝ) : ι → ℝ) := by
    have hv : L (Pi.single i (1 : ℝ) : ι → ℝ) = ∑ a : ι, Q a i • (Pi.single a (1 : ℝ) : ι → ℝ) := by
      ext c; simp [Q, Finset.sum_apply, Pi.single_apply]
    have h1 : H (L (Pi.single i (1 : ℝ) : ι → ℝ)) =
        ∑ a : ι, Q a i • H (Pi.single a (1 : ℝ) : ι → ℝ) := by
      rw [hv, map_sum]; apply Finset.sum_congr rfl; intro a _; rw [map_smul]
    rw [h1, ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl; intro a _
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, hv, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [map_smul, smul_eq_mul]; ring
  change ∑ i : ι, H (L (Pi.single i (1 : ℝ) : ι → ℝ)) (L (Pi.single i (1 : ℝ) : ι → ℝ)) =
    ∑ a : ι, H (Pi.single a (1 : ℝ) : ι → ℝ) (Pi.single a (1 : ℝ) : ι → ℝ)
  simp_rw [hExpand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hRowOrth]
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl, one_mul]
  · intro b _ hba; rw [if_neg (Ne.symm hba), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lift `realCoordinateLaplacian_hermitianSpectralFunction` from diagonal coordinates to
every `z : HermitianCoordinate n → ℝ` whose Hermitian matrix has strictly increasing eigenvalues. -/
theorem realCoordinateLaplacian_hermitianSpectralFunction_of_strict {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hG : ContDiff ℝ 2 (hermitianSpectralFunction f))
    {z : HermitianCoordinate n → ℝ}
    (hStrict : StrictMono (finiteIncreasingEigenvalues (hermitianOfCoordinates z))) :
    let x := finiteIncreasingEigenvalues (hermitianOfCoordinates z)
    realCoordinateLaplacian (hermitianSpectralFunction f) z =
      realCoordinateLaplacian f x + 2 * ∑ ij : UpperPair n,
        fderiv ℝ f x ((x ij.val.2 - x ij.val.1)⁻¹ • rootPairStep ij.val.1 ij.val.2) := by
  intro x
  obtain ⟨U, hU⟩ := exists_unitary_diagonalize_increasing (hermitianOfCoordinates z)
  have hDiag : unitaryHermitianCoordinates U (diagonalHermitianCoordinates x) = z := by
    apply hermitianOfCoordinates_injective
    rw [hermitianOfCoordinates_unitaryHermitianCoordinates]
    apply Subtype.ext
    change (U : Matrix (Fin n) (Fin n) ℂ) * (hermitianOfCoordinates (diagonalHermitianCoordinates x)).val *
      star (U : Matrix (Fin n) (Fin n) ℂ) = (hermitianOfCoordinates z).val
    rw [hermitianOfCoordinates_diagonal, ← hU]
  have hInv : hermitianSpectralFunction f ∘ unitaryHermitianCoordinates U = hermitianSpectralFunction f := by
    funext w; exact hermitianSpectralFunction_unitaryHermitianCoordinates U f w
  have hLap := realCoordinateLaplacian_comp_orthogonal (unitaryHermitianCoordinates U)
    (sum_mul_unitaryHermitianCoordinates U) hG (diagonalHermitianCoordinates x)
  rw [hDiag, hInv] at hLap
  rw [← hLap]
  exact realCoordinateLaplacian_hermitianSpectralFunction f hf hStrict

/-- Real trigonometric polynomial represented as a list of `(frequency, cosCoeff, sinCoeff)` triples. -/
abbrev TrigPoly := List (ℝ × ℝ × ℝ)

namespace TrigPoly

def eval (φ : TrigPoly) (x : ℝ) : ℝ :=
  (φ.map fun t => t.2.1 * Real.cos (t.1 * x) + t.2.2 * Real.sin (t.1 * x)).sum

def deriv1 (φ : TrigPoly) : TrigPoly :=
  φ.map fun t => (t.1, t.1 * t.2.2, -(t.1 * t.2.1))

def deriv2 (φ : TrigPoly) : TrigPoly := φ.deriv1.deriv1

def deriv3 (φ : TrigPoly) : TrigPoly := φ.deriv2.deriv1

def norm0 (φ : TrigPoly) : ℝ :=
  (φ.map fun t => |t.2.1| + |t.2.2|).sum

def divDiff (φ : TrigPoly) (u v : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, φ.deriv2.eval ((1 - θ) * u + θ * v)

theorem eval_nil (x : ℝ) : eval [] x = 0 := rfl

theorem eval_cons (t : ℝ × ℝ × ℝ) (φ : TrigPoly) (x : ℝ) :
    eval (t :: φ) x = (t.2.1 * Real.cos (t.1 * x) + t.2.2 * Real.sin (t.1 * x)) + eval φ x := rfl

theorem eval_append (φ ψ : TrigPoly) (x : ℝ) :
    eval (φ ++ ψ) x = eval φ x + eval ψ x := by
  simp [eval, List.map_append, List.sum_append]

theorem deriv1_append (φ ψ : TrigPoly) : deriv1 (φ ++ ψ) = deriv1 φ ++ deriv1 ψ := by
  simp [deriv1, List.map_append]

theorem norm0_nonneg (φ : TrigPoly) : 0 ≤ norm0 φ := by
  induction φ with
  | nil => simp [norm0]
  | cons t φ ih =>
    simp only [norm0, List.map_cons, List.sum_cons]
    exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) ih

theorem hasDerivAt_eval (φ : TrigPoly) (x : ℝ) : HasDerivAt (eval φ) (eval φ.deriv1 x) x := by
  induction φ with
  | nil => simpa [eval, deriv1] using! hasDerivAt_const x (0 : ℝ)
  | cons t φ ih =>
    simp only [eval_cons, deriv1, List.map_cons]
    have hLin : HasDerivAt (fun y : ℝ => t.1 * y) t.1 x := by
      simpa using (hasDerivAt_id x).const_mul t.1
    have hCos : HasDerivAt (fun y : ℝ => t.2.1 * Real.cos (t.1 * y)) (-(t.1 * t.2.1) * Real.sin (t.1 * x)) x := by
      rw [show -(t.1 * t.2.1) * Real.sin (t.1 * x) =
        t.2.1 * (-Real.sin (t.1 * x) * t.1) by ring]
      exact ((Real.hasDerivAt_cos (t.1 * x)).comp x hLin).const_mul t.2.1
    have hSin : HasDerivAt (fun y : ℝ => t.2.2 * Real.sin (t.1 * y)) (t.1 * t.2.2 * Real.cos (t.1 * x)) x := by
      rw [show t.1 * t.2.2 * Real.cos (t.1 * x) =
        t.2.2 * (Real.cos (t.1 * x) * t.1) by ring]
      exact ((Real.hasDerivAt_sin (t.1 * x)).comp x hLin).const_mul t.2.2
    have hValue :
        ((t.1 * t.2.2) * Real.cos (t.1 * x) + (-(t.1 * t.2.1)) * Real.sin (t.1 * x)) +
          eval (deriv1 φ) x =
        (-(t.1 * t.2.1) * Real.sin (t.1 * x) + t.1 * t.2.2 * Real.cos (t.1 * x)) +
          eval (deriv1 φ) x := by ring
    change HasDerivAt _
      (t.1 * t.2.2 * Real.cos (t.1 * x) + -(t.1 * t.2.1) * Real.sin (t.1 * x) +
        eval (deriv1 φ) x) x
    rw [hValue]
    exact (hCos.add hSin).add ih

theorem deriv_eval (φ : TrigPoly) : deriv (eval φ) = eval φ.deriv1 := by
  funext x; exact (hasDerivAt_eval φ x).deriv

theorem contDiff_eval (φ : TrigPoly) (m : WithTop ℕ∞) : ContDiff ℝ m (eval φ) := by
  induction φ with
  | nil => simpa [eval] using! (contDiff_const (c := (0 : ℝ)))
  | cons t φ ih =>
    have hEq : eval (t :: φ) = fun x =>
        (t.2.1 * Real.cos (t.1 * x) + t.2.2 * Real.sin (t.1 * x)) + eval φ x := rfl
    rw [hEq]
    refine ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).add ih

theorem abs_eval_le (φ : TrigPoly) (x : ℝ) : |eval φ x| ≤ norm0 φ := by
  induction φ with
  | nil => simp [eval, norm0]
  | cons t φ ih =>
    simp only [eval_cons, norm0, List.map_cons, List.sum_cons]
    calc |(t.2.1 * Real.cos (t.1 * x) + t.2.2 * Real.sin (t.1 * x)) + eval φ x|
        ≤ |t.2.1 * Real.cos (t.1 * x) + t.2.2 * Real.sin (t.1 * x)| + |eval φ x| := abs_add_le _ _
      _ ≤ (|t.2.1 * Real.cos (t.1 * x)| + |t.2.2 * Real.sin (t.1 * x)|) + |eval φ x| :=
          add_le_add_left (abs_add_le _ _) _
      _ ≤ (|t.2.1| + |t.2.2|) + norm0 φ := by
          refine add_le_add (add_le_add ?_ ?_) ih
          · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
          · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)

theorem divDiff_diag (φ : TrigPoly) (u : ℝ) : divDiff φ u u = φ.deriv2.eval u := by
  unfold divDiff
  have hEq : (fun θ : ℝ => φ.deriv2.eval ((1 - θ) * u + θ * u)) = fun _ => φ.deriv2.eval u := by
    funext θ; congr 1; ring
  rw [hEq, intervalIntegral.integral_const, sub_zero, one_smul]

theorem divDiff_eq_slope (φ : TrigPoly) {u v : ℝ} (huv : u ≠ v) :
    divDiff φ u v = (φ.deriv1.eval v - φ.deriv1.eval u) / (v - u) := by
  unfold divDiff
  let F (θ : ℝ) : ℝ := φ.deriv1.eval ((1 - θ) * u + θ * v)
  have hF (θ : ℝ) : HasDerivAt F ((v - u) * φ.deriv2.eval ((1 - θ) * u + θ * v)) θ := by
    have hLin : HasDerivAt (fun s : ℝ => (1 - s) * u + s * v) (v - u) θ := by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) * u) (-u) θ := by
        simpa only [id_eq, neg_one_mul] using! ((hasDerivAt_id θ).const_sub 1).mul_const u
      have h2 : HasDerivAt (fun s : ℝ => s * v) v θ := by
        simpa using (hasDerivAt_id θ).mul_const v
      rw [sub_eq_neg_add]
      exact h1.add h2
    simpa only [F, deriv2, Function.comp_def, mul_comm] using!
      (hasDerivAt_eval φ.deriv1 ((1 - θ) * u + θ * v)).comp θ hLin
  have hCont : Continuous (fun θ : ℝ => (v - u) * φ.deriv2.eval ((1 - θ) * u + θ * v)) :=
    continuous_const.mul ((contDiff_eval φ.deriv2 0).continuous.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hF θ) (hCont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hFTC
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hEnd : F 1 - F 0 = φ.deriv1.eval v - φ.deriv1.eval u := by dsimp only [F]; ring_nf
  rw [hEnd] at hFTC
  exact (eq_div_iff hvu).mpr (by rw [mul_comm]; exact hFTC)

theorem divDiff_symm (φ : TrigPoly) (u v : ℝ) : divDiff φ u v = divDiff φ v u := by
  by_cases h : u = v
  · subst h; rfl
  · rw [divDiff_eq_slope φ h, divDiff_eq_slope φ (Ne.symm h)]
    have h1 : u - v = -(v - u) := by ring
    have h2 : φ.deriv1.eval u - φ.deriv1.eval v = -(φ.deriv1.eval v - φ.deriv1.eval u) := by ring
    rw [h1, h2, neg_div_neg_eq]

theorem divDiff_append (φ ψ : TrigPoly) (u v : ℝ) :
    divDiff (φ ++ ψ) u v = divDiff φ u v + divDiff ψ u v := by
  unfold divDiff
  have hEq : (fun θ : ℝ => (φ ++ ψ).deriv2.eval ((1 - θ) * u + θ * v)) =
      fun θ => φ.deriv2.eval ((1 - θ) * u + θ * v) + ψ.deriv2.eval ((1 - θ) * u + θ * v) := by
    funext θ; simp [deriv2, deriv1_append, eval_append]
  rw [hEq]
  refine intervalIntegral.integral_add ?_ ?_
  · exact ((contDiff_eval φ.deriv2 0).continuous.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  · exact ((contDiff_eval ψ.deriv2 0).continuous.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1

theorem abs_divDiff_le (φ : TrigPoly) (u v : ℝ) : |divDiff φ u v| ≤ φ.deriv2.norm0 := by
  unfold divDiff
  calc |∫ θ in (0 : ℝ)..1, φ.deriv2.eval ((1 - θ) * u + θ * v)|
      = ‖∫ θ in (0 : ℝ)..1, φ.deriv2.eval ((1 - θ) * u + θ * v)‖ := (Real.norm_eq_abs _).symm
    _ ≤ φ.deriv2.norm0 * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
          rw [Real.norm_eq_abs]; exact abs_eval_le φ.deriv2 _
    _ = φ.deriv2.norm0 := by simp

theorem abs_eval_sub_le (φ : TrigPoly) (x y : ℝ) : |eval φ x - eval φ y| ≤ φ.deriv1.norm0 * |x - y| := by
  have h1 := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hasDerivAt_eval φ z).differentiableAt)
    (fun z _ => by rw [deriv_eval, Real.norm_eq_abs]; exact abs_eval_le φ.deriv1 z)
    convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h1

theorem abs_divDiff_sub_le (φ : TrigPoly) (u v u' v' : ℝ) :
    |divDiff φ u v - divDiff φ u' v'| ≤ (1 / 2 : ℝ) * φ.deriv3.norm0 * (|u - u'| + |v - v'|) := by
  unfold divDiff
  have hInt1 : IntervalIntegrable (fun θ : ℝ => φ.deriv2.eval ((1 - θ) * u + θ * v)) volume 0 1 :=
    ((contDiff_eval φ.deriv2 0).continuous.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable (fun θ : ℝ => φ.deriv2.eval ((1 - θ) * u' + θ * v')) volume 0 1 :=
    ((contDiff_eval φ.deriv2 0).continuous.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hInt1 hInt2]
  have hBound : ∀ θ ∈ Ioc (0 : ℝ) 1,
      ‖φ.deriv2.eval ((1 - θ) * u + θ * v) - φ.deriv2.eval ((1 - θ) * u' + θ * v')‖ ≤
        φ.deriv3.norm0 * ((1 - θ) * |u - u'| + θ * |v - v'|) := fun θ hθ => by
    rw [Real.norm_eq_abs]
    refine (abs_eval_sub_le φ.deriv2 _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm0_nonneg _)
    have hEq : ((1 - θ) * u + θ * v) - ((1 - θ) * u' + θ * v') = (1 - θ) * (u - u') + θ * (v - v') := by ring
    rw [hEq]
    calc |(1 - θ) * (u - u') + θ * (v - v')|
        ≤ |(1 - θ) * (u - u')| + |θ * (v - v')| := abs_add_le _ _
      _ = (1 - θ) * |u - u'| + θ * |v - v'| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1.le]
  have hIntB : IntervalIntegrable (fun θ : ℝ => φ.deriv3.norm0 * ((1 - θ) * |u - u'| + θ * |v - v'|)) volume 0 1 :=
    (continuous_const.mul (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hLe := intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ hBound) hIntB
  rw [Real.norm_eq_abs] at hLe
  refine hLe.trans_eq ?_
  have hIntA : IntervalIntegrable (fun θ : ℝ => (1 - θ) * |u - u'|) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hIntC : IntervalIntegrable (fun θ : ℝ => θ * |v - v'|) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hIntA hIntC,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have hI1 : (∫ θ in (0 : ℝ)..1, (1 - θ)) = 1 / 2 := by
    have hId : IntervalIntegrable (fun θ : ℝ => θ) volume 0 1 := continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1) hId,
      intervalIntegral.integral_const, integral_id]; norm_num
  have hI2 : (∫ θ in (0 : ℝ)..1, θ) = 1 / 2 := by rw [integral_id]; norm_num
  rw [hI1, hI2]; ring

end TrigPoly

section MatrixExpTrace

open scoped Matrix.Norms.Operator

/-- The real-linear map from `HermitianCoordinate n → ℝ` into `Matrix (Fin n) (Fin n) ℂ`. -/
private def hermitianMatrixCLM (n : ℕ) : (HermitianCoordinate n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (hermitianOfCoordinates z).val
      map_add' := hermitianOfCoordinates_add
      map_smul' := hermitianOfCoordinates_smul }

private theorem hermitianMatrixCLM_apply {n : ℕ} (z : HermitianCoordinate n → ℝ) :
    hermitianMatrixCLM n z = (hermitianOfCoordinates z).val := rfl

/-- Complex trace of `exp(i ω H(z))` on `HermitianCoordinate n → ℝ`. -/
def expTrace {n : ℕ} (ω : ℝ) (z : HermitianCoordinate n → ℝ) : ℂ :=
  (NormedSpace.exp (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val)).trace

/-- Real trace functional `z ↦ Tr(φ(scale • H(z)))` for a trigonometric polynomial `φ`. -/
def trigTrace {n : ℕ} (φ : TrigPoly) (scale : ℝ) (z : HermitianCoordinate n → ℝ) : ℝ :=
  (φ.map fun t => t.2.1 * (expTrace (t.1 * scale) z).re + t.2.2 * (expTrace (t.1 * scale) z).im).sum

/-- Spectral evaluation of `expTrace ω z` as `∑ j, exp(i ω λ_j)`. -/
theorem expTrace_eq_sum_eigenvalues {n : ℕ} (ω : ℝ) (z : HermitianCoordinate n → ℝ) :
    expTrace ω z =
      ∑ j : Fin n, Complex.exp (((ω * finiteIncreasingEigenvalues (hermitianOfCoordinates z) j : ℝ) : ℂ) * Complex.I) := by
  unfold expTrace
  obtain ⟨U, hU⟩ := exists_unitary_diagonalize_increasing (hermitianOfCoordinates z)
  let u : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ)
  let uUnit : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨u, star u, Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩
  let lam := finiteIncreasingEigenvalues (hermitianOfCoordinates z)
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j => (((ω * lam j : ℝ) : ℂ) * Complex.I)
  have hConj : (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val) =
      (uUnit : Matrix (Fin n) (Fin n) ℂ) * D * ((uUnit⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hU]
    change ((ω : ℂ) * Complex.I) • (u * Matrix.diagonal (fun j => (lam j : ℂ)) * star u) = u * D * star u
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Complex.ofReal_mul]; ring
    · simp [D, hij]
  rw [hConj, Matrix.exp_units_conj uUnit D, Matrix.trace_mul_cycle]
  have hInv : ((uUnit⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
      (uUnit : Matrix (Fin n) (Fin n) ℂ) = 1 := uUnit.inv_mul
  rw [hInv, Matrix.one_mul, Matrix.exp_diagonal, Matrix.trace_diagonal]
  apply Finset.sum_congr rfl; intro j _
  change (NormedSpace.exp (fun i => (((ω * lam i : ℝ) : ℂ) * Complex.I))) j = _
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

/-- Spectral evaluation of `trigTrace φ scale z` as `∑ j, φ(scale * λ_j)`. -/
theorem trigTrace_eq_sum_eigenvalues {n : ℕ} (φ : TrigPoly) (scale : ℝ) (z : HermitianCoordinate n → ℝ) :
    trigTrace φ scale z =
      ∑ j : Fin n, φ.eval (scale * finiteIncreasingEigenvalues (hermitianOfCoordinates z) j) := by
  induction φ with
  | nil => simp [trigTrace, TrigPoly.eval]
  | cons t φ ih =>
    unfold trigTrace at ih ⊢
    simp only [List.map_cons, List.sum_cons, TrigPoly.eval_cons, Finset.sum_add_distrib]
    rw [ih]; congr 1
    rw [expTrace_eq_sum_eigenvalues (t.1 * scale) z, Complex.re_sum, Complex.im_sum,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro j _; rw [Complex.exp_ofReal_mul_I_re, mul_assoc]
    · apply Finset.sum_congr rfl; intro j _; rw [Complex.exp_ofReal_mul_I_im, mul_assoc]

/-- 10-line FTC Duhamel identity for the matrix exponential. -/
theorem matrix_exp_sub_eq_duhamel {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp (A + B) - NormedSpace.exp A =
      ∫ u in (0 : ℝ)..1,
        NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • (A + B)) := by
  let g (u : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
    NormedSpace.exp ((1 - u) • A) * NormedSpace.exp (u • (A + B))
  have hg (u : ℝ) : HasDerivAt g
      (NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • (A + B))) u := by
    have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((1 - s) • A))
        (-(NormedSpace.exp ((1 - u) • A) * A)) u := by
      have hSub : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hComp := (hasDerivAt_exp_smul_const A (1 - u)).scomp u hSub
      simpa only [Function.comp_def, neg_one_smul] using! hComp
    have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (A + B)))
        ((A + B) * NormedSpace.exp (u • (A + B))) u :=
      hasDerivAt_exp_smul_const' (A + B) u
    have hValue :
        -(NormedSpace.exp ((1 - u) • A) * A) * NormedSpace.exp (u • (A + B)) +
          NormedSpace.exp ((1 - u) • A) * ((A + B) * NormedSpace.exp (u • (A + B))) =
        NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • (A + B)) := by
      simp only [neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [← hValue]
    exact h1.mul h2
  have hContExp : Continuous (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
    continuous_iff_continuousAt.mpr fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).continuousAt
  have hCont : Continuous (fun u : ℝ =>
      NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • (A + B))) :=
    ((hContExp.comp ((continuous_const.sub continuous_id).smul continuous_const)).mul continuous_const).mul
      (hContExp.comp (continuous_id.smul continuous_const))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg u) (hCont.intervalIntegrable 0 1)
  simpa [g] using! hFTC.symm

/-- Global `C²` smoothness of `expTrace ω` and `trigTrace φ scale`. -/
theorem contDiff_expTrace {n : ℕ} (ω : ℝ) : ContDiff ℝ 2 (expTrace (n := n) ω) := by
  have hExpCD : ContDiff ℝ 2 (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
    contDiff_iff_contDiffAt.mpr fun A => (NormedSpace.exp_analytic A).contDiffAt.of_le le_top
  let trCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.trace
        map_add' := Matrix.trace_add
        map_smul' := fun c A => by simp [Matrix.trace_smul] }
  let scaleCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => ((ω : ℂ) * Complex.I) • A
        map_add' := fun A B => smul_add _ A B
        map_smul' := fun c A => by dsimp only [RingHom.id_apply]; exact (smul_comm c ((ω : ℂ) * Complex.I) A).symm }
  exact trCLM.contDiff.comp (hExpCD.comp (scaleCLM.contDiff.comp (hermitianMatrixCLM n).contDiff))

theorem contDiff_trigTrace {n : ℕ} (φ : TrigPoly) (scale : ℝ) :
    ContDiff ℝ 2 (trigTrace (n := n) φ scale) := by
  induction φ with
  | nil => simpa [trigTrace] using! (contDiff_const (c := (0 : ℝ)))
  | cons t φ ih =>
    have hEq : trigTrace (n := n) (t :: φ) scale = fun z : HermitianCoordinate n → ℝ =>
        (t.2.1 * (expTrace (t.1 * scale) z).re + t.2.2 * (expTrace (t.1 * scale) z).im) +
          trigTrace φ scale z := rfl
    rw [hEq]
    have hCD := contDiff_expTrace (n := n) (t.1 * scale)
    exact ((contDiff_const.mul (Complex.reCLM.contDiff.comp hCD)).add
      (contDiff_const.mul (Complex.imCLM.contDiff.comp hCD))).add ih

/-- Hilbert–Schmidt squared norm `∑ i j, ‖M i j‖^2` on `Matrix (Fin n) (Fin n) ℂ`. -/
private def hsNormSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2

private theorem hsNormSq_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ hsNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem hsNormSq_eq_trace_conjTranspose_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    hsNormSq M = (Mᴴ * M).trace.re := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem hsNormSq_eq_trace_mul_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    hsNormSq M = (M * Mᴴ).trace.re := by
  rw [hsNormSq_eq_trace_conjTranspose_mul, Matrix.trace_mul_comm]

private theorem norm_trace_mul_le_hs {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(A * B).trace‖ ≤ Real.sqrt (hsNormSq A) * Real.sqrt (hsNormSq B) := by
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n × Fin n))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
  have h1 : ‖(A * B).trace‖ ≤ ∑ p : Fin n × Fin n, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    calc ‖∑ i : Fin n, ∑ j : Fin n, A i j * B j i‖
        ≤ ∑ i : Fin n, ‖∑ j : Fin n, A i j * B j i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j * B j i‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ * ‖B j i‖ := by simp_rw [norm_mul]
      _ = ∑ p : Fin n × Fin n, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ :=
          (Fintype.sum_prod_type (fun p : Fin n × Fin n => ‖A p.1 p.2‖ * ‖B p.2 p.1‖)).symm
  refine h1.trans (hCS.trans_eq ?_)
  congr 1
  · congr 1; unfold hsNormSq; exact Fintype.sum_prod_type _
  · congr 1; unfold hsNormSq
    rw [Fintype.sum_prod_type, Finset.sum_comm]

private theorem exp_i_hermitian_unitary {n : ℕ} (c : ℝ) (H : HermitianMatrix (Fin n)) :
    let U := NormedSpace.exp (((c : ℂ) * Complex.I) • H.val)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  intro U
  have hConj : Uᴴ = NormedSpace.exp (-(((c : ℂ) * Complex.I) • H.val)) := by
    dsimp only [U]
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, H.property.eq]
    congr 1; simp [StarMul.star_mul, neg_smul, mul_comm]
  have hComm1 : Commute (-(((c : ℂ) * Complex.I) • H.val)) (((c : ℂ) * Complex.I) • H.val) :=
    (Commute.refl _).neg_left
  have hComm2 : Commute (((c : ℂ) * Complex.I) • H.val) (-(((c : ℂ) * Complex.I) • H.val)) :=
    (Commute.refl _).neg_right
  constructor
  · rw [hConj, ← Matrix.exp_add_of_commute _ _ hComm1, neg_add_cancel, NormedSpace.exp_zero]
  · rw [hConj, ← Matrix.exp_add_of_commute _ _ hComm2, add_neg_cancel, NormedSpace.exp_zero]

private theorem hsNormSq_mul_unitary {n : ℕ} (M U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U * Uᴴ = 1) : hsNormSq (M * U) = hsNormSq M := by
  rw [hsNormSq_eq_trace_mul_conjTranspose, hsNormSq_eq_trace_mul_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.mul_assoc M, ← Matrix.mul_assoc U, hU, Matrix.one_mul]

private theorem hsNormSq_unitary_mul {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℂ)
    (hU : Uᴴ * U = 1) : hsNormSq (U * M) = hsNormSq M := by
  rw [hsNormSq_eq_trace_conjTranspose_mul, hsNormSq_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc Mᴴ, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

private theorem hsNormSq_hermitianOfCoordinates_le {n : ℕ} (v : HermitianCoordinate n → ℝ) :
    hsNormSq (hermitianOfCoordinates v).val ≤ (Fintype.card (HermitianCoordinate n) : ℝ) * ‖v‖ ^ 2 := by
  rw [hsNormSq_eq_trace_mul_conjTranspose, (hermitianOfCoordinates v).property.eq,
    ← sq, trace_sq_hermitianOfCoordinates v]
  calc ∑ c : HermitianCoordinate n, v c ^ 2
      ≤ ∑ _ : HermitianCoordinate n, ‖v‖ ^ 2 := Finset.sum_le_sum fun c _ => by
        have h1 : |v c| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v c
        nlinarith [abs_nonneg (v c), sq_abs (v c)]
    _ = (Fintype.card (HermitianCoordinate n) : ℝ) * ‖v‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact first directional derivative of `expTrace ω`: `D(expTrace ω)(z)(v) = Tr((i ω H(v)) exp(i ω H(z)))`. -/
theorem fderiv_expTrace_apply {n : ℕ} (ω : ℝ) (z v : HermitianCoordinate n → ℝ) :
    fderiv ℝ (expTrace ω) z v =
      ((((ω : ℂ) * Complex.I) • (hermitianOfCoordinates v).val) *
        NormedSpace.exp (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val)).trace := by
  let A : Matrix (Fin n) (Fin n) ℂ := ((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val
  let B : Matrix (Fin n) (Fin n) ℂ := ((ω : ℂ) * Complex.I) • (hermitianOfCoordinates v).val
  have hLine : HasDerivAt (fun s : ℝ => expTrace ω (z + s • v)) (B * NormedSpace.exp A).trace 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    let φ (s : ℝ) : ℂ :=
      ∫ u in (0 : ℝ)..1,
        (NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • (A + s • B))).trace
    have hEqSlope : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
        s⁻¹ • (expTrace ω (z + s • v) - expTrace ω z) = φ s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hAdd : ((ω : ℂ) * Complex.I) • (hermitianOfCoordinates (z + s • v)).val = A + s • B := by
        rw [hermitianOfCoordinates_add, hermitianOfCoordinates_smul, smul_add, smul_comm]
      have hSub : expTrace ω (z + s • v) - expTrace ω z =
          (NormedSpace.exp (A + s • B) - NormedSpace.exp A).trace := by
        unfold expTrace; rw [hAdd, Matrix.trace_sub]
      rw [hSub, matrix_exp_sub_eq_duhamel A (s • B)]
      let trL : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := Matrix.trace, map_add' := Matrix.trace_add,
            map_smul' := fun c M => by simp [Matrix.trace_smul] }
      have hContExp : Continuous (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
        continuous_iff_continuousAt.mpr fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).continuousAt
      letI : ENormedAddMonoid (Matrix (Fin n) (Fin n) ℂ) := NormedAddGroup.toENormedAddMonoid
      have hInt : IntervalIntegrable (fun u : ℝ =>
          NormedSpace.exp ((1 - u) • A) * (s • B) * NormedSpace.exp (u • (A + s • B))) volume 0 1 :=
        (((hContExp.comp ((continuous_const.sub continuous_id).smul continuous_const)).mul continuous_const).mul
          (hContExp.comp (continuous_id.smul continuous_const))).intervalIntegrable 0 1
      change s⁻¹ • trL _ = φ s
      erw [← trL.intervalIntegral_comp_comm hInt]
      change s⁻¹ • ∫ u in (0 : ℝ)..1,
        (NormedSpace.exp ((1 - u) • A) * (s • B) * NormedSpace.exp (u • (A + s • B))).trace = φ s
      dsimp only [φ]
      have hPull : (fun u : ℝ =>
          (NormedSpace.exp ((1 - u) • A) * (s • B) * NormedSpace.exp (u • (A + s • B))).trace) =
          fun u => s • (NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • (A + s • B))).trace := by
        funext u; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
      rw [hPull, intervalIntegral.integral_smul, inv_smul_smul₀ hs]
    have hContPhi : Continuous φ := by
      let F (s u : ℝ) : ℂ :=
        (NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • (A + s • B))).trace
      have hContExp : Continuous (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
        continuous_iff_continuousAt.mpr fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).continuousAt
      have hTrC : Continuous (Matrix.trace : Matrix (Fin n) (Fin n) ℂ → ℂ) :=
        continuous_finsetSum _ fun i _ => continuous_apply_apply i i
      have hFCont : Continuous (Function.uncurry F) :=
        hTrC.comp (((hContExp.comp ((continuous_const.sub continuous_snd).smul continuous_const)).mul
          continuous_const).mul (hContExp.comp (continuous_snd.smul
          (continuous_const.add (continuous_fst.smul continuous_const)))))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFCont 0 1
    have hPhi0 : φ 0 = (B * NormedSpace.exp A).trace := by
      dsimp only [φ]
      have hConst : (fun u : ℝ =>
          (NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • (A + (0 : ℝ) • B))).trace) =
          fun _ => (B * NormedSpace.exp A).trace := by
        funext u
        rw [zero_smul, add_zero, Matrix.trace_mul_cycle,
          ← Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_left _ |>.smul_right _),
          ← add_smul, add_sub_cancel, one_smul, Matrix.trace_mul_comm]
      rw [hConst, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [← hPhi0]
    exact (hContPhi.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hEqSlope.mono fun s hs => by simpa only [zero_add, zero_smul, add_zero] using hs.symm)
  have hChain : HasDerivAt (fun s : ℝ => expTrace ω (z + s • v)) (fderiv ℝ (expTrace ω) z v) 0 := by
    have hLin : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hFD := ((contDiff_expTrace ω).differentiable (by norm_num) z).hasFDerivAt
    have hZ0 : z + (0 : ℝ) • v = z := by simp
    rw [← hZ0] at hFD
    simpa only [Function.comp_def, zero_smul, add_zero] using! hFD.comp_hasDerivAt 0 hLin
  exact hChain.unique hLine

/-- Exact second directional derivative of `expTrace ω` via Duhamel integral. -/
theorem fderiv_fderiv_expTrace_apply {n : ℕ} (ω : ℝ) (z w v : HermitianCoordinate n → ℝ) :
    fderiv ℝ (fderiv ℝ (expTrace ω)) z w v =
      ∫ u in (0 : ℝ)..1,
        ((((ω : ℂ) * Complex.I) • (hermitianOfCoordinates v).val) *
          NormedSpace.exp ((1 - u) • (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val)) *
          (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates w).val) *
          NormedSpace.exp (u • (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val))).trace := by
  let A : Matrix (Fin n) (Fin n) ℂ := ((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val
  let B : Matrix (Fin n) (Fin n) ℂ := ((ω : ℂ) * Complex.I) • (hermitianOfCoordinates v).val
  let C : Matrix (Fin n) (Fin n) ℂ := ((ω : ℂ) * Complex.I) • (hermitianOfCoordinates w).val
  have hLine : HasDerivAt (fun s : ℝ => fderiv ℝ (expTrace ω) (z + s • w) v)
      (∫ u in (0 : ℝ)..1, (B * NormedSpace.exp ((1 - u) • A) * C * NormedSpace.exp (u • A)).trace) 0 := by
    simp_rw [fderiv_expTrace_apply]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    let φ (s : ℝ) : ℂ :=
      ∫ u in (0 : ℝ)..1,
        (B * NormedSpace.exp ((1 - u) • A) * C * NormedSpace.exp (u • (A + s • C))).trace
    have hEqSlope : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
        s⁻¹ • ((B * NormedSpace.exp (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates (z + s • w)).val)).trace -
          (B * NormedSpace.exp A).trace) = φ s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hAdd : ((ω : ℂ) * Complex.I) • (hermitianOfCoordinates (z + s • w)).val = A + s • C := by
        rw [hermitianOfCoordinates_add, hermitianOfCoordinates_smul, smul_add, smul_comm]
      rw [hAdd, ← Matrix.trace_sub, ← Matrix.mul_sub, matrix_exp_sub_eq_duhamel A (s • C)]
      let bmTr : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M => (B * M).trace
            map_add' := fun M₁ M₂ => by rw [Matrix.mul_add, Matrix.trace_add]
            map_smul' := fun c M => by simp [Matrix.trace_smul] }
      have hContExp : Continuous (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
        continuous_iff_continuousAt.mpr fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).continuousAt
      letI : ENormedAddMonoid (Matrix (Fin n) (Fin n) ℂ) := NormedAddGroup.toENormedAddMonoid
      have hInt : IntervalIntegrable (fun u : ℝ =>
          NormedSpace.exp ((1 - u) • A) * (s • C) * NormedSpace.exp (u • (A + s • C))) volume 0 1 :=
        (((hContExp.comp ((continuous_const.sub continuous_id).smul continuous_const)).mul continuous_const).mul
          (hContExp.comp (continuous_id.smul continuous_const))).intervalIntegrable 0 1
      change s⁻¹ • bmTr _ = φ s
      erw [← bmTr.intervalIntegral_comp_comm hInt]
      change s⁻¹ • ∫ u in (0 : ℝ)..1,
        (B * (NormedSpace.exp ((1 - u) • A) * (s • C) * NormedSpace.exp (u • (A + s • C)))).trace = φ s
      dsimp only [φ]
      have hPull : (fun u : ℝ =>
          (B * (NormedSpace.exp ((1 - u) • A) * (s • C) * NormedSpace.exp (u • (A + s • C)))).trace) =
          fun u => s • (B * NormedSpace.exp ((1 - u) • A) * C * NormedSpace.exp (u • (A + s • C))).trace := by
        funext u
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc]
      rw [hPull, intervalIntegral.integral_smul, inv_smul_smul₀ hs]
    have hContPhi : Continuous φ := by
      let F (s u : ℝ) : ℂ :=
        (B * NormedSpace.exp ((1 - u) • A) * C * NormedSpace.exp (u • (A + s • C))).trace
      have hContExp : Continuous (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
        continuous_iff_continuousAt.mpr fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).continuousAt
      have hTrC : Continuous (Matrix.trace : Matrix (Fin n) (Fin n) ℂ → ℂ) :=
        continuous_finsetSum _ fun i _ => continuous_apply_apply i i
      have hFCont : Continuous (Function.uncurry F) :=
        hTrC.comp ((((continuous_const.mul (hContExp.comp ((continuous_const.sub continuous_snd).smul
          continuous_const))).mul continuous_const)).mul (hContExp.comp (continuous_snd.smul
          (continuous_const.add (continuous_fst.smul continuous_const)))))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFCont 0 1
    have hPhi0 : φ 0 = ∫ u in (0 : ℝ)..1,
        (B * NormedSpace.exp ((1 - u) • A) * C * NormedSpace.exp (u • A)).trace := by
      simp [φ]
    rw [← hPhi0]
    exact (hContPhi.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hEqSlope.mono fun s hs => by simpa only [zero_add, zero_smul, add_zero] using hs.symm)
  have hChain : HasDerivAt (fun s : ℝ => fderiv ℝ (expTrace ω) (z + s • w) v)
      (fderiv ℝ (fderiv ℝ (expTrace ω)) z w v) 0 := by
    have hLin : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    have hCD1 : ContDiff ℝ 1 (fderiv ℝ (expTrace (n := n) ω)) :=
      ContDiff.fderiv_right (m := 1) (contDiff_expTrace ω) (by norm_num)
    have hF2 : HasFDerivAt (fun y => fderiv ℝ (expTrace ω) y v)
        ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ (expTrace ω)) z)) z :=
      (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z ((hCD1.differentiable one_ne_zero z).hasFDerivAt)
    have hZ0 : z + (0 : ℝ) • w = z := by simp
    rw [← hZ0] at hF2
    simpa only [Function.comp_def, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using! hF2.comp_hasDerivAt 0 hLin
  exact hChain.unique hLine

/-- Global `0, 1, 2`-th derivative bounds for `expTrace ω` (completely independent of `z`). -/
theorem norm_expTrace_bounds {n : ℕ} (ω : ℝ) :
    let K : ℝ := Real.sqrt (Fintype.card (HermitianCoordinate n) : ℝ)
    ∀ z : HermitianCoordinate n → ℝ,
      ‖expTrace ω z‖ ≤ (n : ℝ) ∧
      ‖fderiv ℝ (expTrace ω) z‖ ≤ |ω| * Real.sqrt (n : ℝ) * K ∧
      ‖fderiv ℝ (fderiv ℝ (expTrace ω)) z‖ ≤ ω ^ 2 * K ^ 2 := by
  intro K z
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hHS_unit (c : ℝ) :
      hsNormSq (NormedSpace.exp (((c : ℂ) * Complex.I) • (hermitianOfCoordinates z).val)) = (n : ℝ) := by
    rw [hsNormSq_eq_trace_conjTranspose_mul, (exp_i_hermitian_unitary c (hermitianOfCoordinates z)).1,
      Matrix.trace_one, Fintype.card_fin]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [expTrace_eq_sum_eigenvalues]
    calc ‖∑ j : Fin n, Complex.exp (((ω * finiteIncreasingEigenvalues (hermitianOfCoordinates z) j : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑ j : Fin n, ‖Complex.exp (((ω * finiteIncreasingEigenvalues (hermitianOfCoordinates z) j : ℝ) : ℂ) * Complex.I)‖ :=
          norm_sum_le _ _
      _ = ∑ _ : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => Complex.norm_exp_ofReal_mul_I _
      _ = (n : ℝ) := by simp
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_expTrace_apply]
    have hU := hHS_unit ω
    have hHS_B : hsNormSq (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates v).val) ≤
        ω ^ 2 * (Fintype.card (HermitianCoordinate n) : ℝ) * ‖v‖ ^ 2 := by
      have hPull : hsNormSq (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates v).val) =
          ω ^ 2 * hsNormSq (hermitianOfCoordinates v).val := by
        unfold hsNormSq; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_I, mul_one, mul_pow, sq_abs]
      rw [hPull, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsNormSq_hermitianOfCoordinates_le v) (sq_nonneg ω)
    have hSqB : Real.sqrt (hsNormSq (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates v).val)) ≤
        |ω| * K * ‖v‖ := by
      have h1 := Real.sqrt_le_sqrt hHS_B
      rw [Real.sqrt_mul (mul_nonneg (sq_nonneg ω) (Nat.cast_nonneg _)),
        Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg v)] at h1
      simpa only [K, mul_assoc] using h1
    calc ‖((((ω : ℂ) * Complex.I) • (hermitianOfCoordinates v).val) *
            NormedSpace.exp (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val)).trace‖
        ≤ Real.sqrt (hsNormSq (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates v).val)) *
            Real.sqrt (hsNormSq (NormedSpace.exp (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val))) :=
          norm_trace_mul_le_hs _ _
      _ ≤ (|ω| * K * ‖v‖) * Real.sqrt (n : ℝ) := by
          rw [hU]; exact mul_le_mul_of_nonneg_right hSqB (Real.sqrt_nonneg _)
      _ = |ω| * Real.sqrt (n : ℝ) * K * ‖v‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_fderiv_expTrace_apply]
    have hPoint (u : ℝ) :
        ‖((((ω : ℂ) * Complex.I) • (hermitianOfCoordinates v).val) *
          NormedSpace.exp ((1 - u) • (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val)) *
          (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates w).val) *
          NormedSpace.exp (u • (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val))).trace‖ ≤
          ω ^ 2 * K ^ 2 * ‖w‖ * ‖v‖ := by
      let B := ((ω : ℂ) * Complex.I) • (hermitianOfCoordinates v).val
      let C := ((ω : ℂ) * Complex.I) • (hermitianOfCoordinates w).val
      let U1 := NormedSpace.exp ((1 - u) • (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val))
      let U2 := NormedSpace.exp (u • (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val))
      have hU1 : U1 * U1ᴴ = 1 := by
        have hEq : (1 - u) • (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val) =
            ((((1 - u) * ω : ℝ) : ℂ) * Complex.I) • (hermitianOfCoordinates z).val := by
          rw [← Complex.coe_smul (1 - u : ℝ), smul_smul]; congr 1; push_cast; ring
        dsimp only [U1]; rw [hEq]
        exact (exp_i_hermitian_unitary ((1 - u) * ω) (hermitianOfCoordinates z)).2
      have hU2 : U2 * U2ᴴ = 1 := by
        have hEq : u • (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates z).val) =
            (((u * ω : ℝ) : ℂ) * Complex.I) • (hermitianOfCoordinates z).val := by
          rw [← Complex.coe_smul u, smul_smul]; congr 1; push_cast; ring
        dsimp only [U2]; rw [hEq]
        exact (exp_i_hermitian_unitary (u * ω) (hermitianOfCoordinates z)).2
      have hHS (x : HermitianCoordinate n → ℝ) :
          Real.sqrt (hsNormSq (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates x).val)) ≤ |ω| * K * ‖x‖ := by
        have hPull : hsNormSq (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates x).val) =
            ω ^ 2 * hsNormSq (hermitianOfCoordinates x).val := by
          unfold hsNormSq; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one, mul_pow, sq_abs]
        have h1 : hsNormSq (((ω : ℂ) * Complex.I) • (hermitianOfCoordinates x).val) ≤
            ω ^ 2 * (Fintype.card (HermitianCoordinate n) : ℝ) * ‖x‖ ^ 2 := by
          rw [hPull, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hsNormSq_hermitianOfCoordinates_le x) (sq_nonneg ω)
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (mul_nonneg (sq_nonneg ω) (Nat.cast_nonneg _)),
          Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] at h2
        simpa only [K, mul_assoc] using h2
      have hAssoc : (B * U1 * C * U2).trace = ((B * U1) * (C * U2)).trace := by
        rw [Matrix.mul_assoc (B * U1)]
      change ‖(B * U1 * C * U2).trace‖ ≤ _
      rw [hAssoc]
      have hStep : ‖((B * U1) * (C * U2)).trace‖ ≤ Real.sqrt (hsNormSq B) * Real.sqrt (hsNormSq C) := by
        have h1 := norm_trace_mul_le_hs (B * U1) (C * U2)
        rwa [hsNormSq_mul_unitary B U1 hU1, hsNormSq_mul_unitary C U2 hU2] at h1
      calc ‖((B * U1) * (C * U2)).trace‖
          ≤ Real.sqrt (hsNormSq B) * Real.sqrt (hsNormSq C) := hStep
        _ ≤ (|ω| * K * ‖v‖) * (|ω| * K * ‖w‖) :=
            mul_le_mul (hHS v) (hHS w) (Real.sqrt_nonneg _) (by positivity)
        _ = (|ω| * |ω|) * K ^ 2 * ‖w‖ * ‖v‖ := by ring
        _ = ω ^ 2 * K ^ 2 * ‖w‖ * ‖v‖ := by rw [← sq, sq_abs]
    calc ‖∫ u in (0 : ℝ)..1, _‖
        ≤ (ω ^ 2 * K ^ 2 * ‖w‖ * ‖v‖) * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hPoint u
      _ = ω ^ 2 * K ^ 2 * ‖w‖ * ‖v‖ := by simp

private theorem fderiv_add_of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (z : E) :
    fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z :=
  ((hf.differentiable one_ne_zero z).hasFDerivAt.add (hg.differentiable one_ne_zero z).hasFDerivAt).fderiv

private theorem exists_C2_bounds_trigTrace {n : ℕ} (s : ℝ) (ψ : TrigPoly) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ z, |trigTrace (n := n) ψ s z| ≤ M) ∧
      (∀ z, ‖fderiv ℝ (trigTrace (n := n) ψ s) z‖ ≤ M) ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ (trigTrace (n := n) ψ s)) z‖ ≤ M) := by
  induction ψ with
  | nil =>
    refine ⟨0, le_rfl, fun _ => by simp [trigTrace], fun z => ?_, fun z => ?_⟩
    · have h0 : trigTrace (n := n) [] s = fun _ => 0 := rfl
      rw [h0, fderiv_const_apply, norm_zero]
    · have h0 : fderiv ℝ (trigTrace (n := n) [] s) = fun _ => 0 := by
        funext w; exact fderiv_const_apply 0
      rw [h0, fderiv_const_apply]
      exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun _ => by simp
  | cons t ψ ih =>
    obtain ⟨Mψ, hMψ0, hψ0, hψ1, hψ2⟩ := ih
    let ω := t.1 * s
    let K := Real.sqrt (Fintype.card (HermitianCoordinate n) : ℝ)
    let B₀ := max (n : ℝ) (max (|ω| * Real.sqrt (n : ℝ) * K) (ω ^ 2 * K ^ 2))
    have hB0 : 0 ≤ B₀ := (Nat.cast_nonneg n).trans (le_max_left _ _)
    let g (z : HermitianCoordinate n → ℝ) : ℝ :=
      t.2.1 * (expTrace ω z).re + t.2.2 * (expTrace ω z).im
    let L : ℂ →L[ℝ] ℝ := t.2.1 • Complex.reCLM + t.2.2 • Complex.imCLM
    have hgEq : g = fun z => L (expTrace ω z) := by
      funext z; simp [g, L]
    have hLg : ‖L‖ ≤ |t.2.1| + |t.2.2| := by
      calc ‖L‖ ≤ ‖t.2.1 • Complex.reCLM‖ + ‖t.2.2 • Complex.imCLM‖ := norm_add_le _ _
        _ = |t.2.1| * ‖Complex.reCLM‖ + |t.2.2| * ‖Complex.imCLM‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |t.2.1| * 1 + |t.2.2| * 1 := by
            gcongr
            · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
                simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
            · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
                simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
        _ = |t.2.1| + |t.2.2| := by ring
    have hCD_e := contDiff_expTrace (n := n) ω
    have hCD_e1 : ContDiff ℝ 1 (fderiv ℝ (expTrace (n := n) ω)) :=
      ContDiff.fderiv_right (m := 1) hCD_e (by norm_num)
    have hgCD : ContDiff ℝ 2 g := by rw [hgEq]; exact L.contDiff.comp hCD_e
    have hgCD1 : ContDiff ℝ 1 (fderiv ℝ g) := ContDiff.fderiv_right (m := 1) hgCD (by norm_num)
    have hPsiCD : ContDiff ℝ 2 (trigTrace (n := n) ψ s) := contDiff_trigTrace ψ s
    have hPsiCD1 : ContDiff ℝ 1 (fderiv ℝ (trigTrace (n := n) ψ s)) :=
      ContDiff.fderiv_right (m := 1) hPsiCD (by norm_num)
    have hD1g (z : HermitianCoordinate n → ℝ) : fderiv ℝ g z = L.comp (fderiv ℝ (expTrace ω) z) := by
      rw [hgEq]
      exact (L.hasFDerivAt.comp z ((hCD_e.differentiable (by norm_num) z).hasFDerivAt)).fderiv
    have hD2g (z : HermitianCoordinate n → ℝ) :
        fderiv ℝ (fderiv ℝ g) z =
          (ContinuousLinearMap.compL ℝ (HermitianCoordinate n → ℝ) ℂ ℝ L).comp
            (fderiv ℝ (fderiv ℝ (expTrace ω)) z) := by
      have hEq : fderiv ℝ g = fun w =>
          (ContinuousLinearMap.compL ℝ (HermitianCoordinate n → ℝ) ℂ ℝ L) (fderiv ℝ (expTrace ω) w) := by
        funext w; exact hD1g w
      rw [hEq]
      exact ((ContinuousLinearMap.compL ℝ (HermitianCoordinate n → ℝ) ℂ ℝ L).hasFDerivAt.comp z
        ((hCD_e1.differentiable one_ne_zero z).hasFDerivAt)).fderiv
    have hCompNorm : ‖ContinuousLinearMap.compL ℝ (HermitianCoordinate n → ℝ) ℂ ℝ L‖ ≤ ‖L‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun T =>
        ContinuousLinearMap.opNorm_comp_le L T
    have hEqSum : trigTrace (n := n) (t :: ψ) s = fun z => g z + trigTrace ψ s z := rfl
    have hF1 : fderiv ℝ (trigTrace (n := n) (t :: ψ) s) = fun w => fderiv ℝ g w + fderiv ℝ (trigTrace ψ s) w := by
      funext w; rw [hEqSum]
      exact ((hgCD.differentiable (by norm_num) w).hasFDerivAt.add
        (hPsiCD.differentiable (by norm_num) w).hasFDerivAt).fderiv
    refine ⟨(|t.2.1| + |t.2.2|) * B₀ + Mψ, by positivity, fun z => ?_, fun z => ?_, fun z => ?_⟩
    · obtain ⟨he0, _, _⟩ := norm_expTrace_bounds (n := n) ω z
      rw [hEqSum]
      calc |g z + trigTrace ψ s z|
          ≤ |g z| + |trigTrace ψ s z| := abs_add_le _ _
        _ ≤ ‖L‖ * ‖expTrace ω z‖ + Mψ := add_le_add (by rw [hgEq, ← Real.norm_eq_abs]; exact L.le_opNorm _) (hψ0 z)
        _ ≤ (|t.2.1| + |t.2.2|) * B₀ + Mψ := by
            gcongr; exact he0.trans (le_max_left _ _)
    · obtain ⟨_, he1, _⟩ := norm_expTrace_bounds (n := n) ω z
      rw [congrFun hF1 z]
      calc ‖fderiv ℝ g z + fderiv ℝ (trigTrace ψ s) z‖
          ≤ ‖fderiv ℝ g z‖ + ‖fderiv ℝ (trigTrace ψ s) z‖ := norm_add_le _ _
        _ ≤ ‖L‖ * ‖fderiv ℝ (expTrace ω) z‖ + Mψ :=
            add_le_add (by rw [hD1g]; exact ContinuousLinearMap.opNorm_comp_le _ _) (hψ1 z)
        _ ≤ (|t.2.1| + |t.2.2|) * B₀ + Mψ := by
            gcongr; exact he1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · obtain ⟨_, _, he2⟩ := norm_expTrace_bounds (n := n) ω z
      have hFD2add : fderiv ℝ (fderiv ℝ (trigTrace (n := n) (t :: ψ) s)) z =
          fderiv ℝ (fderiv ℝ g) z + fderiv ℝ (fderiv ℝ (trigTrace ψ s)) z := by
        rw [hF1]
        exact fderiv_add_of_contDiff hgCD1 hPsiCD1 z
      rw [hFD2add]
      set A2 := fderiv ℝ (fderiv ℝ g) z
      set B2 := fderiv ℝ (fderiv ℝ (trigTrace ψ s)) z
      calc ‖A2 + B2‖
          ≤ ‖A2‖ + ‖B2‖ := norm_add_le A2 B2
        _ ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ (expTrace ω)) z‖ + Mψ :=
            add_le_add (by
              dsimp only [A2]; rw [hD2g]
              exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right hCompNorm (norm_nonneg _))) (hψ2 z)
        _ ≤ (|t.2.1| + |t.2.2|) * B₀ + Mψ := by
            gcongr; exact he2.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Global `C²` uniform bounds for `z ↦ Real.exp (k * (trigTrace φ (1 / √k) z - c))`. -/
theorem exists_C2_bounds_exp_trigTrace {n : ℕ} (φ : TrigPoly) (k : ℕ) (c : ℝ) :
    let G (z : HermitianCoordinate n → ℝ) : ℝ :=
      Real.exp ((k : ℝ) * (trigTrace φ (1 / Real.sqrt (k : ℝ)) z - c))
    ContDiff ℝ 2 G ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ z, |G z| ≤ C) ∧
      (∀ z, ‖fderiv ℝ G z‖ ≤ C) ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ C) := by
  intro G
  let s : ℝ := 1 / Real.sqrt (k : ℝ)
  let F (z : HermitianCoordinate n → ℝ) : ℝ := (k : ℝ) * (trigTrace φ s z - c)
  have hTrigCD : ContDiff ℝ 2 (trigTrace (n := n) φ s) := contDiff_trigTrace φ s
  have hTrigCD1 : ContDiff ℝ 1 (fderiv ℝ (trigTrace (n := n) φ s)) :=
    ContDiff.fderiv_right (m := 1) hTrigCD (by norm_num)
  have hFCD : ContDiff ℝ 2 F := contDiff_const.mul (hTrigCD.sub contDiff_const)
  have hFCD1 : ContDiff ℝ 1 (fderiv ℝ F) := ContDiff.fderiv_right (m := 1) hFCD (by norm_num)
  have hGCD : ContDiff ℝ 2 G := Real.contDiff_exp.comp hFCD
  obtain ⟨M, hM0, hT0, hT1, hT2⟩ := exists_C2_bounds_trigTrace (n := n) s φ
  have hF0 (z : HermitianCoordinate n → ℝ) : |F z| ≤ (k : ℝ) * (M + |c|) := by
    dsimp only [F]; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hT0 z) le_rfl)) (Nat.cast_nonneg k)
  have hF1_eq (z : HermitianCoordinate n → ℝ) : fderiv ℝ F z = (k : ℝ) • fderiv ℝ (trigTrace φ s) z := by
    have h1 : HasFDerivAt (fun w => trigTrace φ s w - c) (fderiv ℝ (trigTrace φ s) z) z :=
      ((hTrigCD.differentiable (by norm_num) z).hasFDerivAt).sub_const c
    exact (h1.const_smul (k : ℝ)).fderiv
  have hF1 (z : HermitianCoordinate n → ℝ) : ‖fderiv ℝ F z‖ ≤ (k : ℝ) * M := by
    rw [hF1_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
    exact mul_le_mul_of_nonneg_left (hT1 z) (Nat.cast_nonneg k)
  have hF2 (z : HermitianCoordinate n → ℝ) : ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ (k : ℝ) * M := by
    have hEq : fderiv ℝ F = fun w => (k : ℝ) • fderiv ℝ (trigTrace φ s) w := funext hF1_eq
    have hFD2 : fderiv ℝ (fderiv ℝ F) z = (k : ℝ) • fderiv ℝ (fderiv ℝ (trigTrace φ s)) z := by
      rw [hEq]
      exact (((hTrigCD1.differentiable one_ne_zero z).hasFDerivAt).const_smul (k : ℝ)).fderiv
    rw [hFD2]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
    calc (k : ℝ) * ‖fderiv ℝ (fderiv ℝ (trigTrace φ s)) z v‖
        ≤ (k : ℝ) * (‖fderiv ℝ (fderiv ℝ (trigTrace φ s)) z‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (Nat.cast_nonneg k)
      _ ≤ (k : ℝ) * (M * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hT2 z) (norm_nonneg v)) (Nat.cast_nonneg k)
      _ = (k : ℝ) * M * ‖v‖ := by ring
  let E := Real.exp ((k : ℝ) * (M + |c|))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hG0 (z : HermitianCoordinate n → ℝ) : |G z| ≤ E := by
    dsimp only [G, E]; rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hF0 z))
  have hD1G (z : HermitianCoordinate n → ℝ) : fderiv ℝ G z = G z • fderiv ℝ F z := by
    have hExp : HasDerivAt Real.exp (Real.exp (F z)) (F z) := Real.hasDerivAt_exp (F z)
    have hFD := (hFCD.differentiable (by norm_num) z).hasFDerivAt
    exact (hExp.comp_hasFDerivAt z hFD).fderiv
  have hG1 (z : HermitianCoordinate n → ℝ) : ‖fderiv ℝ G z‖ ≤ E * ((k : ℝ) * M) := by
    rw [hD1G, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hG0 z) (hF1 z) (norm_nonneg _) hE0
  have hG2 (z : HermitianCoordinate n → ℝ) : ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ E * ((k : ℝ) * M + ((k : ℝ) * M) ^ 2) := by
    have hEq : fderiv ℝ G = G • fderiv ℝ F := funext hD1G
    rw [hEq]
    have hProd := HasFDerivAt.smul ((hGCD.differentiable (by norm_num) z).hasFDerivAt)
      ((hFCD1.differentiable one_ne_zero z).hasFDerivAt)
    rw [hProd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    calc ‖G z • fderiv ℝ (fderiv ℝ F) z w + (fderiv ℝ G z w) • fderiv ℝ F z‖
        ≤ ‖G z • fderiv ℝ (fderiv ℝ F) z w‖ + ‖(fderiv ℝ G z w) • fderiv ℝ F z‖ := norm_add_le _ _
      _ ≤ E * ((k : ℝ) * M * ‖w‖) + (E * ((k : ℝ) * M) * ‖w‖) * ((k : ℝ) * M) := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hG0 z)
              ((ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right (hF2 z) (norm_nonneg w)))
              (norm_nonneg _) hE0
          · rw [norm_smul]
            exact mul_le_mul
              ((ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right (hG1 z) (norm_nonneg w)))
              (hF1 z) (norm_nonneg _) (by positivity)
      _ = E * ((k : ℝ) * M + ((k : ℝ) * M) ^ 2) * ‖w‖ := by ring
  let C : ℝ := max E (max (E * ((k : ℝ) * M)) (E * ((k : ℝ) * M + ((k : ℝ) * M) ^ 2)))
  exact ⟨hGCD, C, hE0.trans (le_max_left _ _),
    fun z => (hG0 z).trans (le_max_left _ _),
    fun z => (hG1 z).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun z => (hG2 z).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end MatrixExpTrace

/-! ### Part 4: Exact 1-step upper AND lower exponential bounds (`dysonMotion_oneStep_exp_bounds`) -/

/-- Exact discrete Dyson generator functional `Ψ_φ(x) = (1/(2k²)) ∑_{i,j} D_φ(x_i/√k, x_j/√k) + (1/(2k)) ∑_i φ'(x_i/√k)²`. -/
def dysonPsi {n : ℕ} (φ : TrigPoly) (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / (2 * (k : ℝ) ^ 2)) *
    (∑ i : Fin n, ∑ j : Fin n, φ.divDiff (x i / Real.sqrt (k : ℝ)) (x j / Real.sqrt (k : ℝ))) +
  (1 / (2 * (k : ℝ))) *
    (∑ i : Fin n, (φ.deriv1.eval (x i / Real.sqrt (k : ℝ))) ^ 2)

private theorem continuous_scaled_coordinate {n : ℕ} (i : Fin n) (c : ℝ) :
    Continuous (fun x : Fin n → ℝ => x i / c) :=
  (show Continuous (fun x : Fin n → ℝ => x i) from continuous_apply i).div_const c

private theorem continuous_dysonPsi {n : ℕ} (φ : TrigPoly) (k : ℕ) :
    Continuous (dysonPsi (n := n) φ k) := by
  have hEval (i : Fin n) := continuous_scaled_coordinate i (Real.sqrt (k : ℝ))
  have hSecond (i j : Fin n) : Continuous (fun x : Fin n → ℝ =>
      φ.divDiff (x i / Real.sqrt (k : ℝ)) (x j / Real.sqrt (k : ℝ))) := by
    unfold TrigPoly.divDiff
    have hFst : Continuous (Prod.fst : (Fin n → ℝ) × ℝ → (Fin n → ℝ)) := continuous_fst
    have hSnd : Continuous (Prod.snd : (Fin n → ℝ) × ℝ → ℝ) := continuous_snd
    have hOneMinus : Continuous (fun p : (Fin n → ℝ) × ℝ => 1 - p.2) :=
      (continuous_const : Continuous (fun _ : (Fin n → ℝ) × ℝ => (1 : ℝ))).sub hSnd
    have hF : Continuous (fun p : (Fin n → ℝ) × ℝ =>
        φ.deriv2.eval ((1 - p.2) * (p.1 i / Real.sqrt (k : ℝ)) + p.2 * (p.1 j / Real.sqrt (k : ℝ)))) :=
      (TrigPoly.contDiff_eval φ.deriv2 0).continuous.comp
        ((hOneMinus.mul ((hEval i).comp hFst)).add (hSnd.mul ((hEval j).comp hFst)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  have hFirst (i : Fin n) : Continuous (fun x : Fin n → ℝ =>
      (φ.deriv1.eval (x i / Real.sqrt (k : ℝ))) ^ 2) :=
    ((TrigPoly.contDiff_eval φ.deriv1 0).continuous.comp (hEval i)).pow 2
  exact ((continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ => hSecond i j).const_mul (1 / (2 * (k : ℝ) ^ 2))).add
      ((continuous_finsetSum Finset.univ fun i _ => hFirst i).const_mul (1 / (2 * (k : ℝ))))

set_option maxHeartbeats 4000000 in
/-- Exact Laplacian identity `(1/2) Δ G(z) = k² Ψ_φ(λ(z)) G(z)` at every strict-spectrum matrix `z`. -/
theorem realCoordinateLaplacian_exp_trigTrace {n : ℕ} (φ : TrigPoly) {k : ℕ} (hk : 0 < k) (c : ℝ)
    {z : HermitianCoordinate n → ℝ}
    (hStrict : StrictMono (finiteIncreasingEigenvalues (hermitianOfCoordinates z))) :
    let G (w : HermitianCoordinate n → ℝ) : ℝ :=
      Real.exp ((k : ℝ) * (trigTrace φ (1 / Real.sqrt (k : ℝ)) w - c))
    (1 / 2 : ℝ) * realCoordinateLaplacian G z =
      (k : ℝ) ^ 2 * dysonPsi φ k (finiteIncreasingEigenvalues (hermitianOfCoordinates z)) * G z := by
  intro G
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hSqPos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  let f (x : Fin n → ℝ) : ℝ :=
    Real.exp ((k : ℝ) * ((∑ i : Fin n, φ.eval (x i / Real.sqrt (k : ℝ))) - c))
  have hGeq : G = hermitianSpectralFunction f := by
    funext w; unfold hermitianSpectralFunction
    dsimp only [G, f]
    rw [trigTrace_eq_sum_eigenvalues]
    refine congrArg (fun y : ℝ => Real.exp ((k : ℝ) * (y - c))) ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [one_div_mul_eq_div]
  have hfCD : ContDiff ℝ 2 f := by
    refine Real.contDiff_exp.comp (contDiff_const.mul ((ContDiff.sum fun i _ => ?_).sub contDiff_const))
    have hEval : ContDiff ℝ 2 (fun w : Fin n → ℝ => w i) :=
      contDiff_apply ℝ (fun _ : Fin n => ℝ) i
    exact (TrigPoly.contDiff_eval φ 2).comp (hEval.div_const _)
  have hGCD : ContDiff ℝ 2 G := (exists_C2_bounds_exp_trigTrace φ k c).1
  rw [hGeq]
  have hLap := realCoordinateLaplacian_hermitianSpectralFunction_of_strict f hfCD (hGeq ▸ hGCD) hStrict
  rw [hLap]
  let x := finiteIncreasingEigenvalues (hermitianOfCoordinates z)
  let y (i : Fin n) : ℝ := x i / Real.sqrt (k : ℝ)
  have hPart1 (i : Fin n) (w : Fin n → ℝ) :
      HasDerivAt (fun h : ℝ => f (varyRealCoordinate w i h))
        (f w * Real.sqrt (k : ℝ) * φ.deriv1.eval (w i / Real.sqrt (k : ℝ))) 0 := by
    have hArg (h : ℝ) : (∑ j : Fin n, φ.eval (varyRealCoordinate w i h j / Real.sqrt (k : ℝ))) =
        φ.eval ((w i + h) / Real.sqrt (k : ℝ)) +
          ∑ j ∈ Finset.univ.erase i, φ.eval (w j / Real.sqrt (k : ℝ)) := by
      refine (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm.trans ?_
      apply congrArg₂ (· + ·)
      · unfold varyRealCoordinate; simp
      · apply Finset.sum_congr rfl; intro j hj
        unfold varyRealCoordinate; simp [(Finset.mem_erase.mp hj).1]
    have hEqF : (fun h : ℝ => f (varyRealCoordinate w i h)) = fun h =>
        Real.exp ((k : ℝ) * ((φ.eval ((w i + h) / Real.sqrt (k : ℝ)) +
          ∑ j ∈ Finset.univ.erase i, φ.eval (w j / Real.sqrt (k : ℝ))) - c)) := by
      funext h; dsimp only [f]; rw [hArg h]
    rw [hEqF]
    have hLin : HasDerivAt (fun h : ℝ => (w i + h) / Real.sqrt (k : ℝ)) ((Real.sqrt (k : ℝ))⁻¹) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_add (w i)).div_const (Real.sqrt (k : ℝ))
      simpa only [one_div, id_eq] using! h1
    have hPhi := (TrigPoly.hasDerivAt_eval φ ((w i + 0) / Real.sqrt (k : ℝ))).comp 0 hLin
    have hExpArg := ((hPhi.add_const (∑ j ∈ Finset.univ.erase i, φ.eval (w j / Real.sqrt (k : ℝ)))).sub_const c).const_mul (k : ℝ)
    have hRes := hExpArg.exp
    have hVal0 : Real.exp ((k : ℝ) * ((φ.eval ((w i + 0) / Real.sqrt (k : ℝ)) +
        ∑ j ∈ Finset.univ.erase i, φ.eval (w j / Real.sqrt (k : ℝ))) - c)) = f w := by
      rw [← hArg 0]
      change f (varyRealCoordinate w i 0) = f w
      exact congrArg f (by funext j; unfold varyRealCoordinate; simp)
    simp only [Function.comp_apply] at hRes
    rw [hVal0, add_zero] at hRes
    convert hRes using 1
    have hKsq : (k : ℝ) * (Real.sqrt (k : ℝ))⁻¹ = Real.sqrt (k : ℝ) := by
      field_simp [hSqPos.ne']; exact (Real.sq_sqrt hkR.le).symm
    calc f w * Real.sqrt (k : ℝ) * φ.deriv1.eval (w i / Real.sqrt (k : ℝ))
        = f w * ((k : ℝ) * (Real.sqrt (k : ℝ))⁻¹) * φ.deriv1.eval (w i / Real.sqrt (k : ℝ)) := by rw [hKsq]
      _ = f w * ((k : ℝ) * (φ.deriv1.eval (w i / Real.sqrt (k : ℝ)) * (Real.sqrt (k : ℝ))⁻¹)) := by ring
  have hPart2 (i : Fin n) :
      deriv (deriv (fun h : ℝ => f (varyRealCoordinate x i h))) 0 =
        f x * (φ.deriv2.eval (y i) + (k : ℝ) * (φ.deriv1.eval (y i)) ^ 2) := by
    have hD1 : deriv (fun h : ℝ => f (varyRealCoordinate x i h)) = fun h =>
        f (varyRealCoordinate x i h) * Real.sqrt (k : ℝ) *
          φ.deriv1.eval (varyRealCoordinate x i h i / Real.sqrt (k : ℝ)) := by
      funext h
      have hShift : (fun u : ℝ => f (varyRealCoordinate x i (h + u))) =
          fun u : ℝ => f (varyRealCoordinate (varyRealCoordinate x i h) i u) := by
        funext u; congr 1; funext j; unfold varyRealCoordinate
        by_cases hj : j = i
        · subst hj; simp [add_assoc]
        · simp [hj]
      have h0 := hPart1 i (varyRealCoordinate x i h)
      rw [← hShift] at h0
      have hh0 : (fun u : ℝ => u - h) h = 0 := sub_self h
      have h0' : HasDerivAt (fun u : ℝ => f (varyRealCoordinate x i (h + u)))
          (f (varyRealCoordinate x i h) * Real.sqrt (k : ℝ) *
            φ.deriv1.eval (varyRealCoordinate x i h i / Real.sqrt (k : ℝ))) ((fun u : ℝ => u - h) h) := by
        rwa [hh0]
      have hSub : HasDerivAt (fun u : ℝ => u - h) 1 h := by
        simpa using (hasDerivAt_id h).sub_const h
      have hComp := HasDerivAt.comp (h := fun u : ℝ => u - h) h h0' hSub
      change HasDerivAt (fun u : ℝ => f (varyRealCoordinate x i (h + (u - h)))) _ h at hComp
      have hEq2 : (fun u : ℝ => f (varyRealCoordinate x i (h + (u - h)))) =
          fun u => f (varyRealCoordinate x i u) := by funext u; ring_nf
      rw [hEq2] at hComp
      simpa only [mul_one] using hComp.deriv
    rw [hD1]
    have hF0 := hPart1 i x
    have hLin : HasDerivAt (fun h : ℝ => varyRealCoordinate x i h i / Real.sqrt (k : ℝ))
        ((Real.sqrt (k : ℝ))⁻¹) 0 := by
      have hEq : (fun h : ℝ => varyRealCoordinate x i h i / Real.sqrt (k : ℝ)) =
          fun h => (x i + h) / Real.sqrt (k : ℝ) := by funext h; unfold varyRealCoordinate; simp
      rw [hEq]; simpa only [one_div, id_eq] using! ((hasDerivAt_id (0 : ℝ)).const_add (x i)).div_const (Real.sqrt (k : ℝ))
    have hPhi2 := (TrigPoly.hasDerivAt_eval φ.deriv1 (varyRealCoordinate x i 0 i / Real.sqrt (k : ℝ))).comp 0 hLin
    have hProd := (hF0.mul_const (Real.sqrt (k : ℝ))).mul hPhi2
    have hV0 : varyRealCoordinate x i 0 = x := by funext j; unfold varyRealCoordinate; simp
    rw [hV0] at hProd
    have hProdDeriv := hProd.deriv
    simp only [Function.comp_def, Pi.mul_def, hV0] at hProdDeriv
    rw [hProdDeriv]
    dsimp only [y, TrigPoly.deriv2]
    symm
    have hSq2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkR.le
    have hCanc : Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ))⁻¹ = 1 := mul_inv_cancel₀ hSqPos.ne'
    calc f x * (φ.deriv1.deriv1.eval (x i / Real.sqrt (k : ℝ)) + (k : ℝ) * φ.deriv1.eval (x i / Real.sqrt (k : ℝ)) ^ 2)
        = f x * (Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ))⁻¹) * φ.deriv1.deriv1.eval (x i / Real.sqrt (k : ℝ)) +
          f x * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * φ.deriv1.eval (x i / Real.sqrt (k : ℝ)) ^ 2 := by
            rw [hCanc, hSq2]; ring
      _ = _ := by ring
  have hPair (ij : UpperPair n) :
      fderiv ℝ f x ((x ij.val.2 - x ij.val.1)⁻¹ • rootPairStep ij.val.1 ij.val.2) =
        f x * φ.divDiff (y ij.val.1) (y ij.val.2) := by
    have hFD (i : Fin n) : fderiv ℝ f x (Pi.single i (1 : ℝ)) =
        f x * Real.sqrt (k : ℝ) * φ.deriv1.eval (y i) := by
      have hLin : HasDerivAt (fun h : ℝ => varyRealCoordinate x i h) (Pi.single i (1 : ℝ)) 0 := by
        have hEq : (fun h : ℝ => varyRealCoordinate x i h) = fun h => x + h • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
          funext h j; unfold varyRealCoordinate
          by_cases hj : j = i <;> simp [hj]
        rw [hEq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : Fin n → ℝ)).const_add x
      have hV0 : varyRealCoordinate x i 0 = x := by funext j; unfold varyRealCoordinate; simp
      have hFAt := (hfCD.differentiable (by norm_num) x).hasFDerivAt
      rw [← hV0] at hFAt
      have hComp := hFAt.comp_hasDerivAt 0 hLin
      rw [hV0] at hComp
      exact hComp.unique (hPart1 i x)
    have hRoot : rootPairStep ij.val.1 ij.val.2 =
        Pi.single ij.val.2 (1 : ℝ) - Pi.single ij.val.1 (1 : ℝ) := by
      ext r; unfold rootPairStep
      by_cases h1 : r = ij.val.1
      · subst h1; have hne : ij.val.1 ≠ ij.val.2 := ij.property.ne; simp [hne]
      · by_cases h2 : r = ij.val.2
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [map_smul, hRoot, map_sub, hFD ij.val.2, hFD ij.val.1, smul_eq_mul]
    have hNe : y ij.val.1 ≠ y ij.val.2 := by
      have hLt : x ij.val.1 < x ij.val.2 := hStrict ij.property
      exact ne_of_lt (div_lt_div_of_pos_right hLt hSqPos)
    rw [φ.divDiff_eq_slope hNe]
    have hxNe : x ij.val.2 - x ij.val.1 ≠ 0 := sub_ne_zero.mpr (hStrict ij.property).ne'
    dsimp only [y]; field_simp [hSqPos.ne', hxNe]
  -- Assemble the full sum `(1/2) ∑_{i, j} D_φ(y_i, y_j)` using symmetry of `divDiff`
  have hDoubleSum :
      (∑ i : Fin n, φ.deriv2.eval (y i)) + 2 * (∑ ij : UpperPair n, φ.divDiff (y ij.val.1) (y ij.val.2)) =
        ∑ i : Fin n, ∑ j : Fin n, φ.divDiff (y i) (y j) := by
    have hSplit (i : Fin n) :
        (∑ j : Fin n, φ.divDiff (y i) (y j)) =
          φ.deriv2.eval (y i) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), φ.divDiff (y i) (y j)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), φ.divDiff (y i) (y j)) := by
      have hPart : (Finset.univ : Finset (Fin n)) =
          ({i} ∪ Finset.univ.filter (fun j => i < j)) ∪ Finset.univ.filter (fun j => j < i) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy i j with h | rfl | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
      have hD1 : Disjoint ({i} : Finset (Fin n)) (Finset.univ.filter fun j => i < j) := by
        simp [Finset.disjoint_singleton_left]
      have hD2 : Disjoint ({i} ∪ Finset.univ.filter fun j => i < j) (Finset.univ.filter fun j => j < i) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hj1 hj2
        rcases hj1 with rfl | hlt
        · exact lt_irrefl _ hj2.2
        · exact lt_asymm hlt.2 hj2.2
      conv_lhs => rw [hPart]
      rw [Finset.sum_union hD2, Finset.sum_union hD1, Finset.sum_singleton, φ.divDiff_diag]
    simp_rw [hSplit, Finset.sum_add_distrib]
    have hUpper : ∑ ij : UpperPair n, φ.divDiff (y ij.val.1) (y ij.val.2) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), φ.divDiff (y i) (y j) := by
      have h1 : (∑ ij : UpperPair n, φ.divDiff (y ij.val.1) (y ij.val.2)) =
          ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
            φ.divDiff (y p.1) (y p.2) := by
        refine Finset.sum_nbij (fun ij : UpperPair n => ij.val)
          (fun ij _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij.property⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_filter]
    have hLower : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), φ.divDiff (y i) (y j) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), φ.divDiff (y i) (y j) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases h : i < j
      · rw [if_pos h, if_pos h, φ.divDiff_symm]
      · rw [if_neg h, if_neg h]
    rw [hUpper, hLower]; ring
  unfold realCoordinateLaplacian dysonPsi
  change (1 / 2 : ℝ) * ((∑ i : Fin n, deriv (deriv (fun h : ℝ => f (varyRealCoordinate x i h))) 0) +
      2 * ∑ ij : UpperPair n, fderiv ℝ f x ((x ij.val.2 - x ij.val.1)⁻¹ • rootPairStep ij.val.1 ij.val.2)) = _
  simp_rw [hPart2, hPair, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change (1 / 2 : ℝ) * (f x * ((∑ i, φ.deriv2.eval (y i)) + (k : ℝ) * ∑ i, φ.deriv1.eval (y i) ^ 2) +
      2 * (f x * ∑ ij : UpperPair n, φ.divDiff (y ij.val.1) (y ij.val.2))) = _
  have hFactor : f x * ((∑ i, φ.deriv2.eval (y i)) + (k : ℝ) * ∑ i, φ.deriv1.eval (y i) ^ 2) +
      2 * (f x * ∑ ij : UpperPair n, φ.divDiff (y ij.val.1) (y ij.val.2)) =
      f x * ((∑ i, ∑ j, φ.divDiff (y i) (y j)) + (k : ℝ) * ∑ i, φ.deriv1.eval (y i) ^ 2) := by
    rw [← hDoubleSum]; ring
  rw [hFactor]
  change (1 / 2 : ℝ) * (f x * _) = (k : ℝ) ^ 2 * _ * f x
  field_simp [hkR.ne']; rfl

/-- Global bound on `|dysonPsi φ k x|`. -/
theorem abs_dysonPsi_le {n k : ℕ} (hk : 0 < k) (φ : TrigPoly) (x : Fin n → ℝ) :
    let M : ℝ := (n : ℝ) / (k : ℝ)
    |dysonPsi φ k x| ≤ (1 / 2 : ℝ) * M ^ 2 * φ.deriv2.norm0 + (1 / 2 : ℝ) * M * φ.deriv1.norm0 ^ 2 := by
  intro M
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  unfold dysonPsi
  have h1 : |∑ i : Fin n, ∑ j : Fin n, φ.divDiff (x i / Real.sqrt (k : ℝ)) (x j / Real.sqrt (k : ℝ))| ≤
      (n : ℝ) ^ 2 * φ.deriv2.norm0 := by
    calc |∑ i : Fin n, ∑ j : Fin n, φ.divDiff (x i / Real.sqrt (k : ℝ)) (x j / Real.sqrt (k : ℝ))|
        ≤ ∑ i : Fin n, |∑ j : Fin n, φ.divDiff (x i / Real.sqrt (k : ℝ)) (x j / Real.sqrt (k : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |φ.divDiff (x i / Real.sqrt (k : ℝ)) (x j / Real.sqrt (k : ℝ))| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, φ.deriv2.norm0 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => φ.abs_divDiff_le _ _
      _ = (n : ℝ) ^ 2 * φ.deriv2.norm0 := by simp [sq, mul_assoc]
  have h2 : |∑ i : Fin n, (φ.deriv1.eval (x i / Real.sqrt (k : ℝ))) ^ 2| ≤
      (n : ℝ) * φ.deriv1.norm0 ^ 2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ i : Fin n, (φ.deriv1.eval (x i / Real.sqrt (k : ℝ))) ^ 2
        ≤ ∑ _ : Fin n, φ.deriv1.norm0 ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs (φ.deriv1.eval _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (φ.deriv1.abs_eval_le _) 2
      _ = (n : ℝ) * φ.deriv1.norm0 ^ 2 := by simp
  calc |(1 / (2 * (k : ℝ) ^ 2)) * _ + (1 / (2 * (k : ℝ))) * _|
      ≤ |(1 / (2 * (k : ℝ) ^ 2)) * _| + |(1 / (2 * (k : ℝ))) * _| := abs_add_le _ _
    _ = (1 / (2 * (k : ℝ) ^ 2)) * |∑ i, ∑ j, _| + (1 / (2 * (k : ℝ))) * |∑ i, _| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ) ^ 2)),
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ)))]
    _ ≤ (1 / (2 * (k : ℝ) ^ 2)) * ((n : ℝ) ^ 2 * φ.deriv2.norm0) +
        (1 / (2 * (k : ℝ))) * ((n : ℝ) * φ.deriv1.norm0 ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (1 / 2 : ℝ) * M ^ 2 * φ.deriv2.norm0 + (1 / 2 : ℝ) * M * φ.deriv1.norm0 ^ 2 := by
        dsimp only [M]; field_simp [hkR.ne']

/-- `ℓ²`-Lipschitz bound for `dysonPsi φ k`. -/
theorem abs_dysonPsi_sub_le {n k : ℕ} (hk : 0 < k) (φ : TrigPoly) (x y : Fin n → ℝ) :
    let M : ℝ := (n : ℝ) / (k : ℝ)
    |dysonPsi φ k x - dysonPsi φ k y| ≤
      ((1 / 2 : ℝ) * M * φ.deriv3.norm0 + φ.deriv1.norm0 * φ.deriv2.norm0) *
        (Real.sqrt (n : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) *
        Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2) := by
  intro M
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hSqPos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hL1 : (∑ i : Fin n, |x i / Real.sqrt (k : ℝ) - y i / Real.sqrt (k : ℝ)|) ≤
      (Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2) := by
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => |x i - y i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hCS
    have hPull : ∑ i : Fin n, |x i / Real.sqrt (k : ℝ) - y i / Real.sqrt (k : ℝ)| =
        (∑ i : Fin n, |x i - y i|) / Real.sqrt (k : ℝ) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _
      rw [← sub_div, abs_div, abs_of_pos hSqPos]
    rw [hPull, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hCS hSqPos.le
  unfold dysonPsi
  have hSplit :
      ((1 / (2 * (k : ℝ) ^ 2)) * ∑ i, ∑ j, φ.divDiff (x i / Real.sqrt k) (x j / Real.sqrt k) +
       (1 / (2 * (k : ℝ))) * ∑ i, (φ.deriv1.eval (x i / Real.sqrt k)) ^ 2) -
      ((1 / (2 * (k : ℝ) ^ 2)) * ∑ i, ∑ j, φ.divDiff (y i / Real.sqrt k) (y j / Real.sqrt k) +
       (1 / (2 * (k : ℝ))) * ∑ i, (φ.deriv1.eval (y i / Real.sqrt k)) ^ 2) =
      (1 / (2 * (k : ℝ) ^ 2)) * ∑ i, ∑ j,
        (φ.divDiff (x i / Real.sqrt k) (x j / Real.sqrt k) -
         φ.divDiff (y i / Real.sqrt k) (y j / Real.sqrt k)) +
      (1 / (2 * (k : ℝ))) * ∑ i,
        ((φ.deriv1.eval (x i / Real.sqrt k)) ^ 2 - (φ.deriv1.eval (y i / Real.sqrt k)) ^ 2) := by
    simp only [Finset.sum_sub_distrib]; ring
  rw [hSplit]
  have hTerm1 : |∑ i : Fin n, ∑ j : Fin n,
      (φ.divDiff (x i / Real.sqrt k) (x j / Real.sqrt k) -
       φ.divDiff (y i / Real.sqrt k) (y j / Real.sqrt k))| ≤
      (n : ℝ) * φ.deriv3.norm0 * ∑ i : Fin n, |x i / Real.sqrt k - y i / Real.sqrt k| := by
    calc |∑ i : Fin n, ∑ j : Fin n, _|
        ≤ ∑ i : Fin n, ∑ j : Fin n, |φ.divDiff (x i / Real.sqrt k) (x j / Real.sqrt k) -
            φ.divDiff (y i / Real.sqrt k) (y j / Real.sqrt k)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            ((1 / 2 : ℝ) * φ.deriv3.norm0 * (|x i / Real.sqrt k - y i / Real.sqrt k| +
              |x j / Real.sqrt k - y j / Real.sqrt k|)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => φ.abs_divDiff_sub_le _ _ _ _
      _ = (n : ℝ) * φ.deriv3.norm0 * ∑ i : Fin n, |x i / Real.sqrt k - y i / Real.sqrt k| := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have hTerm2 : |∑ i : Fin n,
      ((φ.deriv1.eval (x i / Real.sqrt k)) ^ 2 - (φ.deriv1.eval (y i / Real.sqrt k)) ^ 2)| ≤
      2 * φ.deriv1.norm0 * φ.deriv2.norm0 * ∑ i : Fin n, |x i / Real.sqrt k - y i / Real.sqrt k| := by
    calc |∑ i : Fin n, _|
        ≤ ∑ i : Fin n, |(φ.deriv1.eval (x i / Real.sqrt k)) ^ 2 - (φ.deriv1.eval (y i / Real.sqrt k)) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (2 * φ.deriv1.norm0 * φ.deriv2.norm0 * |x i / Real.sqrt k - y i / Real.sqrt k|) :=
          Finset.sum_le_sum fun i _ => by
            have hEq : (φ.deriv1.eval (x i / Real.sqrt k)) ^ 2 - (φ.deriv1.eval (y i / Real.sqrt k)) ^ 2 =
                (φ.deriv1.eval (x i / Real.sqrt k) + φ.deriv1.eval (y i / Real.sqrt k)) *
                (φ.deriv1.eval (x i / Real.sqrt k) - φ.deriv1.eval (y i / Real.sqrt k)) := by ring
            rw [hEq, abs_mul]
            have hSum : |φ.deriv1.eval (x i / Real.sqrt k) + φ.deriv1.eval (y i / Real.sqrt k)| ≤
                2 * φ.deriv1.norm0 := by
              have h1 := φ.deriv1.abs_eval_le (x i / Real.sqrt k)
              have h2 := φ.deriv1.abs_eval_le (y i / Real.sqrt k)
              linarith [abs_add_le (φ.deriv1.eval (x i / Real.sqrt k)) (φ.deriv1.eval (y i / Real.sqrt k))]
            have hDiff := φ.deriv1.abs_eval_sub_le (x i / Real.sqrt k) (y i / Real.sqrt k)
            calc |φ.deriv1.eval _ + φ.deriv1.eval _| * |φ.deriv1.eval _ - φ.deriv1.eval _|
                ≤ (2 * φ.deriv1.norm0) * (φ.deriv2.norm0 * |x i / Real.sqrt k - y i / Real.sqrt k|) :=
                  mul_le_mul hSum hDiff (abs_nonneg _) (by linarith [φ.deriv1.norm0_nonneg])
              _ = 2 * φ.deriv1.norm0 * φ.deriv2.norm0 * |x i / Real.sqrt k - y i / Real.sqrt k| := by ring
      _ = 2 * φ.deriv1.norm0 * φ.deriv2.norm0 * ∑ i : Fin n, |x i / Real.sqrt k - y i / Real.sqrt k| := by
          rw [← Finset.mul_sum]
  calc |(1 / (2 * (k : ℝ) ^ 2)) * _ + (1 / (2 * (k : ℝ))) * _|
      ≤ (1 / (2 * (k : ℝ) ^ 2)) * |∑ i, ∑ j, _| + (1 / (2 * (k : ℝ))) * |∑ i, _| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ) ^ 2)),
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ)))]
    _ ≤ (1 / (2 * (k : ℝ) ^ 2)) * ((n : ℝ) * φ.deriv3.norm0 * ∑ i, |x i / Real.sqrt k - y i / Real.sqrt k|) +
        (1 / (2 * (k : ℝ))) * (2 * φ.deriv1.norm0 * φ.deriv2.norm0 * ∑ i, |x i / Real.sqrt k - y i / Real.sqrt k|) :=
        add_le_add (mul_le_mul_of_nonneg_left hTerm1 (by positivity))
          (mul_le_mul_of_nonneg_left hTerm2 (by positivity))
    _ = ((1 / 2 : ℝ) * M * φ.deriv3.norm0 + φ.deriv1.norm0 * φ.deriv2.norm0) *
          ((1 / (k : ℝ)) * ∑ i, |x i / Real.sqrt k - y i / Real.sqrt k|) := by
        dsimp only [M]; field_simp [hkR.ne']
    _ ≤ ((1 / 2 : ℝ) * M * φ.deriv3.norm0 + φ.deriv1.norm0 * φ.deriv2.norm0) *
          ((1 / (k : ℝ)) * ((Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt (∑ i, (x i - y i) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1 (by positivity)) ?_
        have hM0 : 0 ≤ M := by positivity
        have h1 := φ.deriv1.norm0_nonneg; have h2 := φ.deriv2.norm0_nonneg; have h3 := φ.deriv3.norm0_nonneg
        positivity
    _ = ((1 / 2 : ℝ) * M * φ.deriv3.norm0 + φ.deriv1.norm0 * φ.deriv2.norm0) *
          (Real.sqrt (n : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) *
          Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2) := by
        field_simp [hkR.ne', hSqPos.ne']

/-- Exact `k²`-speed discretization error constant for one step of size `Δt` tested against `φ : TrigPoly`.
Depends ONLY on `φ.deriv1.norm0`, `φ.deriv2.norm0`, `φ.deriv3.norm0` (independent of `φ.norm0`!). -/
def dysonOneStepErr (M Δt : ℝ) (φ : TrigPoly) : ℝ :=
  let R := 6 + 6 * φ.deriv1.norm0
  let L_R := ((1 / 2 : ℝ) * M * φ.deriv3.norm0 + φ.deriv1.norm0 * φ.deriv2.norm0) * R * M ^ (3 / 2 : ℝ)
  (2 / 3 : ℝ) * L_R * Δt ^ (3 / 2 : ℝ)

/-- Exact `O(1)` (speed-1, i.e. `O(1/k²)` in the rate) tail error constant for one step of size `Δt`. -/
def dysonOneStepTailErr (M Δt : ℝ) (φ : TrigPoly) : ℝ :=
  let B_Ψ := (1 / 2 : ℝ) * M ^ 2 * φ.deriv2.norm0 + (1 / 2 : ℝ) * M * φ.deriv1.norm0 ^ 2
  2 * B_Ψ * Δt

theorem dysonOneStepErr_nonneg {M Δt : ℝ} (hM : 0 ≤ M) (hΔ : 0 ≤ Δt) (φ : TrigPoly) :
    0 ≤ dysonOneStepErr M Δt φ := by
  unfold dysonOneStepErr
  have h1 := φ.deriv1.norm0_nonneg
  have h2 := φ.deriv2.norm0_nonneg; have h3 := φ.deriv3.norm0_nonneg
  positivity

theorem dysonOneStepTailErr_nonneg {M Δt : ℝ} (hM : 0 ≤ M) (hΔ : 0 ≤ Δt) (φ : TrigPoly) :
    0 ≤ dysonOneStepTailErr M Δt φ := by
  unfold dysonOneStepTailErr
  have h1 := φ.deriv1.norm0_nonneg; have h2 := φ.deriv2.norm0_nonneg
  positivity

/-- Cardinality of `HermitianCoordinate n` is `n ^ 2`. -/
theorem card_hermitianCoordinate (n : ℕ) : Fintype.card (HermitianCoordinate n) = n ^ 2 := by
  have h1 : Fintype.card (UpperPair n) * 2 + n = n ^ 2 := by
    have hUp : Fintype.card (UpperPair n) = n * (n - 1) / 2 := by
      have hBi : Fintype.card (UpperPair n) =
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card := by
        rw [Fintype.card_subtype]
      rw [hBi]
      have hAll : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card +
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1).card +
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card = n * n := by
        have hTot : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by simp
        have hU1 : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2) ∪
            ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1) ∪
            ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2) = Finset.univ := by
          ext ⟨a, b⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rcases lt_trichotomy a b with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
        have hD1 : Disjoint ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2)
            ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
        have hD2 : Disjoint (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2) ∪
            ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1))
            ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
          rcases h1 with h1 | h1 <;> [exact ne_of_lt h1.2 h2.2; exact ne_of_gt h1.2 h2.2]
        have hCardEq := congrArg Finset.card hU1
        rw [Finset.card_union_of_disjoint hD2, Finset.card_union_of_disjoint hD1, hTot] at hCardEq
        exact hCardEq
      have hSym : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1).card =
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card :=
        Finset.card_bij (fun p _ => (p.2, p.1))
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
          (fun a _ b _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
      have hDiag : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card = n := by
        have : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card =
            (Finset.univ : Finset (Fin n)).card :=
          Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => Prod.ext h (by
              simp only [Finset.mem_filter] at ha hb; rw [← ha.2, ← hb.2, h]))
            (fun i _ => ⟨(i, i), by simp, rfl⟩)
        simpa using this
      have hEven : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by simp only [Nat.add_sub_cancel]; ring⟩
      have hMul : n * (n - 1) = n * n - n := by
        cases n with
        | zero => simp
        | succ m => rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
      omega
    have hEven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by simp only [Nat.add_sub_cancel]; ring⟩
    have hMul : n * (n - 1) / 2 * 2 = n * (n - 1) := Nat.div_mul_cancel hEven
    rw [hUp, hMul]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, sq]
      ring
  change Fintype.card (Fin n ⊕ (UpperPair n × Bool)) = n ^ 2
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
  omega

/-- Almost surely under `dysonMotionMeasure Δ x`, the point lies in `strictChamber n`. -/
theorem ae_strictMono_dysonMotionMeasure {n : ℕ} (Δ : ℝ) (x : closedChamber n) :
    ∀ᵐ y ∂dysonMotionMeasure Δ x, StrictMono y := by
  rw [ae_iff]
  change dysonMotionMeasure Δ x (strictChamber n)ᶜ = 0
  unfold dysonMotionMeasure
  rw [withDensity_apply _ (isOpen_strictChamber n).measurableSet.compl,
    Measure.restrict_restrict (isOpen_strictChamber n).measurableSet.compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

set_option maxHeartbeats 6400000 in
/-- **Scale-free tilted Gaussian Hilbert–Schmidt tail** (independent of `φ.norm0`!):
for `R := 6 + 6 * φ.deriv1.norm0`, `0 ≤ r ≤ 1`, and `G(z) = exp(k (Tr φ(H(z)/√k) - Tr φ(H(xDiag)/√k)))`,
the ratio `(∫_{Bad} G(xDiag + r•z) dγ) / (∫ G(xDiag + r•z) dγ)` is at most `exp(-M² k²)`. -/
theorem dysonGaussianShift_bad_ratio_le {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (x : closedChamber n) (φ : TrigPoly) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let M : ℝ := (n : ℝ) / (k : ℝ)
    let R : ℝ := 6 + 6 * φ.deriv1.norm0
    let xDiag : HermitianCoordinate n → ℝ := diagonalHermitianCoordinates x.val
    let c₀ : ℝ := trigTrace φ (1 / Real.sqrt (k : ℝ)) xDiag
    let G (z : HermitianCoordinate n → ℝ) : ℝ :=
      Real.exp ((k : ℝ) * (trigTrace φ (1 / Real.sqrt (k : ℝ)) z - c₀))
    let γ := standardGaussianVectorMeasure (HermitianCoordinate n)
    let Bad : Set (HermitianCoordinate n → ℝ) :=
      {z | R ^ 2 * (Fintype.card (HermitianCoordinate n) : ℝ) < ∑ c, z c ^ 2}
    0 < (∫ z, G (xDiag + r • z) ∂γ) ∧
    (∫ z in Bad, G (xDiag + r • z) ∂γ) / (∫ z, G (xDiag + r • z) ∂γ) ≤
      Real.exp (-(M ^ 2 * (k : ℝ) ^ 2)) := by
  intro M R xDiag c₀ G γ Bad
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hSqPos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hM1 : 1 ≤ M := (one_le_div hkR).mpr (by exact_mod_cast hkn)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hCard : Fintype.card (HermitianCoordinate n) = n ^ 2 := card_hermitianCoordinate n
  have hL1 : 0 ≤ φ.deriv1.norm0 := φ.deriv1.norm0_nonneg
  have hR0 : 0 ≤ R := by dsimp only [R]; linarith
  have hxEig : finiteIncreasingEigenvalues (hermitianOfCoordinates xDiag) = x.val :=
    (finiteIncreasingEigenvalues_eq_of_prod_eq (hermitianOfCoordinates xDiag) x.val x.property
      (by rw [hermitianOfCoordinates_diagonal, Matrix.charpoly_diagonal])).symm
  have hc0Eq : c₀ = ∑ i : Fin n, φ.eval (x.val i / Real.sqrt (k : ℝ)) := by
    dsimp only [c₀]; rw [trigTrace_eq_sum_eigenvalues, hxEig]
    apply Finset.sum_congr rfl; intro i _; rw [one_div_mul_eq_div]
  obtain ⟨hGCD, C_G, hCG0, hGB0, _, _⟩ := exists_C2_bounds_exp_trigTrace (n := n) φ k c₀
  have hIntG : Integrable (fun z => G (xDiag + r • z)) γ :=
    (integrable_const C_G).mono'
      (hGCD.continuous.comp (continuous_gaussianShift xDiag r)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hGB0 _)
  -- Step 1: Pointwise Lipschitz bound via MVT + Cauchy–Schwarz + Hoffman–Wielandt
  let a : ℝ := Real.sqrt M * (k : ℝ) * φ.deriv1.norm0 * r
  have ha0 : 0 ≤ a := by positivity
  have hLip (z : HermitianCoordinate n → ℝ) :
      |(k : ℝ) * (trigTrace φ (1 / Real.sqrt (k : ℝ)) (xDiag + r • z) - c₀)| ≤
        a * Real.sqrt (∑ c : HermitianCoordinate n, z c ^ 2) := by
    let y := finiteIncreasingEigenvalues (hermitianOfCoordinates (xDiag + r • z))
    have hDiff : trigTrace φ (1 / Real.sqrt (k : ℝ)) (xDiag + r • z) - c₀ =
        ∑ i : Fin n, (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x.val i / Real.sqrt (k : ℝ))) := by
      rw [trigTrace_eq_sum_eigenvalues, hc0Eq, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; rw [one_div_mul_eq_div]
    rw [hDiff, abs_mul, abs_of_pos hkR]
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => |y i - x.val i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hCS
    have hHW := hoffman_wielandt_coordinates xDiag (r • z)
    rw [hxEig] at hHW
    have hRpull : ∑ c : HermitianCoordinate n, (r • z) c ^ 2 = r ^ 2 * ∑ c, z c ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [hRpull] at hHW
    have hSqHW : Real.sqrt (∑ i : Fin n, (y i - x.val i) ^ 2) ≤
        r * Real.sqrt (∑ c : HermitianCoordinate n, z c ^ 2) := by
      have h1 := Real.sqrt_le_sqrt hHW
      rwa [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0] at h1
    have hN : (n : ℝ) = M * (k : ℝ) := by dsimp only [M]; field_simp [hkR.ne']
    have hSqrtN : Real.sqrt (n : ℝ) = Real.sqrt M * Real.sqrt (k : ℝ) := by
      rw [hN, Real.sqrt_mul hM0.le]
    calc (k : ℝ) * |∑ i : Fin n, (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x.val i / Real.sqrt (k : ℝ)))|
        ≤ (k : ℝ) * ∑ i : Fin n, |φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x.val i / Real.sqrt (k : ℝ))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hkR.le
      _ ≤ (k : ℝ) * ∑ i : Fin n, (φ.deriv1.norm0 * |y i / Real.sqrt (k : ℝ) - x.val i / Real.sqrt (k : ℝ)|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => φ.abs_eval_sub_le _ _) hkR.le
      _ = (k : ℝ) * φ.deriv1.norm0 * ((∑ i : Fin n, |y i - x.val i|) / Real.sqrt (k : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_div, ← mul_assoc]
          congr 1; apply Finset.sum_congr rfl; intro i _
          rw [← sub_div, abs_div, abs_of_pos hSqPos]
      _ ≤ (k : ℝ) * φ.deriv1.norm0 * ((Real.sqrt (n : ℝ) * Real.sqrt (∑ i, (y i - x.val i) ^ 2)) / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCS hSqPos.le) (by positivity)
      _ ≤ (k : ℝ) * φ.deriv1.norm0 * ((Real.sqrt (n : ℝ) * (r * Real.sqrt (∑ c, z c ^ 2))) / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hSqHW (Real.sqrt_nonneg _)) hSqPos.le) (by positivity)
      _ = a * Real.sqrt (∑ c : HermitianCoordinate n, z c ^ 2) := by
          dsimp only [a]; rw [hSqrtN]; field_simp [hSqPos.ne']
  -- Step 2: Lower bound on `∫ G(xDiag + r•z) dγ` on the `R₀ = 2` ball (probability ≥ 1/3 ≥ exp(-2))
  let Bad0 : Set (HermitianCoordinate n → ℝ) :=
    {z | (2 : ℝ) ^ 2 * (Fintype.card (HermitianCoordinate n) : ℝ) < ∑ c, z c ^ 2}
  have hBad0Meas : MeasurableSet Bad0 :=
    (isOpen_lt continuous_const (continuous_finsetSum _ fun c _ => (continuous_apply c).pow 2)).measurableSet
  have hTail0 : γ.real Bad0 ≤ 2 / 3 := by
    have hT := standardGaussianVector_sq_sum_tail (ι := HermitianCoordinate n) (R := 2) (by norm_num)
    rw [measureReal_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hT).trans ?_
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    have hN1 : (1 : ℝ) ≤ (Fintype.card (HermitianCoordinate n) : ℝ) := by
      rw [hCard]; have : 1 ≤ n := lt_of_lt_of_le hk hkn
      exact_mod_cast one_le_pow₀ this
    have hExpLe : Real.exp (-((2 : ℝ) ^ 2 - 2) / 4 * (Fintype.card (HermitianCoordinate n) : ℝ)) ≤
        Real.exp (-(1 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    refine hExpLe.trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2 / 3)]
    have h1 := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith only [h1]
  have hGood0Prob : Real.exp (-2 : ℝ) ≤ γ.real Bad0ᶜ := by
    have hComp : γ.real Bad0ᶜ = 1 - γ.real Bad0 := by
      rw [measureReal_compl hBad0Meas, measureReal_univ_eq_one]
    rw [hComp]
    have hExp2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 3)]
      have h1 := Real.add_one_le_exp (2 : ℝ); linarith only [h1]
    linarith only [hTail0, hExp2]
  have hMkSq1 : (1 : ℝ) ≤ M ^ 2 * (k : ℝ) ^ 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hM2 : (1 : ℝ) ≤ M ^ 2 := by nlinarith [hM1]
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [hk1]
    nlinarith [hM2, hk2]
  have hM32le : M ^ (3 / 2 : ℝ) ≤ M ^ 2 := by
    have hSqM : Real.sqrt M ≤ M := by
      rw [Real.sqrt_le_left hM0.le]; nlinarith [hM1]
    have hMpow : M ^ (3 / 2 : ℝ) = Real.sqrt M * M := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hM0.ne']; norm_num
    rw [hMpow, sq]; exact mul_le_mul_of_nonneg_right hSqM hM0.le
  have hGPos (w : HermitianCoordinate n → ℝ) : 0 < G w := Real.exp_pos _
  have hLowerU : Real.exp (-((2 + 2 * φ.deriv1.norm0) * (M ^ 2 * (k : ℝ) ^ 2))) ≤
      ∫ z, G (xDiag + r • z) ∂γ := by
    have hOnGood0 (z : HermitianCoordinate n → ℝ) (hz : z ∈ Bad0ᶜ) :
        Real.exp (-(2 * φ.deriv1.norm0 * (M ^ 2 * (k : ℝ) ^ 2))) ≤ G (xDiag + r • z) := by
      have hSumLe : ∑ c : HermitianCoordinate n, z c ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by
        have h1 : ∑ c : HermitianCoordinate n, z c ^ 2 ≤ (2 : ℝ) ^ 2 * (Fintype.card (HermitianCoordinate n) : ℝ) :=
          not_lt.mp hz
        rw [hCard, Nat.cast_pow] at h1; linarith only [h1]
      have hSqLe : Real.sqrt (∑ c : HermitianCoordinate n, z c ^ 2) ≤ 2 * (n : ℝ) := by
        have h1 := Real.sqrt_le_sqrt hSumLe
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hN : (n : ℝ) = M * (k : ℝ) := by dsimp only [M]; field_simp [hkR.ne']
      have hMpow : Real.sqrt M * M = M ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hM0.ne']; norm_num
      have hASq : a * Real.sqrt (∑ c : HermitianCoordinate n, z c ^ 2) ≤
          2 * φ.deriv1.norm0 * (M ^ 2 * (k : ℝ) ^ 2) := by
        calc a * Real.sqrt (∑ c, z c ^ 2)
            ≤ a * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hSqLe ha0
          _ = 2 * φ.deriv1.norm0 * r * (Real.sqrt M * M) * (k : ℝ) ^ 2 := by
              dsimp only [a]; rw [hN]; ring
          _ = 2 * φ.deriv1.norm0 * r * M ^ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := by rw [hMpow]
          _ ≤ 2 * φ.deriv1.norm0 * 1 * M ^ 2 * (k : ℝ) ^ 2 := by
              gcongr
          _ = 2 * φ.deriv1.norm0 * (M ^ 2 * (k : ℝ) ^ 2) := by ring
      dsimp only [G]
      refine Real.exp_le_exp.mpr ?_
      have hAbs := (abs_le.mp (hLip z)).1
      linarith only [hAbs, hASq]
    calc Real.exp (-((2 + 2 * φ.deriv1.norm0) * (M ^ 2 * (k : ℝ) ^ 2)))
        ≤ Real.exp (-2 : ℝ) * Real.exp (-(2 * φ.deriv1.norm0 * (M ^ 2 * (k : ℝ) ^ 2))) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hMkSq1])
      _ ≤ γ.real Bad0ᶜ * Real.exp (-(2 * φ.deriv1.norm0 * (M ^ 2 * (k : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right hGood0Prob (Real.exp_nonneg _)
      _ = ∫ _ in Bad0ᶜ, Real.exp (-(2 * φ.deriv1.norm0 * (M ^ 2 * (k : ℝ) ^ 2))) ∂γ := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in Bad0ᶜ, G (xDiag + r • z) ∂γ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hIntG.integrableOn
            hBad0Meas.compl hOnGood0
      _ ≤ ∫ z, G (xDiag + r • z) ∂γ :=
          setIntegral_le_integral hIntG (ae_of_all _ fun _ => (hGPos _).le)
  have huPos : 0 < ∫ z, G (xDiag + r • z) ∂γ := lt_of_lt_of_le (Real.exp_pos _) hLowerU
  refine ⟨huPos, ?_⟩
  -- Step 3: Upper bound on `∫_{Bad} G(xDiag + r•z) dγ` via pointwise completing the square
  have hBadMeas : MeasurableSet Bad :=
    (isOpen_lt continuous_const (continuous_finsetSum _ fun c _ => (continuous_apply c).pow 2)).measurableSet
  have hIntExp4 := integrable_exp_sq_sum_div_four (HermitianCoordinate n)
  have hUpperBad : (∫ z in Bad, G (xDiag + r • z) ∂γ) ≤
      Real.exp ((2 * φ.deriv1.norm0 ^ 2 - R ^ 2 / 8 + 1 / 2) * (M ^ 2 * (k : ℝ) ^ 2)) := by
    have hOnBad (z : HermitianCoordinate n → ℝ) (hz : z ∈ Bad) :
        G (xDiag + r • z) ≤
          Real.exp ((2 * φ.deriv1.norm0 ^ 2 - R ^ 2 / 8) * (M ^ 2 * (k : ℝ) ^ 2)) *
            Real.exp ((∑ c : HermitianCoordinate n, z c ^ 2) / 4) := by
      have hS := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun (c : HermitianCoordinate n) _ => sq_nonneg (z c))
      set s := Real.sqrt (∑ c : HermitianCoordinate n, z c ^ 2)
      have hAMGM : a * s ≤ s ^ 2 / 8 + 2 * a ^ 2 := by nlinarith [sq_nonneg (s - 4 * a)]
      have hGt : R ^ 2 * (M ^ 2 * (k : ℝ) ^ 2) < s ^ 2 := by
        have h1 : R ^ 2 * (Fintype.card (HermitianCoordinate n) : ℝ) < ∑ c, z c ^ 2 := hz
        rw [hCard, Nat.cast_pow, ← hS] at h1
        have hN : (n : ℝ) ^ 2 = M ^ 2 * (k : ℝ) ^ 2 := by dsimp only [M]; field_simp [hkR.ne']
        rwa [hN] at h1
      have h2a2 : 2 * a ^ 2 ≤ 2 * φ.deriv1.norm0 ^ 2 * (M ^ 2 * (k : ℝ) ^ 2) := by
        have hMleM2 : M ≤ M ^ 2 := by nlinarith [hM1]
        have hRsq1 : r ^ 2 ≤ 1 := by nlinarith [hr0, hr1]
        have hEq : 2 * a ^ 2 = 2 * φ.deriv1.norm0 ^ 2 * r ^ 2 * M * (k : ℝ) ^ 2 := by
          dsimp only [a]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM0.le]; ring
        rw [hEq]
        calc 2 * φ.deriv1.norm0 ^ 2 * r ^ 2 * M * (k : ℝ) ^ 2
            ≤ 2 * φ.deriv1.norm0 ^ 2 * 1 * M ^ 2 * (k : ℝ) ^ 2 := by gcongr
          _ = 2 * φ.deriv1.norm0 ^ 2 * (M ^ 2 * (k : ℝ) ^ 2) := by ring
      rw [← Real.exp_add]
      dsimp only [G]
      refine Real.exp_le_exp.mpr ?_
      have hLipU := (abs_le.mp (hLip z)).2
      rw [← hS]
      linarith only [hLipU, hAMGM, hGt, h2a2]
    have hExp4Le : (∫ z, Real.exp ((∑ c : HermitianCoordinate n, z c ^ 2) / 4) ∂γ) ≤
        Real.exp ((1 / 2 : ℝ) * (M ^ 2 * (k : ℝ) ^ 2)) := by
      refine (integral_exp_sq_sum_div_four_le (HermitianCoordinate n)).trans_eq ?_
      rw [hCard, Nat.cast_pow]; congr 1
      have hN : (n : ℝ) ^ 2 = M ^ 2 * (k : ℝ) ^ 2 := by dsimp only [M]; field_simp [hkR.ne']
      rw [hN]; ring
    calc (∫ z in Bad, G (xDiag + r • z) ∂γ)
        ≤ ∫ z in Bad, Real.exp ((2 * φ.deriv1.norm0 ^ 2 - R ^ 2 / 8) * (M ^ 2 * (k : ℝ) ^ 2)) *
            Real.exp ((∑ c : HermitianCoordinate n, z c ^ 2) / 4) ∂γ :=
          setIntegral_mono_on hIntG.integrableOn (hIntExp4.const_mul _).integrableOn hBadMeas hOnBad
      _ ≤ ∫ z, Real.exp ((2 * φ.deriv1.norm0 ^ 2 - R ^ 2 / 8) * (M ^ 2 * (k : ℝ) ^ 2)) *
            Real.exp ((∑ c : HermitianCoordinate n, z c ^ 2) / 4) ∂γ :=
          setIntegral_le_integral (hIntExp4.const_mul _) (ae_of_all _ fun _ => by positivity)
      _ = Real.exp ((2 * φ.deriv1.norm0 ^ 2 - R ^ 2 / 8) * (M ^ 2 * (k : ℝ) ^ 2)) *
            ∫ z, Real.exp ((∑ c : HermitianCoordinate n, z c ^ 2) / 4) ∂γ := integral_const_mul _ _
      _ ≤ Real.exp ((2 * φ.deriv1.norm0 ^ 2 - R ^ 2 / 8) * (M ^ 2 * (k : ℝ) ^ 2)) *
            Real.exp ((1 / 2 : ℝ) * (M ^ 2 * (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hExp4Le (Real.exp_nonneg _)
      _ = Real.exp ((2 * φ.deriv1.norm0 ^ 2 - R ^ 2 / 8 + 1 / 2) * (M ^ 2 * (k : ℝ) ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
  -- Step 4: Divide upper bound by lower bound; `R = 6 + 6 * φ.deriv1.norm0` kills all `φ.deriv1.norm0` terms!
  have hDiv1 : (∫ z in Bad, G (xDiag + r • z) ∂γ) / (∫ z, G (xDiag + r • z) ∂γ) ≤
      Real.exp ((2 * φ.deriv1.norm0 ^ 2 - R ^ 2 / 8 + 1 / 2) * (M ^ 2 * (k : ℝ) ^ 2)) /
        Real.exp (-((2 + 2 * φ.deriv1.norm0) * (M ^ 2 * (k : ℝ) ^ 2))) :=
    div_le_div₀ (Real.exp_nonneg _) hUpperBad (Real.exp_pos _) hLowerU
  refine hDiv1.trans ?_
  rw [← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have hCoeff : 2 * φ.deriv1.norm0 ^ 2 + 2 * φ.deriv1.norm0 + 5 / 2 - R ^ 2 / 8 ≤ -1 := by
    have hRdef : R = 6 + 6 * φ.deriv1.norm0 := rfl
    rw [hRdef]; nlinarith [hL1]
  have hSubEq : (2 * φ.deriv1.norm0 ^ 2 - R ^ 2 / 8 + 1 / 2) * (M ^ 2 * (k : ℝ) ^ 2) -
      -((2 + 2 * φ.deriv1.norm0) * (M ^ 2 * (k : ℝ) ^ 2)) =
      (2 * φ.deriv1.norm0 ^ 2 + 2 * φ.deriv1.norm0 + 5 / 2 - R ^ 2 / 8) * (M ^ 2 * (k : ℝ) ^ 2) := by ring
  rw [hSubEq]
  nlinarith [hCoeff, mul_nonneg (sq_nonneg M) (sq_nonneg (k : ℝ))]

set_option maxHeartbeats 5500000 in
/-- **Exact 1-step Upper AND Lower Exponential Bounds** for `dysonMotionMeasure Δt x` (`0 < Δt ≤ 1`):
via Gaussian heat equation (`hasDerivAt_gaussianShift_of_C2_bounded`), unitary Laplacian invariance
(`realCoordinateLaplacian_exp_trigTrace`), Hoffman–Wielandt (`hoffman_wielandt_coordinates`),
and the scale-free tilted `χ²_{n²}` tail (`dysonGaussianShift_bad_ratio_le`, independent of `φ.norm0`!). -/
theorem dysonMotion_oneStep_exp_bounds {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {Δt : ℝ} (hΔ : 0 < Δt) (hΔ1 : Δt ≤ 1) (x : closedChamber n) (φ : TrigPoly) :
    let M : ℝ := (n : ℝ) / (k : ℝ)
    |Real.log (∫ y, Real.exp ((k : ℝ) * ∑ i : Fin n,
          (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x.val i / Real.sqrt (k : ℝ))))
        ∂dysonMotionMeasure Δt x) -
      (k : ℝ) ^ 2 * Δt * dysonPsi φ k x.val| ≤
      (k : ℝ) ^ 2 * dysonOneStepErr M Δt φ + dysonOneStepTailErr M Δt φ := by
  intro M
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hSqPos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hM1 : 1 ≤ M := (one_le_div hkR).mpr (by exact_mod_cast hkn)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hCard : Fintype.card (HermitianCoordinate n) = n ^ 2 := card_hermitianCoordinate n
  let xDiag : HermitianCoordinate n → ℝ := diagonalHermitianCoordinates x.val
  let c₀ : ℝ := trigTrace φ (1 / Real.sqrt (k : ℝ)) xDiag
  have hxEig : finiteIncreasingEigenvalues (hermitianOfCoordinates xDiag) = x.val :=
    (finiteIncreasingEigenvalues_eq_of_prod_eq (hermitianOfCoordinates xDiag) x.val x.property
      (by rw [hermitianOfCoordinates_diagonal, Matrix.charpoly_diagonal])).symm
  have hc0Eq : c₀ = ∑ i : Fin n, φ.eval (x.val i / Real.sqrt (k : ℝ)) := by
    dsimp only [c₀]; rw [trigTrace_eq_sum_eigenvalues, hxEig]
    apply Finset.sum_congr rfl; intro i _; rw [one_div_mul_eq_div]
  let G (z : HermitianCoordinate n → ℝ) : ℝ :=
    Real.exp ((k : ℝ) * (trigTrace φ (1 / Real.sqrt (k : ℝ)) z - c₀))
  obtain ⟨hGCD, C_G, hCG0, hGB0, hGB1, hGB2⟩ := exists_C2_bounds_exp_trigTrace (n := n) φ k c₀
  let γ := standardGaussianVectorMeasure (HermitianCoordinate n)
  let u (r : ℝ) : ℝ := ∫ z, G (xDiag + r • z) ∂γ
  -- Relate `u (Real.sqrt Δt)` to the Dyson expectation
  have hMapLaw (r : ℝ) (hr : 0 < r) :
      γ.map (fun z => finiteIncreasingEigenvalues (hermitianOfCoordinates (xDiag + r • z))) =
        dysonMotionMeasure (r ^ 2) x := by
    rw [← hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure (sq_pos_of_pos hr) x,
      hermitianGaussianSpectralMeasure_eq_centered_map]
    have hScale : (Measure.pi fun _ : HermitianCoordinate n => gaussianReal 0 (r ^ 2).toNNReal) =
        γ.map (fun z : HermitianCoordinate n → ℝ => r • z) := by
      unfold γ standardGaussianVectorMeasure
      have hEach : gaussianReal 0 (r ^ 2).toNNReal = (gaussianReal 0 1).map (fun t : ℝ => r * t) := by
        rw [gaussianReal_map_const_mul]
        simp only [mul_zero, mul_one]
        congr 1; ext; exact Real.coe_toNNReal _ (sq_nonneg r)
      simp_rw [hEach]
      exact (Measure.pi_map_pi fun _ => (measurable_const_mul r).aemeasurable).symm
    rw [hScale, Measure.map_map]
    · rfl
    · exact (continuous_finiteIncreasingEigenvalues.comp
        (continuous_hermitianOfCoordinates.comp (continuous_const.add continuous_id))).measurable
    · exact ((continuous_id : Continuous (id : (HermitianCoordinate n → ℝ) → _)).const_smul r).measurable
  have huEq (r : ℝ) (hr : 0 < r) :
      u r = ∫ y, Real.exp ((k : ℝ) * ∑ i : Fin n,
          (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x.val i / Real.sqrt (k : ℝ))))
        ∂dysonMotionMeasure (r ^ 2) x := by
    rw [← hMapLaw r hr]
    have hGVal (z : HermitianCoordinate n → ℝ) :
        G (xDiag + r • z) = Real.exp ((k : ℝ) * ∑ i : Fin n,
          (φ.eval (finiteIncreasingEigenvalues (hermitianOfCoordinates (xDiag + r • z)) i / Real.sqrt (k : ℝ)) -
           φ.eval (x.val i / Real.sqrt (k : ℝ)))) := by
      dsimp only [G]
      rw [trigTrace_eq_sum_eigenvalues, hc0Eq, ← Finset.sum_sub_distrib]
      refine congrArg (fun y : ℝ => Real.exp ((k : ℝ) * y)) ?_
      apply Finset.sum_congr rfl
      intro i _
      rw [one_div_mul_eq_div]
    rw [integral_map]
    · exact integral_congr_ae (ae_of_all _ fun z => hGVal z)
    · exact (continuous_finiteIncreasingEigenvalues.comp
        (continuous_hermitianOfCoordinates.comp (continuous_gaussianShift xDiag r))).measurable.aemeasurable
    · have hTerm (i : Fin n) : Continuous (fun y : Fin n → ℝ =>
          φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x.val i / Real.sqrt (k : ℝ))) :=
        ((TrigPoly.contDiff_eval φ 0).continuous.comp (continuous_scaled_coordinate i (Real.sqrt (k : ℝ)))).sub
          (show Continuous (fun _ : Fin n → ℝ => φ.eval (x.val i / Real.sqrt (k : ℝ))) from continuous_const)
      exact (Real.continuous_exp.comp ((continuous_finsetSum Finset.univ fun i _ => hTerm i).const_mul
        (k : ℝ))).aestronglyMeasurable
  have huPosStrict (r : ℝ) : 0 < u r := by
    have hIntG : Integrable (fun z => G (xDiag + r • z)) γ :=
      (integrable_const C_G).mono'
        (hGCD.continuous.comp (continuous_gaussianShift xDiag r)).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hGB0 _)
    have hLow (z : HermitianCoordinate n → ℝ) :
        Real.exp (-(2 * M * φ.norm0 * (k : ℝ) ^ 2)) ≤ G z := by
      have hDiff : |trigTrace φ (1 / Real.sqrt (k : ℝ)) z - c₀| ≤ 2 * (n : ℝ) * φ.norm0 := by
        rw [trigTrace_eq_sum_eigenvalues, hc0Eq]
        calc |∑ i : Fin n, φ.eval _ - ∑ i : Fin n, φ.eval _|
            ≤ |∑ i : Fin n, φ.eval _| + |∑ i : Fin n, φ.eval _| := abs_sub _ _
          _ ≤ (∑ i : Fin n, |φ.eval _|) + (∑ i : Fin n, |φ.eval _|) :=
              add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ (∑ _ : Fin n, φ.norm0) + (∑ _ : Fin n, φ.norm0) :=
              add_le_add (Finset.sum_le_sum fun _ _ => φ.abs_eval_le _)
                (Finset.sum_le_sum fun _ _ => φ.abs_eval_le _)
          _ = 2 * (n : ℝ) * φ.norm0 := by simp; ring
      have hEqM : (k : ℝ) * (2 * (n : ℝ) * φ.norm0) = 2 * M * φ.norm0 * (k : ℝ) ^ 2 := by
        dsimp only [M]; field_simp [hkR.ne']
      dsimp only [G]
      exact Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left (abs_le.mp hDiff).1 hkR.le; linarith only [this, hEqM])
    calc 0 < Real.exp (-(2 * M * φ.norm0 * (k : ℝ) ^ 2)) := Real.exp_pos _
      _ = ∫ _, Real.exp (-(2 * M * φ.norm0 * (k : ℝ) ^ 2)) ∂γ := by simp [measure_univ]
      _ ≤ u r := integral_mono (integrable_const _) hIntG fun z => hLow _
  -- Derivative bound on `log (u r)` for every `0 < r ≤ 1`
  let R : ℝ := 6 + 6 * φ.deriv1.norm0
  let B_Ψ : ℝ := (1 / 2 : ℝ) * M ^ 2 * φ.deriv2.norm0 + (1 / 2 : ℝ) * M * φ.deriv1.norm0 ^ 2
  let L_R : ℝ := ((1 / 2 : ℝ) * M * φ.deriv3.norm0 + φ.deriv1.norm0 * φ.deriv2.norm0) * R * M ^ (3 / 2 : ℝ)
  have hLogDeriv (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      HasDerivAt (fun q => Real.log (u q))
        ((r * ∫ z, realCoordinateLaplacian G (xDiag + r • z) ∂γ) / u r) r ∧
      |(r * ∫ z, realCoordinateLaplacian G (xDiag + r • z) ∂γ) / u r -
        2 * r * (k : ℝ) ^ 2 * dysonPsi φ k x.val| ≤
        2 * r ^ 2 * (k : ℝ) ^ 2 * L_R + 4 * r * B_Ψ := by
    have hUD := hasDerivAt_gaussianShift_of_C2_bounded hCG0 hGCD hGB0 hGB1 hGB2 xDiag r
    have hLD : HasDerivAt (fun q => Real.log (u q))
        ((r * ∫ z, realCoordinateLaplacian G (xDiag + r • z) ∂γ) / u r) r :=
      hUD.log (huPosStrict r).ne'
    refine ⟨hLD, ?_⟩
    -- Replace `realCoordinateLaplacian G (xDiag + r • z)` a.e. using strict-chamber support of `dysonMotionMeasure`
    have hStrictAE : ∀ᵐ z ∂γ,
        StrictMono (finiteIncreasingEigenvalues (hermitianOfCoordinates (xDiag + r • z))) := by
      have hDM : ∀ᵐ y ∂dysonMotionMeasure (r ^ 2) x, StrictMono y :=
        ae_strictMono_dysonMotionMeasure (r ^ 2) x
      have hFMeas : Measurable (fun z : HermitianCoordinate n → ℝ =>
          finiteIncreasingEigenvalues (hermitianOfCoordinates (xDiag + r • z))) :=
        (continuous_finiteIncreasingEigenvalues.comp
          (continuous_hermitianOfCoordinates.comp (continuous_gaussianShift xDiag r))).measurable
      rw [← hMapLaw r hr] at hDM
      exact (ae_map_iff hFMeas.aemeasurable (isOpen_strictChamber n).measurableSet).mp hDM
    let ψ (z : HermitianCoordinate n → ℝ) : ℝ :=
      dysonPsi φ k (finiteIncreasingEigenvalues (hermitianOfCoordinates (xDiag + r • z)))
    let ψ₀ : ℝ := dysonPsi φ k x.val
    have hLapEq : (∫ z, realCoordinateLaplacian G (xDiag + r • z) ∂γ) =
        2 * (k : ℝ) ^ 2 * ∫ z, ψ z * G (xDiag + r • z) ∂γ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hStrictAE] with z hz
      have h1 := realCoordinateLaplacian_exp_trigTrace φ hk c₀ hz
      dsimp only [ψ, G] at h1 ⊢
      linarith only [h1]
    have hIntG : Integrable (fun z => G (xDiag + r • z)) γ :=
      (integrable_const C_G).mono'
        (hGCD.continuous.comp (continuous_gaussianShift xDiag r)).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hGB0 _)
    have hPsiCont : Continuous ψ :=
      (continuous_dysonPsi φ k).comp (continuous_finiteIncreasingEigenvalues.comp
        (continuous_hermitianOfCoordinates.comp (continuous_gaussianShift xDiag r)))
    have hIntPsiG : Integrable (fun z => ψ z * G (xDiag + r • z)) γ :=
      (integrable_const (B_Ψ * C_G)).mono'
        (hPsiCont.mul (hGCD.continuous.comp (continuous_gaussianShift xDiag r))).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (abs_dysonPsi_le hk φ _) (hGB0 _) (abs_nonneg _) (by
            dsimp only [B_Ψ]; have := φ.deriv1.norm0_nonneg; have := φ.deriv2.norm0_nonneg; positivity))
    have hSub : (r * ∫ z, realCoordinateLaplacian G (xDiag + r • z) ∂γ) / u r -
        2 * r * (k : ℝ) ^ 2 * ψ₀ =
        (2 * r * (k : ℝ) ^ 2 / u r) * ∫ z, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ := by
      rw [hLapEq]
      have hIntDiff : (∫ z, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ) =
          (∫ z, ψ z * G (xDiag + r • z) ∂γ) - ψ₀ * u r := by
        have hEq : (fun z => (ψ z - ψ₀) * G (xDiag + r • z)) =
            fun z => ψ z * G (xDiag + r • z) - ψ₀ * G (xDiag + r • z) := by funext z; ring
        rw [hEq, integral_sub hIntPsiG (hIntG.const_mul ψ₀), integral_const_mul]
      rw [hIntDiff]; field_simp [(huPosStrict r).ne']
    rw [hSub, abs_mul, abs_of_pos (div_pos (by positivity) (huPosStrict r))]
    -- Split `∫ (ψ z - ψ₀) G dγ` into `Badᶜ = {∑ z_c^2 ≤ R^2 n^2}` and `Bad`
    let Bad : Set (HermitianCoordinate n → ℝ) := {z | R ^ 2 * (Fintype.card (HermitianCoordinate n) : ℝ) < ∑ c, z c ^ 2}
    have hBadMeas : MeasurableSet Bad :=
      (isOpen_lt continuous_const (continuous_finsetSum _ fun c _ => (continuous_apply c).pow 2)).measurableSet
    have hGoodBound (z : HermitianCoordinate n → ℝ) (hz : z ∈ Badᶜ) :
        |ψ z - ψ₀| ≤ r * L_R := by
      have hSumLe : ∑ c : HermitianCoordinate n, z c ^ 2 ≤ R ^ 2 * (n : ℝ) ^ 2 := by
        have h1 : ∑ c : HermitianCoordinate n, z c ^ 2 ≤ R ^ 2 * (Fintype.card (HermitianCoordinate n) : ℝ) :=
          not_lt.mp hz
        rwa [hCard, Nat.cast_pow] at h1
      have hHW := hoffman_wielandt_coordinates xDiag (r • z)
      rw [hxEig] at hHW
      have hHW2 : ∑ i : Fin n, (finiteIncreasingEigenvalues (hermitianOfCoordinates (xDiag + r • z)) i - x.val i) ^ 2 ≤
          (r * R * (n : ℝ)) ^ 2 := by
        refine hHW.trans ?_
        have hEq : ∑ c : HermitianCoordinate n, (r • z) c ^ 2 = r ^ 2 * ∑ c, z c ^ 2 := by
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        rw [hEq]
        calc r ^ 2 * ∑ c, z c ^ 2 ≤ r ^ 2 * (R ^ 2 * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hSumLe (sq_nonneg r)
          _ = (r * R * (n : ℝ)) ^ 2 := by ring
      have hR0 : 0 ≤ R := by dsimp only [R]; linarith [φ.deriv1.norm0_nonneg]
      have hSqrtHW : Real.sqrt (∑ i : Fin n, (finiteIncreasingEigenvalues (hermitianOfCoordinates (xDiag + r • z)) i - x.val i) ^ 2) ≤
          r * R * (n : ℝ) := by
        have h1 := Real.sqrt_le_sqrt hHW2
        rwa [Real.sqrt_sq (by positivity)] at h1
      refine (abs_dysonPsi_sub_le hk φ _ _).trans ?_
      have hC0 : 0 ≤ (1 / 2 : ℝ) * M * φ.deriv3.norm0 + φ.deriv1.norm0 * φ.deriv2.norm0 := by
        have := φ.deriv1.norm0_nonneg; have := φ.deriv2.norm0_nonneg; have := φ.deriv3.norm0_nonneg; positivity
      have hM32 : (Real.sqrt (n : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) * (n : ℝ) = M ^ (3 / 2 : ℝ) := by
        have hN : (n : ℝ) = M * (k : ℝ) := by dsimp only [M]; field_simp [hkR.ne']
        rw [hN, Real.sqrt_mul hM0.le]
        have hMpow : M ^ (3 / 2 : ℝ) = Real.sqrt M * M := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hM0.ne']; norm_num
        rw [hMpow]; field_simp [hkR.ne', hSqPos.ne']
      calc _ ≤ ((1 / 2 : ℝ) * M * φ.deriv3.norm0 + φ.deriv1.norm0 * φ.deriv2.norm0) *
                (Real.sqrt (n : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) * (r * R * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hSqrtHW (by positivity)
        _ = r * (((1 / 2 : ℝ) * M * φ.deriv3.norm0 + φ.deriv1.norm0 * φ.deriv2.norm0) * R *
              ((Real.sqrt (n : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) * (n : ℝ))) := by ring
        _ = r * L_R := by rw [hM32]
    have hGPos (w : HermitianCoordinate n → ℝ) : 0 < G w := Real.exp_pos _
    have hL0 : 0 ≤ L_R := by
      have h1 := φ.deriv1.norm0_nonneg
      have h2 := φ.deriv2.norm0_nonneg
      have h3 := φ.deriv3.norm0_nonneg
      have hR0' : 0 ≤ R := by linarith
      dsimp only [L_R]; positivity
    have hB0 : 0 ≤ B_Ψ := by
      have h1 := φ.deriv1.norm0_nonneg
      have h2 := φ.deriv2.norm0_nonneg
      dsimp only [B_Ψ]; positivity
    have hIntAbs : |∫ z, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ| ≤
        r * L_R * u r + 2 * B_Ψ * (∫ z in Bad, G (xDiag + r • z) ∂γ) := by
      have hIntSub : Integrable (fun z => (ψ z - ψ₀) * G (xDiag + r • z)) γ :=
        (hIntPsiG.sub (hIntG.const_mul ψ₀)).congr (ae_of_all _ fun z => (sub_mul (ψ z) ψ₀ _).symm)
      have hSplitInt : (∫ z, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ) =
          (∫ z in Badᶜ, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ) +
          (∫ z in Bad, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ) := by
        rw [← integral_add_compl hBadMeas hIntSub, add_comm]
      rw [hSplitInt]
      have hPartGood : |∫ z in Badᶜ, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ| ≤ r * L_R * u r := by
        calc |∫ z in Badᶜ, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ|
            = ‖∫ z in Badᶜ, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ z in Badᶜ, ‖(ψ z - ψ₀) * G (xDiag + r • z)‖ ∂γ := norm_integral_le_integral_norm _
          _ ≤ ∫ z in Badᶜ, (r * L_R) * G (xDiag + r • z) ∂γ := by
              refine setIntegral_mono_on hIntSub.norm.integrableOn (hIntG.const_mul _).integrableOn hBadMeas.compl
                fun z hz => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hGPos _)]
              exact mul_le_mul_of_nonneg_right (hGoodBound z hz) (hGPos _).le
          _ ≤ ∫ z, (r * L_R) * G (xDiag + r • z) ∂γ :=
              setIntegral_le_integral (hIntG.const_mul _) (ae_of_all _ fun z =>
                mul_nonneg (mul_nonneg hr.le hL0) (hGPos _).le)
          _ = r * L_R * u r := integral_const_mul _ _
      have hPartBad : |∫ z in Bad, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ| ≤
          2 * B_Ψ * (∫ z in Bad, G (xDiag + r • z) ∂γ) := by
        calc |∫ z in Bad, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ|
            = ‖∫ z in Bad, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ z in Bad, ‖(ψ z - ψ₀) * G (xDiag + r • z)‖ ∂γ := norm_integral_le_integral_norm _
          _ ≤ ∫ z in Bad, (2 * B_Ψ) * G (xDiag + r • z) ∂γ := by
              refine setIntegral_mono_on hIntSub.norm.integrableOn (hIntG.const_mul _).integrableOn
                hBadMeas fun z _ => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hGPos _)]
              have hP : |ψ z - ψ₀| ≤ 2 * B_Ψ := by
                have h1 : |ψ z| ≤ B_Ψ :=
                  abs_dysonPsi_le hk φ (finiteIncreasingEigenvalues (hermitianOfCoordinates (xDiag + r • z)))
                have h2 : |ψ₀| ≤ B_Ψ := abs_dysonPsi_le hk φ x.val
                exact (abs_sub _ _).trans (by linarith only [h1, h2])
              exact mul_le_mul_of_nonneg_right hP (hGPos _).le
          _ = 2 * B_Ψ * (∫ z in Bad, G (xDiag + r • z) ∂γ) := integral_const_mul _ _
      exact (abs_add_le _ _).trans (add_le_add hPartGood hPartBad)
    have hExpKill : (k : ℝ) ^ 2 * ((∫ z in Bad, G (xDiag + r • z) ∂γ) / u r) ≤ 1 := by
      have hRatio := (dysonGaussianShift_bad_ratio_le hk hkn x φ hr.le hr1).2
      have hNeg : -(M ^ 2 * (k : ℝ) ^ 2) ≤ -((k : ℝ) ^ 2) := by
        have hMsq1 : 1 ≤ M ^ 2 := by nlinarith [hM1]
        nlinarith [hMsq1, sq_nonneg (k : ℝ)]
      calc (k : ℝ) ^ 2 * ((∫ z in Bad, G (xDiag + r • z) ∂γ) / u r)
          ≤ (k : ℝ) ^ 2 * Real.exp (-(M ^ 2 * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hRatio (sq_nonneg _)
        _ ≤ (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hNeg) (sq_nonneg _)
        _ ≤ 1 := by
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
            have := Real.add_one_le_exp ((k : ℝ) ^ 2); linarith only [this]
    calc (2 * r * (k : ℝ) ^ 2 / u r) * |∫ z, (ψ z - ψ₀) * G (xDiag + r • z) ∂γ|
        ≤ (2 * r * (k : ℝ) ^ 2 / u r) *
            (r * L_R * u r + 2 * B_Ψ * (∫ z in Bad, G (xDiag + r • z) ∂γ)) :=
          mul_le_mul_of_nonneg_left hIntAbs (by positivity)
      _ = 2 * r ^ 2 * (k : ℝ) ^ 2 * L_R +
          4 * r * B_Ψ * ((k : ℝ) ^ 2 * ((∫ z in Bad, G (xDiag + r • z) ∂γ) / u r)) := by
          field_simp [(huPosStrict r).ne']; ring
      _ ≤ 2 * r ^ 2 * (k : ℝ) ^ 2 * L_R + 4 * r * B_Ψ * 1 := by gcongr
      _ = 2 * r ^ 2 * (k : ℝ) ^ 2 * L_R + 4 * r * B_Ψ := by ring
  -- Integrate the differential inequality on `[0, √Δt]` via `monotoneOn_of_deriv_nonneg` / `antitoneOn_of_deriv_nonpos`
  have hContU : Continuous u := by
    refine continuous_iff_continuousAt.mpr fun r₀ => ?_
    exact (hasDerivAt_gaussianShift_of_C2_bounded hCG0 hGCD hGB0 hGB1 hGB2 xDiag r₀).continuousAt
  have hContLog : Continuous (fun r => Real.log (u r)) :=
    hContU.log fun r => (huPosStrict r).ne'
  let S := Real.sqrt Δt
  have hS0 : 0 < S := Real.sqrt_pos.mpr hΔ
  have hS1 : S ≤ 1 := by
    dsimp only [S]; rw [Real.sqrt_le_one]; exact hΔ1
  have hu0 : Real.log (u 0) = 0 := by
    have h1 : u 0 = 1 := by
      dsimp only [u, G]; simp [c₀, measure_univ]
    rw [h1, Real.log_one]
  let E_fn (r : ℝ) : ℝ := (2 / 3 : ℝ) * (k : ℝ) ^ 2 * L_R * r ^ 3 + 2 * B_Ψ * r ^ 2
  have hEDeriv (r : ℝ) : HasDerivAt E_fn (2 * r ^ 2 * (k : ℝ) ^ 2 * L_R + 4 * r * B_Ψ) r := by
    have h1 := ((hasDerivAt_pow 3 r).const_mul ((2 / 3 : ℝ) * (k : ℝ) ^ 2 * L_R))
    have h2 := ((hasDerivAt_pow 2 r).const_mul (2 * B_Ψ))
    convert h1.add h2 using 1; ring
  let Main (r : ℝ) : ℝ := (k : ℝ) ^ 2 * r ^ 2 * dysonPsi φ k x.val
  have hMainDeriv (r : ℝ) : HasDerivAt Main (2 * r * (k : ℝ) ^ 2 * dysonPsi φ k x.val) r := by
    convert ((hasDerivAt_pow 2 r).const_mul ((k : ℝ) ^ 2)).mul_const (dysonPsi φ k x.val) using 1; ring
  have hUpper : Real.log (u S) - Main S ≤ E_fn S := by
    let h (r : ℝ) : ℝ := Real.log (u r) - Main r - E_fn r
    have hAnti : AntitoneOn h (Icc 0 S) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 S) ?_ ?_ ?_
      · exact ((hContLog.sub (continuous_const.mul (continuous_pow 2) |>.mul continuous_const)).sub
          ((continuous_const.mul (continuous_pow 3)).add (continuous_const.mul (continuous_pow 2)))).continuousOn
      · intro r hr
        rw [interior_Icc] at hr
        exact (((hLogDeriv r hr.1 (hr.2.le.trans hS1)).1.sub (hMainDeriv r)).sub (hEDeriv r)).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hD := ((hLogDeriv r hr.1 (hr.2.le.trans hS1)).1.sub (hMainDeriv r)).sub (hEDeriv r)
        change deriv ((fun q => Real.log (u q)) - Main - E_fn) r ≤ 0
        rw [hD.deriv]
        have hB := (abs_le.mp (hLogDeriv r hr.1 (hr.2.le.trans hS1)).2).2
        linarith only [hB]
    have h0S := hAnti ⟨le_rfl, hS0.le⟩ ⟨hS0.le, le_rfl⟩ hS0.le
    dsimp only [h, Main, E_fn] at h0S
    rw [hu0] at h0S
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul,
      sub_zero, add_zero] at h0S
    dsimp only [Main, E_fn]; linarith only [h0S]
  have hLower : -E_fn S ≤ Real.log (u S) - Main S := by
    let h (r : ℝ) : ℝ := Real.log (u r) - Main r + E_fn r
    have hMono : MonotoneOn h (Icc 0 S) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 S) ?_ ?_ ?_
      · exact ((hContLog.sub (continuous_const.mul (continuous_pow 2) |>.mul continuous_const)).add
          ((continuous_const.mul (continuous_pow 3)).add (continuous_const.mul (continuous_pow 2)))).continuousOn
      · intro r hr
        rw [interior_Icc] at hr
        exact (((hLogDeriv r hr.1 (hr.2.le.trans hS1)).1.sub (hMainDeriv r)).add (hEDeriv r)).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hD := ((hLogDeriv r hr.1 (hr.2.le.trans hS1)).1.sub (hMainDeriv r)).add (hEDeriv r)
        change 0 ≤ deriv ((fun q => Real.log (u q)) - Main + E_fn) r
        rw [hD.deriv]
        have hB := (abs_le.mp (hLogDeriv r hr.1 (hr.2.le.trans hS1)).2).1
        linarith only [hB]
    have h0S := hMono ⟨le_rfl, hS0.le⟩ ⟨hS0.le, le_rfl⟩ hS0.le
    dsimp only [h, Main, E_fn] at h0S
    rw [hu0] at h0S
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul,
      sub_zero, add_zero] at h0S
    dsimp only [Main, E_fn]; linarith only [h0S]
  have hSsq : S ^ 2 = Δt := Real.sq_sqrt hΔ.le
  have hS3 : S ^ 3 = Δt ^ (3 / 2 : ℝ) := by
    calc S ^ 3 = S ^ 2 * S := by ring
      _ = Δt * Δt ^ (1 / 2 : ℝ) := by rw [hSsq]; dsimp only [S]; rw [Real.sqrt_eq_rpow]
      _ = Δt ^ (1 + 1 / 2 : ℝ) := by rw [Real.rpow_add hΔ, Real.rpow_one]
      _ = Δt ^ (3 / 2 : ℝ) := by norm_num
  have hUEq' := huEq S hS0
  rw [hSsq] at hUEq'
  rw [← hUEq']
  have hMainEq : Main S = (k : ℝ) ^ 2 * Δt * dysonPsi φ k x.val := by dsimp only [Main]; rw [hSsq]
  have hErrEq : E_fn S = (k : ℝ) ^ 2 * dysonOneStepErr M Δt φ + dysonOneStepTailErr M Δt φ := by
    dsimp only [E_fn, dysonOneStepErr, dysonOneStepTailErr, L_R, B_Ψ, R]; rw [hSsq, hS3]; ring
  rw [← hMainEq, ← hErrEq]
  exact abs_le.mpr ⟨hLower, hUpper⟩

/-! ### Part 5: Multi-step Dyson chain, bridge disintegration, unconditioned & tilted LDP upper bounds -/

/-- Recursive density of the `N`-step Dyson Markov chain with time step `Δ` starting at `x₀`. -/
def dysonChainDensity {n : ℕ} (Δ : ℝ) (x₀ : Fin n → ℝ) :
    (N : ℕ) → (Fin N → Fin n → ℝ) → ℝ≥0∞
  | 0, _ => 1
  | N + 1, z =>
      (if StrictMono (z 0) then ENNReal.ofReal (chamberHeatDensity Δ x₀ (z 0)) else 0) *
        dysonChainDensity Δ (z 0) N (fun i => z i.succ)

theorem measurable_dysonChainDensity {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ (N : ℕ), Measurable (fun p : (Fin n → ℝ) × (Fin N → Fin n → ℝ) =>
      dysonChainDensity Δ p.1 N p.2)
  | 0 => measurable_const
  | N + 1 => by
    have hHead : Measurable (fun p : (Fin n → ℝ) × (Fin (N + 1) → Fin n → ℝ) =>
        if StrictMono (p.2 0) then ENNReal.ofReal (chamberHeatDensity Δ p.1 (p.2 0)) else 0) := by
      have hSet : MeasurableSet {p : (Fin n → ℝ) × (Fin (N + 1) → Fin n → ℝ) | StrictMono (p.2 0)} := by
        change MeasurableSet (((fun f : Fin (N + 1) → Fin n → ℝ => f 0) ∘ Prod.snd) ⁻¹' strictChamber n)
        exact ((measurable_pi_apply (0 : Fin (N + 1))).comp measurable_snd) (isOpen_strictChamber n).measurableSet
      have hDens : Measurable (fun p : (Fin n → ℝ) × (Fin (N + 1) → Fin n → ℝ) =>
          ENNReal.ofReal (chamberHeatDensity Δ p.1 (p.2 0))) := by
        change Measurable (fun p : (Fin n → ℝ) × (Fin (N + 1) → Fin n → ℝ) =>
          ENNReal.ofReal (normalizedHeatKernel Δ p.1 (p.2 0) * (Matrix.vandermonde (p.2 0)).det ^ 2))
        have hCont : Continuous (fun p : (Fin n → ℝ) × (Fin (N + 1) → Fin n → ℝ) =>
            normalizedHeatKernel Δ p.1 (p.2 0) * (Matrix.vandermonde (p.2 0)).det ^ 2) :=
          ((continuous_normalizedHeatKernel_endpoints hΔ).comp
            (continuous_fst.prodMk ((continuous_apply (0 : Fin (N + 1))).comp continuous_snd))).mul
            ((continuous_vandermonde_det.comp
              ((continuous_apply (0 : Fin (N + 1))).comp continuous_snd)).pow 2)
        exact hCont.measurable.ennreal_ofReal
      exact Measurable.ite hSet hDens measurable_const
    have hEval0 : Measurable (fun p : (Fin n → ℝ) × (Fin (N + 1) → Fin n → ℝ) => p.2 0) :=
      (measurable_pi_apply (0 : Fin (N + 1)) : Measurable fun f : Fin (N + 1) → Fin n → ℝ => f 0).comp measurable_snd
    have hEvalTail : Measurable (fun p : (Fin n → ℝ) × (Fin (N + 1) → Fin n → ℝ) => fun i : Fin N => p.2 i.succ) :=
      Measurable.of_eval fun i : Fin N =>
        (measurable_pi_apply i.succ : Measurable fun f : Fin (N + 1) → Fin n → ℝ => f i.succ).comp measurable_snd
    have hTail : Measurable (fun p : (Fin n → ℝ) × (Fin (N + 1) → Fin n → ℝ) =>
        dysonChainDensity Δ (p.2 0) N (fun i => p.2 i.succ)) :=
      (measurable_dysonChainDensity hΔ N).comp (hEval0.prodMk hEvalTail)
    exact hHead.mul hTail

/-- The `N`-step Dyson Markov chain measure on `Fin N → Fin n → ℝ` with step `Δ > 0`. -/
def dysonChainMeasure {n : ℕ} (N : ℕ) (Δ : ℝ) (x₀ : Fin n → ℝ) :
    Measure (Fin N → Fin n → ℝ) :=
  (volume : Measure (Fin N → Fin n → ℝ)).withDensity (dysonChainDensity Δ x₀ N)

theorem lintegral_dysonChainMeasure_zero {n : ℕ} (Δ : ℝ) (x₀ : Fin n → ℝ)
    (g : (Fin 0 → Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ z, g z ∂dysonChainMeasure 0 Δ x₀) = g Fin.elim0 := by
  haveI : Unique (Fin 0 → Fin n → ℝ) := Pi.uniqueOfIsEmpty _
  have hVol : (volume : Measure (Fin 0 → Fin n → ℝ)) univ = 1 := by simp [MeasureTheory.volume_pi]
  have hD0 : dysonChainDensity Δ x₀ 0 = 1 := rfl
  unfold dysonChainMeasure
  rw [hD0, withDensity_one]
  have hConst : g = fun _ => g Fin.elim0 := by funext z; congr 1; exact Subsingleton.elim z Fin.elim0
  rw [hConst, lintegral_const, hVol, mul_one]

theorem lintegral_dysonChainMeasure_succ {n N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (x₀ : closedChamber n)
    (g : (Fin (N + 1) → Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g z ∂dysonChainMeasure (N + 1) Δ x₀.val) =
      ∫⁻ x₁, (∫⁻ z', g (Fin.cons x₁ z') ∂dysonChainMeasure N Δ x₁)
        ∂dysonMotionMeasure Δ x₀ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Fin n → ℝ) 0
  have hv : MeasurePreserving e volume
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin N → Fin n → ℝ))) :=
    volume_preserving_piFinSuccAbove _ _
  have hDensM : Measurable (dysonChainDensity Δ x₀.val (N + 1)) :=
    (measurable_dysonChainDensity hΔ (N + 1)).comp (measurable_const.prodMk measurable_id)
  unfold dysonChainMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hDensM hg]
  let F (p : (Fin n → ℝ) × (Fin N → Fin n → ℝ)) : ℝ≥0∞ :=
    (if StrictMono p.1 then ENNReal.ofReal (chamberHeatDensity Δ x₀.val p.1) else 0) *
      (dysonChainDensity Δ p.1 N p.2 * g (Fin.cons p.1 p.2))
  have hConsMeas : Measurable (fun p : (Fin n → ℝ) × (Fin N → Fin n → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (N + 1) → Fin n → ℝ)) := by
    refine Measurable.of_eval fun i => ?_
    refine Fin.cases (motive := fun i => Measurable (fun p : (Fin n → ℝ) × (Fin N → Fin n → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (N + 1) → Fin n → ℝ) i)) ?_ ?_ i
    · simpa using measurable_fst
    · intro j; simpa only [Function.comp_def] using! (measurable_pi_apply j).comp measurable_snd
  have hHeadM : Measurable (fun p : (Fin n → ℝ) × (Fin N → Fin n → ℝ) =>
      if StrictMono p.1 then ENNReal.ofReal (chamberHeatDensity Δ x₀.val p.1) else 0) :=
    Measurable.ite (measurable_fst (isOpen_strictChamber n).measurableSet)
      ((measurable_chamberHeatDensity hΔ x₀.val).ennreal_ofReal.comp measurable_fst) measurable_const
  have hFMeas : Measurable F :=
    hHeadM.mul ((measurable_dysonChainDensity hΔ N).mul (hg.comp hConsMeas))
  have hEq : (fun z : Fin (N + 1) → Fin n → ℝ => dysonChainDensity Δ x₀.val (N + 1) z * g z) =
      fun z => F (e z) := by
    funext z
    have hCons : Fin.cons (z 0) (fun i : Fin N => z i.succ) = z := by
      funext i; refine Fin.cases rfl (fun j => rfl) i
    change (if StrictMono (z 0) then ENNReal.ofReal (chamberHeatDensity Δ x₀.val (z 0)) else 0) *
      dysonChainDensity Δ (z 0) N (fun i => z i.succ) * g z = _
    dsimp only [F, e]
    change _ = (if StrictMono (z 0) then ENNReal.ofReal (chamberHeatDensity Δ x₀.val (z 0)) else 0) *
      (dysonChainDensity Δ (z 0) N (fun i => z i.succ) * g (Fin.cons (z 0) (fun i => z i.succ)))
    rw [hCons, mul_assoc]
  simp_rw [Pi.mul_apply]
  rw [hEq, ← hv.lintegral_map_equiv F e, lintegral_prod _ hFMeas.aemeasurable]
  -- Evaluate outer integral against `dysonMotionMeasure Δ x₀`
  have hInnerM : Measurable (fun x₁ : Fin n → ℝ =>
      ∫⁻ z' : Fin N → Fin n → ℝ, dysonChainDensity Δ x₁ N z' * g (Fin.cons x₁ z')) :=
    ((measurable_dysonChainDensity hΔ N).mul (hg.comp hConsMeas)).lintegral_prod_right'
  have hInnerEq (x₁ : Fin n → ℝ) :
      (∫⁻ z' : Fin N → Fin n → ℝ, g (Fin.cons x₁ z') ∂(volume.withDensity (dysonChainDensity Δ x₁ N))) =
        ∫⁻ z' : Fin N → Fin n → ℝ, dysonChainDensity Δ x₁ N z' * g (Fin.cons x₁ z') := by
    have hD1 : Measurable (dysonChainDensity Δ x₁ N) :=
      (measurable_dysonChainDensity hΔ N).comp (measurable_const.prodMk measurable_id)
    have hG1 : Measurable (fun z' => g (Fin.cons x₁ z')) := hg.comp (hConsMeas.comp (measurable_const.prodMk measurable_id))
    exact lintegral_withDensity_eq_lintegral_mul _ hD1 hG1
  simp_rw [hInnerEq]
  unfold dysonMotionMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_chamberHeatDensity hΔ x₀.val).ennreal_ofReal hInnerM,
    ← lintegral_indicator (isOpen_strictChamber n).measurableSet]
  apply lintegral_congr; intro x₁
  dsimp only [F]
  have hM : Measurable (fun z' : Fin N → Fin n → ℝ => dysonChainDensity Δ x₁ N z' * g (Fin.cons x₁ z')) :=
    ((measurable_dysonChainDensity hΔ N).comp (measurable_const.prodMk measurable_id)).mul
      (hg.comp (hConsMeas.comp (measurable_const.prodMk measurable_id)))
  rw [lintegral_const_mul (μ := volume)
    (if StrictMono x₁ then ENNReal.ofReal (chamberHeatDensity Δ x₀.val x₁) else 0) hM]
  by_cases hx₁ : x₁ ∈ strictChamber n
  · have hS : StrictMono x₁ := hx₁
    rw [if_pos hS, Set.indicator_of_mem hx₁, Pi.mul_apply]
  · have hNS : ¬ StrictMono x₁ := hx₁
    rw [if_neg hNS, zero_mul, Set.indicator_of_notMem hx₁]

theorem dysonChainMeasure_isProbability {n : ℕ} :
    ∀ (N : ℕ) {Δ : ℝ} (_hΔ : 0 < Δ) (x₀ : closedChamber n),
      IsProbabilityMeasure (dysonChainMeasure N Δ x₀.val)
  | 0, Δ, _, x₀ => ⟨by
      rw [← lintegral_one, lintegral_dysonChainMeasure_zero]⟩
  | N + 1, Δ, hΔ, x₀ => ⟨by
      rw [← lintegral_one, lintegral_dysonChainMeasure_succ hΔ x₀ (fun _ => 1) measurable_const]
      haveI := dysonMotionMeasure_isProbability hΔ x₀
      have hAE : ∀ᵐ x₁ ∂dysonMotionMeasure Δ x₀,
          (∫⁻ _ : Fin N → Fin n → ℝ, (1 : ℝ≥0∞) ∂dysonChainMeasure N Δ x₁) = 1 := by
        filter_upwards [ae_strictMono_dysonMotionMeasure Δ x₀] with x₁ hx₁
        haveI := dysonChainMeasure_isProbability N hΔ ⟨x₁, hx₁.monotone⟩
        rw [lintegral_one, measure_univ]
      rw [lintegral_congr_ae hAE, lintegral_one, measure_univ]⟩

theorem dysonChainMeasure_strict_ae {n : ℕ} :
    ∀ (N : ℕ) {Δ : ℝ} (_hΔ : 0 < Δ) (x₀ : closedChamber n),
      ∀ᵐ z ∂dysonChainMeasure N Δ x₀.val, ∀ j : Fin N, StrictMono (z j)
  | 0, _, _, _ => ae_of_all _ fun _ j => Fin.elim0 j
  | N + 1, Δ, hΔ, x₀ => by
      let S : Set (Fin (N + 1) → Fin n → ℝ) := {z | ∀ j : Fin (N + 1), StrictMono (z j)}
      have hSMeas : MeasurableSet S := by
        have hEq : S = ⋂ j : Fin (N + 1), (fun z : Fin (N + 1) → Fin n → ℝ => z j) ⁻¹' strictChamber n := by
          ext z; simp [S, strictChamber]
        rw [hEq]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (isOpen_strictChamber n).measurableSet
      rw [ae_iff]
      change dysonChainMeasure (N + 1) Δ x₀.val Sᶜ = 0
      rw [← lintegral_indicator_one hSMeas.compl]
      change (∫⁻ z, Sᶜ.indicator (fun _ => (1 : ℝ≥0∞)) z ∂dysonChainMeasure (N + 1) Δ x₀.val) = 0
      rw [lintegral_dysonChainMeasure_succ hΔ x₀ _ (measurable_const.indicator hSMeas.compl)]
      have hZero : ∀ᵐ x₁ ∂dysonMotionMeasure Δ x₀,
          (∫⁻ z', Sᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (Fin.cons x₁ z') ∂dysonChainMeasure N Δ x₁) = 0 := by
        filter_upwards [ae_strictMono_dysonMotionMeasure Δ x₀] with x₁ hx₁
        have hAE := dysonChainMeasure_strict_ae N hΔ ⟨x₁, hx₁.monotone⟩
        refine (lintegral_eq_zero_iff ?_).mpr ?_
        · exact (measurable_const.indicator hSMeas.compl).comp (by
            refine Measurable.of_eval fun i => ?_
            refine Fin.cases (motive := fun i => Measurable (fun z' : Fin N → Fin n → ℝ =>
              (Fin.cons x₁ z' : Fin (N + 1) → Fin n → ℝ) i))
              (by simpa using measurable_const) (fun j => by simpa using measurable_pi_apply j) i)
        · filter_upwards [hAE] with z' hz'
          have hIn : Fin.cons x₁ z' ∈ S := fun j => Fin.cases hx₁ hz' j
          simp [hIn]
      rw [lintegral_congr_ae hZero, lintegral_zero]

/-- Subsampling a fine mesh of size `N * r - 1` (`r ≥ 1`, `N ≥ 1`) onto the coarse mesh of size `N - 1`. -/
def submeshSelect {n : ℕ} (N r : ℕ) (hr : 0 < r) (z : Fin (N * r - 1) → Fin n → ℝ) :
    Fin (N - 1) → Fin n → ℝ :=
  fun j => z ⟨(j.val + 1) * r - 1, by
    have hj : j.val + 1 < N := by omega
    have hMul : (j.val + 1) * r < N * r := Nat.mul_lt_mul_of_pos_right hj hr
    have hPos : 0 < (j.val + 1) * r := Nat.mul_pos (Nat.succ_pos _) hr
    omega⟩

theorem measurable_submeshSelect {n : ℕ} (N r : ℕ) (hr : 0 < r) :
    Measurable (submeshSelect (n := n) N r hr) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem chamberHeatChain_piCongrLeft {n : ℕ} (Δ : ℝ) (x y : Fin n → ℝ)
    {a b : ℕ} (h : a = b) (z : Fin a → Fin n → ℝ) :
    chamberHeatChain Δ x y a z =
      chamberHeatChain Δ x y b (MeasurableEquiv.piCongrLeft (fun _ => Fin n → ℝ) (finCongr h) z) := by
  subst h; rfl

private theorem dysonChainDensity_cast {n : ℕ} (Δ : ℝ) (x₀ : Fin n → ℝ)
    {a b : ℕ} (h : a = b) (z : Fin a → Fin n → ℝ) (w : Fin b → Fin n → ℝ)
    (hzw : ∀ i : Fin a, z i = w (finCongr h i)) :
    dysonChainDensity Δ x₀ a z = dysonChainDensity Δ x₀ b w := by
  subst h; congr 1; funext i; exact hzw i

/-- Marginalizing out the `r - 1` intermediate points in every subinterval of a subdivided
`chamberHeatChain` recovers the coarse `chamberHeatChain`. -/
theorem lintegral_chamberHeatChain_submesh {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (r : ℕ) (hr : 0 < r) :
    ∀ (N : ℕ) (hN : 0 < N) (x y : Fin n → ℝ)
      (g : (Fin (N - 1) → Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g),
      (∫⁻ z : Fin (N * r - 1) → Fin n → ℝ,
        chamberHeatChain (Δ / (r : ℝ)) x y (N * r - 1) z * g (submeshSelect N r hr z)) =
      ∫⁻ w : Fin (N - 1) → Fin n → ℝ, chamberHeatChain Δ x y (N - 1) w * g w := by
  intro N
  induction N with
  | zero => intro hN; omega
  | succ m ih =>
    intro _ x y g hg
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hΔr : 0 < Δ / (r : ℝ) := div_pos hΔ hrR
    have hrMul : (r : ℝ) * (Δ / (r : ℝ)) = Δ := mul_div_cancel₀ Δ hrR.ne'
    cases m with
    | zero =>
      -- `N = 1`: `N - 1 = 0`, `N * r - 1 = r - 1`
      haveI : Unique (Fin 0 → Fin n → ℝ) := Pi.uniqueOfIsEmpty _
      have hConst (z : Fin (1 * r - 1) → Fin n → ℝ) : submeshSelect 1 r hr z = Fin.elim0 :=
        Subsingleton.elim _ _
      simp_rw [hConst]
      have hM : Measurable (fun z : Fin (1 * r - 1) → Fin n → ℝ =>
          chamberHeatChain (Δ / (r : ℝ)) x y (1 * r - 1) z) :=
        measurable_chamberHeatChain measurable_const measurable_const measurable_id
      rw [lintegral_mul_const _ hM, lintegral_chamberHeatChain hΔr]
      have hEqR : ((1 * r - 1 + 1 : ℕ) : ℝ) * (Δ / (r : ℝ)) = Δ := by
        have h1 : 1 * r - 1 + 1 = r := by omega
        rw [h1, hrMul]
      rw [hEqR]
      have hVol : (volume : Measure (Fin 0 → Fin n → ℝ)) univ = 1 := by simp [MeasureTheory.volume_pi]
      have hRHS : (fun w : Fin 0 → Fin n → ℝ => chamberHeatChain Δ x y 0 w * g w) =
          fun _ => chamberHeat Δ x y * g Fin.elim0 := by
        funext w; rw [Subsingleton.elim w Fin.elim0]; rfl
      rw [hRHS, lintegral_const, hVol, mul_one]
    | succ m =>
      -- `N = m + 2`: split `(m + 2) * r - 1 = k2 + k1 + 1` where `k1 = r - 1, k2 = (m + 1) * r - 1`
      let k1 : ℕ := r - 1
      let k2 : ℕ := (m + 1) * r - 1
      have hSplitChain : ∀ (a b : ℕ) (x y : Fin n → ℝ)
          (h : (Fin n → ℝ) → (Fin b → Fin n → ℝ) → ℝ≥0∞),
          Measurable (Function.uncurry h) →
          (∫⁻ z : Fin (b + a + 1) → Fin n → ℝ,
            chamberHeatChain (Δ / (r : ℝ)) x y (b + a + 1) z *
              h (z ⟨a, by omega⟩) (fun j => z ⟨a + 1 + j.val, by omega⟩)) =
          ∫⁻ u : Fin n → ℝ, chamberHeat (((a + 1 : ℕ) : ℝ) * (Δ / (r : ℝ))) x u *
            ∫⁻ v : Fin b → Fin n → ℝ, chamberHeatChain (Δ / (r : ℝ)) u y b v * h u v := by
        intro a
        induction a with
        | zero =>
          intro b x y h hh
          let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (b + 1) => Fin n → ℝ) 0
          let F (p : (Fin n → ℝ) × (Fin b → Fin n → ℝ)) : ℝ≥0∞ :=
            chamberHeat (Δ / (r : ℝ)) x p.1 * (chamberHeatChain (Δ / (r : ℝ)) p.1 y b p.2 * h p.1 p.2)
          have hF : Measurable F := (measurable_chamberHeat_comp measurable_const measurable_fst).mul
            ((measurable_chamberHeatChain measurable_fst measurable_const measurable_snd).mul hh)
          have hv : MeasurePreserving e0 volume
              ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin b → Fin n → ℝ))) :=
            volume_preserving_piFinSuccAbove _ _
          have hEq : (fun z : Fin (b + 1) → Fin n → ℝ =>
              chamberHeatChain (Δ / (r : ℝ)) x y (b + 1) z *
                h (z ⟨0, by omega⟩) (fun j => z ⟨0 + 1 + j.val, by omega⟩)) = fun z => F (e0 z) := by
            funext z
            have h0 : (⟨0, by omega⟩ : Fin (b + 1)) = 0 := rfl
            have hS (j : Fin b) : (⟨0 + 1 + j.val, by omega⟩ : Fin (b + 1)) = j.succ :=
              Fin.ext (by simp [Nat.add_comm])
            simp_rw [h0, hS]
            change (chamberHeat (Δ / (r : ℝ)) x (z 0) * chamberHeatChain (Δ / (r : ℝ)) (z 0) y b (fun j => z j.succ)) *
              h (z 0) (fun j => z j.succ) = _
            dsimp only [F, e0]
            change _ = chamberHeat (Δ / (r : ℝ)) x (z 0) *
              (chamberHeatChain (Δ / (r : ℝ)) (z 0) y b (fun j => z j.succ) * h (z 0) (fun j => z j.succ))
            rw [mul_assoc]
          change (∫⁻ z : Fin (b + 1) → Fin n → ℝ,
            chamberHeatChain (Δ / (r : ℝ)) x y (b + 1) z *
              h (z ⟨0, by omega⟩) (fun j => z ⟨0 + 1 + j.val, by omega⟩)) = _
          rw [hEq, ← hv.lintegral_map_equiv F e0, lintegral_prod _ hF.aemeasurable]
          apply lintegral_congr; intro u
          have hM : Measurable (fun v => chamberHeatChain (Δ / (r : ℝ)) u y b v * h u v) :=
            (measurable_chamberHeatChain measurable_const measurable_const measurable_id).mul
              (hh.comp (measurable_const.prodMk measurable_id))
          dsimp only [F]
          rw [lintegral_const_mul _ hM]; simp
        | succ a iha =>
          intro b x y h hh
          let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((b + a + 1) + 1) => Fin n → ℝ) 0
          have hv : MeasurePreserving e0 volume
              ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin (b + a + 1) → Fin n → ℝ))) :=
            volume_preserving_piFinSuccAbove _ _
          let F (p : (Fin n → ℝ) × (Fin (b + a + 1) → Fin n → ℝ)) : ℝ≥0∞ :=
            chamberHeat (Δ / (r : ℝ)) x p.1 *
              (chamberHeatChain (Δ / (r : ℝ)) p.1 y (b + a + 1) p.2 *
                h (p.2 ⟨a, by omega⟩) (fun j => p.2 ⟨a + 1 + j.val, by omega⟩))
          have hF : Measurable F := (measurable_chamberHeat_comp measurable_const measurable_fst).mul
            ((measurable_chamberHeatChain measurable_fst measurable_const measurable_snd).mul
              (hh.comp (((measurable_pi_apply _).comp measurable_snd).prodMk
                (Measurable.of_eval fun j => (measurable_pi_apply _).comp measurable_snd))))
          have hEq : (fun z : Fin ((b + a + 1) + 1) → Fin n → ℝ =>
              chamberHeatChain (Δ / (r : ℝ)) x y ((b + a + 1) + 1) z *
                h (z ⟨a + 1, by omega⟩) (fun j => z ⟨a + 1 + 1 + j.val, by omega⟩)) = fun z => F (e0 z) := by
            funext z
            change (chamberHeat (Δ / (r : ℝ)) x (z 0) *
                chamberHeatChain (Δ / (r : ℝ)) (z 0) y (b + a + 1) (fun j => z j.succ)) *
              h (z ⟨a + 1, by omega⟩) (fun j => z ⟨a + 1 + 1 + j.val, by omega⟩) = _
            have hA : (⟨a + 1, by omega⟩ : Fin ((b + a + 1) + 1)) = (⟨a, by omega⟩ : Fin (b + a + 1)).succ :=
              Fin.ext rfl
            have hJ (j : Fin b) : (⟨a + 1 + 1 + j.val, by omega⟩ : Fin ((b + a + 1) + 1)) =
                (⟨a + 1 + j.val, by omega⟩ : Fin (b + a + 1)).succ :=
              Fin.ext (by simp; omega)
            simp_rw [hA, hJ]
            dsimp only [F, e0]
            change _ = chamberHeat (Δ / (r : ℝ)) x (z 0) *
              (chamberHeatChain (Δ / (r : ℝ)) (z 0) y (b + a + 1) (fun j => z j.succ) *
                h (z (⟨a, by omega⟩ : Fin (b + a + 1)).succ)
                  (fun j => z (⟨a + 1 + j.val, by omega⟩ : Fin (b + a + 1)).succ))
            rw [mul_assoc]
          change (∫⁻ z : Fin ((b + a + 1) + 1) → Fin n → ℝ,
            chamberHeatChain (Δ / (r : ℝ)) x y ((b + a + 1) + 1) z *
              h (z ⟨a + 1, by omega⟩) (fun j => z ⟨a + 1 + 1 + j.val, by omega⟩)) = _
          rw [hEq, ← hv.lintegral_map_equiv F e0, lintegral_prod _ hF.aemeasurable]
          have hInner (w : Fin n → ℝ) : (∫⁻ p2, F (w, p2)) =
              chamberHeat (Δ / (r : ℝ)) x w * ∫⁻ u, chamberHeat (((a + 1 : ℕ) : ℝ) * (Δ / (r : ℝ))) w u *
                ∫⁻ v, chamberHeatChain (Δ / (r : ℝ)) u y b v * h u v := by
            dsimp only [F]
            have hH2 : Measurable (fun p2 : Fin (b + a + 1) → Fin n → ℝ =>
                h (p2 ⟨a, by omega⟩) (fun j => p2 ⟨a + 1 + j.val, by omega⟩)) := by
              change Measurable ((Function.uncurry h) ∘ fun p2 : Fin (b + a + 1) → Fin n → ℝ =>
                (p2 ⟨a, by omega⟩, fun j : Fin b => p2 ⟨a + 1 + j.val, by omega⟩))
              exact hh.comp ((measurable_pi_apply (⟨a, by omega⟩ : Fin (b + a + 1))).prodMk
                (Measurable.of_eval fun j : Fin b => measurable_pi_apply (⟨a + 1 + j.val, by omega⟩ : Fin (b + a + 1))))
            have hM : Measurable (fun p2 : Fin (b + a + 1) → Fin n → ℝ =>
                chamberHeatChain (Δ / (r : ℝ)) w y (b + a + 1) p2 *
                  h (p2 ⟨a, by omega⟩) (fun j => p2 ⟨a + 1 + j.val, by omega⟩)) :=
              (measurable_chamberHeatChain measurable_const measurable_const measurable_id).mul hH2
            rw [lintegral_const_mul _ hM, iha b w y h hh]
          simp_rw [hInner]
          let T (w u : Fin n → ℝ) : ℝ≥0∞ :=
            chamberHeat (Δ / (r : ℝ)) x w *
              (chamberHeat (((a + 1 : ℕ) : ℝ) * (Δ / (r : ℝ))) w u *
                ∫⁻ v, chamberHeatChain (Δ / (r : ℝ)) u y b v * h u v)
          have hVint : Measurable (fun u : Fin n → ℝ => ∫⁻ v, chamberHeatChain (Δ / (r : ℝ)) u y b v * h u v) :=
            ((measurable_chamberHeatChain measurable_fst measurable_const measurable_snd).mul hh).lintegral_prod_right'
          have hT : Measurable (Function.uncurry T) :=
            (measurable_chamberHeat_comp measurable_const measurable_fst).mul
              ((measurable_chamberHeat_comp measurable_fst measurable_snd).mul (hVint.comp measurable_snd))
          have hSwap : (∫⁻ w, chamberHeat (Δ / (r : ℝ)) x w * ∫⁻ u,
              chamberHeat (((a + 1 : ℕ) : ℝ) * (Δ / (r : ℝ))) w u *
                ∫⁻ v, chamberHeatChain (Δ / (r : ℝ)) u y b v * h u v) =
              ∫⁻ u, ∫⁻ w, T w u := by
            rw [← lintegral_lintegral_swap hT.aemeasurable]
            apply lintegral_congr; intro w
            have hM : Measurable (fun u : Fin n → ℝ =>
                chamberHeat (((a + 1 : ℕ) : ℝ) * (Δ / (r : ℝ))) w u *
                  ∫⁻ v, chamberHeatChain (Δ / (r : ℝ)) u y b v * h u v) :=
              (measurable_chamberHeat_comp measurable_const measurable_id).mul hVint
            rw [lintegral_const_mul _ hM]
          rw [hSwap]
          apply lintegral_congr; intro u
          have hPull : (fun w => T w u) = fun w =>
              (chamberHeat (Δ / (r : ℝ)) x w * chamberHeat (((a + 1 : ℕ) : ℝ) * (Δ / (r : ℝ))) w u) *
                ∫⁻ v, chamberHeatChain (Δ / (r : ℝ)) u y b v * h u v := by
            funext w; dsimp only [T]; ring
          have hM : Measurable (fun w : Fin n → ℝ =>
              chamberHeat (Δ / (r : ℝ)) x w * chamberHeat (((a + 1 : ℕ) : ℝ) * (Δ / (r : ℝ))) w u) :=
            (measurable_chamberHeat_comp measurable_const measurable_id).mul
              (measurable_chamberHeat_comp measurable_id measurable_const)
          rw [hPull, lintegral_mul_const _ hM,
            lintegral_chamberHeat_mul hΔr (by positivity)]
          congr 2; push_cast; ring
      -- Apply `hSplitChain k1 k2` to `(m + 2) * r - 1 = k2 + k1 + 1`
      have hLenEq : (m + 2) * r - 1 = k2 + k1 + 1 := by
        dsimp only [k1, k2]
        have h1 : (m + 2) * r = r + (m + 1) * r := by ring
        have h2 : 0 < (m + 1) * r := Nat.mul_pos (Nat.succ_pos m) hr
        omega
      let eEq : (Fin ((m + 2) * r - 1) → Fin n → ℝ) ≃ᵐ (Fin (k2 + k1 + 1) → Fin n → ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ => Fin n → ℝ) (finCongr hLenEq)
      have hvEq : MeasurePreserving eEq volume volume :=
        volume_measurePreserving_piCongrLeft (fun _ : Fin (k2 + k1 + 1) => Fin n → ℝ) (finCongr hLenEq)
      let hTail (u : Fin n → ℝ) (v : Fin k2 → Fin n → ℝ) : ℝ≥0∞ :=
        g (Fin.cons u (submeshSelect (m + 1) r hr v))
      have hhTail : Measurable (Function.uncurry hTail) := by
        refine hg.comp (Measurable.of_eval fun i => ?_)
        refine Fin.cases (motive := fun i => Measurable (fun p : (Fin n → ℝ) × (Fin k2 → Fin n → ℝ) =>
          (Fin.cons p.1 (submeshSelect (m + 1) r hr p.2) : Fin (m + 1) → Fin n → ℝ) i))
          (by simpa using measurable_fst) (fun j => ?_) i
        simpa only [Function.comp_def] using! ((measurable_pi_apply j).comp (measurable_submeshSelect (m + 1) r hr)).comp measurable_snd
      have hRewrite : (∫⁻ z : Fin ((m + 2) * r - 1) → Fin n → ℝ,
          chamberHeatChain (Δ / (r : ℝ)) x y ((m + 2) * r - 1) z * g (submeshSelect (m + 2) r hr z)) =
          ∫⁻ z : Fin (k2 + k1 + 1) → Fin n → ℝ,
            chamberHeatChain (Δ / (r : ℝ)) x y (k2 + k1 + 1) z *
              hTail (z ⟨k1, by omega⟩) (fun j => z ⟨k1 + 1 + j.val, by omega⟩) := by
        let G2 (w : Fin (k2 + k1 + 1) → Fin n → ℝ) : ℝ≥0∞ :=
          chamberHeatChain (Δ / (r : ℝ)) x y (k2 + k1 + 1) w *
            hTail (w ⟨k1, by omega⟩) (fun j => w ⟨k1 + 1 + j.val, by omega⟩)
        rw [show (∫⁻ z : Fin (k2 + k1 + 1) → Fin n → ℝ,
            chamberHeatChain (Δ / (r : ℝ)) x y (k2 + k1 + 1) z *
              hTail (z ⟨k1, by omega⟩) (fun j => z ⟨k1 + 1 + j.val, by omega⟩)) =
            ∫⁻ z : Fin ((m + 2) * r - 1) → Fin n → ℝ, G2 (eEq z) from hvEq.lintegral_map_equiv G2 eEq]
        apply lintegral_congr; intro z
        dsimp only [G2]
        have hC : chamberHeatChain (Δ / (r : ℝ)) x y ((m + 2) * r - 1) z =
            chamberHeatChain (Δ / (r : ℝ)) x y (k2 + k1 + 1) (eEq z) :=
          chamberHeatChain_piCongrLeft (Δ / (r : ℝ)) x y hLenEq z
        have hS : submeshSelect (m + 2) r hr z =
            Fin.cons (eEq z ⟨k1, by omega⟩) (submeshSelect (m + 1) r hr (fun j => eEq z ⟨k1 + 1 + j.val, by omega⟩)) := by
          funext i
          refine Fin.cases ?_ ?_ i
          · change z ⟨(0 + 1) * r - 1, _⟩ = z ⟨k1, _⟩
            congr 1; ext; dsimp only [k1]; omega
          · intro j
            change z ⟨(j.val + 1 + 1) * r - 1, _⟩ = z ⟨k1 + 1 + ((j.val + 1) * r - 1), _⟩
            congr 1; ext; dsimp only [k1]
            have h1 : (j.val + 1 + 1) * r = r + (j.val + 1) * r := by ring
            have h2 : 0 < (j.val + 1) * r := Nat.mul_pos (Nat.succ_pos _) hr
            omega
        rw [hC, hS]
      rw [hRewrite, hSplitChain k1 k2 x y hTail hhTail]
      have hk1Eq : ((k1 + 1 : ℕ) : ℝ) * (Δ / (r : ℝ)) = Δ := by
        have h1 : k1 + 1 = r := by dsimp only [k1]; omega
        rw [h1, hrMul]
      simp_rw [hk1Eq]
      have hInnerIH (u : Fin n → ℝ) :
          (∫⁻ v : Fin k2 → Fin n → ℝ, chamberHeatChain (Δ / (r : ℝ)) u y k2 v * hTail u v) =
          ∫⁻ w : Fin m → Fin n → ℝ, chamberHeatChain Δ u y m w * g (Fin.cons u w) := by
        have hG1 : Measurable (fun w : Fin m → Fin n → ℝ => g (Fin.cons u w)) :=
          hg.comp (Measurable.of_eval fun i =>
            Fin.cases (motive := fun i => Measurable (fun w : Fin m → Fin n → ℝ =>
              (Fin.cons u w : Fin (m + 1) → Fin n → ℝ) i))
              (by simp [measurable_const]) (fun j => by simpa using measurable_pi_apply j) i)
        exact ih (Nat.succ_pos m) u y (fun w => g (Fin.cons u w)) hG1
      simp_rw [hInnerIH]
      -- Reassemble RHS via `volume_preserving_piFinSuccAbove`
      let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) 0
      have hvR : MeasurePreserving eR volume
          ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin m → Fin n → ℝ))) :=
        volume_preserving_piFinSuccAbove _ _
      let FR (p : (Fin n → ℝ) × (Fin m → Fin n → ℝ)) : ℝ≥0∞ :=
        chamberHeat Δ x p.1 * (chamberHeatChain Δ p.1 y m p.2 * g (Fin.cons p.1 p.2))
      have hConsM : Measurable (fun p : (Fin n → ℝ) × (Fin m → Fin n → ℝ) =>
          (Fin.cons p.1 p.2 : Fin (m + 1) → Fin n → ℝ)) :=
        Measurable.of_eval fun i =>
          Fin.cases (motive := fun i => Measurable (fun p : (Fin n → ℝ) × (Fin m → Fin n → ℝ) =>
            (Fin.cons p.1 p.2 : Fin (m + 1) → Fin n → ℝ) i))
            (by simpa using measurable_fst)
            (fun j => by simpa only [Function.comp_def] using! (measurable_pi_apply j).comp measurable_snd) i
      have hFR : Measurable FR := (measurable_chamberHeat_comp measurable_const measurable_fst).mul
        ((measurable_chamberHeatChain measurable_fst measurable_const measurable_snd).mul (hg.comp hConsM))
      have hEqR : (fun w : Fin (m + 1) → Fin n → ℝ => chamberHeatChain Δ x y (m + 1) w * g w) =
          fun w => FR (eR w) := by
        funext w
        have hCons : Fin.cons (w 0) (fun i : Fin m => w i.succ) = w := by
          funext i; exact Fin.cases rfl (fun j => rfl) i
        change (chamberHeat Δ x (w 0) * chamberHeatChain Δ (w 0) y m (fun i => w i.succ)) * g w = _
        dsimp only [FR, eR]
        change _ = chamberHeat Δ x (w 0) * (chamberHeatChain Δ (w 0) y m (fun i => w i.succ) *
          g (Fin.cons (w 0) (fun i => w i.succ)))
        rw [hCons, mul_assoc]
      change _ = ∫⁻ w : Fin (m + 1) → Fin n → ℝ, chamberHeatChain Δ x y (m + 1) w * g w
      rw [hEqR, ← hvR.lintegral_map_equiv FR eR, lintegral_prod _ hFR.aemeasurable]
      apply lintegral_congr; intro u
      dsimp only [FR]
      have hMR : Measurable (fun v : Fin m → Fin n → ℝ => chamberHeatChain Δ u y m v * g (Fin.cons u v)) :=
        (measurable_chamberHeatChain measurable_const measurable_const measurable_id).mul
          (hg.comp (hConsM.comp (measurable_const.prodMk measurable_id)))
      rw [lintegral_const_mul _ hMR]

/-- Exact multi-time finite-dimensional marginal of `nonintersectingUnitBridgeMeasure x y`
at the equal mesh `t_j = j / N` (`j = 1, ..., N - 1`, `N ≥ 2`). -/
theorem lintegral_nonintersectingUnitBridgeMeasure_mesh {n N : ℕ} (hN : 2 ≤ N)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (g : (Fin (N - 1) → Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, g (independentBridgeMeshPositions (N - 1) p) ∂nonintersectingUnitBridgeMeasure x y) =
      (∫⁻ w : Fin (N - 1) → Fin n → ℝ, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g w) /
        chamberHeat 1 x y := by
  have hNPos : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNPos
  have hΔ : 0 < 1 / (N : ℝ) := by positivity
  -- First prove for bounded `g ≤ C` (`C : ℕ`), then pass `C → ∞` by monotone convergence
  have hBdd (C : ℕ) (h : (Fin (N - 1) → Fin n → ℝ) → ℝ≥0∞) (hh : Measurable h)
      (hLe : ∀ w, h w ≤ (C : ℝ≥0∞)) :
      (∫⁻ p in strictlyOrderedBridges n, h (independentBridgeMeshPositions (N - 1) p)
        ∂independentUnitBridges x y) =
      (∫⁻ w : Fin (N - 1) → Fin n → ℝ, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * h w) /
        ENNReal.ofReal (diagonalHeatProduct 1 x y) := by
    let A := strictlyOrderedBridges n
    have hA := (isOpen_strictlyOrderedBridges n).measurableSet
    let H (p : BridgeFamily n) := h (independentBridgeMeshPositions (N - 1) p)
    have hH : Measurable H := hh.comp (measurable_independentBridgeMeshPositions (N - 1))
    have hStep (r : ℕ) :
        (∫⁻ p, ENNReal.ofReal (heatMeshWeight (N * (r + 2)) (bridgeVectorPath p)) * H p
          ∂independentUnitBridges x y) =
        (∫⁻ w : Fin (N - 1) → Fin n → ℝ, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * h w) /
          ENNReal.ofReal (diagonalHeatProduct 1 x y) := by
      have hr : 0 < r + 2 := Nat.succ_pos _
      let m_sub : ℕ := N * (r + 2) - 1
      have hProdGe : 4 ≤ N * (r + 2) := by nlinarith
      have hmPos : 0 < m_sub := by dsimp only [m_sub]; omega
      have hm1 : m_sub + 1 = N * (r + 2) := Nat.sub_add_cancel (by omega)
      have hSubEq (p : BridgeFamily n) :
          independentBridgeMeshPositions (N - 1) p =
            submeshSelect N (r + 2) hr (independentBridgeMeshPositions m_sub p) := by
        funext j i
        change p i (heatMeshTime (N - 1 + 1) j.succ.castSucc) =
          p i (heatMeshTime (m_sub + 1) (⟨(j.val + 1) * (r + 2) - 1, _⟩ : Fin m_sub).succ.castSucc)
        congr 1; apply Subtype.ext
        change ((j.val + 1 : ℕ) : ℝ) / ((N - 1 + 1 : ℕ) : ℝ) =
          ((((j.val + 1) * (r + 2) - 1 + 1 : ℕ) : ℝ) / ((m_sub + 1 : ℕ) : ℝ))
        have h1 : N - 1 + 1 = N := by omega
        have h2 : (j.val + 1) * (r + 2) - 1 + 1 = (j.val + 1) * (r + 2) := by
          have : 0 < (j.val + 1) * (r + 2) := Nat.mul_pos (Nat.succ_pos _) hr
          omega
        rw [h1, h2, hm1]; push_cast
        have hrR : ((r : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hNR.ne', hrR]
      simp_rw [show H = fun p => h (submeshSelect N (r + 2) hr (independentBridgeMeshPositions m_sub p)) by
        funext p; dsimp only [H]; rw [hSubEq p]]
      rw [← hm1, lintegral_heatMeshWeight_mul hmPos x y (fun z => h (submeshSelect N (r + 2) hr z))
        (hh.comp (measurable_submeshSelect N (r + 2) hr))]
      congr 1
      have hDiv : (1 / ((m_sub + 1 : ℕ) : ℝ)) = (1 / (N : ℝ)) / ((r + 2 : ℕ) : ℝ) := by
        rw [hm1]; push_cast; field_simp [hNR.ne', (by positivity : (r : ℝ) + 2 ≠ 0)]
      rw [hDiv]
      exact lintegral_chamberHeatChain_submesh hΔ (r + 2) hr N hNPos x y h hh
    have hLim : Tendsto (fun r : ℕ => ∫⁻ p, ENNReal.ofReal (heatMeshWeight (N * (r + 2)) (bridgeVectorPath p)) * H p
        ∂independentUnitBridges x y) atTop
        (𝓝 (∫⁻ p in A, H p ∂independentUnitBridges x y)) := by
      rw [← lintegral_indicator hA]
      have hIdx : Tendsto (fun r : ℕ => N * (r + 2)) atTop atTop :=
        tendsto_atTop_mono (fun r => by dsimp only [id_eq]; nlinarith) tendsto_id
      apply tendsto_lintegral_of_dominated_convergence (bound := fun _ => (C : ℝ≥0∞))
      · intro r; exact (measurable_heatMeshWeight_bridgeVectorPath _).ennreal_ofReal.mul hH
      · intro r; refine ae_of_all _ fun p => ?_
        have hΘ : ENNReal.ofReal (heatMeshWeight (N * (r + 2)) (bridgeVectorPath p)) ≤ 1 := by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (heatMeshWeight_mem_unit _ _).2
        exact (mul_le_mul' hΘ (hLe _)).trans_eq (one_mul _)
      · simp
      · filter_upwards [ae_tendsto_heatMeshWeight hx hy] with p hp
        have he : A.indicator H p = A.indicator (fun _ => 1) p * H p := by by_cases h : p ∈ A <;> simp [h]
        rw [he]
        exact ENNReal.Tendsto.mul_const (hp.comp hIdx)
          (Or.inr (ne_of_lt ((hLe _).trans_lt (ENNReal.natCast_lt_top C))))
    simp_rw [hStep] at hLim
    exact tendsto_nhds_unique hLim tendsto_const_nhds
  -- Pass `C → ∞` by monotone convergence
  let gC (C : ℕ) (w : Fin (N - 1) → Fin n → ℝ) : ℝ≥0∞ := min (g w) (C : ℝ≥0∞)
  have hgC_mono : Monotone gC := fun i j hij w => min_le_min le_rfl (Nat.cast_le.mpr hij)
  have hgC_sup (w : Fin (N - 1) → Fin n → ℝ) : (⨆ C : ℕ, gC C w) = g w := by
    apply le_antisymm (iSup_le fun C => min_le_left _ _)
    by_cases hTop : g w = ∞
    · rw [hTop, show (⨆ C : ℕ, gC C w) = ⨆ C : ℕ, (C : ℝ≥0∞) by congr 1; funext C; simp [gC, hTop]]
      exact ENNReal.iSup_natCast.symm.le
    · obtain ⟨C, hC⟩ := exists_nat_ge (g w).toReal
      refine le_iSup_of_le C ?_
      dsimp only [gC]; rw [min_eq_left]
      rw [← ENNReal.ofReal_toReal hTop, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hC
  have hRestrict :
      (∫⁻ p in strictlyOrderedBridges n, g (independentBridgeMeshPositions (N - 1) p)
        ∂independentUnitBridges x y) =
      (∫⁻ w : Fin (N - 1) → Fin n → ℝ, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g w) /
        ENNReal.ofReal (diagonalHeatProduct 1 x y) := by
    have hL : (∫⁻ p in strictlyOrderedBridges n, g (independentBridgeMeshPositions (N - 1) p)
        ∂independentUnitBridges x y) =
        ⨆ C : ℕ, ∫⁻ p in strictlyOrderedBridges n, gC C (independentBridgeMeshPositions (N - 1) p)
          ∂independentUnitBridges x y := by
      have hSup1 : (fun p => g (independentBridgeMeshPositions (N - 1) p)) =
          fun p => ⨆ C : ℕ, gC C (independentBridgeMeshPositions (N - 1) p) :=
        funext fun p => (hgC_sup _).symm
      rw [hSup1]
      exact lintegral_iSup (fun C => (hg.min measurable_const).comp (measurable_independentBridgeMeshPositions (N - 1)))
        (fun i j hij p => hgC_mono hij _)
    have hR : (∫⁻ w : Fin (N - 1) → Fin n → ℝ, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g w) =
        ⨆ C : ℕ, ∫⁻ w : Fin (N - 1) → Fin n → ℝ, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * gC C w := by
      have hSup2 : (fun w : Fin (N - 1) → Fin n → ℝ => chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g w) =
          fun w => ⨆ C : ℕ, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * gC C w :=
        funext fun w => by rw [← ENNReal.mul_iSup, hgC_sup]
      rw [hSup2]
      exact lintegral_iSup (fun C => (measurable_chamberHeatChain measurable_const measurable_const measurable_id).mul
        (hg.min measurable_const)) (fun i j hij w => mul_le_mul_right (hgC_mono hij w) _)
    rw [hL, hR, ENNReal.iSup_div]
    congr 1; funext C
    exact hBdd C (gC C) (hg.min measurable_const) (fun _ => min_le_right _ _)
  -- Divide by `independentUnitBridges x y (strictlyOrderedBridges n) = orderedHeatRatio 1 x y`
  unfold nonintersectingUnitBridgeMeasure
  rw [lintegral_smul_measure, smul_eq_mul, hRestrict, independentUnitBridges_nonintersection hx hy]
  have hDiag : 0 < diagonalHeatProduct 1 x y := diagonalHeatProduct_pos zero_lt_one x y
  have hDet : 0 < (heatMatrix 1 x y).det := det_heatMatrix_pos zero_lt_one hx hy
  have hOrd : orderedHeatRatio 1 x y = (heatMatrix 1 x y).det / diagonalHeatProduct 1 x y := rfl
  rw [hOrd, ENNReal.ofReal_div_of_pos hDiag, chamberHeat, if_pos ⟨hx, hy⟩, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hDet).ne') (Or.inl ENNReal.ofReal_ne_top),
    inv_inv]
  have hDne0 : ENNReal.ofReal (diagonalHeatProduct 1 x y) ≠ 0 := (ENNReal.ofReal_pos.mpr hDiag).ne'
  calc (ENNReal.ofReal (heatMatrix 1 x y).det)⁻¹ * ENNReal.ofReal (diagonalHeatProduct 1 x y) *
        ((∫⁻ w, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g w) *
          (ENNReal.ofReal (diagonalHeatProduct 1 x y))⁻¹)
      = (∫⁻ w, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g w) *
          (ENNReal.ofReal (heatMatrix 1 x y).det)⁻¹ *
          (ENNReal.ofReal (diagonalHeatProduct 1 x y) * (ENNReal.ofReal (diagonalHeatProduct 1 x y))⁻¹) := by ring
    _ = (∫⁻ w, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g w) *
          (ENNReal.ofReal (heatMatrix 1 x y).det)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hDne0 ENNReal.ofReal_ne_top, mul_one]

/-- Helper: concatenate the `N - 1` interior bridge mesh positions with the terminal endpoint `y`
into a `Fin N → Fin n → ℝ` vector. -/
def bridgeMeshWithEnd {n : ℕ} (N : ℕ) (hN : 1 ≤ N) (p : BridgeFamily n) (y : Fin n → ℝ) :
    Fin N → Fin n → ℝ :=
  fun j => if h : j.val < N - 1 then independentBridgeMeshPositions (N - 1) p ⟨j.val, h⟩ else y

/-- **Exact Multi-time Bridge Disintegration Identity**:
Sampling `y ~ dysonMotionMeasure 1 x` and then sampling the bridge `p ~ nonintersectingUnitBridgeMeasure x y`
at the `N - 1` interior times `1/N, ..., (N-1)/N` gives the EXACT `N`-step Dyson Markov chain
`dysonChainMeasure N (1/N) x`! -/
theorem dysonChainMeasure_bridge_disintegration {n N : ℕ} (hN : 2 ≤ N)
    {x : Fin n → ℝ} (hx : StrictMono x)
    (g : (Fin N → Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, (∫⁻ p, g (bridgeMeshWithEnd N (by omega) p y) ∂nonintersectingUnitBridgeMeasure x y)
      ∂dysonMotionMeasure 1 ⟨x, hx.monotone⟩) =
      ∫⁻ z, g z ∂dysonChainMeasure N (1 / (N : ℝ)) x := by
  have hNPos : 0 < N := by omega
  have hΔ : 0 < 1 / (N : ℝ) := by positivity
  -- Key Vandermonde telescoping identity on strict chamber paths
  have hTele : ∀ (m : ℕ) (x₀ y : Fin n → ℝ) (w : Fin m → Fin n → ℝ),
      StrictMono x₀ → StrictMono y →
      chamberHeatChain (1 / (N : ℝ)) x₀ y m w *
        ENNReal.ofReal ((Matrix.vandermonde y).det / (Matrix.vandermonde x₀).det) =
      dysonChainDensity (1 / (N : ℝ)) x₀ (m + 1)
        (fun j => if h : j.val < m then w ⟨j.val, h⟩ else y) := by
    intro m
    induction m with
    | zero =>
      intro x₀ y _ hx₀ hy
      have hDetX : 0 < (Matrix.vandermonde x₀).det := det_vandermonde_pos hx₀
      have hDetY : 0 < (Matrix.vandermonde y).det := det_vandermonde_pos hy
      have hK : 0 < normalizedHeatKernel (1 / (N : ℝ)) x₀ y :=
        normalizedHeatKernel_pos_of_monotone hΔ hx₀.monotone hy.monotone
      have h0 : (fun j : Fin 1 => if h : j.val < 0 then Fin.elim0 ⟨j.val, h⟩ else y) 0 = y := by simp
      change chamberHeat (1 / (N : ℝ)) x₀ y *
          ENNReal.ofReal ((Matrix.vandermonde y).det / (Matrix.vandermonde x₀).det) =
        (if StrictMono y then ENNReal.ofReal (chamberHeatDensity (1 / (N : ℝ)) x₀ y) else 0) * 1
      rw [chamberHeat, if_pos ⟨hx₀, hy⟩, if_pos hy, mul_one,
        ← ENNReal.ofReal_mul (det_heatMatrix_pos hΔ hx₀ hy).le]
      congr 1
      rw [det_heatMatrix_eq_vandermonde hΔ.ne' x₀ y]
      unfold chamberHeatDensity
      field_simp [hDetX.ne']
    | succ m ihm =>
      intro x₀ y w hx₀ hy
      have h0 : (if h : (0 : Fin (m + 2)).val < m + 1 then w ⟨0, h⟩ else y) = w 0 := by simp
      have hSucc : (fun i : Fin (m + 1) =>
          if h : i.succ.val < m + 1 then w ⟨i.succ.val, h⟩ else y) =
          fun i : Fin (m + 1) => if h : i.val < m then (fun j : Fin m => w j.succ) ⟨i.val, h⟩ else y := by
        funext i
        by_cases hi : i.val < m
        · have hi' : i.succ.val < m + 1 := by simp [hi]
          rw [dif_pos hi', dif_pos hi]; rfl
        · have hi' : ¬ i.succ.val < m + 1 := by simp [hi]
          rw [dif_neg hi', dif_neg hi]
      change (chamberHeat (1 / (N : ℝ)) x₀ (w 0) *
          chamberHeatChain (1 / (N : ℝ)) (w 0) y m (fun j => w j.succ)) *
          ENNReal.ofReal ((Matrix.vandermonde y).det / (Matrix.vandermonde x₀).det) =
        (if StrictMono (if h : (0 : Fin (m + 2)).val < m + 1 then w ⟨0, h⟩ else y) then
            ENNReal.ofReal (chamberHeatDensity (1 / (N : ℝ)) x₀
              (if h : (0 : Fin (m + 2)).val < m + 1 then w ⟨0, h⟩ else y)) else 0) *
          dysonChainDensity (1 / (N : ℝ))
            (if h : (0 : Fin (m + 2)).val < m + 1 then w ⟨0, h⟩ else y) (m + 1)
            (fun i => if h : i.succ.val < m + 1 then w ⟨i.succ.val, h⟩ else y)
      rw [h0, hSucc]
      by_cases hw0 : StrictMono (w 0)
      · have hDetX : 0 < (Matrix.vandermonde x₀).det := det_vandermonde_pos hx₀
        have hDetW : 0 < (Matrix.vandermonde (w 0)).det := det_vandermonde_pos hw0
        have hDetY : 0 < (Matrix.vandermonde y).det := det_vandermonde_pos hy
        have hSplitDet : ENNReal.ofReal ((Matrix.vandermonde y).det / (Matrix.vandermonde x₀).det) =
            ENNReal.ofReal ((Matrix.vandermonde (w 0)).det / (Matrix.vandermonde x₀).det) *
            ENNReal.ofReal ((Matrix.vandermonde y).det / (Matrix.vandermonde (w 0)).det) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hDetW.le hDetX.le)]
          congr 1; field_simp [hDetX.ne', hDetW.ne']
        rw [hSplitDet]
        have hRearr : (chamberHeat (1 / (N : ℝ)) x₀ (w 0) * chamberHeatChain (1 / (N : ℝ)) (w 0) y m (fun j => w j.succ)) *
            (ENNReal.ofReal ((Matrix.vandermonde (w 0)).det / (Matrix.vandermonde x₀).det) *
              ENNReal.ofReal ((Matrix.vandermonde y).det / (Matrix.vandermonde (w 0)).det)) =
            (chamberHeat (1 / (N : ℝ)) x₀ (w 0) * ENNReal.ofReal ((Matrix.vandermonde (w 0)).det / (Matrix.vandermonde x₀).det)) *
            (chamberHeatChain (1 / (N : ℝ)) (w 0) y m (fun j => w j.succ) *
              ENNReal.ofReal ((Matrix.vandermonde y).det / (Matrix.vandermonde (w 0)).det)) := by ring
        rw [hRearr]
        rw [show chamberHeat (1 / (N : ℝ)) x₀ (w 0) *
            ENNReal.ofReal ((Matrix.vandermonde (w 0)).det / (Matrix.vandermonde x₀).det) =
            ENNReal.ofReal (chamberHeatDensity (1 / (N : ℝ)) x₀ (w 0)) by
          rw [chamberHeat, if_pos ⟨hx₀, hw0⟩, ← ENNReal.ofReal_mul (det_heatMatrix_pos hΔ hx₀ hw0).le]
          congr 1; rw [det_heatMatrix_eq_vandermonde hΔ.ne' x₀ (w 0)]; unfold chamberHeatDensity
          field_simp [hDetX.ne']]
        rw [if_pos hw0, ihm (w 0) y (fun j => w j.succ) hw0 hy]
      · rw [chamberHeat, if_neg (fun h => hw0 h.2), if_neg hw0, zero_mul, zero_mul, zero_mul]
  -- Evaluate the inner bridge integral for a.e. `y` (`StrictMono y`)
  have hStrictY : ∀ᵐ y ∂dysonMotionMeasure 1 ⟨x, hx.monotone⟩, StrictMono y :=
    ae_strictMono_dysonMotionMeasure 1 ⟨x, hx.monotone⟩
  let mkPath (w : Fin (N - 1) → Fin n → ℝ) (y : Fin n → ℝ) : Fin N → Fin n → ℝ :=
    fun j => if h : j.val < N - 1 then w ⟨j.val, h⟩ else y
  have hMkMeas : Measurable (fun p : (Fin (N - 1) → Fin n → ℝ) × (Fin n → ℝ) => mkPath p.1 p.2) := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j.val < N - 1
    · simp only [mkPath, dif_pos hj]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [mkPath, dif_neg hj]; exact measurable_snd
  have hInnerAE : ∀ᵐ y ∂dysonMotionMeasure 1 ⟨x, hx.monotone⟩,
      (∫⁻ p, g (bridgeMeshWithEnd N (by omega) p y) ∂nonintersectingUnitBridgeMeasure x y) =
      (∫⁻ w : Fin (N - 1) → Fin n → ℝ, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g (mkPath w y)) /
        chamberHeat 1 x y := by
    filter_upwards [hStrictY] with y hy
    have hEqP (p : BridgeFamily n) :
        bridgeMeshWithEnd N (by omega) p y = mkPath (independentBridgeMeshPositions (N - 1) p) y := rfl
    simp_rw [hEqP]
    exact lintegral_nonintersectingUnitBridgeMeasure_mesh hN hx hy (fun w => g (mkPath w y))
      (hg.comp (hMkMeas.comp (measurable_id.prodMk measurable_const)))
  rw [lintegral_congr_ae hInnerAE]
  -- Unfold `dysonMotionMeasure 1` and cancel `chamberHeat 1 x y`!
  unfold dysonMotionMeasure
  have hOuterMeas : Measurable (fun y : Fin n → ℝ =>
      (∫⁻ w : Fin (N - 1) → Fin n → ℝ, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g (mkPath w y)) /
        chamberHeat 1 x y) := by
    have hNum : Measurable (fun y : Fin n → ℝ =>
        ∫⁻ w : Fin (N - 1) → Fin n → ℝ, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g (mkPath w y)) :=
      ((measurable_chamberHeatChain measurable_const measurable_snd measurable_fst).mul
        (hg.comp hMkMeas)).lintegral_prod_left'
    exact hNum.div (measurable_chamberHeat_comp measurable_const measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_chamberHeatDensity zero_lt_one x).ennreal_ofReal hOuterMeas,
    ← lintegral_indicator (isOpen_strictChamber n).measurableSet]
  have hCancel : ∀ y : Fin n → ℝ,
      (strictChamber n).indicator (fun y => ENNReal.ofReal (chamberHeatDensity 1 x y) *
        ((∫⁻ w, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g (mkPath w y)) / chamberHeat 1 x y)) y =
      ∫⁻ w : Fin (N - 1) → Fin n → ℝ, dysonChainDensity (1 / (N : ℝ)) x N (mkPath w y) * g (mkPath w y) := by
    intro y
    by_cases hy : y ∈ strictChamber n
    · have hyS : StrictMono y := hy
      rw [Set.indicator_of_mem hy]
      have hDetX : 0 < (Matrix.vandermonde x).det := det_vandermonde_pos hx
      have hDetY : 0 < (Matrix.vandermonde y).det := det_vandermonde_pos hyS
      have hChPos : 0 < (heatMatrix 1 x y).det := det_heatMatrix_pos zero_lt_one hx hyS
      have hChEq : chamberHeat 1 x y = ENNReal.ofReal (heatMatrix 1 x y).det := by
        rw [chamberHeat, if_pos ⟨hx, hyS⟩]
      have hRatioEq : ENNReal.ofReal (chamberHeatDensity 1 x y) / chamberHeat 1 x y =
          ENNReal.ofReal ((Matrix.vandermonde y).det / (Matrix.vandermonde x).det) := by
        rw [hChEq, ← ENNReal.ofReal_div_of_pos hChPos]
        congr 1; rw [det_heatMatrix_eq_vandermonde one_ne_zero x y]; unfold chamberHeatDensity
        field_simp [hDetX.ne', (normalizedHeatKernel_pos_of_monotone zero_lt_one hx.monotone hyS.monotone).ne']
      have hM : Measurable (fun w : Fin (N - 1) → Fin n → ℝ =>
          chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g (mkPath w y)) :=
        (measurable_chamberHeatChain measurable_const measurable_const measurable_id).mul
          (hg.comp (hMkMeas.comp (measurable_id.prodMk measurable_const)))
      rw [div_eq_mul_inv, mul_left_comm, ← div_eq_mul_inv, hRatioEq, mul_comm,
        ← lintegral_const_mul _ hM]
      apply lintegral_congr; intro w
      rw [← mul_assoc, mul_comm (ENNReal.ofReal _)]
      have hT := hTele (N - 1) x y w hx hyS
      have hN1 : N - 1 + 1 = N := by omega
      have hEqT : dysonChainDensity (1 / (N : ℝ)) x (N - 1 + 1)
          (fun j => if h : j.val < N - 1 then w ⟨j.val, h⟩ else y) =
          dysonChainDensity (1 / (N : ℝ)) x N (mkPath w y) :=
        dysonChainDensity_cast (1 / (N : ℝ)) x hN1 _ _ fun j => by
          dsimp only [mkPath, finCongr]; rfl
      rw [hT, hEqT]
    · rw [Set.indicator_of_notMem hy]
      symm; refine (lintegral_eq_zero_iff ?_).mpr (ae_of_all _ fun w => ?_)
      · exact ((measurable_dysonChainDensity hΔ N).comp (measurable_const.prodMk
          (hMkMeas.comp (measurable_id.prodMk measurable_const)))).mul
          (hg.comp (hMkMeas.comp (measurable_id.prodMk measurable_const)))
      · -- Since `¬ StrictMono y`, the last factor of `dysonChainDensity` is 0!
        have hLastZero : ∀ (k : ℕ) (hk : 0 < k) (x₀ : Fin n → ℝ) (z : Fin k → Fin n → ℝ),
            ¬ StrictMono (z ⟨k - 1, by omega⟩) → dysonChainDensity (1 / (N : ℝ)) x₀ k z = 0 := by
          intro k
          induction k with
          | zero => intro hk; omega
          | succ m ihm =>
            cases m with
            | zero =>
              intro _ x₀ z hnz
              change (if StrictMono (z 0) then _ else 0) * 1 = 0
              have hnz0 : ¬ StrictMono (z 0) := hnz
              rw [if_neg hnz0, zero_mul]
            | succ m =>
              intro _ x₀ z hnz
              change (if StrictMono (z 0) then _ else 0) *
                dysonChainDensity (1 / (N : ℝ)) (z 0) (m + 1) (fun i => z i.succ) = 0
              have hnz' : ¬ StrictMono ((fun i : Fin (m + 1) => z i.succ) ⟨m + 1 - 1, by omega⟩) := by
                have hIdx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)).succ = ⟨m + 1 + 1 - 1, by omega⟩ :=
                  Fin.ext (by simp)
                simpa only [hIdx] using hnz
              rw [ihm (Nat.succ_pos m) (z 0) (fun i => z i.succ) hnz', mul_zero]
        have hLast : mkPath w y ⟨N - 1, by omega⟩ = y := by simp [mkPath]
        have hD0 : dysonChainDensity (1 / (N : ℝ)) x N (mkPath w y) = 0 :=
          hLastZero N hNPos x (mkPath w y) (by rwa [hLast])
        change dysonChainDensity (1 / (N : ℝ)) x N (mkPath w y) * g (mkPath w y) = 0
        rw [hD0, zero_mul]
  change (∫⁻ y : Fin n → ℝ,
    (strictChamber n).indicator (fun y => ENNReal.ofReal (chamberHeatDensity 1 x y) *
      ((∫⁻ w, chamberHeatChain (1 / (N : ℝ)) x y (N - 1) w * g (mkPath w y)) / chamberHeat 1 x y)) y) = _
  simp_rw [hCancel]
  -- Reassemble `volume` on `(Fin (N - 1) → Fin n → ℝ) × (Fin n → ℝ)` into `Fin N → Fin n → ℝ`
  have hN1 : N = (N - 1) + 1 := by omega
  let eLast : (Fin N → Fin n → ℝ) ≃ᵐ (Fin n → ℝ) × (Fin (N - 1) → Fin n → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => Fin n → ℝ) (finCongr hN1)).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((N - 1) + 1) => Fin n → ℝ) (Fin.last (N - 1)))
  have hvLast : MeasurePreserving eLast volume
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin (N - 1) → Fin n → ℝ))) :=
    (volume_preserving_piFinSuccAbove _ _).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin ((N - 1) + 1) => Fin n → ℝ) (finCongr hN1))
  let H (p : (Fin n → ℝ) × (Fin (N - 1) → Fin n → ℝ)) : ℝ≥0∞ :=
    dysonChainDensity (1 / (N : ℝ)) x N (mkPath p.2 p.1) * g (mkPath p.2 p.1)
  have hH : Measurable H :=
    ((measurable_dysonChainDensity hΔ N).comp (measurable_const.prodMk
      (hMkMeas.comp (measurable_snd.prodMk measurable_fst)))).mul
      (hg.comp (hMkMeas.comp (measurable_snd.prodMk measurable_fst)))
  rw [← lintegral_prod _ hH.aemeasurable, hvLast.lintegral_map_equiv H eLast]
  unfold dysonChainMeasure
  have hDensN : Measurable (dysonChainDensity (1 / (N : ℝ)) x N) :=
    (measurable_dysonChainDensity hΔ N).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul _ hDensN hg]
  simp_rw [Pi.mul_apply]
  apply lintegral_congr; intro z
  have hEqZ : mkPath (eLast z).2 (eLast z).1 = z := by
    let w : Fin ((N - 1) + 1) → Fin n → ℝ :=
      MeasurableEquiv.piCongrLeft (fun _ => Fin n → ℝ) (finCongr hN1) z
    have hCongr (i : Fin ((N - 1) + 1)) : w i = z ((finCongr hN1).symm i) := by
      have h1 := Equiv.piCongrLeft_apply (fun _ : Fin ((N - 1) + 1) => Fin n → ℝ)
        (finCongr hN1) z i
      simpa [w, MeasurableEquiv.coe_piCongrLeft] using h1
    have hLast1 : (eLast z).1 = w (Fin.last (N - 1)) := rfl
    have hLast2 (k : Fin (N - 1)) : (eLast z).2 k = w k.castSucc := by
      change w ((Fin.last (N - 1)).succAbove k) = w k.castSucc
      rw [Fin.succAbove_last]
    funext j
    by_cases hj : j.val < N - 1
    · simp only [mkPath, dif_pos hj, hLast2, hCongr]
      congr 1
    · have hjEq : j.val = N - 1 := by omega
      simp only [mkPath, dif_neg hj, hLast1, hCongr]
      congr 1; exact Fin.ext hjEq.symm
  dsimp only [H]; rw [hEqZ]

/-- Discrete-time Matytsin action functional for a sequence of `N` test trigonometric polynomials
`Φ : Fin N → TrigPoly` along a discrete path `z : Fin N → Fin n → ℝ` starting at `x₀`. -/
def discreteMatytsinJ {n k N : ℕ} (Δ : ℝ) (Φ : Fin N → TrigPoly)
    (x₀ : Fin n → ℝ) (z : Fin N → Fin n → ℝ) : ℝ :=
  ∑ m : Fin N,
    let prev : Fin n → ℝ := if h : m.val = 0 then x₀ else z ⟨m.val - 1, by omega⟩
    ((1 / (k : ℝ)) * ∑ i : Fin n,
        ((Φ m).eval (z m i / Real.sqrt (k : ℝ)) - (Φ m).eval (prev i / Real.sqrt (k : ℝ))) -
      Δ * dysonPsi (Φ m) k prev)

theorem measurable_discreteMatytsinJ {n k N : ℕ} (Δ : ℝ) (Φ : Fin N → TrigPoly) (x₀ : Fin n → ℝ) :
    Measurable (discreteMatytsinJ (k := k) Δ Φ x₀) := by
  unfold discreteMatytsinJ
  refine Finset.measurable_sum _ fun m _ => ?_
  have hPrev : Measurable (fun z : Fin N → Fin n → ℝ =>
      if h : m.val = 0 then x₀ else z ⟨m.val - 1, by omega⟩) := by
    by_cases hm : m.val = 0
    · simp only [dif_pos hm]; exact measurable_const
    · simp only [dif_neg hm]; exact measurable_pi_apply _
  refine ((measurable_const (a := (1 / (k : ℝ)))).mul (Finset.measurable_sum _ fun i _ => ?_)).sub
    ((measurable_const (a := Δ)).mul ?_)
  · exact (((TrigPoly.contDiff_eval (Φ m) 0).continuous.measurable).comp
      (((measurable_pi_apply i).comp (measurable_pi_apply m)).div_const _)).sub
      (((TrigPoly.contDiff_eval (Φ m) 0).continuous.measurable).comp
        (((measurable_pi_apply i).comp hPrev).div_const _))
  · exact (continuous_dysonPsi (Φ m) k).measurable.comp hPrev

/-- **Exact Multi-step Exponential Martingale Bounds** (both upper AND lower!) for `dysonChainMeasure`. -/
theorem dysonChain_exp_bounds {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    ∀ (N : ℕ) (Φ : Fin N → TrigPoly) (x₀ : closedChamber n),
      let M : ℝ := (n : ℝ) / (k : ℝ)
      let E : ℝ := ∑ m : Fin N, ((k : ℝ) ^ 2 * dysonOneStepErr M Δ (Φ m) + dysonOneStepTailErr M Δ (Φ m))
      ENNReal.ofReal (Real.exp (-E)) ≤
        (∫⁻ z, ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ Φ x₀.val z))
          ∂dysonChainMeasure N Δ x₀.val) ∧
      (∫⁻ z, ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ Φ x₀.val z))
          ∂dysonChainMeasure N Δ x₀.val) ≤
        ENNReal.ofReal (Real.exp E) := by
  intro N
  induction N with
  | zero =>
    intro Φ x₀
    dsimp only
    rw [lintegral_dysonChainMeasure_zero]
    simp [discreteMatytsinJ]
  | succ N ih =>
    intro Φ x₀
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    let M : ℝ := (n : ℝ) / (k : ℝ)
    let ΦTail : Fin N → TrigPoly := fun m => Φ m.succ
    let e0 : ℝ := (k : ℝ) ^ 2 * dysonOneStepErr M Δ (Φ 0) + dysonOneStepTailErr M Δ (Φ 0)
    let eTail : ℝ := ∑ m : Fin N, ((k : ℝ) ^ 2 * dysonOneStepErr M Δ (ΦTail m) + dysonOneStepTailErr M Δ (ΦTail m))
    have hESum : (∑ m : Fin (N + 1), ((k : ℝ) ^ 2 * dysonOneStepErr M Δ (Φ m) + dysonOneStepTailErr M Δ (Φ m))) =
        e0 + eTail := Fin.sum_univ_succ _
    have hFactor (x₁ : Fin n → ℝ) (z' : Fin N → Fin n → ℝ) :
        (k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ Φ x₀.val (Fin.cons x₁ z') =
          ((k : ℝ) * ∑ i : Fin n, ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
            (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val) +
          (k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ ΦTail x₁ z' := by
      have hHead : (k : ℝ) ^ 2 * ((1 / (k : ℝ)) * ∑ i : Fin n,
            ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
            Δ * dysonPsi (Φ 0) k x₀.val) =
          (k : ℝ) * ∑ i : Fin n, ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
            (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val := by
        field_simp [hkR.ne']
      have hPrev (m : Fin N) :
          (if h : m.succ.val = 0 then x₀.val else (Fin.cons x₁ z' : Fin (N + 1) → Fin n → ℝ) ⟨m.succ.val - 1, by omega⟩) =
          (if h : m.val = 0 then x₁ else z' ⟨m.val - 1, by omega⟩) := by
        rw [dif_neg (show m.succ.val ≠ 0 by simp)]
        by_cases hm : m.val = 0
        · rw [dif_pos hm]
          have h0 : (⟨m.succ.val - 1, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp [hm])
          rw [h0, Fin.cons_zero]
        · rw [dif_neg hm]
          have hEq : (⟨m.succ.val - 1, by omega⟩ : Fin (N + 1)) = (⟨m.val - 1, by omega⟩ : Fin N).succ :=
            Fin.ext (by simp; omega)
          rw [hEq, Fin.cons_succ]
      unfold discreteMatytsinJ
      rw [Fin.sum_univ_succ, mul_add]
      have hTerm0 : (if h : (0 : Fin (N + 1)).val = 0 then x₀.val else
          (Fin.cons x₁ z' : Fin (N + 1) → Fin n → ℝ) ⟨(0 : Fin (N + 1)).val - 1, by omega⟩) = x₀.val := rfl
      have hZ0 : (Fin.cons x₁ z' : Fin (N + 1) → Fin n → ℝ) 0 = x₁ := by simp
      rw [hTerm0, hZ0, hHead]
      exact congrArg (fun S =>
        ((k : ℝ) * ∑ i : Fin n, ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
          (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val) + (k : ℝ) ^ 2 * S)
        (Finset.sum_congr rfl fun m _ => by simp only [Fin.cons_succ, hPrev m, ΦTail])
    have hMeas : Measurable (fun z : Fin (N + 1) → Fin n → ℝ =>
        ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ Φ x₀.val z))) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_discreteMatytsinJ Δ Φ x₀.val))).ennreal_ofReal
    rw [lintegral_dysonChainMeasure_succ hΔ x₀ _ hMeas]
    have hStrict1 : ∀ᵐ x₁ ∂dysonMotionMeasure Δ x₀, StrictMono x₁ :=
      ae_strictMono_dysonMotionMeasure Δ x₀
    -- Step 1 integral bound for `Φ 0`
    have hOne := dysonMotion_oneStep_exp_bounds hk hkn hΔ hΔ1 x₀ (Φ 0)
    let Z0 : ℝ := ∫ x₁, Real.exp ((k : ℝ) * ∑ i : Fin n,
        ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))))
      ∂dysonMotionMeasure Δ x₀
    have hZ0Pos : 0 < Z0 := by
      haveI := dysonMotionMeasure_isProbability hΔ x₀
      let B0 := Real.exp (-(2 * (k : ℝ) * (n : ℝ) * (Φ 0).norm0))
      have hInt : Integrable (fun x₁ : Fin n → ℝ => Real.exp ((k : ℝ) * ∑ i : Fin n,
          ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))))
          (dysonMotionMeasure Δ x₀) := by
        refine (integrable_const (Real.exp (2 * (k : ℝ) * (n : ℝ) * (Φ 0).norm0))).mono' ?_ (ae_of_all _ fun x₁ => ?_)
        · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
            ((TrigPoly.contDiff_eval (Φ 0) 0).continuous.comp ((continuous_apply i).div_const _)).sub continuous_const))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          have hS : ∑ i : Fin n, ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) ≤
              2 * (n : ℝ) * (Φ 0).norm0 := by
            calc _ ≤ ∑ i : Fin n, (|(Φ 0).eval _| + |(Φ 0).eval _|) :=
                  Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_sub _ _)
              _ ≤ ∑ _ : Fin n, ((Φ 0).norm0 + (Φ 0).norm0) :=
                  Finset.sum_le_sum fun _ _ => add_le_add ((Φ 0).abs_eval_le _) ((Φ 0).abs_eval_le _)
              _ = 2 * (n : ℝ) * (Φ 0).norm0 := by simp; ring
          have := mul_le_mul_of_nonneg_left hS hkR.le; linarith only [this]
      calc 0 < B0 := Real.exp_pos _
        _ = ∫ _, B0 ∂dysonMotionMeasure Δ x₀ := by simp [measure_univ]
        _ ≤ Z0 := integral_mono (integrable_const _) hInt fun x₁ => by
            refine Real.exp_le_exp.mpr ?_
            have hS : -(2 * (n : ℝ) * (Φ 0).norm0) ≤
                ∑ i : Fin n, ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) := by
              have hA : |∑ i : Fin n, ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))| ≤
                  2 * (n : ℝ) * (Φ 0).norm0 := by
                calc _ ≤ ∑ i : Fin n, |(Φ 0).eval _ - (Φ 0).eval _| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ i : Fin n, (|(Φ 0).eval _| + |(Φ 0).eval _|) := Finset.sum_le_sum fun _ _ => abs_sub _ _
                  _ ≤ ∑ _ : Fin n, ((Φ 0).norm0 + (Φ 0).norm0) :=
                      Finset.sum_le_sum fun _ _ => add_le_add ((Φ 0).abs_eval_le _) ((Φ 0).abs_eval_le _)
                  _ = 2 * (n : ℝ) * (Φ 0).norm0 := by simp; ring
              exact (abs_le.mp hA).1
            have := mul_le_mul_of_nonneg_left hS hkR.le; linarith only [this]
    have hZ0LInt : (∫⁻ x₁, ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
          ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
          (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val)) ∂dysonMotionMeasure Δ x₀) =
        ENNReal.ofReal (Z0 * Real.exp (-((k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val))) := by
      haveI := dysonMotionMeasure_isProbability hΔ x₀
      have hPull (x₁ : Fin n → ℝ) :
          ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
              (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val)) =
          ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))))) *
          ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← sub_eq_add_neg]
      simp_rw [hPull]
      have hM1 : Measurable (fun x₁ : Fin n → ℝ => ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
          ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))))) :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          (((TrigPoly.contDiff_eval (Φ 0) 0).continuous.measurable).comp ((measurable_pi_apply i).div_const _)).sub
            measurable_const))).ennreal_ofReal
      rw [lintegral_mul_const _ hM1, ← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul hZ0Pos.le]
      refine (integrable_const (Real.exp (2 * (k : ℝ) * (n : ℝ) * (Φ 0).norm0))).mono'
        (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((TrigPoly.contDiff_eval (Φ 0) 0).continuous.comp ((continuous_apply i).div_const _)).sub continuous_const))).aestronglyMeasurable
        (ae_of_all _ fun x₁ => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          have hS : ∑ i : Fin n, ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) ≤
              2 * (n : ℝ) * (Φ 0).norm0 := by
            calc _ ≤ ∑ i : Fin n, (|(Φ 0).eval _| + |(Φ 0).eval _|) :=
                  Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_sub _ _)
              _ ≤ ∑ _ : Fin n, ((Φ 0).norm0 + (Φ 0).norm0) :=
                  Finset.sum_le_sum fun _ _ => add_le_add ((Φ 0).abs_eval_le _) ((Φ 0).abs_eval_le _)
              _ = 2 * (n : ℝ) * (Φ 0).norm0 := by simp; ring
          have := mul_le_mul_of_nonneg_left hS hkR.le; linarith only [this])
    have hZ0Bounds :
        Real.exp (-e0) ≤ Z0 * Real.exp (-((k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val)) ∧
        Z0 * Real.exp (-((k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val)) ≤ Real.exp e0 := by
      have hAbs := abs_le.mp hOne
      change -e0 ≤ Real.log Z0 - (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val ∧
        Real.log Z0 - (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val ≤ e0 at hAbs
      have hEq : Z0 * Real.exp (-((k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val)) =
          Real.exp (Real.log Z0 - (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val) := by
        rw [Real.exp_sub, Real.exp_log hZ0Pos, Real.exp_neg, div_eq_mul_inv]
      rw [hEq]
      exact ⟨Real.exp_le_exp.mpr hAbs.1, Real.exp_le_exp.mpr hAbs.2⟩
    have hInnerFactor (x₁ : Fin n → ℝ) :
        (∫⁻ z', ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ Φ x₀.val (Fin.cons x₁ z')))
          ∂dysonChainMeasure N Δ x₁) =
        ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
            ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
            (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val)) *
          ∫⁻ z', ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ ΦTail x₁ z'))
            ∂dysonChainMeasure N Δ x₁ := by
      have hEq (z' : Fin N → Fin n → ℝ) :
          ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ Φ x₀.val (Fin.cons x₁ z'))) =
          ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
              (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val)) *
          ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ ΦTail x₁ z')) := by
        rw [hFactor x₁ z', Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      simp_rw [hEq]
      exact lintegral_const_mul _ ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_discreteMatytsinJ Δ ΦTail x₁))).ennreal_ofReal)
    simp_rw [hInnerFactor]
    rw [hESum]
    have hM0 : Measurable (fun a : Fin n → ℝ =>
        ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
            ((Φ 0).eval (a i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
            (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val))) :=
      (Real.continuous_exp.measurable.comp ((measurable_const.mul
        (Finset.measurable_sum _ fun i _ =>
          (((TrigPoly.contDiff_eval (Φ 0) 0).continuous.measurable).comp ((measurable_pi_apply i).div_const _)).sub
            measurable_const)).sub measurable_const)).ennreal_ofReal
    constructor
    · have hLowAE : ∀ᵐ x₁ ∂dysonMotionMeasure Δ x₀,
          ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
              (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val)) * ENNReal.ofReal (Real.exp (-eTail)) ≤
          ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
              (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val)) *
            ∫⁻ z', ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ ΦTail x₁ z'))
              ∂dysonChainMeasure N Δ x₁ := by
        filter_upwards [hStrict1] with x₁ hx₁
        exact mul_le_mul_right (ih ΦTail ⟨x₁, hx₁.monotone⟩).1 _
      refine le_trans ?_ (lintegral_mono_ae hLowAE)
      rw [lintegral_mul_const _ hM0,
        hZ0LInt, ← ENNReal.ofReal_mul (mul_nonneg hZ0Pos.le (Real.exp_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show -(e0 + eTail) = -e0 + -eTail by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hZ0Bounds.1 (Real.exp_nonneg _)
    · have hUpAE : ∀ᵐ x₁ ∂dysonMotionMeasure Δ x₀,
          ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
              (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val)) *
            (∫⁻ z', ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ ΦTail x₁ z'))
              ∂dysonChainMeasure N Δ x₁) ≤
          ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) -
              (k : ℝ) ^ 2 * Δ * dysonPsi (Φ 0) k x₀.val)) * ENNReal.ofReal (Real.exp eTail) := by
        filter_upwards [hStrict1] with x₁ hx₁
        exact mul_le_mul_right (ih ΦTail ⟨x₁, hx₁.monotone⟩).2 _
      refine (lintegral_mono_ae hUpAE).trans ?_
      rw [lintegral_mul_const _ hM0,
        hZ0LInt, ← ENNReal.ofReal_mul (mul_nonneg hZ0Pos.le (Real.exp_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right hZ0Bounds.2 (Real.exp_nonneg _)

/-- **Unconditioned Multi-step Discrete LDP Upper Bound (`dysonChain_ldp_upper`)**:
if `discreteMatytsinJ Δ Φ x₀ z ≥ α` on a measurable set `A`, then
`dysonChainMeasure N Δ x₀ A ≤ exp(-k² α + E)`. -/
theorem dysonChain_ldp_upper {n k N : ℕ} (hk : 0 < k) (hkn : k ≤ n) {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (Φ : Fin N → TrigPoly) (x₀ : closedChamber n)
    {A : Set (Fin N → Fin n → ℝ)} (hA : MeasurableSet A) {α : ℝ}
    (hLower : ∀ z ∈ A, α ≤ discreteMatytsinJ (k := k) Δ Φ x₀.val z) :
    let M : ℝ := (n : ℝ) / (k : ℝ)
    let E : ℝ := ∑ m : Fin N, ((k : ℝ) ^ 2 * dysonOneStepErr M Δ (Φ m) + dysonOneStepTailErr M Δ (Φ m))
    dysonChainMeasure N Δ x₀.val A ≤ ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2 * α) + E)) := by
  intro M E
  have hExpPos : 0 < Real.exp ((k : ℝ) ^ 2 * α) := Real.exp_pos _
  have hStep : ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * α)) * dysonChainMeasure N Δ x₀.val A ≤
      ∫⁻ z, ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ Φ x₀.val z))
        ∂dysonChainMeasure N Δ x₀.val := by
    calc ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * α)) * dysonChainMeasure N Δ x₀.val A
        = ∫⁻ _ in A, ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * α)) ∂dysonChainMeasure N Δ x₀.val := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in A, ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ Φ x₀.val z))
            ∂dysonChainMeasure N Δ x₀.val :=
          setLIntegral_mono' hA fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hLower z hz) (sq_nonneg _)))
      _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ Φ x₀.val z))
            ∂dysonChainMeasure N Δ x₀.val := setLIntegral_le_lintegral _ _
  have hUp := hStep.trans (dysonChain_exp_bounds hk hkn hΔ hΔ1 N Φ x₀).2
  have hMul : dysonChainMeasure N Δ x₀.val A ≤
      (ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * α)))⁻¹ * ENNReal.ofReal (Real.exp E) := by
    have hInv := mul_le_mul_right hUp (ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * α)))⁻¹
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hExpPos).ne' ENNReal.ofReal_ne_top,
      one_mul] at hInv
  refine hMul.trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos hExpPos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hExpPos.le),
    ← Real.exp_neg, ← Real.exp_add]

/-- Exact 1-step partition function `Z_φ(x) = ∫ exp(k ∑ (φ(y_i/√k) - φ(x_i/√k))) d(dysonMotionMeasure Δ x)`
(extended by 1 outside `closedChamber n`). -/
def dysonOneStepPartition {n : ℕ} (k : ℕ) (Δ : ℝ) (φ : TrigPoly) (x : Fin n → ℝ) : ℝ :=
  if hx : Monotone x then
    ∫ y, Real.exp ((k : ℝ) * ∑ i : Fin n, (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x i / Real.sqrt (k : ℝ))))
      ∂dysonMotionMeasure Δ ⟨x, hx⟩
  else 1

theorem dysonOneStepPartition_pos {n k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (φ : TrigPoly) (x : Fin n → ℝ) :
    0 < dysonOneStepPartition k Δ φ x := by
  unfold dysonOneStepPartition
  split_ifs with hx
  · haveI := dysonMotionMeasure_isProbability hΔ ⟨x, hx⟩
    let B := Real.exp (-(2 * (k : ℝ) * (n : ℝ) * φ.norm0))
    have hInt : Integrable (fun y : Fin n → ℝ => Real.exp ((k : ℝ) * ∑ i : Fin n,
        (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x i / Real.sqrt (k : ℝ)))))
        (dysonMotionMeasure Δ ⟨x, hx⟩) := by
      refine (integrable_const (Real.exp (2 * (k : ℝ) * (n : ℝ) * φ.norm0))).mono'
        (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((TrigPoly.contDiff_eval φ 0).continuous.comp ((continuous_apply i).div_const _)).sub continuous_const))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          have hS : ∑ i : Fin n, (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x i / Real.sqrt (k : ℝ))) ≤
              2 * (n : ℝ) * φ.norm0 := by
            calc _ ≤ ∑ i : Fin n, (|φ.eval _| + |φ.eval _|) := Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_sub _ _)
              _ ≤ ∑ _ : Fin n, (φ.norm0 + φ.norm0) := Finset.sum_le_sum fun _ _ => add_le_add (φ.abs_eval_le _) (φ.abs_eval_le _)
              _ = 2 * (n : ℝ) * φ.norm0 := by simp; ring
          have := mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg k); linarith only [this])
    calc 0 < B := Real.exp_pos _
      _ = ∫ _, B ∂dysonMotionMeasure Δ ⟨x, hx⟩ := by simp [measure_univ]
      _ ≤ _ := integral_mono (integrable_const _) hInt fun y => by
          refine Real.exp_le_exp.mpr ?_
          have hA : |∑ i : Fin n, (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x i / Real.sqrt (k : ℝ)))| ≤
              2 * (n : ℝ) * φ.norm0 := by
            calc _ ≤ ∑ i : Fin n, |φ.eval _ - φ.eval _| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i : Fin n, (|φ.eval _| + |φ.eval _|) := Finset.sum_le_sum fun _ _ => abs_sub _ _
              _ ≤ ∑ _ : Fin n, (φ.norm0 + φ.norm0) := Finset.sum_le_sum fun _ _ => add_le_add (φ.abs_eval_le _) (φ.abs_eval_le _)
              _ = 2 * (n : ℝ) * φ.norm0 := by simp; ring
          have := mul_le_mul_of_nonneg_left (abs_le.mp hA).1 (Nat.cast_nonneg k); linarith only [this]
  · exact zero_lt_one

theorem measurable_dysonOneStepPartition {n k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (φ : TrigPoly) :
    Measurable (dysonOneStepPartition (n := n) k Δ φ) := by
  have hClosed : MeasurableSet {x : Fin n → ℝ | Monotone x} := by
    have hEq : {x : Fin n → ℝ | Monotone x} = ⋂ i : Fin n, ⋂ j : Fin n,
        if i ≤ j then {x : Fin n → ℝ | x i ≤ x j} else univ := by
      ext x; simp only [mem_setOf_eq, mem_iInter]; constructor
      · intro hx i j; split_ifs with h; exact hx h; exact mem_univ _
      · intro h i j hij; simpa [hij] using h i j
    rw [hEq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    split_ifs
    · exact (isClosed_le (continuous_apply i) (continuous_apply j)).measurableSet
    · exact MeasurableSet.univ
  have hCont : Continuous (fun x : Fin n → ℝ =>
      ∫ y, Real.exp ((k : ℝ) * ∑ i : Fin n, (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x i / Real.sqrt (k : ℝ))))
        ∂hermitianGaussianSpectralMeasure Δ x) := by
    -- Express via `hermitianGaussianSpectralMeasure_eq_centered_map` as a Gaussian integral over `z`!
    let γΔ := Measure.pi fun _ : HermitianCoordinate n => gaussianReal 0 Δ.toNNReal
    have hEq (x : Fin n → ℝ) :
        (∫ y, Real.exp ((k : ℝ) * ∑ i : Fin n, (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x i / Real.sqrt (k : ℝ))))
          ∂hermitianGaussianSpectralMeasure Δ x) =
        ∫ z, Real.exp ((k : ℝ) * ∑ i : Fin n,
          (φ.eval (finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates x + z)) i / Real.sqrt (k : ℝ)) -
           φ.eval (x i / Real.sqrt (k : ℝ)))) ∂γΔ := by
      rw [hermitianGaussianSpectralMeasure_eq_centered_map, integral_map]
      · exact (continuous_finiteIncreasingEigenvalues.comp
          (continuous_hermitianOfCoordinates.comp (continuous_const.add continuous_id))).measurable.aemeasurable
      · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((TrigPoly.contDiff_eval φ 0).continuous.comp ((continuous_apply i).div_const _)).sub continuous_const))).aestronglyMeasurable
    simp_rw [hEq]
    refine continuous_of_dominated (bound := fun _ => Real.exp (2 * (k : ℝ) * (n : ℝ) * φ.norm0)) ?_ ?_
      (integrable_const _) ?_
    · intro x
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((TrigPoly.contDiff_eval φ 0).continuous.comp
          (((continuous_apply i).comp (continuous_finiteIncreasingEigenvalues.comp
            (continuous_hermitianOfCoordinates.comp (continuous_const.add continuous_id)))).div_const _)).sub
        continuous_const))).aestronglyMeasurable
    · intro x; refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hS : ∑ i : Fin n,
          (φ.eval (finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates x + z)) i / Real.sqrt (k : ℝ)) -
           φ.eval (x i / Real.sqrt (k : ℝ))) ≤ 2 * (n : ℝ) * φ.norm0 := by
        calc _ ≤ ∑ i : Fin n,
              (|φ.eval (finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates x + z)) i / Real.sqrt (k : ℝ))| +
               |φ.eval (x i / Real.sqrt (k : ℝ))|) :=
              Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_sub _ _)
          _ ≤ ∑ _ : Fin n, (φ.norm0 + φ.norm0) :=
              Finset.sum_le_sum fun _ _ => add_le_add (φ.abs_eval_le _) (φ.abs_eval_le _)
          _ = 2 * (n : ℝ) * φ.norm0 := by simp; ring
      have := mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg k); linarith only [this]
    · refine ae_of_all _ fun z => ?_
      have hDiagC : Continuous (diagonalHermitianCoordinates (n := n)) := by
        refine continuous_pi fun c => ?_
        cases c with
        | inl i => exact continuous_apply i
        | inr _ => exact continuous_const
      have hEig : Continuous (fun x : Fin n → ℝ =>
          finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates x + z))) :=
        continuous_finiteIncreasingEigenvalues.comp
          (continuous_hermitianOfCoordinates.comp (hDiagC.add_const z))
      have hφ := (TrigPoly.contDiff_eval φ 0).continuous
      have hTerm (i : Fin n) : Continuous (fun x : Fin n → ℝ =>
          φ.eval (finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates x + z)) i /
            Real.sqrt (k : ℝ)) - φ.eval (x i / Real.sqrt (k : ℝ))) :=
        (hφ.comp (((continuous_apply i).comp hEig).div_const (Real.sqrt (k : ℝ)))).sub
          (hφ.comp (continuous_scaled_coordinate i (Real.sqrt (k : ℝ))))
      exact Real.continuous_exp.comp ((continuous_finsetSum Finset.univ fun i _ => hTerm i).const_mul (k : ℝ))
  have hEqFun : dysonOneStepPartition (n := n) k Δ φ =
      fun x => if x ∈ {x : Fin n → ℝ | Monotone x} then
        ∫ y, Real.exp ((k : ℝ) * ∑ i : Fin n, (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x i / Real.sqrt (k : ℝ))))
          ∂hermitianGaussianSpectralMeasure Δ x else 1 := by
    funext x; unfold dysonOneStepPartition
    by_cases hx : Monotone x
    · have hMem : x ∈ {y : Fin n → ℝ | Monotone y} := hx
      rw [dif_pos hx, if_pos hMem, hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure hΔ ⟨x, hx⟩]
    · have hNMem : x ∉ {y : Fin n → ℝ | Monotone y} := hx
      rw [dif_neg hx, if_neg hNMem]
  rw [hEqFun]
  exact Measurable.ite hClosed hCont.measurable measurable_const

/-- Exact Radon–Nikodym tilting weight of the `N`-step exponentially tilted Dyson Markov chain
with drift potential `Φ : Fin N → TrigPoly`. -/
def dysonTiltedWeight {n k N : ℕ} (Δ : ℝ) (Φ : Fin N → TrigPoly)
    (x₀ : Fin n → ℝ) (z : Fin N → Fin n → ℝ) : ℝ≥0∞ :=
  ∏ m : Fin N,
    let prev : Fin n → ℝ := if h : m.val = 0 then x₀ else z ⟨m.val - 1, by omega⟩
    ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
        ((Φ m).eval (z m i / Real.sqrt (k : ℝ)) - (Φ m).eval (prev i / Real.sqrt (k : ℝ)))) /
      dysonOneStepPartition k Δ (Φ m) prev)

theorem measurable_dysonTiltedWeight {n k N : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (Φ : Fin N → TrigPoly) (x₀ : Fin n → ℝ) :
    Measurable (dysonTiltedWeight (k := k) Δ Φ x₀) := by
  unfold dysonTiltedWeight
  refine Finset.measurable_prod _ fun m _ => ?_
  have hPrev : Measurable (fun z : Fin N → Fin n → ℝ =>
      if h : m.val = 0 then x₀ else z ⟨m.val - 1, by omega⟩) := by
    by_cases hm : m.val = 0
    · simp only [dif_pos hm]; exact measurable_const
    · simp only [dif_neg hm]; exact measurable_pi_apply _
  refine ((Real.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    (((TrigPoly.contDiff_eval (Φ m) 0).continuous.measurable).comp
      (((measurable_pi_apply i).comp (measurable_pi_apply m)).div_const _)).sub
    (((TrigPoly.contDiff_eval (Φ m) 0).continuous.measurable).comp
      (((measurable_pi_apply i).comp hPrev).div_const _))))).div
    ((measurable_dysonOneStepPartition hΔ (Φ m)).comp hPrev)).ennreal_ofReal

/-- The exact `N`-step exponentially tilted Dyson Markov chain probability measure `Q^{Φ, N}`. -/
def dysonTiltedChainMeasure {n k N : ℕ} (Δ : ℝ) (Φ : Fin N → TrigPoly)
    (x₀ : Fin n → ℝ) : Measure (Fin N → Fin n → ℝ) :=
  (dysonChainMeasure N Δ x₀).withDensity (dysonTiltedWeight (k := k) Δ Φ x₀)

/-- Exact two-sided comparison between `dysonTiltedWeight` and `exp(k² discreteMatytsinJ)`. -/
theorem dysonTiltedWeight_bounds {n k N : ℕ} (hk : 0 < k) (hkn : k ≤ n) {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (Φ : Fin N → TrigPoly) (x₀ : closedChamber n)
    {z : Fin N → Fin n → ℝ} (hz : ∀ m : Fin N, Monotone (z m)) :
    let M : ℝ := (n : ℝ) / (k : ℝ)
    let E : ℝ := ∑ m : Fin N, ((k : ℝ) ^ 2 * dysonOneStepErr M Δ (Φ m) + dysonOneStepTailErr M Δ (Φ m))
    ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ Φ x₀.val z - E)) ≤
      dysonTiltedWeight (k := k) Δ Φ x₀.val z ∧
    dysonTiltedWeight (k := k) Δ Φ x₀.val z ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ Φ x₀.val z + E)) := by
  intro M E
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hFactor (m : Fin N) :
      let prev : Fin n → ℝ := if h : m.val = 0 then x₀.val else z ⟨m.val - 1, by omega⟩
      let em : ℝ := (k : ℝ) ^ 2 * dysonOneStepErr M Δ (Φ m) + dysonOneStepTailErr M Δ (Φ m)
      let term : ℝ := (k : ℝ) * ∑ i : Fin n,
          ((Φ m).eval (z m i / Real.sqrt (k : ℝ)) - (Φ m).eval (prev i / Real.sqrt (k : ℝ))) -
        (k : ℝ) ^ 2 * Δ * dysonPsi (Φ m) k prev
      Real.exp (term - em) ≤
        Real.exp ((k : ℝ) * ∑ i : Fin n,
          ((Φ m).eval (z m i / Real.sqrt (k : ℝ)) - (Φ m).eval (prev i / Real.sqrt (k : ℝ)))) /
          dysonOneStepPartition k Δ (Φ m) prev ∧
      Real.exp ((k : ℝ) * ∑ i : Fin n,
          ((Φ m).eval (z m i / Real.sqrt (k : ℝ)) - (Φ m).eval (prev i / Real.sqrt (k : ℝ)))) /
          dysonOneStepPartition k Δ (Φ m) prev ≤
        Real.exp (term + em) := by
    intro prev em term
    have hPrevMono : Monotone prev := by
      dsimp only [prev]; split_ifs
      · exact x₀.property
      · exact hz _
    have hOne := dysonMotion_oneStep_exp_bounds hk hkn hΔ hΔ1 ⟨prev, hPrevMono⟩ (Φ m)
    have hZEq : dysonOneStepPartition k Δ (Φ m) prev =
        ∫ y, Real.exp ((k : ℝ) * ∑ i : Fin n,
            ((Φ m).eval (y i / Real.sqrt (k : ℝ)) - (Φ m).eval (prev i / Real.sqrt (k : ℝ))))
          ∂dysonMotionMeasure Δ ⟨prev, hPrevMono⟩ := by
      unfold dysonOneStepPartition; rw [dif_pos hPrevMono]
    have hZPos : 0 < dysonOneStepPartition k Δ (Φ m) prev := dysonOneStepPartition_pos hΔ (Φ m) prev
    rw [← hZEq] at hOne
    have hAbs := abs_le.mp hOne
    have hDivEq : Real.exp ((k : ℝ) * ∑ i : Fin n,
        ((Φ m).eval (z m i / Real.sqrt (k : ℝ)) - (Φ m).eval (prev i / Real.sqrt (k : ℝ)))) /
        dysonOneStepPartition k Δ (Φ m) prev =
        Real.exp ((k : ℝ) * ∑ i : Fin n,
          ((Φ m).eval (z m i / Real.sqrt (k : ℝ)) - (Φ m).eval (prev i / Real.sqrt (k : ℝ))) -
          Real.log (dysonOneStepPartition k Δ (Φ m) prev)) := by
      rw [Real.exp_sub, Real.exp_log hZPos]
    rw [hDivEq]
    constructor
    · exact Real.exp_le_exp.mpr (by dsimp only [term, em]; linarith only [hAbs.2])
    · exact Real.exp_le_exp.mpr (by dsimp only [term, em]; linarith only [hAbs.1])
  have hProdEq : dysonTiltedWeight (k := k) Δ Φ x₀.val z =
      ENNReal.ofReal (∏ m : Fin N,
        let prev : Fin n → ℝ := if h : m.val = 0 then x₀.val else z ⟨m.val - 1, by omega⟩
        Real.exp ((k : ℝ) * ∑ i : Fin n,
          ((Φ m).eval (z m i / Real.sqrt (k : ℝ)) - (Φ m).eval (prev i / Real.sqrt (k : ℝ)))) /
          dysonOneStepPartition k Δ (Φ m) prev) := by
    unfold dysonTiltedWeight
    rw [ENNReal.ofReal_prod_of_nonneg fun m _ => div_nonneg (Real.exp_nonneg _)
      (dysonOneStepPartition_pos hΔ (Φ m) _).le]
  have hSumJ : (k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ Φ x₀.val z =
      ∑ m : Fin N,
        let prev : Fin n → ℝ := if h : m.val = 0 then x₀.val else z ⟨m.val - 1, by omega⟩
        ((k : ℝ) * ∑ i : Fin n,
            ((Φ m).eval (z m i / Real.sqrt (k : ℝ)) - (Φ m).eval (prev i / Real.sqrt (k : ℝ))) -
          (k : ℝ) ^ 2 * Δ * dysonPsi (Φ m) k prev) := by
    unfold discreteMatytsinJ; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _; field_simp [hkR.ne']
  rw [hProdEq]
  constructor
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [hSumJ, show (∑ m : Fin N, _) - E = ∑ m : Fin N, _ from by
      dsimp only [E]; rw [← Finset.sum_sub_distrib], Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) (fun m _ => (hFactor m).1)
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [hSumJ, show (∑ m : Fin N, _) + E = ∑ m : Fin N, _ from by
      dsimp only [E]; rw [← Finset.sum_add_distrib], Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun m _ => div_nonneg (Real.exp_nonneg _)
      (dysonOneStepPartition_pos hΔ (Φ m) _).le) (fun m _ => (hFactor m).2)

private theorem dysonTiltedWeight_cons {n k N : ℕ} (Δ : ℝ) (Φ : Fin (N + 1) → TrigPoly)
    (x₀ x₁ : Fin n → ℝ) (z' : Fin N → Fin n → ℝ) :
    dysonTiltedWeight (k := k) Δ Φ x₀ (Fin.cons x₁ z') =
      ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
          ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀ i / Real.sqrt (k : ℝ)))) /
        dysonOneStepPartition k Δ (Φ 0) x₀) *
      dysonTiltedWeight (k := k) Δ (fun m => Φ m.succ) x₁ z' := by
  have hPrev (m : Fin N) :
      (if h : m.succ.val = 0 then x₀ else (Fin.cons x₁ z' : Fin (N + 1) → Fin n → ℝ) ⟨m.succ.val - 1, by omega⟩) =
      (if h : m.val = 0 then x₁ else z' ⟨m.val - 1, by omega⟩) := by
    rw [dif_neg (show m.succ.val ≠ 0 by simp)]
    by_cases hm : m.val = 0
    · rw [dif_pos hm]
      have h0 : (⟨m.succ.val - 1, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp [hm])
      rw [h0, Fin.cons_zero]
    · rw [dif_neg hm]
      have hEq : (⟨m.succ.val - 1, by omega⟩ : Fin (N + 1)) = (⟨m.val - 1, by omega⟩ : Fin N).succ :=
        Fin.ext (by simp; omega)
      rw [hEq, Fin.cons_succ]
  unfold dysonTiltedWeight
  rw [Fin.prod_univ_succ]
  have hTerm0 : (if h : (0 : Fin (N + 1)).val = 0 then x₀ else
      (Fin.cons x₁ z' : Fin (N + 1) → Fin n → ℝ) ⟨(0 : Fin (N + 1)).val - 1, by omega⟩) = x₀ := rfl
  have hZ0 : (Fin.cons x₁ z' : Fin (N + 1) → Fin n → ℝ) 0 = x₁ := by simp
  rw [hTerm0, hZ0]
  exact congrArg (fun P =>
    ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
        ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀ i / Real.sqrt (k : ℝ)))) /
      dysonOneStepPartition k Δ (Φ 0) x₀) * P)
    (Finset.prod_congr rfl fun m _ => by simp only [Fin.cons_succ, hPrev m])

/-- **Exact Probability Normalization** of `dysonTiltedChainMeasure`: `Q^{Φ, N}(univ) = 1`! -/
theorem dysonTiltedChainMeasure_isProbability {n k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ (N : ℕ) (Φ : Fin N → TrigPoly) (x₀ : closedChamber n),
      IsProbabilityMeasure (dysonTiltedChainMeasure (k := k) Δ Φ x₀.val)
  | 0, Φ, x₀ => ⟨by
      unfold dysonTiltedChainMeasure
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_dysonChainMeasure_zero]
      simp [dysonTiltedWeight]⟩
  | N + 1, Φ, x₀ => ⟨by
      unfold dysonTiltedChainMeasure
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_dysonChainMeasure_succ hΔ x₀ _ (measurable_dysonTiltedWeight hΔ Φ x₀.val)]
      let ΦTail : Fin N → TrigPoly := fun m => Φ m.succ
      simp_rw [dysonTiltedWeight_cons]
      have hStrict1 : ∀ᵐ x₁ ∂dysonMotionMeasure Δ x₀, StrictMono x₁ :=
        ae_strictMono_dysonMotionMeasure Δ x₀
      have hInnerAE : ∀ᵐ x₁ ∂dysonMotionMeasure Δ x₀,
          (∫⁻ z', ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))) /
            dysonOneStepPartition k Δ (Φ 0) x₀.val) * dysonTiltedWeight (k := k) Δ ΦTail x₁ z'
            ∂dysonChainMeasure N Δ x₁) =
          ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))) /
            dysonOneStepPartition k Δ (Φ 0) x₀.val) := by
        filter_upwards [hStrict1] with x₁ hx₁
        rw [lintegral_const_mul _ (measurable_dysonTiltedWeight hΔ ΦTail x₁)]
        have hP := (dysonTiltedChainMeasure_isProbability (k := k) hΔ N ΦTail ⟨x₁, hx₁.monotone⟩).measure_univ
        unfold dysonTiltedChainMeasure at hP
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hP
        rw [hP, mul_one]
      rw [lintegral_congr_ae hInnerAE]
      have hZPos := dysonOneStepPartition_pos (n := n) (k := k) hΔ (Φ 0) x₀.val
      have hZEq : dysonOneStepPartition k Δ (Φ 0) x₀.val =
          ∫ x₁, Real.exp ((k : ℝ) * ∑ i : Fin n,
            ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))))
          ∂dysonMotionMeasure Δ x₀ := by
        unfold dysonOneStepPartition; rw [dif_pos (show Monotone x₀.val from x₀.property)]
      have hInt : Integrable (fun x₁ : Fin n → ℝ => Real.exp ((k : ℝ) * ∑ i : Fin n,
          ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))))
          (dysonMotionMeasure Δ x₀) := by
        haveI := dysonMotionMeasure_isProbability hΔ x₀
        refine (integrable_const (Real.exp (2 * (k : ℝ) * (n : ℝ) * (Φ 0).norm0))).mono'
          (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
            ((TrigPoly.contDiff_eval (Φ 0) 0).continuous.comp ((continuous_apply i).div_const _)).sub continuous_const))).aestronglyMeasurable
          (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            refine Real.exp_le_exp.mpr ?_
            have hS : ∑ i : Fin n, ((Φ 0).eval (y i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) ≤
                2 * (n : ℝ) * (Φ 0).norm0 := by
              calc _ ≤ ∑ i : Fin n, (|(Φ 0).eval (y i / Real.sqrt (k : ℝ))| + |(Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))|) :=
                    Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_sub _ _)
                _ ≤ ∑ _ : Fin n, ((Φ 0).norm0 + (Φ 0).norm0) :=
                    Finset.sum_le_sum fun _ _ => add_le_add ((Φ 0).abs_eval_le _) ((Φ 0).abs_eval_le _)
                _ = 2 * (n : ℝ) * (Φ 0).norm0 := by simp; ring
            exact (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg k)).trans_eq (by ring))
      rw [← ofReal_integral_eq_lintegral_ofReal (hInt.div_const _)
        (ae_of_all _ fun _ => div_nonneg (Real.exp_nonneg _) hZPos.le),
        integral_div, ← hZEq, div_self hZPos.ne', ENNReal.ofReal_one]⟩

/-- Discrete tilted Matytsin functional `J^Φ(z, Ψ) := J(z, Φ + Ψ) - J(z, Φ)`, whose zero-level
equation is `∂_t ρ + ∂_x(ρ (Hρ + φ')) = 0`. -/
def discreteTiltedMatytsinJ {n k N : ℕ} (Δ : ℝ) (Φ Ψ : Fin N → TrigPoly)
    (x₀ : Fin n → ℝ) (z : Fin N → Fin n → ℝ) : ℝ :=
  discreteMatytsinJ (k := k) Δ (fun m => Φ m ++ Ψ m) x₀ z -
    discreteMatytsinJ (k := k) Δ Φ x₀ z

theorem dysonPsi_append {n k : ℕ} (hk : 0 < k) (φ ψ : TrigPoly) (x : Fin n → ℝ) :
    dysonPsi (φ ++ ψ) k x - dysonPsi φ k x =
      dysonPsi ψ k x +
      (1 / (k : ℝ)) * ∑ i : Fin n,
        φ.deriv1.eval (x i / Real.sqrt (k : ℝ)) * ψ.deriv1.eval (x i / Real.sqrt (k : ℝ)) := by
  unfold dysonPsi
  have hDD (i j : Fin n) :
      (φ ++ ψ).divDiff (x i / Real.sqrt (k : ℝ)) (x j / Real.sqrt (k : ℝ)) =
        φ.divDiff (x i / Real.sqrt (k : ℝ)) (x j / Real.sqrt (k : ℝ)) +
        ψ.divDiff (x i / Real.sqrt (k : ℝ)) (x j / Real.sqrt (k : ℝ)) :=
    TrigPoly.divDiff_append φ ψ _ _
  have hD1 (i : Fin n) :
      (φ ++ ψ).deriv1.eval (x i / Real.sqrt (k : ℝ)) =
        φ.deriv1.eval (x i / Real.sqrt (k : ℝ)) + ψ.deriv1.eval (x i / Real.sqrt (k : ℝ)) := by
    rw [TrigPoly.deriv1_append, TrigPoly.eval_append]
  simp_rw [hDD, hD1, add_sq, Finset.sum_add_distrib]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : ∑ i : Fin n, 2 * φ.deriv1.eval (x i / Real.sqrt (k : ℝ)) * ψ.deriv1.eval (x i / Real.sqrt (k : ℝ)) =
      2 * ∑ i : Fin n, φ.deriv1.eval (x i / Real.sqrt (k : ℝ)) * ψ.deriv1.eval (x i / Real.sqrt (k : ℝ)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [h2]; field_simp [hkR.ne']; ring

/-- **Tilted Multi-step Discrete LDP Upper Bound (`dysonTiltedChain_ldp_upper`)**:
under `Q^{Φ, N} = dysonTiltedChainMeasure Δ Φ x₀`, if `discreteTiltedMatytsinJ Δ Φ Ψ x₀ z ≥ α`
on a measurable set `A`, then
`Q^{Φ, N}(A) ≤ exp(-k² α + E(Φ + Ψ) + E(Φ))`. -/
theorem dysonTiltedChain_ldp_upper {n k N : ℕ} (hk : 0 < k) (hkn : k ≤ n) {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (Φ Ψ : Fin N → TrigPoly) (x₀ : closedChamber n)
    {A : Set (Fin N → Fin n → ℝ)} (hA : MeasurableSet A) {α : ℝ}
    (hLower : ∀ z ∈ A, α ≤ discreteTiltedMatytsinJ (k := k) Δ Φ Ψ x₀.val z) :
    let M : ℝ := (n : ℝ) / (k : ℝ)
    let E_sum : ℝ :=
      (∑ m : Fin N, ((k : ℝ) ^ 2 * dysonOneStepErr M Δ (Φ m ++ Ψ m) + dysonOneStepTailErr M Δ (Φ m ++ Ψ m))) +
      (∑ m : Fin N, ((k : ℝ) ^ 2 * dysonOneStepErr M Δ (Φ m) + dysonOneStepTailErr M Δ (Φ m)))
    dysonTiltedChainMeasure (k := k) Δ Φ x₀.val A ≤
      ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2 * α) + E_sum)) := by
  intro M E_sum
  let E_Φ : ℝ := ∑ m : Fin N, ((k : ℝ) ^ 2 * dysonOneStepErr M Δ (Φ m) + dysonOneStepTailErr M Δ (Φ m))
  let E_ΦΨ : ℝ := ∑ m : Fin N, ((k : ℝ) ^ 2 * dysonOneStepErr M Δ (Φ m ++ Ψ m) + dysonOneStepTailErr M Δ (Φ m ++ Ψ m))
  have hStrictAE := dysonChainMeasure_strict_ae N hΔ x₀
  unfold dysonTiltedChainMeasure
  rw [withDensity_apply _ hA]
  have hDom : (∫⁻ z in A, dysonTiltedWeight (k := k) Δ Φ x₀.val z ∂dysonChainMeasure N Δ x₀.val) ≤
      ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2 * α) + E_Φ)) *
        ∫⁻ z, ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ (fun m => Φ m ++ Ψ m) x₀.val z))
          ∂dysonChainMeasure N Δ x₀.val := by
    have hM : Measurable (fun z : Fin N → Fin n → ℝ =>
        ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 * discreteMatytsinJ (k := k) Δ (fun m => Φ m ++ Ψ m) x₀.val z))) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_discreteMatytsinJ Δ (fun m => Φ m ++ Ψ m) x₀.val))).ennreal_ofReal
    rw [← lintegral_const_mul _ hM]
    refine le_trans ?_ (setLIntegral_le_lintegral A _)
    refine setLIntegral_mono_ae' hA ?_
    filter_upwards [hStrictAE] with z hz hzA
    have hW := (dysonTiltedWeight_bounds hk hkn hΔ hΔ1 Φ x₀ (fun m => (hz m).monotone)).2
    refine hW.trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hLow := hLower z hzA
    unfold discreteTiltedMatytsinJ at hLow
    have hMul := mul_le_mul_of_nonneg_left hLow (sq_nonneg (k : ℝ))
    linarith only [hMul]
  refine hDom.trans ?_
  have hUp := (dysonChain_exp_bounds hk hkn hΔ hΔ1 N (fun m => Φ m ++ Ψ m) x₀).2
  refine (mul_le_mul_right hUp _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2; dsimp only [E_sum, E_Φ, E_ΦΨ]; ring

set_option maxHeartbeats 3500000 in
/-- One-step `ℓ²`-displacement tail under the exponentially tilted transition kernel
(completely independent of `φ.norm0`!). -/
theorem dysonTiltedOneStep_displacement_tail {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (x : closedChamber n) (φ : TrigPoly) :
    let R : ℝ := 6 + 6 * φ.deriv1.norm0
    (∫⁻ y in {y : Fin n → ℝ | Real.sqrt Δ * R * (n : ℝ) < Real.sqrt (∑ i : Fin n, (y i - x.val i) ^ 2)},
      ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
          (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x.val i / Real.sqrt (k : ℝ)))) /
        dysonOneStepPartition k Δ φ x.val)
      ∂dysonMotionMeasure Δ x) ≤
    ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2))) := by
  intro R
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let M : ℝ := (n : ℝ) / (k : ℝ)
  have hM1 : 1 ≤ M := (one_le_div hkR).mpr (by exact_mod_cast hkn)
  have hR0 : 0 ≤ R := by dsimp only [R]; linarith [φ.deriv1.norm0_nonneg]
  let r : ℝ := Real.sqrt Δ
  have hrPos : 0 < r := Real.sqrt_pos.mpr hΔ
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr hΔ1
  have hrSq : r ^ 2 = Δ := Real.sq_sqrt hΔ.le
  let xDiag : HermitianCoordinate n → ℝ := diagonalHermitianCoordinates x.val
  let c₀ : ℝ := trigTrace φ (1 / Real.sqrt (k : ℝ)) xDiag
  let G (z : HermitianCoordinate n → ℝ) : ℝ :=
    Real.exp ((k : ℝ) * (trigTrace φ (1 / Real.sqrt (k : ℝ)) z - c₀))
  let γ := standardGaussianVectorMeasure (HermitianCoordinate n)
  let Bad : Set (HermitianCoordinate n → ℝ) :=
    {z | R ^ 2 * (Fintype.card (HermitianCoordinate n) : ℝ) < ∑ c, z c ^ 2}
  let A : Set (Fin n → ℝ) :=
    {y : Fin n → ℝ | r * R * (n : ℝ) < Real.sqrt (∑ i : Fin n, (y i - x.val i) ^ 2)}
  have hAMeas : MeasurableSet A :=
    (isOpen_lt continuous_const (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).pow 2))).measurableSet
  have hBadMeas : MeasurableSet Bad :=
    (isOpen_lt continuous_const (continuous_finsetSum _ fun c _ => (continuous_apply c).pow 2)).measurableSet
  let mapF (z : HermitianCoordinate n → ℝ) : Fin n → ℝ :=
    finiteIncreasingEigenvalues (hermitianOfCoordinates (xDiag + r • z))
  have hShiftCont : Continuous (fun z : HermitianCoordinate n → ℝ => xDiag + r • z) :=
    continuous_gaussianShift xDiag r
  have hMapCont : Continuous mapF :=
    continuous_finiteIncreasingEigenvalues.comp (continuous_hermitianOfCoordinates.comp hShiftCont)
  have hMapLaw : γ.map mapF = dysonMotionMeasure Δ x := by
    rw [← hrSq, ← hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure (sq_pos_of_pos hrPos) x,
      hermitianGaussianSpectralMeasure_eq_centered_map]
    have hScale : (Measure.pi fun _ : HermitianCoordinate n => gaussianReal 0 (r ^ 2).toNNReal) =
        γ.map (fun z : HermitianCoordinate n → ℝ => r • z) := by
      unfold γ standardGaussianVectorMeasure
      have hEach : gaussianReal 0 (r ^ 2).toNNReal = (gaussianReal 0 1).map (fun t : ℝ => r * t) := by
        rw [gaussianReal_map_const_mul]; simp only [mul_zero, mul_one]
        congr 1; ext; exact Real.coe_toNNReal _ (sq_nonneg r)
      simp_rw [hEach]
      exact (Measure.pi_map_pi fun _ => (measurable_const_mul r).aemeasurable).symm
    rw [hScale, Measure.map_map]
    · rfl
    · exact (continuous_finiteIncreasingEigenvalues.comp
        (continuous_hermitianOfCoordinates.comp (continuous_const.add continuous_id))).measurable
    · exact ((continuous_id : Continuous (id : (HermitianCoordinate n → ℝ) → _)).const_smul r).measurable
  have hxEig : finiteIncreasingEigenvalues (hermitianOfCoordinates xDiag) = x.val :=
    (finiteIncreasingEigenvalues_eq_of_prod_eq (hermitianOfCoordinates xDiag) x.val x.property
      (by rw [hermitianOfCoordinates_diagonal, Matrix.charpoly_diagonal])).symm
  have hc0Eq : c₀ = ∑ i : Fin n, φ.eval (x.val i / Real.sqrt (k : ℝ)) := by
    dsimp only [c₀]; rw [trigTrace_eq_sum_eigenvalues, hxEig]
    apply Finset.sum_congr rfl; intro i _; rw [one_div_mul_eq_div]
  have hGVal (z : HermitianCoordinate n → ℝ) :
      G (xDiag + r • z) = Real.exp ((k : ℝ) * ∑ i : Fin n,
        (φ.eval (mapF z i / Real.sqrt (k : ℝ)) - φ.eval (x.val i / Real.sqrt (k : ℝ)))) := by
    dsimp only [G, mapF]
    rw [trigTrace_eq_sum_eigenvalues, hc0Eq, ← Finset.sum_sub_distrib]
    refine congrArg (fun y : ℝ => Real.exp ((k : ℝ) * y)) ?_
    apply Finset.sum_congr rfl; intro i _; rw [one_div_mul_eq_div]
  have hPreSub : mapF ⁻¹' A ⊆ Bad := by
    intro z hz
    dsimp only [mem_preimage, A, Bad] at hz ⊢
    by_contra hNot
    have hLe : ∑ c : HermitianCoordinate n, z c ^ 2 ≤ R ^ 2 * (Fintype.card (HermitianCoordinate n) : ℝ) :=
      not_lt.mp hNot
    have hHW := hoffman_wielandt_coordinates xDiag (r • z)
    rw [hxEig] at hHW
    have hRpull : ∑ c : HermitianCoordinate n, (r • z) c ^ 2 = r ^ 2 * ∑ c, z c ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [hRpull] at hHW
    have hCard := card_hermitianCoordinate n
    rw [hCard, Nat.cast_pow] at hLe
    have hSq : ∑ i : Fin n, (mapF z i - x.val i) ^ 2 ≤ (r * R * (n : ℝ)) ^ 2 := by
      refine hHW.trans ?_
      calc r ^ 2 * ∑ c, z c ^ 2 ≤ r ^ 2 * (R ^ 2 * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hLe (sq_nonneg r)
        _ = (r * R * (n : ℝ)) ^ 2 := by ring
    have hSqrt := Real.sqrt_le_sqrt hSq
    rw [Real.sqrt_sq (by positivity)] at hSqrt
    exact not_lt.mpr hSqrt hz
  have hZPos : 0 < dysonOneStepPartition k Δ φ x.val := dysonOneStepPartition_pos hΔ φ x.val
  have hZEq : dysonOneStepPartition k Δ φ x.val = ∫ z, G (xDiag + r • z) ∂γ := by
    unfold dysonOneStepPartition; rw [dif_pos (show Monotone x.val from x.property), ← hMapLaw, integral_map]
    · exact integral_congr_ae (ae_of_all _ fun z => (hGVal z).symm)
    · exact hMapCont.measurable.aemeasurable
    · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((TrigPoly.contDiff_eval φ 0).continuous.comp ((continuous_apply i).div_const _)).sub continuous_const))).aestronglyMeasurable
  obtain ⟨hGCD, C_G, _, hGB0, _, _⟩ := exists_C2_bounds_exp_trigTrace (n := n) φ k c₀
  have hIntG : Integrable (fun z => G (xDiag + r • z)) γ :=
    (integrable_const C_G).mono'
      (hGCD.continuous.comp (continuous_gaussianShift xDiag r)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hGB0 _)
  let fn (y : Fin n → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
      (φ.eval (y i / Real.sqrt (k : ℝ)) - φ.eval (x.val i / Real.sqrt (k : ℝ)))) /
    dysonOneStepPartition k Δ φ x.val)
  have hfnMeas : Measurable fn :=
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((TrigPoly.contDiff_eval φ 0).continuous.comp ((continuous_apply i).div_const _)).sub continuous_const))).measurable).div_const _).ennreal_ofReal
  have hMapInt : (∫⁻ y in A, fn y ∂dysonMotionMeasure Δ x) =
      ∫⁻ z in mapF ⁻¹' A, ENNReal.ofReal (G (xDiag + r • z) / dysonOneStepPartition k Δ φ x.val) ∂γ := by
    rw [← hMapLaw, setLIntegral_map hAMeas hfnMeas hMapCont.measurable]
    exact setLIntegral_congr_fun (hAMeas.preimage hMapCont.measurable) (fun z _ => by simp [fn, hGVal z])
  rw [show (∫⁻ y in A, fn y ∂dysonMotionMeasure Δ x) =
      ∫⁻ z in mapF ⁻¹' A, ENNReal.ofReal (G (xDiag + r • z) / dysonOneStepPartition k Δ φ x.val) ∂γ from hMapInt]
  have hMonoSet : (∫⁻ z in mapF ⁻¹' A, ENNReal.ofReal (G (xDiag + r • z) / dysonOneStepPartition k Δ φ x.val) ∂γ) ≤
      ∫⁻ z in Bad, ENNReal.ofReal (G (xDiag + r • z) / dysonOneStepPartition k Δ φ x.val) ∂γ :=
    lintegral_mono_set hPreSub
  refine hMonoSet.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hIntG.div_const _).integrableOn
    (ae_of_all _ fun _ => div_nonneg (Real.exp_nonneg _) hZPos.le), integral_div, hZEq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hRatio := (dysonGaussianShift_bad_ratio_le hk hkn x φ hrPos.le hr1).2
  refine hRatio.trans (Real.exp_le_exp.mpr ?_)
  have hMsq1 : 1 ≤ M ^ 2 := by nlinarith [hM1]
  nlinarith [hMsq1, sq_nonneg (k : ℝ)]

/-- **Scale-free Second-Moment Tail under `dysonTiltedChainMeasure`** (independent of `Φ.norm0`!):
under `Q^{Φ, N}`, with probability at least `1 - N * exp(-k²)`, every time step `m : Fin N`
satisfies `√((1/k²) ∑ (z m i)²) ≤ √((1/k²) ∑ (x₀ i)²) + √Δ * M * ∑ j, (6 + 6 * (Φ j).deriv1.norm0)`. -/
theorem dysonTiltedChain_secondMoment_tail {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    ∀ (N : ℕ) (Φ : Fin N → TrigPoly) (x₀ : closedChamber n),
      let M : ℝ := (n : ℝ) / (k : ℝ)
      let R_sum : ℝ := ∑ m : Fin N, (6 + 6 * (Φ m).deriv1.norm0)
      dysonTiltedChainMeasure (k := k) Δ Φ x₀.val
        {z : Fin N → Fin n → ℝ | ∃ m : Fin N,
          Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, x₀.val i ^ 2) + Real.sqrt Δ * M * R_sum <
            Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, z m i ^ 2)} ≤
      ENNReal.ofReal ((N : ℝ) * Real.exp (-((k : ℝ) ^ 2))) := by
  intro N
  induction N with
  | zero =>
    intro Φ x₀
    dsimp only
    have hEmpty : {z : Fin 0 → Fin n → ℝ | ∃ m : Fin 0,
        Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, x₀.val i ^ 2) +
          Real.sqrt Δ * ((n : ℝ) / (k : ℝ)) * (∑ m : Fin 0, (6 + 6 * (Φ m).deriv1.norm0)) <
          Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, z m i ^ 2)} = ∅ := by
      ext z; simp
    rw [hEmpty, measure_empty]; exact bot_le
  | succ N ih =>
    intro Φ x₀
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    let M : ℝ := (n : ℝ) / (k : ℝ)
    let r₀ : ℝ := 6 + 6 * (Φ 0).deriv1.norm0
    let ΦTail : Fin N → TrigPoly := fun m => Φ m.succ
    let R_tail : ℝ := ∑ m : Fin N, (6 + 6 * (ΦTail m).deriv1.norm0)
    let R_sum : ℝ := ∑ m : Fin (N + 1), (6 + 6 * (Φ m).deriv1.norm0)
    have hRsplit : R_sum = r₀ + R_tail := Fin.sum_univ_succ _
    have hRtail0 : 0 ≤ R_tail := Finset.sum_nonneg fun m _ => by linarith [(ΦTail m).deriv1.norm0_nonneg]
    let E : Set (Fin (N + 1) → Fin n → ℝ) := {z | ∃ m : Fin (N + 1),
      Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, x₀.val i ^ 2) + Real.sqrt Δ * M * R_sum <
        Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, z m i ^ 2)}
    let B0 : Set (Fin (N + 1) → Fin n → ℝ) := {z |
      Real.sqrt Δ * r₀ * (n : ℝ) < Real.sqrt (∑ i : Fin n, (z 0 i - x₀.val i) ^ 2)}
    let B1 : Set (Fin (N + 1) → Fin n → ℝ) := {z | ∃ m : Fin N,
      Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, z 0 i ^ 2) + Real.sqrt Δ * M * R_tail <
        Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, z m.succ i ^ 2)}
    have hSub : E ⊆ B0 ∪ B1 := by
      intro z hz
      by_cases h0 : z ∈ B0
      · exact Or.inl h0
      · right
        have hStep0 : Real.sqrt (∑ i : Fin n, (z 0 i - x₀.val i) ^ 2) ≤ Real.sqrt Δ * r₀ * (n : ℝ) :=
          not_lt.mp h0
        -- Triangle inequality: `√(∑ (z 0 i)²) ≤ √(∑ (x₀ i)²) + √(∑ (z 0 i - x₀ i)²)`
        have hTri : Real.sqrt (∑ i : Fin n, z 0 i ^ 2) ≤
            Real.sqrt (∑ i : Fin n, x₀.val i ^ 2) + Real.sqrt (∑ i : Fin n, (z 0 i - x₀.val i) ^ 2) := by
          have hSq : ∑ i : Fin n, z 0 i ^ 2 ≤
              (Real.sqrt (∑ i : Fin n, x₀.val i ^ 2) + Real.sqrt (∑ i : Fin n, (z 0 i - x₀.val i) ^ 2)) ^ 2 := by
            have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
              (fun i => |x₀.val i|) (fun i => |z 0 i - x₀.val i|)
            simp only [sq_abs] at hCS
            have hExpand : ∑ i : Fin n, z 0 i ^ 2 =
                (∑ i : Fin n, x₀.val i ^ 2) + (∑ i : Fin n, (z 0 i - x₀.val i) ^ 2) +
                2 * ∑ i : Fin n, x₀.val i * (z 0 i - x₀.val i) := by
              have hT (i : Fin n) : z 0 i ^ 2 =
                  x₀.val i ^ 2 + (z 0 i - x₀.val i) ^ 2 + 2 * (x₀.val i * (z 0 i - x₀.val i)) := by ring
              simp_rw [hT, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hCross : ∑ i : Fin n, x₀.val i * (z 0 i - x₀.val i) ≤
                ∑ i : Fin n, |x₀.val i| * |z 0 i - x₀.val i| :=
              Finset.sum_le_sum fun i _ => by rw [← abs_mul]; exact le_abs_self _
            have hA := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin n) _ => sq_nonneg (x₀.val i))
            have hB := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin n) _ => sq_nonneg (z 0 i - x₀.val i))
            nlinarith [hExpand, hCross, hCS, hA, hB]
          have hS := Real.sqrt_le_sqrt hSq
          rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hS
        have hM2_0 : Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, z 0 i ^ 2) ≤
            Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, x₀.val i ^ 2) + Real.sqrt Δ * M * r₀ := by
          have hPull (v : Fin n → ℝ) : Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, v i ^ 2) =
              Real.sqrt (∑ i : Fin n, v i ^ 2) / (k : ℝ) := by
            rw [Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv, Real.sqrt_sq hkR.le, inv_mul_eq_div]
          rw [hPull (z 0), hPull x₀.val]
          have hDiv := div_le_div_of_nonneg_right (hTri.trans (add_le_add_right hStep0 _)) hkR.le
          refine hDiv.trans_eq ?_
          dsimp only [M]; field_simp [hkR.ne']
        rcases hz with ⟨m, hm⟩
        refine Fin.cases ?_ ?_ m hm
        · intro hBad0
          exfalso
          have hNonneg : 0 ≤ Real.sqrt Δ * M * R_tail := by positivity
          rw [hRsplit, mul_add] at hBad0
          linarith only [hBad0, hM2_0, hNonneg]
        · intro m' hm'
          refine ⟨m', ?_⟩
          rw [hRsplit, mul_add] at hm'
          linarith only [hm', hM2_0]
    have hB0Meas : MeasurableSet B0 := by
      have hEval₀ : Continuous (fun z : Fin (N + 1) → Fin n → ℝ => z 0) := continuous_apply 0
      have hTerm (i : Fin n) : Continuous (fun z : Fin (N + 1) → Fin n → ℝ => (z 0 i - x₀.val i) ^ 2) :=
        (((continuous_apply i : Continuous (fun x : Fin n → ℝ => x i)).comp hEval₀).sub
          (show Continuous (fun _ : Fin (N + 1) → Fin n → ℝ => x₀.val i) from continuous_const)).pow 2
      exact (isOpen_lt continuous_const
        (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ => hTerm i))).measurableSet
    have hB1Meas : MeasurableSet B1 := by
      have hB1Eq : B1 = ⋃ m : Fin N, {z : Fin (N + 1) → Fin n → ℝ |
          Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, z 0 i ^ 2) + Real.sqrt Δ * M * R_tail <
            Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, z m.succ i ^ 2)} := by
        ext z; simp [B1]
      rw [hB1Eq]
      exact MeasurableSet.iUnion fun m => (isOpen_lt
        ((Real.continuous_sqrt.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp (continuous_apply 0)).pow 2))).add continuous_const)
        (Real.continuous_sqrt.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp (continuous_apply m.succ)).pow 2)))).measurableSet
    refine (measure_mono hSub).trans ((measure_union_le B0 B1).trans ?_)
    have hFactor (x₁ : Fin n → ℝ) (z' : Fin N → Fin n → ℝ) :
        dysonTiltedWeight (k := k) Δ Φ x₀.val (Fin.cons x₁ z') =
          ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))) /
            dysonOneStepPartition k Δ (Φ 0) x₀.val) *
          dysonTiltedWeight (k := k) Δ ΦTail x₁ z' :=
      dysonTiltedWeight_cons Δ Φ x₀.val x₁ z'
    have hStrict1 : ∀ᵐ x₁ ∂dysonMotionMeasure Δ x₀, StrictMono x₁ :=
      ae_strictMono_dysonMotionMeasure Δ x₀
    -- Bound 1: `Q(B0) ≤ exp(-k²)`
    have hQB0 : dysonTiltedChainMeasure (k := k) Δ Φ x₀.val B0 ≤ ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2))) := by
      unfold dysonTiltedChainMeasure
      rw [withDensity_apply _ hB0Meas, ← lintegral_indicator hB0Meas,
        lintegral_dysonChainMeasure_succ hΔ x₀ _ ((measurable_dysonTiltedWeight hΔ Φ x₀.val).indicator hB0Meas)]
      let A0 : Set (Fin n → ℝ) := {y : Fin n → ℝ | Real.sqrt Δ * r₀ * (n : ℝ) < Real.sqrt (∑ i : Fin n, (y i - x₀.val i) ^ 2)}
      have hA0Meas : MeasurableSet A0 :=
        (isOpen_lt continuous_const (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).sub continuous_const).pow 2))).measurableSet
      have hInner (x₁ : Fin n → ℝ) (hx₁ : StrictMono x₁) :
          (∫⁻ z', B0.indicator (dysonTiltedWeight (k := k) Δ Φ x₀.val) (Fin.cons x₁ z') ∂dysonChainMeasure N Δ x₁) =
            A0.indicator (fun y => ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (y i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))) /
              dysonOneStepPartition k Δ (Φ 0) x₀.val)) x₁ := by
        by_cases hmem : x₁ ∈ A0
        · rw [indicator_of_mem hmem]
          have hInd : ∀ z', B0.indicator (dysonTiltedWeight (k := k) Δ Φ x₀.val) (Fin.cons x₁ z') =
              ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
                ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))) /
                dysonOneStepPartition k Δ (Φ 0) x₀.val) *
              dysonTiltedWeight (k := k) Δ ΦTail x₁ z' := fun z' => by
            rw [indicator_of_mem (by simpa [B0, A0] using hmem), hFactor]
          simp_rw [hInd]
          rw [lintegral_const_mul _ (measurable_dysonTiltedWeight hΔ ΦTail x₁)]
          have hP := (dysonTiltedChainMeasure_isProbability (k := k) hΔ N ΦTail ⟨x₁, hx₁.monotone⟩).measure_univ
          unfold dysonTiltedChainMeasure at hP
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hP
          rw [hP, mul_one]
        · rw [indicator_of_notMem hmem]
          have hInd : ∀ z', B0.indicator (dysonTiltedWeight (k := k) Δ Φ x₀.val) (Fin.cons x₁ z') = 0 := fun z' =>
            indicator_of_notMem (by simpa [B0, A0] using hmem) _
          simp_rw [hInd, lintegral_zero]
      rw [lintegral_congr_ae (hStrict1.mono hInner), lintegral_indicator hA0Meas]
      exact dysonTiltedOneStep_displacement_tail hk hkn hΔ hΔ1 x₀ (Φ 0)
    -- Bound 2: `Q(B1) ≤ N * exp(-k²)`
    have hQB1 : dysonTiltedChainMeasure (k := k) Δ Φ x₀.val B1 ≤
        ENNReal.ofReal ((N : ℝ) * Real.exp (-((k : ℝ) ^ 2))) := by
      unfold dysonTiltedChainMeasure
      rw [withDensity_apply _ hB1Meas, ← lintegral_indicator hB1Meas,
        lintegral_dysonChainMeasure_succ hΔ x₀ _ ((measurable_dysonTiltedWeight hΔ Φ x₀.val).indicator hB1Meas)]
      have hInner (x₁ : Fin n → ℝ) (hx₁ : StrictMono x₁) :
          (∫⁻ z', B1.indicator (dysonTiltedWeight (k := k) Δ Φ x₀.val) (Fin.cons x₁ z') ∂dysonChainMeasure N Δ x₁) ≤
            ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))) /
              dysonOneStepPartition k Δ (Φ 0) x₀.val) *
            ENNReal.ofReal ((N : ℝ) * Real.exp (-((k : ℝ) ^ 2))) := by
        let E1 : Set (Fin N → Fin n → ℝ) := {z' | ∃ m : Fin N,
          Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, x₁ i ^ 2) + Real.sqrt Δ * M * R_tail <
            Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, z' m i ^ 2)}
        have hE1Meas : MeasurableSet E1 := by
          have hE1Eq : E1 = ⋃ m : Fin N, {z' : Fin N → Fin n → ℝ |
              Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, x₁ i ^ 2) + Real.sqrt Δ * M * R_tail <
                Real.sqrt ((1 / (k : ℝ) ^ 2) * ∑ i : Fin n, z' m i ^ 2)} := by
            ext z'; simp [E1]
          rw [hE1Eq]
          exact MeasurableSet.iUnion fun m => (isOpen_lt continuous_const
            (Real.continuous_sqrt.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
              ((continuous_apply i).comp (continuous_apply m)).pow 2)))).measurableSet
        have hInd (z' : Fin N → Fin n → ℝ) :
            B1.indicator (dysonTiltedWeight (k := k) Δ Φ x₀.val) (Fin.cons x₁ z') =
              ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
                ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))) /
                dysonOneStepPartition k Δ (Φ 0) x₀.val) *
              E1.indicator (dysonTiltedWeight (k := k) Δ ΦTail x₁) z' := by
          by_cases hm : z' ∈ E1
          · rw [indicator_of_mem hm, indicator_of_mem (by simpa [B1, E1] using hm), hFactor]
          · rw [indicator_of_notMem hm, indicator_of_notMem (by simpa [B1, E1] using hm), mul_zero]
        simp_rw [hInd]
        rw [lintegral_const_mul _ ((measurable_dysonTiltedWeight hΔ ΦTail x₁).indicator hE1Meas),
          lintegral_indicator hE1Meas]
        have hIH : dysonTiltedChainMeasure (k := k) Δ ΦTail x₁ E1 ≤
            ENNReal.ofReal ((N : ℝ) * Real.exp (-((k : ℝ) ^ 2))) := ih ΦTail ⟨x₁, hx₁.monotone⟩
        unfold dysonTiltedChainMeasure at hIH
        rw [withDensity_apply _ hE1Meas] at hIH
        exact mul_le_mul_right hIH _
      refine (lintegral_mono_ae (hStrict1.mono hInner)).trans ?_
      have hMeas1 : Measurable (fun x₁ : Fin n → ℝ =>
          ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
            ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))) /
            dysonOneStepPartition k Δ (Φ 0) x₀.val)) :=
        (((Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((TrigPoly.contDiff_eval (Φ 0) 0).continuous.comp ((continuous_apply i).div_const _)).sub continuous_const))).measurable).div_const _).ennreal_ofReal
      rw [lintegral_mul_const _ hMeas1]
      have hZ1 : (∫⁻ x₁, ENNReal.ofReal (Real.exp ((k : ℝ) * ∑ i : Fin n,
          ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))) /
          dysonOneStepPartition k Δ (Φ 0) x₀.val) ∂dysonMotionMeasure Δ x₀) = 1 := by
        have hZPos := dysonOneStepPartition_pos (n := n) (k := k) hΔ (Φ 0) x₀.val
        have hZEq : dysonOneStepPartition k Δ (Φ 0) x₀.val =
            ∫ x₁, Real.exp ((k : ℝ) * ∑ i : Fin n,
              ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))))
            ∂dysonMotionMeasure Δ x₀ := by
          unfold dysonOneStepPartition; rw [dif_pos (show Monotone x₀.val from x₀.property)]
        have hInt : Integrable (fun x₁ : Fin n → ℝ => Real.exp ((k : ℝ) * ∑ i : Fin n,
            ((Φ 0).eval (x₁ i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ)))))
            (dysonMotionMeasure Δ x₀) := by
          haveI := dysonMotionMeasure_isProbability hΔ x₀
          refine (integrable_const (Real.exp (2 * (k : ℝ) * (n : ℝ) * (Φ 0).norm0))).mono'
            (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
              ((TrigPoly.contDiff_eval (Φ 0) 0).continuous.comp ((continuous_apply i).div_const _)).sub continuous_const))).aestronglyMeasurable
            (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              refine Real.exp_le_exp.mpr ?_
              have hS : ∑ i : Fin n, ((Φ 0).eval (y i / Real.sqrt (k : ℝ)) - (Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))) ≤
                  2 * (n : ℝ) * (Φ 0).norm0 := by
                calc _ ≤ ∑ i : Fin n, (|(Φ 0).eval (y i / Real.sqrt (k : ℝ))| + |(Φ 0).eval (x₀.val i / Real.sqrt (k : ℝ))|) :=
                      Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_sub _ _)
                  _ ≤ ∑ _ : Fin n, ((Φ 0).norm0 + (Φ 0).norm0) :=
                      Finset.sum_le_sum fun _ _ => add_le_add ((Φ 0).abs_eval_le _) ((Φ 0).abs_eval_le _)
                  _ = 2 * (n : ℝ) * (Φ 0).norm0 := by simp; ring
              exact (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg k)).trans_eq (by ring))
        rw [← ofReal_integral_eq_lintegral_ofReal (hInt.div_const _)
          (ae_of_all _ fun _ => div_nonneg (Real.exp_nonneg _) hZPos.le),
          integral_div, ← hZEq, div_self hZPos.ne', ENNReal.ofReal_one]
      rw [hZ1, one_mul]
    refine (add_le_add hQB0 hQB1).trans_eq ?_
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
    congr 1; push_cast; ring

end

end AggarwalHuang
