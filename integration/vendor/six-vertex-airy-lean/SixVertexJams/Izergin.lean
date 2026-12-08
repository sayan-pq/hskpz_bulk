import SixVertexJams.NumeratorPolynomial
import SixVertexJams.SpectralGeneric
import SixVertexJams.SymmetricPartition

/-!
# Izergin–Korepin interpolation

After clearing denominators, the degree limit in the first row is
(2N) for a grid of size (N+1). There are (N+1) freezing nodes and
(N) coincident-row nodes. The interpolation is applied to either the
shift itself, the hyperbolic exponential, or the trigonometric
exponential, as appropriate to the regime.
-/

namespace SixVertexJams.Inhomogeneous

open Polynomial
open scoped BigOperators

noncomputable section

private def nodes {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) : Fin (N + 1) ⊕ Fin N → ℝ :=
  Sum.elim (fun j => P.gammaMinus - zeta j) xi

private theorem sine_ne_on_nodes {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ)
    (hRow : ∀ i j, i ≠ j → Spectral.sine P.regime (xi i - xi j) ≠ 0)
    (hCol : ∀ i j, i ≠ j → Spectral.sine P.regime (zeta i - zeta j) ≠ 0)
    (hFreeze : ∀ i j, P.aAt (xi i + zeta j) ≠ 0) :
    ∀ i j, i ≠ j → Spectral.sine P.regime (nodes P xi zeta i - nodes P xi zeta j) ≠ 0 := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hij' : j ≠ i := by rintro rfl; exact hij rfl
      change Spectral.sine P.regime
        ((P.gammaMinus - zeta i) - (P.gammaMinus - zeta j)) ≠ 0
      rw [show (P.gammaMinus - zeta i) - (P.gammaMinus - zeta j) = zeta j - zeta i by ring]
      exact hCol _ _ hij'
    | inr j =>
      change Spectral.sine P.regime (P.gammaMinus - zeta i - xi j) ≠ 0
      rw [show P.gammaMinus - zeta i - xi j = P.gammaMinus - (xi j + zeta i) by ring]
      exact hFreeze j i
  | inr i =>
    cases j with
    | inl j =>
      change Spectral.sine P.regime (xi i - (P.gammaMinus - zeta j)) ≠ 0
      rw [show xi i - (P.gammaMinus - zeta j) = -(P.gammaMinus - (xi i + zeta j)) by ring,
        Spectral.sine_neg]
      exact neg_ne_zero.mpr (hFreeze i j)
    | inr j =>
      exact hRow _ _ (fun h => hij (congrArg Sum.inr h))

private theorem agrees_at_nodes {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ)
    (ih : ∀ e : Fin N ↪ Fin (N + 1),
      partition P xi (zeta ∘ e) * denominator P xi (zeta ∘ e) = numerator P xi (zeta ∘ e)) :
    ∀ t, let x := nodes P xi zeta t
      partition P (Fin.cons x xi) zeta * denominator P (Fin.cons x xi) zeta =
        numerator P (Fin.cons x xi) zeta := by
  intro t
  cases t with
  | inl j =>
    dsimp [nodes]
    let row : Fin (N + 1) → ℝ := Fin.cons (P.gammaMinus - zeta j) xi
    let p := Equiv.swap (Fin.last N) j
    let col := zeta ∘ p
    refine partition_izergin_of_permute_columns P row zeta p
      (partition_column_perm P row zeta p) ?_
    change partition P row col * denominator P row col = numerator P row col
    have hFreeze : row 0 + col (Fin.last N) = P.gammaMinus := by
      simp [row, col, p]
    let e : Fin N ↪ Fin (N + 1) :=
      ⟨fun c => p c.castSucc, p.injective.comp (Fin.castSucc_injective N)⟩
    have hSmall := ih e
    change partition P (fun r : Fin N => row r.succ) (fun c : Fin N => col c.castSucc) *
      denominator P (fun r : Fin N => row r.succ) (fun c : Fin N => col c.castSucc) =
        numerator P (fun r : Fin N => row r.succ) (fun c : Fin N => col c.castSucc) at hSmall
    rw [partition_freezing_southeast P row col hFreeze, numerator_freezing_southeast P row col hFreeze,
      ← hSmall]
    unfold denominator
    rw [vandermonde_first P.regime row, vandermonde_last P.regime col]
    ring
  | inr i =>
    dsimp [nodes]
    let row : Fin (N + 1) → ℝ := Fin.cons (xi i) xi
    have hn : (0 : Fin (N + 1)) ≠ i.succ := (Fin.succ_ne_zero _).symm
    have he : row 0 = row i.succ := rfl
    rw [denominator, vandermonde_eq_zero_of_shift_eq P.regime row hn he,
      numerator_eq_zero_of_row_eq P row zeta hn he, zero_mul, mul_zero]

/-- Compare polynomials in a spectral coordinate while removing any
nonzero gauge factor used to make their exponents nonnegative. -/
private theorem compare_on_nodes {K : Type*} [Field K] {N : ℕ}
    (q p : K[X]) (hq : q.natDegree ≤ 2*N) (hp : p.natDegree ≤ 2*N)
    (lift : ℝ →+* K) (hLift : Function.Injective lift) (coordinate gauge : ℝ → K)
    (hg : ∀ x, gauge x ≠ 0) (xs : Fin (N + 1) ⊕ Fin N → ℝ)
    (hNodes : Function.Injective (coordinate ∘ xs)) (A B : ℝ → ℝ)
    (hQ : ∀ u, q.eval (coordinate u) = gauge u * lift (A u))
    (hP : ∀ u, p.eval (coordinate u) = gauge u * lift (B u))
    (h : ∀ i, A (xs i) = B (xs i)) :
    ∀ u, A u = B u := by
  have hPoly : q - p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (q-p) hNodes
    · intro i
      simp only [Function.comp_apply, eval_sub, hQ, hP, h, sub_self]
    · have hDeg := (natDegree_sub_le q p).trans (max_le hq hp)
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
  have hpq : q = p := sub_eq_zero.mp hPoly
  intro x
  apply hLift
  apply mul_left_cancel₀ (hg x)
  rw [← hQ, ← hP, hpq]

private theorem disordered_sine_zero_of_coordinate_eq (P : Spectral.Parameters)
    (h : P.regime = .disordered) {x y : ℝ}
    (he : disorderedExponential (2*x) = disorderedExponential (2*y)) :
    Spectral.sine P.regime (x-y) = 0 := by
  have h₁ : disorderedExponential (x-y) * disorderedExponential (x+y) =
      disorderedExponential (y-x) * disorderedExponential (x+y) := by
    rw [← disorderedExponential_add, ← disorderedExponential_add,
      show x-y+(x+y) = 2*x by ring, show y-x+(x+y) = 2*y by ring]
    exact he
  have h₂ := mul_right_cancel₀ (Complex.exp_ne_zero _) h₁
  apply Complex.ofReal_injective
  rw [disordered_sine_exponential P h, neg_sub, h₂, sub_self, mul_zero, Complex.ofReal_zero]

private theorem denominator_cons {N : ℕ} (P : Spectral.Parameters)
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) (x : ℝ) :
    denominator P (Fin.cons x xi) zeta =
      (vandermonde P.regime xi * vandermonde P.regime zeta) *
        ∏ r, Spectral.sine P.regime (xi r - x) := by
  unfold denominator
  rw [vandermonde_first]
  simp only [Fin.cons_succ, Fin.cons_zero]
  ring

private theorem compare_first_row {N : ℕ} (P : Spectral.Parameters)
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ)
    (hNodes : ∀ i j, i ≠ j →
      Spectral.sine P.regime (nodes P xi zeta i - nodes P xi zeta j) ≠ 0)
    (hEq : ∀ t, let x := nodes P xi zeta t
      partition P (Fin.cons x xi) zeta * denominator P (Fin.cons x xi) zeta =
        numerator P (Fin.cons x xi) zeta) :
    ∀ x, partition P (Fin.cons x xi) zeta * denominator P (Fin.cons x xi) zeta =
        numerator P (Fin.cons x xi) zeta := by
  let d := vandermonde P.regime xi * vandermonde P.regime zeta
  cases hr : P.regime with
  | critical =>
    apply compare_on_nodes (criticalCrossPolynomial P xi zeta d)
      (criticalNumeratorPolynomial P xi zeta)
      (criticalCrossPolynomial_natDegree_le _ _ _ _) (criticalNumeratorPolynomial_natDegree_le _ _ _)
      (RingHom.id ℝ) Function.injective_id id (fun _ => 1) (fun _ => one_ne_zero) (nodes P xi zeta)
    · intro i j he
      by_contra hn
      exact hNodes i j hn (by
        change nodes P xi zeta i = nodes P xi zeta j at he
        rw [he, sub_self, Spectral.sine_zero])
    · intro x
      rw [criticalCrossPolynomial_eval P hr, RingHom.id_apply, one_mul, denominator_cons]
      simp only [d, hr, Spectral.sine, id_eq]
      ring
    · intro x
      simpa only [id_eq, RingHom.id_apply, one_mul] using
        criticalNumeratorPolynomial_eval P hr xi zeta x
    · exact hEq
  | antiferroelectric =>
    apply compare_on_nodes (antiferroelectricCrossPolynomial P xi zeta d)
      (antiferroelectricNumeratorPolynomial P xi zeta)
      (antiferroelectricCrossPolynomial_natDegree_le _ _ _ _)
      (antiferroelectricNumeratorPolynomial_natDegree_le _ _ _)
      (RingHom.id ℝ) Function.injective_id (fun x => Real.exp (2*x))
      (fun x => Real.exp x ^ (2*N)) (fun x => pow_ne_zero _ (Real.exp_ne_zero _)) (nodes P xi zeta)
    · intro i j he
      by_contra hn
      have hx : nodes P xi zeta i = nodes P xi zeta j := by
        have hr := Real.exp_injective he
        linarith
      exact hNodes i j hn (by rw [hx, sub_self, Spectral.sine_zero])
    · intro x
      rw [antiferroelectricCrossPolynomial_eval P hr, RingHom.id_apply, denominator_cons]
      simp only [d, hr, Spectral.sine]
      ring
    · intro x
      exact antiferroelectricNumeratorPolynomial_eval P hr xi zeta x
    · exact hEq
  | disordered =>
    apply compare_on_nodes (disorderedCrossPolynomial P xi zeta (d : ℂ))
      (disorderedNumeratorPolynomial P xi zeta) (disorderedCrossPolynomial_natDegree_le _ _ _ _)
      (disorderedNumeratorPolynomial_natDegree_le _ _ _) Complex.ofRealHom Complex.ofReal_injective
      (fun x => disorderedExponential (2*x)) (fun x => disorderedExponential x ^ (2*N))
      (fun x => pow_ne_zero _ (Complex.exp_ne_zero _)) (nodes P xi zeta)
    · intro i j he
      by_contra hn
      exact hNodes i j hn (disordered_sine_zero_of_coordinate_eq P hr he)
    · intro x
      rw [disorderedCrossPolynomial_eval P hr, map_mul, denominator_cons, map_mul]
      simp only [d, hr, Spectral.sine, Complex.ofRealHom_eq_coe, Complex.ofReal_mul,
        Complex.ofReal_prod]
      ring
    · intro x
      exact disorderedNumeratorPolynomial_eval P hr xi zeta x
    · exact hEq

/-- The cleared Izergin determinant on separated interpolation data. -/
theorem partition_mul_denominator_eq_numerator_of_regular (P : Spectral.Parameters) {N : ℕ}
    (xi zeta : Fin N → ℝ)
    (hRow : ∀ i j, i ≠ j → Spectral.sine P.regime (xi i - xi j) ≠ 0)
    (hCol : ∀ i j, i ≠ j → Spectral.sine P.regime (zeta i - zeta j) ≠ 0)
    (hFreeze : ∀ i j, P.aAt (xi i + zeta j) ≠ 0) :
    partition P xi zeta * denominator P xi zeta = numerator P xi zeta := by
  induction N with
  | zero => simp [partition_empty, denominator, vandermonde, numerator]
  | succ N ih =>
    let tail : Fin N → ℝ := fun i => xi i.succ
    have hTail (i j : Fin N) (hn : i ≠ j) :
        Spectral.sine P.regime (tail i - tail j) ≠ 0 :=
      hRow _ _ (fun h => hn (Fin.succ_injective _ h))
    have hNoFreeze (i : Fin N) (j : Fin (N+1)) : P.aAt (tail i + zeta j) ≠ 0 :=
      hFreeze i.succ j
    have hSmall (e : Fin N ↪ Fin (N+1)) :
        partition P tail (zeta ∘ e) * denominator P tail (zeta ∘ e) = numerator P tail (zeta ∘ e) :=
      ih tail (zeta ∘ e) hTail (fun i j h => hCol (e i) (e j) (fun he => h (e.injective he)))
        (fun i j => hNoFreeze i (e j))
    have hAll := compare_first_row P tail zeta (sine_ne_on_nodes P tail zeta hTail hCol hNoFreeze)
      (agrees_at_nodes P tail zeta hSmall) (xi 0)
    have hCons : Fin.cons (xi 0) tail = xi := by
      funext i
      cases i using Fin.cases <;> rfl
    rwa [hCons] at hAll

/-- Equation (2.28) after clearing denominators, including coincident rows,
coincident columns, and cells at freezing shifts. -/
theorem partition_mul_denominator_eq_numerator (P : Spectral.Parameters) {N : ℕ}
    (xi zeta : Fin N → ℝ) :
    partition P xi zeta * denominator P xi zeta = numerator P xi zeta := by
  rw [mul_comm]
  symm
  apply numerator_eq_denominator_mul_partition_of_regular P
  intro x z h
  simpa only [mul_comm] using
    (partition_mul_denominator_eq_numerator_of_regular P x z h.rows h.columns h.noFreeze).symm

/-- The Izergin–Korepin determinant (2.28) at spectral shifts where the
fractions displayed in the manuscript are defined. -/
theorem partition_eq_izergin (P : Spectral.Parameters) {N : ℕ} (xi zeta : Fin N → ℝ)
    (hCell : ∀ i j, cellProduct P (xi i + zeta j) ≠ 0)
    (hDenominator : denominator P xi zeta ≠ 0) :
    partition P xi zeta =
      ((∏ i : Fin N, ∏ j : Fin N, cellProduct P (xi i + zeta j)) / denominator P xi zeta) *
        (Matrix.of fun i j => P.kernel (xi i + zeta j)).det := by
  rw [div_mul_eq_mul_div, ← numerator_eq_prefactor_mul_det P xi zeta hCell]
  exact (eq_div_iff hDenominator).mpr (partition_mul_denominator_eq_numerator P xi zeta)

end

end SixVertexJams.Inhomogeneous
