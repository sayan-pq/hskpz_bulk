import SixVertexJams.Inhomogeneous
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs

open scoped BigOperators

namespace SixVertexJams.Inhomogeneous

open Polynomial

noncomputable section

/-- The weight of all rows except the first. -/
def upperRowsWeight {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) (σ : Configuration (N + 1)) : ℝ :=
  ∏ r : Fin N, ∏ c : Fin (N + 1),
    Deletion.spectralWeight P (xi r + zeta c) (σ.val.occupation r.succ c)

theorem weight_eq_erased_bottom {N : ℕ} (P : Spectral.Parameters) (x : ℝ) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) (σ : Configuration (N + 1)) :
    weight P (Fin.cons x xi) zeta σ =
      (∏ c ∈ Finset.univ.erase (Probe.outerColumn σ 0),
        if c < Probe.outerColumn σ 0 then P.bAt (x + zeta c) else P.aAt (x + zeta c)) *
        P.c * upperRowsWeight P xi zeta σ := by
  let exit := Probe.outerColumn σ 0
  let vertex := fun c : Fin (N + 1) =>
    Deletion.spectralWeight P (x + zeta c) (σ.val.occupation 0 c)
  unfold weight
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change (∏ c, vertex c) * upperRowsWeight P xi zeta σ = _
  rw [← Finset.prod_erase_mul Finset.univ vertex (Finset.mem_univ exit)]
  have hTurn : vertex exit = P.c := by
    dsimp only [vertex]
    rw [BoundaryTransform.occupation_bottom_turn, Deletion.spectralWeight_turn]
  rw [hTurn]
  congr 2
  apply Finset.prod_congr rfl
  intro c hc
  have hn : c ≠ exit := (Finset.mem_erase.mp hc).1
  rcases lt_or_gt_of_ne hn with hLeft | hRight
  · dsimp only [vertex]
    rw [BoundaryTransform.occupation_bottom_left σ hLeft, Deletion.spectralWeight_horizontal,
      if_pos hLeft]
  · dsimp only [vertex]
    rw [BoundaryTransform.occupation_bottom_right σ hRight, Deletion.spectralWeight_empty,
      if_neg (not_lt_of_gt hRight)]

/-- Form the polynomial after replacing each non-turn bottom-row weight by
a polynomial. The sole turn factor and all higher rows are constant. -/
def rowPolynomial {N : ℕ} {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (P : Spectral.Parameters) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ)
    (a b : Fin (N + 1) → R[X]) : R[X] :=
  ∑ σ : Configuration (N + 1),
    C (lift (P.c * upperRowsWeight P xi zeta σ)) *
      ∏ c ∈ Finset.univ.erase (Probe.outerColumn σ 0),
        if c < Probe.outerColumn σ 0 then b c else a c

theorem rowPolynomial_natDegree_le {N : ℕ} {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (P : Spectral.Parameters) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ)
    (a b : Fin (N + 1) → R[X])
    (ha : ∀ c, (a c).natDegree ≤ 1) (hb : ∀ c, (b c).natDegree ≤ 1) :
    (rowPolynomial lift P xi zeta a b).natDegree ≤ N := by
  unfold rowPolynomial
  apply natDegree_sum_le_of_forall_le
  intro σ _
  let turn := Probe.outerColumn σ 0
  calc
    _ ≤ (∏ c ∈ Finset.univ.erase turn, if c < turn then b c else a c).natDegree :=
      natDegree_C_mul_le _ _
    _ ≤ ∑ c ∈ Finset.univ.erase turn, (if c < turn then b c else a c).natDegree :=
      natDegree_prod_le _ _
    _ ≤ ∑ _ ∈ Finset.univ.erase turn, 1 := by
      apply Finset.sum_le_sum
      intro c _
      split_ifs
      · exact hb c
      · exact ha c
    _ = N := by simp [Finset.card_erase_of_mem (Finset.mem_univ turn)]

/-- Evaluation of the row polynomial in an arbitrary coefficient ring.
A shared gauge on the non-turn entries contributes its Nth power. -/
theorem eval_rowPolynomial {N : ℕ} {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (P : Spectral.Parameters) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ)
    (a b : Fin (N + 1) → R[X]) (x : ℝ) (z gauge : R)
    (ha : ∀ c, (a c).eval z = gauge * lift (P.aAt (x + zeta c)))
    (hb : ∀ c, (b c).eval z = gauge * lift (P.bAt (x + zeta c))) :
    (rowPolynomial lift P xi zeta a b).eval z =
      gauge ^ N * lift (partition P (Fin.cons x xi) zeta) := by
  unfold rowPolynomial partition
  rw [eval_finsetSum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [eval_mul, eval_C, eval_prod, weight_eq_erased_bottom]
  have hEval (col : Fin (N + 1)) :
      (if col < Probe.outerColumn σ 0 then b col else a col).eval z =
        gauge * lift (if col < Probe.outerColumn σ 0 then P.bAt (x + zeta col) else P.aAt (x + zeta col)) := by
    split_ifs
    · exact hb col
    · exact ha col
  simp_rw [hEval]
  rw [Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ (Probe.outerColumn σ 0)), Finset.card_univ,
    Fintype.card_fin]
  simp only [map_mul, map_prod, Nat.add_sub_cancel]
  ring

/-- Critical-regime polynomial in the first row shift. -/
def criticalRowPolynomial {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) : ℝ[X] :=
  rowPolynomial (RingHom.id ℝ) P xi zeta
    (fun c => C (P.gammaMinus - zeta c) - X)
    (fun c => C (P.gammaPlus + zeta c) + X)

theorem criticalRowPolynomial_natDegree_le {N : ℕ} (P : Spectral.Parameters)
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) :
    (criticalRowPolynomial P xi zeta).natDegree ≤ N := by
  unfold criticalRowPolynomial
  apply rowPolynomial_natDegree_le
  · intro c
    exact (natDegree_sub_le _ _).trans (by simp)
  · intro c
    exact (natDegree_add_le _ _).trans (by simp)

theorem criticalRowPolynomial_eval {N : ℕ} (P : Spectral.Parameters)
    (h : P.regime = .critical) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) (x : ℝ) :
    (criticalRowPolynomial P xi zeta).eval x = partition P (Fin.cons x xi) zeta := by
  unfold criticalRowPolynomial
  have hp := eval_rowPolynomial (RingHom.id ℝ) P xi zeta
    (fun c => C (P.gammaMinus - zeta c) - X) (fun c => C (P.gammaPlus + zeta c) + X)
    x x 1
    (fun c => by simp [Spectral.Parameters.aAt, h, Spectral.sine]; ring)
    (fun c => by simp [Spectral.Parameters.bAt, h, Spectral.sine]; ring)
  simpa using hp

def criticalRowVandermonde {N : ℕ} (xi : Fin N → ℝ) : ℝ[X] :=
  ∏ r, (C (xi r) - X)

theorem criticalRowVandermonde_natDegree_le {N : ℕ} (xi : Fin N → ℝ) :
    (criticalRowVandermonde xi).natDegree ≤ N := by
  unfold criticalRowVandermonde
  calc
    _ ≤ ∑ r : Fin N, (C (xi r) - X).natDegree :=
      natDegree_prod_le (Finset.univ : Finset (Fin N)) (fun r => C (xi r) - X)
    _ ≤ ∑ _ : Fin N, 1 := by
      apply Finset.sum_le_sum
      intro r _
      exact (natDegree_sub_le _ _).trans (by simp)
    _ = N := by simp

/-- Cross-multiplication by the part of the critical row Vandermonde
depending on the variable row leaves a polynomial of degree at most 2N.
The constant scalar accounts for all other spectral differences. -/
def criticalCrossPolynomial {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) (constant : ℝ) : ℝ[X] :=
  C constant * (criticalRowVandermonde xi * criticalRowPolynomial P xi zeta)

theorem criticalCrossPolynomial_natDegree_le {N : ℕ} (P : Spectral.Parameters)
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) (constant : ℝ) :
    (criticalCrossPolynomial P xi zeta constant).natDegree ≤ 2 * N := by
  unfold criticalCrossPolynomial
  refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
  have hV := criticalRowVandermonde_natDegree_le xi
  have hZ := criticalRowPolynomial_natDegree_le P xi zeta
  omega

theorem criticalCrossPolynomial_eval {N : ℕ} (P : Spectral.Parameters)
    (h : P.regime = .critical) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ)
    (constant x : ℝ) :
    (criticalCrossPolynomial P xi zeta constant).eval x =
      constant * (∏ r, (xi r - x)) * partition P (Fin.cons x xi) zeta := by
  simp only [criticalCrossPolynomial, eval_mul, eval_C, criticalRowPolynomial_eval P h,
    criticalRowVandermonde, eval_prod, eval_sub, eval_X, mul_assoc]

private def affinePolynomial {R : Type*} [CommRing R] (a b : R) : R[X] :=
  C a + C b * X

private theorem affinePolynomial_natDegree_le {R : Type*} [CommRing R] (a b : R) :
    (affinePolynomial a b).natDegree ≤ 1 := by
  unfold affinePolynomial
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

/-- The degree-one polynomial for a gauged spectral difference. -/
def spectralDifferencePolynomial {R : Type*} [CommRing R] (exp : ℝ → R) (amp : R)
    (c : ℝ) : R[X] :=
  affinePolynomial (amp * exp c) (-amp * exp (-c))

/-- The degree-one polynomial for a gauged spectral sum. -/
def spectralSumPolynomial {R : Type*} [CommRing R] (exp : ℝ → R) (amp : R)
    (c : ℝ) : R[X] :=
  affinePolynomial (-amp * exp (-c)) (amp * exp c)

theorem spectralDifferencePolynomial_natDegree_le {R : Type*} [CommRing R]
    (exp : ℝ → R) (amp : R) (c : ℝ) :
    (spectralDifferencePolynomial exp amp c).natDegree ≤ 1 :=
  affinePolynomial_natDegree_le _ _

theorem spectralSumPolynomial_natDegree_le {R : Type*} [CommRing R]
    (exp : ℝ → R) (amp : R) (c : ℝ) :
    (spectralSumPolynomial exp amp c).natDegree ≤ 1 :=
  affinePolynomial_natDegree_le _ _

theorem spectralDifferencePolynomial_eval {R : Type*} [CommRing R]
    (exp : ℝ → R) (hAdd : ∀ x y, exp (x + y) = exp x * exp y) (amp : R) (c x : ℝ) :
    (spectralDifferencePolynomial exp amp c).eval (exp (2 * x)) =
      exp x * (amp * (exp (c - x) - exp (-(c - x)))) := by
  have h₁ : exp x * exp (c - x) = exp c := by
    rw [← hAdd, show x + (c - x) = c by ring]
  have h₂ : exp x * exp (-(c - x)) = exp (-c) * exp (2 * x) := by
    rw [← hAdd, ← hAdd, show x + -(c - x) = -c + 2 * x by ring]
  simp only [spectralDifferencePolynomial, affinePolynomial, eval_add, eval_mul, eval_C, eval_X]
  calc
    _ = amp * (exp c - exp (-c) * exp (2 * x)) := by ring
    _ = _ := by rw [← h₁, ← h₂]; ring

theorem spectralSumPolynomial_eval {R : Type*} [CommRing R]
    (exp : ℝ → R) (hAdd : ∀ x y, exp (x + y) = exp x * exp y) (amp : R) (c x : ℝ) :
    (spectralSumPolynomial exp amp c).eval (exp (2 * x)) =
      exp x * (amp * (exp (c + x) - exp (-(c + x)))) := by
  have h₁ : exp x * exp (c + x) = exp c * exp (2 * x) := by
    rw [← hAdd, ← hAdd, show x + (c + x) = c + 2 * x by ring]
  have h₂ : exp x * exp (-(c + x)) = exp (-c) := by
    rw [← hAdd, show x + -(c + x) = -c by ring]
  simp only [spectralSumPolynomial, affinePolynomial, eval_add, eval_mul, eval_C, eval_X]
  calc
    _ = amp * (exp c * exp (2 * x) - exp (-c)) := by ring
    _ = _ := by rw [← h₁, ← h₂]; ring


theorem spectralDifferencePolynomial_eval_aAt {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (exp : ℝ → R) (hAdd : ∀ x y, exp (x + y) = exp x * exp y) (amp : R) (P : Spectral.Parameters)
    (hSine : ∀ u, lift (Spectral.sine P.regime u) = amp * (exp u - exp (-u))) (zeta x : ℝ) :
    (spectralDifferencePolynomial exp amp (P.gammaMinus - zeta)).eval (exp (2 * x)) =
      exp x * lift (P.aAt (x + zeta)) := by
  rw [spectralDifferencePolynomial_eval exp hAdd, Spectral.Parameters.aAt, hSine]
  rw [show P.gammaMinus - zeta - x = P.gammaMinus - (x + zeta) by ring]

theorem spectralSumPolynomial_eval_bAt {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (exp : ℝ → R) (hAdd : ∀ x y, exp (x + y) = exp x * exp y) (amp : R) (P : Spectral.Parameters)
    (hSine : ∀ u, lift (Spectral.sine P.regime u) = amp * (exp u - exp (-u))) (zeta x : ℝ) :
    (spectralSumPolynomial exp amp (P.gammaPlus + zeta)).eval (exp (2 * x)) =
      exp x * lift (P.bAt (x + zeta)) := by
  rw [spectralSumPolynomial_eval exp hAdd, Spectral.Parameters.bAt, hSine]
  rw [show P.gammaPlus + zeta + x = P.gammaPlus + (x + zeta) by ring]

/-- Polynomial in the squared exponential rapidity. Each of the N
non-turn bottom-row weights contributes one exponential gauge. -/
def transformedRowPolynomial {N : ℕ} {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (exp : ℝ → R) (amp : R) (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) : R[X] :=
  rowPolynomial lift P xi zeta
    (fun c => spectralDifferencePolynomial exp amp (P.gammaMinus - zeta c))
    (fun c => spectralSumPolynomial exp amp (P.gammaPlus + zeta c))

theorem transformedRowPolynomial_natDegree_le {N : ℕ} {R : Type*} [CommRing R]
    (lift : ℝ →+* R) (exp : ℝ → R) (amp : R) (P : Spectral.Parameters)
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) :
    (transformedRowPolynomial lift exp amp P xi zeta).natDegree ≤ N := by
  apply rowPolynomial_natDegree_le
  · exact fun _ => spectralDifferencePolynomial_natDegree_le _ _ _
  · exact fun _ => spectralSumPolynomial_natDegree_le _ _ _

theorem transformedRowPolynomial_eval {N : ℕ} {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (exp : ℝ → R) (hAdd : ∀ x y, exp (x + y) = exp x * exp y) (amp : R) (P : Spectral.Parameters)
    (hSine : ∀ u, lift (Spectral.sine P.regime u) = amp * (exp u - exp (-u)))
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) (x : ℝ) :
    (transformedRowPolynomial lift exp amp P xi zeta).eval (exp (2 * x)) =
      exp x ^ N * lift (partition P (Fin.cons x xi) zeta) := by
  apply eval_rowPolynomial
  · exact fun c => spectralDifferencePolynomial_eval_aAt lift exp hAdd amp P hSine (zeta c) x
  · exact fun c => spectralSumPolynomial_eval_bAt lift exp hAdd amp P hSine (zeta c) x

def transformedRowVandermonde {N : ℕ} {R : Type*} [CommRing R]
    (exp : ℝ → R) (amp : R) (xi : Fin N → ℝ) : R[X] :=
  ∏ r, spectralDifferencePolynomial exp amp (xi r)

theorem transformedRowVandermonde_natDegree_le {N : ℕ} {R : Type*} [CommRing R]
    (exp : ℝ → R) (amp : R) (xi : Fin N → ℝ) :
    (transformedRowVandermonde exp amp xi).natDegree ≤ N := by
  unfold transformedRowVandermonde
  calc
    _ ≤ ∑ r : Fin N, (spectralDifferencePolynomial exp amp (xi r)).natDegree :=
      natDegree_prod_le Finset.univ _
    _ ≤ ∑ _ : Fin N, 1 := Finset.sum_le_sum fun _ _ =>
      spectralDifferencePolynomial_natDegree_le _ _ _
    _ = N := by simp

theorem transformedRowVandermonde_eval {N : ℕ} {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (exp : ℝ → R) (hAdd : ∀ x y, exp (x + y) = exp x * exp y) (amp : R) (P : Spectral.Parameters)
    (hSine : ∀ u, lift (Spectral.sine P.regime u) = amp * (exp u - exp (-u)))
    (xi : Fin N → ℝ) (x : ℝ) :
    (transformedRowVandermonde exp amp xi).eval (exp (2 * x)) =
      exp x ^ N * lift (∏ r, Spectral.sine P.regime (xi r - x)) := by
  simp_rw [transformedRowVandermonde, eval_prod, spectralDifferencePolynomial_eval exp hAdd, ← hSine]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_prod]

/-- Cross-multiplied partition polynomial for an exponential spectral
parameter. The row Vandermonde contributes the same gauge as the partition. -/
def transformedCrossPolynomial {N : ℕ} {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (exp : ℝ → R) (amp : R) (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) (constant : R) : R[X] :=
  C constant * (transformedRowVandermonde exp amp xi * transformedRowPolynomial lift exp amp P xi zeta)

theorem transformedCrossPolynomial_natDegree_le {N : ℕ} {R : Type*} [CommRing R]
    (lift : ℝ →+* R) (exp : ℝ → R) (amp : R) (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) (constant : R) :
    (transformedCrossPolynomial lift exp amp P xi zeta constant).natDegree ≤ 2 * N := by
  unfold transformedCrossPolynomial
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have hV := transformedRowVandermonde_natDegree_le exp amp xi
  have hZ := transformedRowPolynomial_natDegree_le lift exp amp P xi zeta
  omega

theorem transformedCrossPolynomial_eval {N : ℕ} {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (exp : ℝ → R) (hAdd : ∀ x y, exp (x + y) = exp x * exp y) (amp : R) (P : Spectral.Parameters)
    (hSine : ∀ u, lift (Spectral.sine P.regime u) = amp * (exp u - exp (-u)))
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) (constant : R) (x : ℝ) :
    (transformedCrossPolynomial lift exp amp P xi zeta constant).eval (exp (2 * x)) =
      exp x ^ (2 * N) * constant * lift (∏ r, Spectral.sine P.regime (xi r - x)) *
        lift (partition P (Fin.cons x xi) zeta) := by
  rw [transformedCrossPolynomial, eval_mul, eval_mul, eval_C,
    transformedRowVandermonde_eval lift exp hAdd amp P hSine xi x,
    transformedRowPolynomial_eval lift exp hAdd amp P hSine xi zeta x,
    two_mul N, pow_add]
  ring


theorem antiferroelectric_sine_exponential (P : Spectral.Parameters)
    (h : P.regime = .antiferroelectric) (u : ℝ) :
    Spectral.sine P.regime u = (1 / 2 : ℝ) * (Real.exp u - Real.exp (-u)) := by
  simp only [h, Spectral.sine, Real.sinh_eq]
  ring

def antiferroelectricCrossPolynomial {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) (constant : ℝ) : ℝ[X] :=
  transformedCrossPolynomial (RingHom.id ℝ) Real.exp (1 / 2) P xi zeta constant

theorem antiferroelectricCrossPolynomial_natDegree_le {N : ℕ} (P : Spectral.Parameters)
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) (constant : ℝ) :
    (antiferroelectricCrossPolynomial P xi zeta constant).natDegree ≤ 2 * N :=
  transformedCrossPolynomial_natDegree_le _ _ _ _ _ _ _

theorem antiferroelectricCrossPolynomial_eval {N : ℕ} (P : Spectral.Parameters)
    (h : P.regime = .antiferroelectric) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ)
    (constant x : ℝ) :
    (antiferroelectricCrossPolynomial P xi zeta constant).eval (Real.exp (2 * x)) =
      Real.exp x ^ (2 * N) * constant * (∏ r, Real.sinh (xi r - x)) *
        partition P (Fin.cons x xi) zeta := by
  have hs : ∀ u, RingHom.id ℝ (Spectral.sine P.regime u) =
      (1 / 2 : ℝ) * (Real.exp u - Real.exp (-u)) := antiferroelectric_sine_exponential P h
  simpa [antiferroelectricCrossPolynomial, h, Spectral.sine] using
    transformedCrossPolynomial_eval (RingHom.id ℝ) Real.exp Real.exp_add (1 / 2) P hs
      xi zeta constant x

def disorderedExponential (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem disorderedExponential_add (x y : ℝ) :
    disorderedExponential (x + y) = disorderedExponential x * disorderedExponential y := by
  unfold disorderedExponential
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]


theorem disordered_sine_exponential (P : Spectral.Parameters)
    (h : P.regime = .disordered) (u : ℝ) :
    (Spectral.sine P.regime u : ℂ) =
      (-Complex.I / 2) * (disorderedExponential u - disorderedExponential (-u)) := by
  rw [h, Spectral.sine, Complex.ofReal_sin, Complex.sin]
  unfold disorderedExponential
  rw [Complex.ofReal_neg]
  ring

def disorderedCrossPolynomial {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) (constant : ℂ) : ℂ[X] :=
  transformedCrossPolynomial Complex.ofRealHom disorderedExponential (-Complex.I / 2)
    P xi zeta constant

theorem disorderedCrossPolynomial_natDegree_le {N : ℕ} (P : Spectral.Parameters)
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) (constant : ℂ) :
    (disorderedCrossPolynomial P xi zeta constant).natDegree ≤ 2 * N :=
  transformedCrossPolynomial_natDegree_le _ _ _ _ _ _ _

theorem disorderedCrossPolynomial_eval {N : ℕ} (P : Spectral.Parameters)
    (h : P.regime = .disordered) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ)
    (constant : ℂ) (x : ℝ) :
    (disorderedCrossPolynomial P xi zeta constant).eval (disorderedExponential (2 * x)) =
      disorderedExponential x ^ (2 * N) * constant * ((∏ r, Real.sin (xi r - x)) : ℂ) *
        (partition P (Fin.cons x xi) zeta : ℂ) := by
  have hs : ∀ u, Complex.ofRealHom (Spectral.sine P.regime u) =
      (-Complex.I / 2) * (disorderedExponential u - disorderedExponential (-u)) :=
    disordered_sine_exponential P h
  simpa [disorderedCrossPolynomial, h, Spectral.sine] using
    transformedCrossPolynomial_eval Complex.ofRealHom disorderedExponential
      disorderedExponential_add (-Complex.I / 2) P hs xi zeta constant x

end

end SixVertexJams.Inhomogeneous
