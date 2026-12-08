import SixVertexJams.ReferenceJets
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Continuous reference orthogonal polynomials

The derivative of the explicit residual kernel gives the monic
orthogonal polynomial in the two continuous regimes.
-/

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped BigOperators Topology Polynomial

namespace SixVertexJams.Spectral.Reference

noncomputable section

private theorem zero_mem_strip (P : Parameters) :
    (0 : ℂ).re ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
  ⟨by simpa using neg_neg_of_pos P.gammaPlus_pos, by simpa using P.gammaMinus_pos⟩

theorem analyticAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun u => ∑ i ∈ s, f i u) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact analyticAt_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) (k : ℕ) :
    iteratedDeriv k (fun u => ∑ i ∈ s, f i u) z = ∑ i ∈ s, iteratedDeriv k (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz' : iteratedDeriv k (0 : ℂ → ℂ) = 0 := by
      induction k with
      | zero => simp [iteratedDeriv_zero]
      | succ j ih => rw [iteratedDeriv_succ, ih]; funext u; exact deriv_const u 0
    simpa only [Finset.sum_empty] using! congrFun hz' z
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hf₁ := hf i (Finset.mem_insert_self i s)
    have hf₂ : ∀ j ∈ s, AnalyticAt ℂ (f j) z := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [show (fun u => f i u + ∑ j ∈ s, f j u) = f i + (fun u => ∑ j ∈ s, f j u) from rfl,
      iteratedDeriv_add hf₁.contDiffAt (analyticAt_finset_sum s hf₂).contDiffAt, ih hf₂]

/-- The complex Laplace transform of a real polynomial against the reference measure. -/
def polynomialLaplace (P : Parameters) (q : ℝ[X]) (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((q.eval x : ℝ) : ℂ) * Complex.exp (z * x) ∂referenceMeasure P

theorem integrable_complexReferenceMoment (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (z * x)) (referenceMeasure P) := by
  have hReal := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (mem_interior_integrableExpSet_referenceMeasure P hz) n
  refine (integrable_norm_iff (by fun_prop)).mp (hReal.norm.congr (.of_forall fun x => ?_))
  simp [Complex.norm_exp, Complex.mul_re, norm_mul, norm_pow, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

private theorem polynomial_times_laplace_sum (q : ℝ[X]) (z : ℂ) (n : ℕ) (x : ℝ) :
    (x : ℂ) ^ n * ((q.eval x : ℝ) : ℂ) * Complex.exp (z * x) =
      ∑ j ∈ Finset.range (q.natDegree + 1), (q.coeff j : ℂ) *
        ((x : ℂ) ^ (n + j) * Complex.exp (z * x)) := by
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add]
  ring

theorem integrable_polynomialReferenceMoment (P : Parameters) (q : ℝ[X]) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ) ^ n * ((q.eval x : ℝ) : ℂ) * Complex.exp (z * x))
      (referenceMeasure P) := by
  refine (integrable_finsetSum' (Finset.range (q.natDegree + 1)) fun j _ =>
    (integrable_complexReferenceMoment P hz (n + j)).const_mul (q.coeff j : ℂ)).congr ?_
  exact .of_forall fun x => by
    simpa only [Finset.sum_apply] using (polynomial_times_laplace_sum q z n x).symm

private theorem polynomialReferenceMoment_eq_sum (P : Parameters) (q : ℝ[X]) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) :
    (∫ x : ℝ, (x : ℂ) ^ n * ((q.eval x : ℝ) : ℂ) * Complex.exp (z * x) ∂referenceMeasure P) =
      ∑ j ∈ Finset.range (q.natDegree + 1), (q.coeff j : ℂ) *
        (∫ x : ℝ, (x : ℂ) ^ (n + j) * Complex.exp (z * x) ∂referenceMeasure P) := by
  rw [integral_congr_ae (.of_forall (polynomial_times_laplace_sum q z n))]
  rw [integral_finsetSum _ (fun j _ =>
    (integrable_complexReferenceMoment P hz (n + j)).const_mul (q.coeff j : ℂ))]
  simp_rw [integral_const_mul]

/-- All polynomial Laplace derivatives are the corresponding tilted moments. -/
theorem iteratedDeriv_polynomialLaplace (P : Parameters) (q : ℝ[X]) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) :
    iteratedDeriv n (polynomialLaplace P q) z =
      ∫ x : ℝ, (x : ℂ) ^ n * ((q.eval x : ℝ) : ℂ) * Complex.exp (z * x) ∂referenceMeasure P := by
  let M := complexMGF id (referenceMeasure P)
  have hExp := mem_interior_integrableExpSet_referenceMeasure P hz
  have hAnal := analyticAt_complexMGF (X := id) (μ := referenceMeasure P) hExp
  have hA (j : ℕ) : AnalyticAt ℂ (iteratedDeriv j M) z := by
    rw [iteratedDeriv_eq_iterate]
    exact hAnal.iterated_deriv j
  have hopen : IsOpen (Complex.re ⁻¹' Ioo (-P.gammaPlus) P.gammaMinus) :=
    isOpen_Ioo.preimage Complex.continuous_re
  have heq : polynomialLaplace P q =ᶠ[𝓝 z] fun u =>
      ∑ j ∈ Finset.range (q.natDegree + 1), (q.coeff j : ℂ) * iteratedDeriv j M u := by
    filter_upwards [hopen.eventually_mem hz] with u hu
    have hu' : u.re ∈ Ioo (-P.gammaPlus) P.gammaMinus := hu
    simp_rw [M, iteratedDeriv_complexMGF (mem_interior_integrableExpSet_referenceMeasure P hu')]
    simpa only [id_eq, polynomialLaplace, pow_zero, one_mul, zero_add] using
      polynomialReferenceMoment_eq_sum P q hu' 0
  rw [heq.iteratedDeriv_eq n,
    iteratedDeriv_finset_sum _ (f := fun j u => (q.coeff j : ℂ) * iteratedDeriv j M u)
      (fun j _ => analyticAt_const.mul (hA j)) n,
    polynomialReferenceMoment_eq_sum P q hz n]
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedDeriv_const_mul (q.coeff j : ℂ) (hA j).contDiffAt]
  have hD : iteratedDeriv n (iteratedDeriv j M) = iteratedDeriv (n + j) M := by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  rw [hD]
  exact congrArg ((q.coeff j : ℂ) * ·) (iteratedDeriv_complexMGF hExp (n + j))

/-- At zero the polynomial Laplace derivatives are real moments. -/
theorem iteratedDeriv_polynomialLaplace_zero (P : Parameters) (q : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (polynomialLaplace P q) 0 =
      ((∫ x : ℝ, x ^ n * q.eval x ∂referenceMeasure P : ℝ) : ℂ) := by
  rw [iteratedDeriv_polynomialLaplace P q (zero_mem_strip P) n, ← integral_complex_ofReal]
  push_cast
  simp

set_option maxHeartbeats 1200000 in
/-- The derivative relation obtained from the explicit residual identity. -/
theorem continuousLaplace_eq_moment_sub_sum (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (n : ℕ) {v : ℂ} (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    continuousLaplace P n v =
      (∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (v * x) ∂referenceMeasure P) -
        ∑ j ∈ Finset.range n, (iteratedDeriv n (continuousLaplace P j) 0 / continuousNorm P j) *
          continuousLaplace P j v := by
  let S : Set ℂ := Complex.re ⁻¹' Ioo (-P.gammaPlus) P.gammaMinus
  have hOpen : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have h0 : (0 : ℂ) ∈ S := zero_mem_strip P
  have h0shift : (0 : ℂ) ∈ (fun u : ℂ => u + v) ⁻¹' S := by
    change (0 + v).re ∈ Ioo (-P.gammaPlus) P.gammaMinus
    simpa using hv
  let A := fun u : ℂ => continuousKernel P (u + v)
  let B := fun j : ℕ => fun u : ℂ =>
    (continuousLaplace P j v / continuousNorm P j) * continuousLaplace P j u
  let R := fun u : ℂ => (continuousPhi P u * continuousPhi P v) ^ n * A u
  have heq : (A - fun u => ∑ j ∈ Finset.range n, B j u) =ᶠ[𝓝 0] R := by
    filter_upwards [hOpen.eventually_mem h0,
      (hOpen.preimage (continuous_id.add continuous_const)).eventually_mem h0shift] with u hu huv
    change A u - ∑ j ∈ Finset.range n, B j u =
      (continuousPhi P u * continuousPhi P v) ^ n * continuousKernel P (u + v)
    have hKernel := continuousKernel_residual P n (show u.re ∈ _ from hu) hv
      (show (u + v).re ∈ _ from huv)
    have hSum : (∑ j ∈ Finset.range n, B j u) =
        ∑ j ∈ Finset.range n, continuousLaplace P j u * continuousLaplace P j v / continuousNorm P j := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [B]
      ring
    rw [hSum]
    exact hKernel
  have hA : AnalyticAt ℂ A 0 := by
    have hf : AnalyticAt ℂ (fun u : ℂ => u + v) 0 := analyticAt_id.add analyticAt_const
    have hg : AnalyticAt ℂ (continuousKernel P) ((fun u : ℂ => u + v) 0) := by
      simpa using analyticAt_continuousKernel P hv
    exact hg.comp (f := fun u : ℂ => u + v) (x := (0 : ℂ)) hf
  have hB (j : ℕ) : AnalyticAt ℂ (B j) 0 :=
    analyticAt_const.mul (analyticAt_continuousLaplace P j h0)
  have hD := heq.iteratedDeriv_eq n
  rw [iteratedDeriv_sub hA.contDiffAt (analyticAt_finset_sum _ fun j _ => hB j).contDiffAt,
    iteratedDeriv_finset_sum _ (fun j _ => hB j) n,
    iteratedDeriv_continuousResidual_zero P n hv] at hD
  rw [← hD]
  rw [show iteratedDeriv n A 0 = iteratedDeriv n (continuousKernel P) v by
    unfold A; simp only [iteratedDeriv_comp_add_const, zero_add],
    iteratedDeriv_continuousKernel_eq_moment P h hv n]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  unfold B
  rw [iteratedDeriv_const_mul (continuousLaplace P j v / continuousNorm P j) (analyticAt_continuousLaplace P j h0).contDiffAt]
  ring

theorem continuousNorm_cast_re (P : Parameters) (n : ℕ) :
    ((continuousNorm P n).re : ℂ) = continuousNorm P n := by
  let h := Real.sin (kappa P * P.gammaPlus) / kappa P
  have hH : continuousH P (P.gammaPlus : ℂ) = (h : ℂ) := by
    unfold continuousH h
    push_cast
    rfl
  have hFormula : continuousNorm P n =
      ((((n.factorial : ℝ) / h ^ n) ^ 2 * h⁻¹ : ℝ) : ℂ) := by
    unfold continuousNorm continuousScale
    rw [continuousKernel_eq_inv_H, add_zero, hH]
    push_cast
    rfl
  rw [hFormula, Complex.ofReal_re]

private def laplaceCoefficient (P : Parameters) (n j : ℕ) : ℂ :=
  iteratedDeriv n (continuousLaplace P j) 0 / continuousNorm P j

/-- A recursive monic family obtained from the rank-one subtraction of
the reference kernel. -/
def recursiveMonicPolynomial (c : ℕ → ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  X ^ n - ∑ j : Fin n, C (c n j) * recursiveMonicPolynomial c j
termination_by n
decreasing_by exact j.isLt

theorem recursiveMonicPolynomial_natDegree_monic (c : ℕ → ℕ → ℝ) (n : ℕ) :
    (recursiveMonicPolynomial c n).natDegree = n ∧
      (recursiveMonicPolynomial c n).Monic := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hz (k : ℕ) (hk : n ≤ k) :
        (∑ j : Fin n, C (c n j) *
          recursiveMonicPolynomial c j).coeff k = 0 := by
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j hj
      have hDeg := (ih j j.isLt).1
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [hDeg]; exact j.isLt.trans_le hk), mul_zero]
    have hCoeff : (recursiveMonicPolynomial c n).coeff n = 1 := by
      rw [recursiveMonicPolynomial, coeff_sub, hz n le_rfl, coeff_X_pow, if_pos rfl, sub_zero]
    have hDeg : (recursiveMonicPolynomial c n).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [recursiveMonicPolynomial, coeff_sub, hz k hk.le, coeff_X_pow,
        if_neg hk.ne', sub_zero]
    exact ⟨natDegree_eq_of_le_of_coeff_ne_zero hDeg (hCoeff ▸ one_ne_zero),
      monic_of_natDegree_le_of_coeff_eq_one n hDeg hCoeff⟩

/-- The monic family obtained from the continuous reference kernel. -/
def continuousOrthogonalPolynomial (P : Parameters) (n : ℕ) : ℝ[X] :=
  recursiveMonicPolynomial (fun n j => (laplaceCoefficient P n j).re) n

theorem continuousOrthogonalPolynomial_natDegree_monic (P : Parameters) (n : ℕ) :
    (continuousOrthogonalPolynomial P n).natDegree = n ∧
      (continuousOrthogonalPolynomial P n).Monic :=
  recursiveMonicPolynomial_natDegree_monic _ n

theorem polynomialLaplace_monic_sub (P : Parameters) (n : ℕ)
    (c : Fin n → ℝ) (q : Fin n → ℝ[X]) {v : ℂ}
    (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    polynomialLaplace P (X ^ n - ∑ j, C (c j) * q j) v =
      (∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (v * x) ∂referenceMeasure P) -
        ∑ j, (c j : ℂ) * polynomialLaplace P (q j) v := by
  let A := fun x : ℝ => (x : ℂ) ^ n * Complex.exp (v * x)
  let B := fun j : Fin n => fun x : ℝ => (c j : ℂ) *
    (((q j).eval x : ℝ) * Complex.exp (v * x))
  have hInt (j : Fin n) : Integrable (B j) (referenceMeasure P) := by
    simpa only [B, pow_zero, one_mul] using
      (integrable_polynomialReferenceMoment P (q j) hv 0).const_mul (c j : ℂ)
  have heq (x : ℝ) : (((X ^ n - ∑ j, C (c j) * q j : ℝ[X]).eval x : ℝ) : ℂ) *
      Complex.exp (v * x) = A x - ∑ j, B j x := by
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    push_cast
    rw [sub_mul, Finset.sum_mul]
    unfold A B
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  unfold polynomialLaplace
  have hIntA : Integrable A (referenceMeasure P) := integrable_complexReferenceMoment P hv n
  have hIntB : Integrable (fun x => ∑ j, B j x) (referenceMeasure P) :=
    integrable_finsetSum _ fun j _ => hInt j
  rw [integral_congr_ae (.of_forall heq), integral_sub hIntA hIntB,
    integral_finsetSum _ (fun j _ => hInt j)]
  simp only [A, B, integral_const_mul]

set_option maxHeartbeats 1200000 in
/-- The first formula of (3.6) on the full complex strip in regimes D and C. -/
theorem polynomialLaplace_continuousOrthogonalPolynomial (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) {v : ℂ}
    (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    polynomialLaplace P (continuousOrthogonalPolynomial P n) v = continuousLaplace P n v := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    have hReal (j : ℕ) (hj : j < n) :
        ((laplaceCoefficient P n j).re : ℂ) = laplaceCoefficient P n j := by
      have hOpen : IsOpen (Complex.re ⁻¹' Ioo (-P.gammaPlus) P.gammaMinus) :=
        isOpen_Ioo.preimage Complex.continuous_re
      have heq : continuousLaplace P j =ᶠ[𝓝 0]
          polynomialLaplace P (continuousOrthogonalPolynomial P j) :=
        (hOpen.eventually_mem (zero_mem_strip P)).mono fun z hz => (ih j hj hz).symm
      unfold laplaceCoefficient
      rw [heq.iteratedDeriv_eq n, iteratedDeriv_polynomialLaplace_zero,
        ← continuousNorm_cast_re P j, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [continuousOrthogonalPolynomial, recursiveMonicPolynomial, polynomialLaplace_monic_sub P n _ _ hv]
    conv_rhs => rw [continuousLaplace_eq_moment_sub_sum P h n hv, ← Fin.sum_univ_eq_sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    change ((laplaceCoefficient P n j).re : ℂ) *
      polynomialLaplace P (continuousOrthogonalPolynomial P j) v = _
    rw [hReal j j.isLt, ih j j.isLt hv]
    rfl

theorem continuousOrthogonalPolynomial_moment (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (n k : ℕ) (hk : k ≤ n) :
    ((∫ x : ℝ, x ^ k * (continuousOrthogonalPolynomial P n).eval x ∂referenceMeasure P : ℝ) : ℂ) =
      if k = n then continuousNorm P n else 0 := by
  have hOpen : IsOpen (Complex.re ⁻¹' Ioo (-P.gammaPlus) P.gammaMinus) :=
    isOpen_Ioo.preimage Complex.continuous_re
  have heq : polynomialLaplace P (continuousOrthogonalPolynomial P n) =ᶠ[𝓝 0]
      continuousLaplace P n :=
    (hOpen.eventually_mem (zero_mem_strip P)).mono fun _ hz =>
      polynomialLaplace_continuousOrthogonalPolynomial P h n hz
  rw [← iteratedDeriv_polynomialLaplace_zero, heq.iteratedDeriv_eq k,
    iteratedDeriv_continuousLaplace_zero P n k hk]

private theorem integrable_referenceRealMoment (P : Parameters) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (referenceMeasure P) := by
  simpa only [id_eq, zero_mul, Real.exp_zero, mul_one] using
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet
      (mem_interior_integrableExpSet_referenceMeasure P (u := 0) (zero_mem_strip P)) k

private theorem integrable_referencePolynomial_eval (P : Parameters) (q : ℝ[X]) :
    Integrable (fun x : ℝ => q.eval x) (referenceMeasure P) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  apply integrable_finsetSum
  intro j hj
  exact (integrable_referenceRealMoment P j).const_mul (q.coeff j)

set_option maxHeartbeats 500000 in
theorem integral_referencePolynomial_mul (P : Parameters) (q r : ℝ[X]) :
    (∫ x : ℝ, q.eval x * r.eval x ∂referenceMeasure P) =
      ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j *
        (∫ x : ℝ, x ^ j * r.eval x ∂referenceMeasure P) := by
  have hInt (j : ℕ) : Integrable (fun x : ℝ => x ^ j * r.eval x) (referenceMeasure P) := by
    simpa only [eval_mul, eval_pow, eval_X] using
      integrable_referencePolynomial_eval P ((X : ℝ[X]) ^ j * r)
  have heq (x : ℝ) : q.eval x * r.eval x =
      ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * (x ^ j * r.eval x) := by
    rw [Polynomial.eval_eq_sum_range (p := q), Finset.sum_mul]
    simp_rw [mul_assoc]
  rw [integral_congr_ae (.of_forall heq), integral_finsetSum _ (fun j _ =>
    (hInt j).const_mul (q.coeff j))]
  simp_rw [integral_const_mul]

/-- The reference polynomial is orthogonal to each polynomial of lower degree. -/
theorem continuousOrthogonalPolynomial_orthogonal (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) (q : ℝ[X]) (hq : q.natDegree < n) :
    (∫ x : ℝ, q.eval x * (continuousOrthogonalPolynomial P n).eval x ∂referenceMeasure P) = 0 := by
  rw [integral_referencePolynomial_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have hlt : j < n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hq
  have hm := continuousOrthogonalPolynomial_moment P h n j hlt.le
  rw [if_neg hlt.ne, Complex.ofReal_eq_zero] at hm
  rw [hm, mul_zero]

/-- The second formula of (3.6), the squared norm of the monic reference polynomial. -/
theorem continuousOrthogonalPolynomial_sqNorm (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) :
    ((∫ x : ℝ, (continuousOrthogonalPolynomial P n).eval x ^ 2 ∂referenceMeasure P : ℝ) : ℂ) =
      continuousNorm P n := by
  have hDeg := (continuousOrthogonalPolynomial_natDegree_monic P n).1
  have hMonic := (continuousOrthogonalPolynomial_natDegree_monic P n).2
  have hCoeff : (continuousOrthogonalPolynomial P n).coeff n = 1 :=
    (congrArg (continuousOrthogonalPolynomial P n).coeff hDeg.symm).trans hMonic
  simp_rw [pow_two]
  rw [integral_referencePolynomial_mul, hDeg, Finset.sum_range_succ]
  have hsum : (∑ j ∈ Finset.range n, (continuousOrthogonalPolynomial P n).coeff j *
      (∫ x : ℝ, x ^ j * (continuousOrthogonalPolynomial P n).eval x ∂referenceMeasure P)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hlt := Finset.mem_range.mp hj
    have hm := continuousOrthogonalPolynomial_moment P h n j hlt.le
    rw [if_neg hlt.ne, Complex.ofReal_eq_zero] at hm
    rw [hm, mul_zero]
  rw [hsum, zero_add, hCoeff, one_mul]
  simpa using continuousOrthogonalPolynomial_moment P h n n le_rfl

/-- Equation (3.7) evaluated where both exponential tilts and their sum are
in the strip of convergence, with actual polynomial integrals. -/
theorem continuousOrthogonalPolynomial_residual (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) {u v : ℂ}
    (hu : u.re ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (huv : (u + v).re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    complexMGF id (referenceMeasure P) (u + v) -
      ∑ j ∈ Finset.range n,
        polynomialLaplace P (continuousOrthogonalPolynomial P j) u *
        polynomialLaplace P (continuousOrthogonalPolynomial P j) v /
        ((∫ x : ℝ, (continuousOrthogonalPolynomial P j).eval x ^ 2 ∂referenceMeasure P : ℝ) : ℂ) =
      (continuousPhi P u * continuousPhi P v) ^ n * continuousKernel P (u + v) := by
  simp only [complexMGF_referenceMeasure_eq_continuousKernel P h huv,
    polynomialLaplace_continuousOrthogonalPolynomial P h _ hu,
    polynomialLaplace_continuousOrthogonalPolynomial P h _ hv,
    continuousOrthogonalPolynomial_sqNorm P h]
  exact continuousKernel_residual P n hu hv huv

end

end SixVertexJams.Spectral.Reference
