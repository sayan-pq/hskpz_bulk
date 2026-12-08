import SixVertexJams.ReferenceOrthogonal

/-!
# Orthogonal polynomials from a reference kernel recurrence

The analytic induction in Proposition 3.4 depends on the base Laplace
transform, the rank-one recurrence, and the simple zero of its factor.
-/

open MeasureTheory ProbabilityTheory Set Polynomial Filter
open scoped Nat BigOperators Polynomial Topology

namespace SixVertexJams.Spectral.Reference

noncomputable section

/-- Analytic data and recurrence of the reference kernels in (3.3)–(3.5). -/
structure KernelSystem (P : Parameters) where
  kernel : ℕ → ℂ → ℂ
  phi : ℂ → ℂ
  phiSlope : ℝ
  phiSlope_pos : 0 < phiSlope
  phi_zero : phi 0 = 0
  phi_deriv_zero : HasDerivAt phi (phiSlope : ℂ) 0
  phi_analytic : ∀ {z : ℂ}, z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus → AnalyticAt ℂ phi z
  kernel_analytic : ∀ (n : ℕ) {z : ℂ}, z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus →
    AnalyticAt ℂ (kernel n) z
  kernel_at_zero_real : ∀ n, ((kernel n 0).re : ℂ) = kernel n 0
  kernel_at_zero_pos : ∀ n, 0 < (kernel n 0).re
  proper : ℂ → Prop
  strip_proper : ∀ {z : ℂ}, z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus → proper z
  recurrence : ∀ (n : ℕ) {u v : ℂ}, proper u → proper v → proper (u + v) →
    kernel n (u + v) - kernel n u * kernel n v / kernel n 0 =
      phi u * phi v * kernel (n + 1) (u + v)
  mgf_eq_kernel : ∀ {z : ℂ}, z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus →
    complexMGF id (referenceMeasure P) z = kernel 0 z

namespace KernelSystem

variable {P : Parameters} (K : KernelSystem P)

private theorem zero_mem_strip :
    (0 : ℂ).re ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
  ⟨by simpa using neg_neg_of_pos P.gammaPlus_pos, by simpa using P.gammaMinus_pos⟩

private theorem strip_open :
    IsOpen (Complex.re ⁻¹' Ioo (-P.gammaPlus) P.gammaMinus) :=
  isOpen_Ioo.preimage Complex.continuous_re

/-- The scalar (n! phi'(0)^n) in the reference Laplace transform. -/
def scale (n : ℕ) : ℂ := (n ! : ℂ) * (K.phiSlope : ℂ) ^ n

/-- The explicit Laplace transform of the monic reference polynomial. -/
def laplace (n : ℕ) (z : ℂ) : ℂ := K.scale n * K.phi z ^ n * K.kernel n z

/-- The explicit squared norm of the monic reference polynomial. -/
def norm (n : ℕ) : ℂ := K.scale n ^ 2 * K.kernel n 0

theorem scale_ne_zero (n : ℕ) : K.scale n ≠ 0 :=
  mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
    (pow_ne_zero n (Complex.ofReal_ne_zero.mpr K.phiSlope_pos.ne'))

theorem kernel_at_zero_ne_zero (n : ℕ) : K.kernel n 0 ≠ 0 := by
  intro hz
  have h := K.kernel_at_zero_pos n
  rw [hz, Complex.zero_re] at h
  exact (lt_irrefl _) h

theorem norm_ne_zero (n : ℕ) : K.norm n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (K.scale_ne_zero n)) (K.kernel_at_zero_ne_zero n)

theorem norm_cast_re (n : ℕ) : ((K.norm n).re : ℂ) = K.norm n := by
  have hs : K.scale n = (((n.factorial : ℝ) * K.phiSlope ^ n : ℝ) : ℂ) := by
    unfold scale
    push_cast
    rfl
  unfold norm
  rw [hs, ← K.kernel_at_zero_real n, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem laplace_rank_one (n : ℕ) (u v : ℂ) :
    K.laplace n u * K.laplace n v / K.norm n =
      (K.phi u * K.phi v) ^ n * (K.kernel n u * K.kernel n v / K.kernel n 0) := by
  unfold laplace norm
  rw [mul_pow]
  field_simp [K.scale_ne_zero n, K.kernel_at_zero_ne_zero n]

theorem residual (n : ℕ) {u v : ℂ} (hu : K.proper u) (hv : K.proper v) (huv : K.proper (u + v)) :
    K.kernel 0 (u + v) -
      ∑ j ∈ Finset.range n, K.laplace j u * K.laplace j v / K.norm j =
      (K.phi u * K.phi v) ^ n * K.kernel n (u + v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, K.laplace_rank_one, ← mul_sub,
      K.recurrence n hu hv huv, pow_succ]
    ring

private theorem phi_eq_mul_dslope (z : ℂ) : K.phi z = z * dslope K.phi 0 z := by
  have h := sub_smul_dslope K.phi 0 z
  simpa only [sub_zero, smul_eq_mul, K.phi_zero] using h.symm

private theorem analyticAt_dslope_phi : AnalyticAt ℂ (dslope K.phi 0) 0 := by
  obtain ⟨q, hq⟩ := K.phi_analytic (zero_mem_strip (P := P))
  exact hq.has_fpower_series_dslope_fslope.analyticAt

theorem analyticAt_laplace (n : ℕ) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) : AnalyticAt ℂ (K.laplace n) z :=
  (analyticAt_const.mul ((K.phi_analytic hz).pow n)).mul (K.kernel_analytic n hz)

theorem iteratedDeriv_laplace_zero (n k : ℕ) (hk : k ≤ n) :
    iteratedDeriv k (K.laplace n) 0 = if k = n then K.norm n else 0 := by
  let g : ℂ → ℂ := fun z => K.scale n * dslope K.phi 0 z ^ n * K.kernel n z
  have hg : AnalyticAt ℂ g 0 :=
    (analyticAt_const.mul (K.analyticAt_dslope_phi.pow n)).mul (K.kernel_analytic n zero_mem_strip)
  have heq : K.laplace n = fun z => z ^ n * g z := by
    funext z
    unfold laplace g
    rw [K.phi_eq_mul_dslope, mul_pow]
    ring
  rw [heq, iteratedDeriv_monomial_mul_at_zero hg k n hk]
  by_cases hkn : k = n
  · subst k
    simp only [if_true, g, dslope_same, K.phi_deriv_zero.deriv, norm, scale]
    ring
  · simp [hkn]

private theorem analyticAt_shifted_kernel (n : ℕ) {v : ℂ}
    (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    AnalyticAt ℂ (fun u : ℂ => K.kernel n (u + v)) 0 := by
  have ha : AnalyticAt ℂ (fun u : ℂ => u + v) 0 := analyticAt_id.add analyticAt_const
  have hb : AnalyticAt ℂ (K.kernel n) ((fun u : ℂ => u + v) 0) := by
    simpa using K.kernel_analytic n hv
  exact hb.comp (f := fun u : ℂ => u + v) (x := (0 : ℂ)) ha

theorem iteratedDeriv_residual_zero (n : ℕ) {v : ℂ}
    (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    iteratedDeriv n (fun u : ℂ => (K.phi u * K.phi v) ^ n * K.kernel n (u + v)) 0 =
      K.laplace n v := by
  let g : ℂ → ℂ := fun u => (dslope K.phi 0 u * K.phi v) ^ n * K.kernel n (u + v)
  have hg : AnalyticAt ℂ g 0 :=
    ((K.analyticAt_dslope_phi.mul analyticAt_const).pow n).mul (K.analyticAt_shifted_kernel n hv)
  have heq : (fun u : ℂ => (K.phi u * K.phi v) ^ n * K.kernel n (u + v)) = fun u => u ^ n * g u := by
    funext u
    unfold g
    rw [K.phi_eq_mul_dslope u, mul_assoc, mul_pow, mul_assoc]
  rw [heq, iteratedDeriv_monomial_mul_at_zero hg n n le_rfl]
  simp only [if_true, g, dslope_same, K.phi_deriv_zero.deriv, laplace, scale, zero_add, mul_pow]
  ring

theorem iteratedDeriv_kernel_zero_eq_moment {v : ℂ}
    (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) :
    iteratedDeriv n (K.kernel 0) v =
      ∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (v * x) ∂referenceMeasure P := by
  have heq : K.kernel 0 =ᶠ[𝓝 v] complexMGF id (referenceMeasure P) :=
    ((strip_open (P := P)).eventually_mem hv).mono fun _ hz => (K.mgf_eq_kernel hz).symm
  rw [heq.iteratedDeriv_eq n]
  exact iteratedDeriv_complexMGF (mem_interior_integrableExpSet_referenceMeasure P hv) n

theorem laplace_eq_moment_sub_sum (n : ℕ) {v : ℂ} (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    K.laplace n v =
      (∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (v * x) ∂referenceMeasure P) -
        ∑ j ∈ Finset.range n, (iteratedDeriv n (K.laplace j) 0 / K.norm j) * K.laplace j v := by
  let S : Set ℂ := Complex.re ⁻¹' Ioo (-P.gammaPlus) P.gammaMinus
  have hOpen : IsOpen S := strip_open
  have h0 : (0 : ℂ) ∈ S := zero_mem_strip
  have h0shift : (0 : ℂ) ∈ (fun u : ℂ => u + v) ⁻¹' S := by
    change (0 + v).re ∈ Ioo (-P.gammaPlus) P.gammaMinus
    simpa using hv
  let A := fun u : ℂ => K.kernel 0 (u + v)
  let B := fun j : ℕ => fun u : ℂ => (K.laplace j v / K.norm j) * K.laplace j u
  let R := fun u : ℂ => (K.phi u * K.phi v) ^ n * K.kernel n (u + v)
  have heq : (A - fun u => ∑ j ∈ Finset.range n, B j u) =ᶠ[𝓝 0] R := by
    filter_upwards [hOpen.eventually_mem h0,
      (hOpen.preimage (continuous_id.add continuous_const)).eventually_mem h0shift] with u hu huv
    change A u - ∑ j ∈ Finset.range n, B j u = (K.phi u * K.phi v) ^ n * K.kernel n (u + v)
    have hKernel := K.residual n (K.strip_proper (show u.re ∈ _ from hu)) (K.strip_proper hv)
      (K.strip_proper (show (u + v).re ∈ _ from huv))
    have hSum : (∑ j ∈ Finset.range n, B j u) =
        ∑ j ∈ Finset.range n, K.laplace j u * K.laplace j v / K.norm j := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [B]
      ring
    rw [hSum]
    exact hKernel
  have hA : AnalyticAt ℂ A 0 := K.analyticAt_shifted_kernel 0 hv
  have hB (j : ℕ) : AnalyticAt ℂ (B j) 0 :=
    analyticAt_const.mul (K.analyticAt_laplace j h0)
  have hD := heq.iteratedDeriv_eq n
  rw [iteratedDeriv_sub hA.contDiffAt (analyticAt_finset_sum _ fun j _ => hB j).contDiffAt,
    iteratedDeriv_finset_sum _ (fun j _ => hB j) n, K.iteratedDeriv_residual_zero n hv] at hD
  rw [← hD]
  rw [show iteratedDeriv n A 0 = iteratedDeriv n (K.kernel 0) v by
    unfold A; simp only [iteratedDeriv_comp_add_const, zero_add],
    K.iteratedDeriv_kernel_zero_eq_moment hv n]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  unfold B
  rw [iteratedDeriv_const_mul (K.laplace j v / K.norm j) (K.analyticAt_laplace j h0).contDiffAt]
  ring

private def laplaceCoefficient (n j : ℕ) : ℂ :=
  iteratedDeriv n (K.laplace j) 0 / K.norm j

/-- The real monic orthogonal polynomial family produced by the recurrence. -/
def polynomial (n : ℕ) : ℝ[X] :=
  recursiveMonicPolynomial (fun n j => (K.laplaceCoefficient n j).re) n

theorem polynomial_natDegree_monic (n : ℕ) : (K.polynomial n).natDegree = n ∧ (K.polynomial n).Monic :=
  recursiveMonicPolynomial_natDegree_monic _ n

/-- Proposition 3.4's Laplace transform for the actual reference polynomial. -/
theorem polynomialLaplace_eq (n : ℕ) {v : ℂ} (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    polynomialLaplace P (K.polynomial n) v = K.laplace n v := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    have hReal (j : ℕ) (hj : j < n) :
        ((K.laplaceCoefficient n j).re : ℂ) = K.laplaceCoefficient n j := by
      have heq : K.laplace j =ᶠ[𝓝 0] polynomialLaplace P (K.polynomial j) :=
        ((strip_open (P := P)).eventually_mem zero_mem_strip).mono fun z hz => (ih j hj hz).symm
      unfold laplaceCoefficient
      rw [heq.iteratedDeriv_eq n, iteratedDeriv_polynomialLaplace_zero,
        ← K.norm_cast_re j, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [polynomial, recursiveMonicPolynomial, polynomialLaplace_monic_sub P n _ _ hv]
    conv_rhs => rw [K.laplace_eq_moment_sub_sum n hv, ← Fin.sum_univ_eq_sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    change ((K.laplaceCoefficient n j).re : ℂ) * polynomialLaplace P (K.polynomial j) v = _
    rw [hReal j j.isLt, ih j j.isLt hv]
    rfl

theorem polynomial_moment (n k : ℕ) (hk : k ≤ n) :
    ((∫ x : ℝ, x ^ k * (K.polynomial n).eval x ∂referenceMeasure P : ℝ) : ℂ) =
      if k = n then K.norm n else 0 := by
  have heq : polynomialLaplace P (K.polynomial n) =ᶠ[𝓝 0] K.laplace n :=
    ((strip_open (P := P)).eventually_mem zero_mem_strip).mono fun _ hz => K.polynomialLaplace_eq n hz
  rw [← iteratedDeriv_polynomialLaplace_zero, heq.iteratedDeriv_eq k, K.iteratedDeriv_laplace_zero n k hk]

theorem polynomial_orthogonal (n : ℕ) (q : ℝ[X]) (hq : q.natDegree < n) :
    (∫ x : ℝ, q.eval x * (K.polynomial n).eval x ∂referenceMeasure P) = 0 := by
  rw [integral_referencePolynomial_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have hlt : j < n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hq
  have hm := K.polynomial_moment n j hlt.le
  rw [if_neg hlt.ne, Complex.ofReal_eq_zero] at hm
  rw [hm, mul_zero]

/-- Proposition 3.4's squared norm for the actual reference polynomial. -/
theorem polynomial_sqNorm (n : ℕ) :
    ((∫ x : ℝ, (K.polynomial n).eval x ^ 2 ∂referenceMeasure P : ℝ) : ℂ) = K.norm n := by
  obtain ⟨hDeg, hMonic⟩ := K.polynomial_natDegree_monic n
  have hCoeff : (K.polynomial n).coeff n = 1 :=
    (congrArg (K.polynomial n).coeff hDeg.symm).trans hMonic
  simp_rw [pow_two]
  rw [integral_referencePolynomial_mul, hDeg, Finset.sum_range_succ]
  have hsum : (∑ j ∈ Finset.range n, (K.polynomial n).coeff j *
      (∫ x : ℝ, x ^ j * (K.polynomial n).eval x ∂referenceMeasure P)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hlt := Finset.mem_range.mp hj
    have hm := K.polynomial_moment n j hlt.le
    rw [if_neg hlt.ne, Complex.ofReal_eq_zero] at hm
    rw [hm, mul_zero]
  rw [hsum, zero_add, hCoeff, one_mul]
  simpa using K.polynomial_moment n n le_rfl

theorem polynomial_residual (n : ℕ) {u v : ℂ}
    (hu : u.re ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) (huv : K.proper (u + v)) :
    K.kernel 0 (u + v) -
      ∑ j ∈ Finset.range n, polynomialLaplace P (K.polynomial j) u *
        polynomialLaplace P (K.polynomial j) v /
        ((∫ x : ℝ, (K.polynomial j).eval x ^ 2 ∂referenceMeasure P : ℝ) : ℂ) =
      (K.phi u * K.phi v) ^ n * K.kernel n (u + v) := by
  simp only [K.polynomialLaplace_eq _ hu, K.polynomialLaplace_eq _ hv, K.polynomial_sqNorm]
  exact K.residual n (K.strip_proper hu) (K.strip_proper hv) huv

end KernelSystem

end

end SixVertexJams.Spectral.Reference
