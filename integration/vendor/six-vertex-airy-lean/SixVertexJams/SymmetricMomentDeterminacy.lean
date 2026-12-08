import SixVertexJams.ExponentialMomentDeterminacy
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Symmetric polynomial moments determine an ordered vector law
-/

namespace SixVertexJams

open Set Function MeasureTheory MvPolynomial
open scoped ENNReal

noncomputable section

abbrev RealVector (n : ℕ) := Fin n → ℝ

private def permuteVector {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : RealVector n) : RealVector n :=
  x ∘ σ

private theorem continuous_permuteVector {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous (permuteVector σ) :=
  continuous_pi fun i => continuous_apply (σ i)

private theorem norm_permuteVector_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : RealVector n) :
    ‖permuteVector σ x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl (σ i)

private def decreasingPermutation {n : ℕ} (x : RealVector n) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans (Tuple.sort x)

private def decreasingVector {n : ℕ} (x : RealVector n) : RealVector n :=
  permuteVector (decreasingPermutation x) x

private theorem antitone_decreasingVector {n : ℕ} (x : RealVector n) :
    Antitone (decreasingVector x) :=
  (Tuple.monotone_sort x).comp_antitone Fin.rev_anti

private theorem decreasingVector_eq_of_antitone {n : ℕ} {x : RealVector n} (hx : Antitone x) :
    decreasingVector x = x := by
  change x ∘ decreasingPermutation x = x ∘ Equiv.refl (Fin n)
  exact Tuple.unique_antitone (antitone_decreasingVector x) hx

private theorem decreasingVector_permuteVector {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : RealVector n) :
    decreasingVector (permuteVector σ x) = decreasingVector x := by
  change x ∘ ((decreasingPermutation (permuteVector σ x)).trans σ) = x ∘ decreasingPermutation x
  exact Tuple.unique_antitone (antitone_decreasingVector (permuteVector σ x)) (antitone_decreasingVector x)

private theorem measurable_decreasingVector (n : ℕ) :
    Measurable (decreasingVector (n := n)) := by
  intro B hB
  have hEq : decreasingVector ⁻¹' B = ⋃ σ : Equiv.Perm (Fin n),
      permuteVector σ ⁻¹' {x : RealVector n | Antitone x} ∩ permuteVector σ ⁻¹' B := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨decreasingPermutation x,antitone_decreasingVector x,hx⟩
    · intro hx
      obtain ⟨σ,hσ,hBσ⟩ := mem_iUnion.mp hx
      have he : decreasingVector x = permuteVector σ x :=
        Tuple.unique_antitone (antitone_decreasingVector x) hσ
      change decreasingVector x ∈ B
      rwa [he]
  rw [hEq]
  exact MeasurableSet.iUnion (fun σ =>
    (isClosed_antitone.measurableSet.preimage (continuous_permuteVector σ).measurable).inter
      (hB.preimage (continuous_permuteVector σ).measurable))

private def symmetrizedVectorMeasure {n : ℕ} (μ : Measure (RealVector n)) : Measure (RealVector n) :=
  ∑ σ : Equiv.Perm (Fin n), μ.map (permuteVector σ)

private instance {n : ℕ} (μ : Measure (RealVector n)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (symmetrizedVectorMeasure μ) := by
  unfold symmetrizedVectorMeasure
  infer_instance

private theorem integrable_exp_permuted {n : ℕ} {μ : Measure (RealVector n)}
    {c : ℝ} (hc : 0 < c) (hμ : Integrable (fun x : RealVector n => Real.exp (c*‖x‖)) μ)
    (σ : Equiv.Perm (Fin n)) :
    Integrable (fun x : RealVector n => Real.exp (c*‖x‖)) (μ.map (permuteVector σ)) := by
  rw [integrable_map_measure (by fun_prop) (continuous_permuteVector σ).measurable.aemeasurable]
  apply hμ.mono' (Real.continuous_exp.comp
    (continuous_const.mul (continuous_permuteVector σ).norm)).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_permuteVector_le σ x) hc.le)

private theorem integrable_linear_power_of_exp {n : ℕ} {μ : Measure (RealVector n)}
    {c : ℝ} (hc : 0 < c) (hμ : Integrable (fun x : RealVector n => Real.exp (c*‖x‖)) μ)
    (L : StrongDual ℝ (RealVector n)) (k : ℕ) :
    Integrable (fun x : RealVector n => (L x)^k) μ := by
  let b := ‖L‖/c
  have hb : 0 ≤ b := div_nonneg (norm_nonneg _) hc.le
  apply (hμ.const_mul (b^k*(k.factorial : ℝ))).mono' (by fun_prop)
  apply ae_of_all
  intro x
  have hB : ‖L x‖ ≤ b*(c*‖x‖) := by
    have he : b*(c*‖x‖) = ‖L‖*‖x‖ := by unfold b; field_simp
    rw [he]
    exact L.le_opNorm x
  rw [norm_pow]
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h := (div_le_iff₀ hk).mp (Real.pow_div_factorial_le_exp (c*‖x‖)
    (mul_nonneg hc.le (norm_nonneg x)) k)
  calc
    _ ≤ (b*(c*‖x‖))^k := pow_le_pow_left₀ (norm_nonneg _) hB k
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left h (pow_nonneg hb _)).trans_eq (by ring)

private def vectorLinearPolynomial {n : ℕ} (L : StrongDual ℝ (RealVector n)) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, C (L (Pi.single i (1 : ℝ))) * X i

private theorem eval_vectorLinearPolynomial {n : ℕ} (L : StrongDual ℝ (RealVector n))
    (x : RealVector n) : eval x (vectorLinearPolynomial L) = L x := by
  have hx : (∑ i : Fin n, x i • (Pi.single i (1 : ℝ) : RealVector n)) = x := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  unfold vectorLinearPolynomial
  simp only [map_sum,map_mul,eval_C,eval_X]
  calc
    _ = L (∑ i : Fin n, x i • (Pi.single i (1 : ℝ) : RealVector n)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
    _ = _ := congrArg L hx

private def symmetricSumPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ σ : Equiv.Perm (Fin n), rename σ p

private theorem symmetric_symmetricSumPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (symmetricSumPolynomial p).IsSymmetric := by
  intro τ
  unfold symmetricSumPolynomial
  simp only [map_sum,rename_rename]
  exact Fintype.sum_equiv (Equiv.mulLeft τ)
    (fun σ : Equiv.Perm (Fin n) => rename (τ ∘ σ) p) (fun σ => rename σ p) (fun _ => rfl)

private theorem integral_linearPower_symm_eq_symmetricMoment {n : ℕ}
    {μ : Measure (RealVector n)} {c : ℝ} (hc : 0 < c)
    (hμ : Integrable (fun x : RealVector n => Real.exp (c*‖x‖)) μ)
    (L : StrongDual ℝ (RealVector n)) (k : ℕ) :
    (∫ x, (L x)^k ∂symmetrizedVectorMeasure μ) =
      ∫ x, eval x (symmetricSumPolynomial ((vectorLinearPolynomial L)^k)) ∂μ := by
  have hp (σ : Equiv.Perm (Fin n)) :
      Integrable (fun x : RealVector n => (L x)^k) (μ.map (permuteVector σ)) :=
    integrable_linear_power_of_exp hc (integrable_exp_permuted hc hμ σ) L k
  have hInt (σ : Equiv.Perm (Fin n)) :
      Integrable (fun x : RealVector n => (L (permuteVector σ x))^k) μ :=
    (integrable_map_measure (by fun_prop) (continuous_permuteVector σ).measurable.aemeasurable).mp (hp σ)
  unfold symmetrizedVectorMeasure symmetricSumPolynomial
  rw [integral_finsetSum_measure (fun σ _ => hp σ)]
  simp only [map_sum,eval_rename,map_pow,eval_vectorLinearPolynomial]
  change _ = ∫ x, ∑ σ : Equiv.Perm (Fin n), (L (permuteVector σ x))^k ∂μ
  rw [integral_finsetSum _ (fun σ _ => hInt σ)]
  apply Finset.sum_congr rfl
  intro σ _
  exact integral_map (continuous_permuteVector σ).measurable.aemeasurable (by fun_prop)

private theorem decreasing_map_symmetrizedVectorMeasure_apply {n : ℕ} (μ : Measure (RealVector n))
    (hOrder : ∀ᵐ x ∂μ, Antitone x) {B : Set (RealVector n)} (hB : MeasurableSet B) :
    (symmetrizedVectorMeasure μ).map decreasingVector B =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)*μ B := by
  rw [Measure.map_apply (measurable_decreasingVector _) hB,symmetrizedVectorMeasure,
    Measure.finsetSum_apply]
  have hσ (σ : Equiv.Perm (Fin n)) : (μ.map (permuteVector σ)).map decreasingVector = μ := by
    rw [Measure.map_map (measurable_decreasingVector _) (continuous_permuteVector σ).measurable]
    calc
      _ = μ.map id := by
        apply Measure.map_congr
        filter_upwards [hOrder] with x hx
        exact (decreasingVector_permuteVector σ x).trans (decreasingVector_eq_of_antitone hx)
      _ = _ := Measure.map_id
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), μ B := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Measure.map_apply (measurable_decreasingVector _) hB,hσ]
    _ = _ := by simp [nsmul_eq_mul]

/-- A finite law supported on decreasing coordinate vectors is
determined by its symmetric polynomial moments and one positive
exponential norm moment. Weak order, including repeated coordinates,
is sufficient. -/
theorem measure_eq_of_symmetricPolynomialMoments {n : ℕ}
    {μ ν : Measure (RealVector n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμOrder : ∀ᵐ x ∂μ, Antitone x) (hνOrder : ∀ᵐ x ∂ν, Antitone x)
    {c : ℝ} (hc : 0 < c)
    (hμ : Integrable (fun x : RealVector n => Real.exp (c*‖x‖)) μ)
    (hν : Integrable (fun x : RealVector n => Real.exp (c*‖x‖)) ν)
    (hMom : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ x, eval x p ∂μ) = ∫ x, eval x p ∂ν) : μ = ν := by
  have hE {ξ : Measure (RealVector n)}
      (hξ : Integrable (fun x : RealVector n => Real.exp (c*‖x‖)) ξ) :
      Integrable (fun x : RealVector n => Real.exp (c*‖x‖)) (symmetrizedVectorMeasure ξ) :=
    integrable_finsetSum_measure.mpr fun σ _ => integrable_exp_permuted hc hξ σ
  have he : symmetrizedVectorMeasure μ = symmetrizedVectorMeasure ν := by
    apply measure_eq_of_linearMoments hc (hE hμ) (hE hν)
    intro L k
    rw [integral_linearPower_symm_eq_symmetricMoment hc hμ,
      integral_linearPower_symm_eq_symmetricMoment hc hν]
    exact hMom _ (symmetric_symmetricSumPolynomial _)
  apply Measure.ext
  intro B hB
  have h := congrArg (fun η : Measure (RealVector n) => η.map decreasingVector B) he
  change (symmetrizedVectorMeasure μ).map decreasingVector B =
    (symmetrizedVectorMeasure ν).map decreasingVector B at h
  rw [decreasing_map_symmetrizedVectorMeasure_apply μ hμOrder hB,
    decreasing_map_symmetrizedVectorMeasure_apply ν hνOrder hB] at h
  exact (ENNReal.mul_right_inj
    (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin n)) ≠ 0))
    (ENNReal.natCast_ne_top _)).mp h

/-- Ascending coordinate vectors are likewise determined by their
symmetric polynomial moments and a positive exponential norm moment. -/
theorem measure_eq_of_symmetricPolynomialMoments_monotone {n : ℕ}
    {μ ν : Measure (RealVector n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμOrder : ∀ᵐ x ∂μ, Monotone x) (hνOrder : ∀ᵐ x ∂ν, Monotone x)
    {c : ℝ} (hc : 0 < c)
    (hμ : Integrable (fun x : RealVector n => Real.exp (c*‖x‖)) μ)
    (hν : Integrable (fun x : RealVector n => Real.exp (c*‖x‖)) ν)
    (hMom : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ x, eval x p ∂μ) = ∫ x, eval x p ∂ν) : μ = ν := by
  let e : RealVector n → RealVector n := permuteVector Fin.revPerm
  have he : Measurable e := (continuous_permuteVector Fin.revPerm).measurable
  have hO (ξ : Measure (RealVector n)) (h : ∀ᵐ x ∂ξ, Monotone x) :
      ∀ᵐ x ∂ξ.map e, Antitone x := by
    apply (ae_map_iff he.aemeasurable isClosed_antitone.measurableSet).mpr
    exact h.mono fun x hx => hx.comp_antitone Fin.rev_anti
  have hInt (ξ : Measure (RealVector n)) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
      (∫ x, eval x p ∂ξ.map e) = ∫ x, eval x p ∂ξ := by
    rw [integral_map he.aemeasurable (MvPolynomial.continuous_eval p).aestronglyMeasurable]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change eval (x ∘ Fin.revPerm) p = _
    rw [← eval_rename, hp]
  have h := measure_eq_of_symmetricPolynomialMoments (hO μ hμOrder) (hO ν hνOrder)
    hc (integrable_exp_permuted hc hμ Fin.revPerm) (integrable_exp_permuted hc hν Fin.revPerm)
    (fun p hp => (hInt μ p hp).trans ((hMom p hp).trans (hInt ν p hp).symm))
  have hRound (ξ : Measure (RealVector n)) : (ξ.map e).map e = ξ := by
    rw [Measure.map_map he he, show e ∘ e = id by funext x i; simp [e,permuteVector], Measure.map_id]
  exact (hRound μ).symm.trans ((congrArg (Measure.map e) h).trans (hRound ν))

end

end SixVertexJams
