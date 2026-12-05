module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsLocalEnergy
public import HalfSpaceKPZ.Polymer.LogGammaDensity

/-! # The alternating log-gamma edge reference density -/

public section

open Real MeasureTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The alternating sign of the top-line increment along the zigzag. -/
@[expose] def zigzagSign (i : ℕ) : ℝ := if i%2 = 0 then 1 else -1

theorem zigzagSign_succ (i : ℕ) : zigzagSign (i+1) = -zigzagSign i := by
  by_cases hi : i%2 = 0
  · simp [zigzagSign,hi,show (i+1)%2 ≠ 0 by omega]
  · simp [zigzagSign,hi,show (i+1)%2 = 0 by omega]

/-- On every edge the signed increment is the odd height minus the even
height. -/
@[expose] def zigzagIncrement (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  zigzagSign i*(x (i+1)-x i)

theorem sum_zigzagIncrement (n : ℕ) (x : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, zigzagIncrement x i) =
      x 0-zigzagSign n*x n-2*(∑ i ∈ Finset.range n, zigzagSign i*x i) := by
  induction n with
  | zero => simp [zigzagSign]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,zigzagSign_succ]
    unfold zigzagIncrement
    ring

/-- The edge density of an alternating log-gamma walk, read along the
signed increments. -/
@[expose] noncomputable def zigzagLogGammaEdgeProduct (θ : ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range n, logInverseGammaDensity θ 1 (-zigzagIncrement x i)

theorem zigzagLogGammaEdgeProduct_eq_exp {θ : ℝ} (hθ : 0 < θ) (n : ℕ) (x : ℕ → ℝ) :
    zigzagLogGammaEdgeProduct θ n x =
      ENNReal.ofReal ((Gamma θ)⁻¹^n*exp (θ*(∑ i ∈ Finset.range n, zigzagIncrement x i)-
        ∑ i ∈ Finset.range n, exp (zigzagIncrement x i))) := by
  have hPos : 0 < Gamma θ := Gamma_pos_of_pos hθ
  unfold zigzagLogGammaEdgeProduct logInverseGammaDensity
  simp only [one_rpow,one_div,neg_neg,one_mul,neg_mul,neg_neg]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hPos.le) (exp_nonneg _)),
    Finset.prod_mul_distrib,← exp_sum,Finset.prod_const,Finset.card_range,Finset.sum_sub_distrib,Finset.mul_sum]
  simp only [mul_neg,neg_neg]

/-- In the free reference law, conditioning the two endpoints converts
the alternating linear character in the block density into the normalized
log-gamma edge product, with a factor depending only on the endpoints. -/
theorem zigzagLogGammaEdgeProduct_fixed_endpoints {θ : ℝ} (hθ : 0 < θ) (n : ℕ) (x : ℕ → ℝ) :
    zigzagLogGammaEdgeProduct θ n x =
      ENNReal.ofReal ((Gamma θ)⁻¹^n*exp (θ*(x 0-zigzagSign n*x n))) *
      ENNReal.ofReal (exp (-(2*θ)*(∑ i ∈ Finset.range n, zigzagSign i*x i)-
        ∑ i ∈ Finset.range n, exp (zigzagIncrement x i))) := by
  rw [zigzagLogGammaEdgeProduct_eq_exp hθ,← ENNReal.ofReal_mul (by positivity),sum_zigzagIncrement]
  congr 1
  rw [mul_assoc,← exp_add]
  congr 2
  ring

end HalfSpaceKPZ.Polymer
