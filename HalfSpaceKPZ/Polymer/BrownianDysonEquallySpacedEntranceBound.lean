module

public import HalfSpaceKPZ.Polymer.BrownianDysonEquallySpacedEntrance

/-! # Uniform integrable bounds in the collapsing-start limit at any rank -/

noncomputable section
public section

open Finset MeasureTheory Real
open scoped ENNReal NNReal Matrix

namespace HalfSpaceKPZ.Polymer

private abbrev pairCount (n : ℕ) : ℕ := ∑ i : Fin n, (Finset.Ioi i).card

private def entranceTilt (T : ℝ≥0) (n : ℕ) : ℝ := (pairCount n:ℝ)*(2+4/(T:ℝ))

/-- Gaussian envelope for all equally spaced starts of gap at most one. -/
@[expose] def brownianDysonEquallySpacedEntranceEnvelope {n : ℕ} (T : ℝ≥0) (y : Fin n → ℝ) : ℝ :=
  let B : ℝ := ((∑ i : Fin n, (Finset.Ioi i).card : ℕ):ℝ)*(2+4/(T:ℝ))
  (∏ i : Fin n, (i.val.factorial:ℝ))⁻¹ * ∏ i,
    ((√(2*Real.pi*(T:ℝ)))⁻¹ * Real.exp ((T:ℝ)*B^2) * Real.exp (-(y i)^2/(4*(T:ℝ))))

theorem brownianDysonEquallySpacedEntranceEnvelope_nonneg {n : ℕ} (T : ℝ≥0) (y : Fin n → ℝ) :
    0 ≤ brownianDysonEquallySpacedEntranceEnvelope T y := by
  unfold brownianDysonEquallySpacedEntranceEnvelope
  positivity

theorem integrable_brownianDysonEquallySpacedEntranceEnvelope {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    Integrable (brownianDysonEquallySpacedEntranceEnvelope (n := n) T) := by
  change Integrable (fun y : Fin n → ℝ ↦ (∏ i : Fin n, (i.val.factorial:ℝ))⁻¹ * ∏ i,
    ((√(2*Real.pi*(T:ℝ)))⁻¹ * Real.exp ((T:ℝ)*(entranceTilt T n)^2) * Real.exp (-(y i)^2/(4*(T:ℝ)))))
  apply Integrable.const_mul
  rw [volume_pi]
  apply Integrable.fintype_prod (f := fun (_ : Fin n) (x : ℝ) ↦
    (√(2*Real.pi*(T:ℝ)))⁻¹ * Real.exp ((T:ℝ)*(entranceTilt T n)^2) * Real.exp (-x^2/(4*(T:ℝ))))
  intro i
  apply Integrable.const_mul
  have h := integrable_exp_neg_mul_sq (b := (4*(T:ℝ))⁻¹) (by positivity)
  convert h using 1
  funext x
  congr 1
  ring

private theorem prod_prod_pair_le_exp {n : ℕ} (F : Fin n → Fin n → ℝ) (A : ℝ)
    (hF : ∀ i j, i < j → |F i j| ≤ Real.exp A) :
    |∏ i : Fin n, ∏ j ∈ Finset.Ioi i, F i j| ≤ Real.exp ((pairCount n:ℝ)*A) := by
  simp only [Finset.abs_prod]
  have h : (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, Real.exp A) = Real.exp ((pairCount n:ℝ)*A) := by
    simp only [Finset.prod_const,Finset.prod_pow_eq_pow_sum,Real.exp_natCast_mul]
  rw [← h]
  exact prod_le_prod₀ (fun i _ ↦ prod_nonneg fun _ _ ↦ abs_nonneg _) (fun i _ ↦
    prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j hj ↦ hF i j (Finset.mem_Ioi.mp hj)))

/-- The integrable envelope bounds the actual Dyson density uniformly in
all ordered initial spacings from zero to one. -/
theorem brownianDysonDensity_equallySpaced_le_envelope {T : ℝ≥0} (hT : 0 < T) {n : ℕ}
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (y : Fin n → ℝ) :
    brownianDysonDensity T (brownianDysonEquallySpacedStart ε) y ≤
      ENNReal.ofReal (brownianDysonEquallySpacedEntranceEnvelope T y) := by
  by_cases hy : StrictMono y
  · have hT' : 0 < (T:ℝ) := NNReal.coe_pos.mpr hT
    let B : ℝ := entranceTilt T n
    let S := ∑ i : Fin n, |y i|
    let R := ∏ i : Fin n, (i.val.factorial:ℝ)
    let D (i j : Fin n) := rankThreeEntranceExpSlope ε (y i/(T:ℝ)) (y j/(T:ℝ))
    let h (i : Fin n) := heatKernel T (y i)
    let E := ∏ i : Fin n, Real.exp (-(ε*i.val)^2/(2*(T:ℝ)))
    have hR : 0 ≤ R := by unfold R; positivity
    have hE : |E| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)]
      exact prod_le_one₀ (fun _ _ ↦ Real.exp_nonneg _) fun _ _ ↦
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hS (i : Fin n) : |y i| ≤ S := single_le_sum (fun j _ ↦ abs_nonneg (y j)) (mem_univ i)
    have hV : |(Matrix.vandermonde y).det| ≤ Real.exp ((pairCount n:ℝ)*(2*S)) := by
      rw [Matrix.det_vandermonde]
      apply prod_prod_pair_le_exp
      intro i j _
      refine (abs_sub _ _).trans ?_
      have h := Real.add_one_le_exp (2*S)
      linarith [hS j,hS i]
    have hD : |∏ i : Fin n, ∏ j ∈ Finset.Ioi i, D i j| ≤ Real.exp ((pairCount n:ℝ)*(4*S/(T:ℝ))) := by
      apply prod_prod_pair_le_exp
      intro i j hij
      refine (abs_rankThreeEntranceExpSlope_le hε hε' (div_lt_div_of_pos_right (hy hij) hT')).trans ?_
      rw [Real.exp_le_exp,abs_div,abs_div,abs_of_nonneg hT'.le,← add_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [hS i,hS j]) hT'.le
    have hH (i : Fin n) : 0 ≤ h i := heatKernel_nonneg _ _
    rw [brownianDysonDensity,ite_eq_left hy]
    apply ENNReal.ofReal_le_ofReal
    rw [brownianDysonTransitionDensity_equallySpaced T ε]
    change (Matrix.vandermonde y).det / R * E * (∏ i, h i) * (∏ i, ∏ j ∈ Finset.Ioi i, D i j) ≤ _
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_div,abs_of_nonneg hR,abs_of_nonneg (prod_nonneg fun i _ ↦ hH i)]
    calc
      _ ≤ Real.exp ((pairCount n:ℝ)*(2*S))/R * 1 * (∏ i, h i) *
          Real.exp ((pairCount n:ℝ)*(4*S/(T:ℝ))) := by
        apply mul_le_mul_of_nonneg _ hD (mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ hH i))
          (Real.exp_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ ↦ hH i)
        exact mul_le_mul_of_nonneg (div_le_div_of_nonneg_right hV hR) hE (by positivity) (by positivity)
      _ = R⁻¹ * ∏ i, h i * Real.exp (B*|y i|) := by
        rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
        have he : (pairCount n:ℝ)*(2*S)+(pairCount n:ℝ)*(4*S/(T:ℝ)) = B*S := by unfold B entranceTilt; ring
        rw [← he,Real.exp_add]
        ring
      _ ≤ _ := by
        change R⁻¹ * (∏ i, h i * Real.exp (B*|y i|)) ≤ R⁻¹ * _
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hR)
        exact prod_le_prod₀ (fun i _ ↦ mul_nonneg (hH i) (Real.exp_nonneg _))
          (fun i _ ↦ heatKernel_mul_exp_abs_le T hT B (y i))
  · rw [brownianDysonDensity,ite_eq_right hy]
    exact bot_le

end HalfSpaceKPZ.Polymer
