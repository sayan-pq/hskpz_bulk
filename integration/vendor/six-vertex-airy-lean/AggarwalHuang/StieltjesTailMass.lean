import AggarwalHuang.StieltjesDerivatives
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Local weighted mass from a square-root population envelope
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

private theorem rpow_four_three_halves : (4:ℝ)^(3/2:ℝ) = 8 := by
  rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num),show ((2:ℕ):ℝ)*(3/2:ℝ) = (3:ℕ) by norm_num,
    Real.rpow_natCast]
  norm_num

private theorem rpow_four_neg_half : (4:ℝ)^(-(1/2:ℝ)) = 1/2 := by
  rw [Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow,
    show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num

private theorem dyadic_cutoff_factor {D B : ℝ} (hD : 0 < D) (j : ℕ) :
    (B*(D*(4:ℝ)^(j+1))^(3/2:ℝ))*(4/(D*4^j)^2) =
      (32*B*D^(-(1/2:ℝ)))*(1/2:ℝ)^j := by
  let X := D*(4:ℝ)^j
  have hX : 0 < X := by dsimp only [X]; positivity
  have he : D*(4:ℝ)^(j+1) = 4*X := by rw [pow_succ]; dsimp only [X]; ring
  rw [he,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hX.le,rpow_four_three_halves]
  have hFirst : (B*(8*X^(3/2:ℝ)))*(4/X^2) = 32*B*X^(-(1/2:ℝ)) := by
    calc
      _ = 32*B*(X^(3/2:ℝ)/X^2) := by ring
      _ = _ := by
        rw [← Real.rpow_natCast X 2,← Real.rpow_sub hX]
        norm_num
  rw [hFirst]
  dsimp only [X]
  rw [Real.mul_rpow hD.le (by positivity),← Real.rpow_natCast (4:ℝ) j,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4),mul_comm (j:ℝ),
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4),rpow_four_neg_half,Real.rpow_natCast]
  ring

set_option maxHeartbeats 850000 in
/-- The weighted Stieltjes tail is uniformly small outside a large
radius under a mass bound of order radius to the power three halves. -/
theorem integral_stieltjes_denominator_outside_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] {B D : ℝ} (hD : 1 ≤ D)
    (hMass : ∀ R ≥ (1:ℝ), μ.real (Icc (-R) R) ≤ B*R^(3/2:ℝ))
    {w : ℂ} (hw : 0 < w.im) (hW : 2*|w.re| ≤ D) :
    (∫ x in {x : ℝ | D ≤ |x|}, (stieltjesQuadraticDenominator w x)⁻¹ ∂μ) ≤
      64*B*D^(-(1/2:ℝ)) := by
  let r (j : ℕ) := D*(4:ℝ)^j
  let A (j : ℕ) := {x : ℝ | r j ≤ |x| ∧ |x| < r (j+1)}
  let f (x : ℝ) := (stieltjesQuadraticDenominator w x)⁻¹
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hr (j : ℕ) : 0 < r j := by dsimp only [r]; positivity
  have hR : Monotone r := fun i j h => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) h) hD₀.le
  have hEq : {x : ℝ | D ≤ |x|} = ⋃ j, A j := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion,A]
    constructor
    · intro hx
      have hTop : Tendsto (fun j : ℕ => r (j+1)) atTop atTop := by
        simpa only [r,Function.comp_def, mul_comm D] using
          (Tendsto.atTop_mul_const hD₀ (tendsto_pow_atTop_atTop_of_one_lt
            (show (1:ℝ)<4 by norm_num))).comp (tendsto_add_atTop_nat 1)
      have he : ∃ j : ℕ, |x| < r (j+1) := (hTop.eventually_gt_atTop |x|).exists
      refine ⟨Nat.find he,?_,Nat.find_spec he⟩
      by_cases h0 : Nat.find he = 0
      · simpa only [h0,r,pow_zero,mul_one] using hx
      · have hd : Nat.find he-1 < Nat.find he := Nat.sub_lt (Nat.pos_of_ne_zero h0) (by decide)
        have hMin := Nat.find_min he hd
        have hJ : Nat.find he-1+1 = Nat.find he := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
        rw [hJ] at hMin
        exact le_of_not_gt hMin
    · rintro ⟨j,hj,_⟩
      exact ((show D = r 0 by simp [r]).le.trans (hR (Nat.zero_le j))).trans hj
  have hMeas (j : ℕ) : MeasurableSet (A j) :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
  have hDisj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    have h (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) :=
      disjoint_left.mpr fun x hx hy => (hx.2.trans_le (hR hij)).not_ge hy.1
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact h i j hij
    · exact (h j i hji).symm
  have hInt : Integrable f μ := by
    have hi := (integrable_stieltjesPowerIntegrand μ 2 hw).norm
    have hf (x : ℝ) : ‖stieltjesPowerIntegrand 2 w x‖ = f x := by
      rw [stieltjesPowerIntegrand,norm_pow,norm_inv,inv_pow,Complex.sq_norm,
        normSq_sub_real_eq_stieltjesQuadraticDenominator]
    simp_rw [hf] at hi
    exact hi
  have hPiece (j : ℕ) :
      (∫ x in A j, f x ∂μ) ≤ (32*B*D^(-(1/2:ℝ)))*(1/2:ℝ)^j := by
    have hRange : A j ⊆ Icc (-(r (j+1))) (r (j+1)) :=
      fun x hx => abs_le.mp hx.2.le
    have hD' : D ≤ r j := (show D = r 0 by simp [r]).le.trans (hR (Nat.zero_le j))
    have hBound (x : ℝ) (hx : x ∈ A j) : f x ≤ 4/(r j)^2 := by
      have hT := norm_sub_norm_le x w.re
      simp only [Real.norm_eq_abs] at hT
      have hLower : r j/2 ≤ |x-w.re| := by linarith only [hx.1,hT,hW,hD']
      have hSq : (r j/2)^2 ≤ stieltjesQuadraticDenominator w x := by
        exact ((pow_le_pow_left₀ (half_pos (hr j)).le hLower 2).trans_eq (sq_abs _)).trans
          (le_add_of_nonneg_right (sq_nonneg _))
      change (stieltjesQuadraticDenominator w x)⁻¹ ≤ _
      refine ((inv_le_inv₀ ((pow_pos (half_pos (hr j)) 2).trans_le hSq)
        (pow_pos (half_pos (hr j)) 2)).mpr hSq).trans_eq ?_
      field_simp [(hr j).ne']
      ring
    have hR₁ : 1 ≤ r (j+1) := hD.trans ((show D = r 0 by simp [r]).le.trans (hR (Nat.zero_le _)))
    have hConst : Integrable (fun _ : ℝ => 4/(r j)^2) (μ.restrict (A j)) := integrable_const _
    have hMeasure : μ.real (A j) ≤ B*(r (j+1))^(3/2:ℝ) :=
      (measureReal_mono hRange).trans (hMass _ hR₁)
    have hComp := setIntegral_mono_on hInt.integrableOn hConst (hMeas j) hBound
    rw [setIntegral_const,smul_eq_mul] at hComp
    exact (hComp.trans (mul_le_mul_of_nonneg_right hMeasure (by positivity))).trans_eq
      (dyadic_cutoff_factor hD₀ j)
  have hSummable : Summable (fun j => ∫ x in A j, f x ∂μ) :=
    (hasSum_integral_iUnion hMeas hDisj hInt.integrableOn).summable
  have hGeo : HasSum (fun j : ℕ => (32*B*D^(-(1/2:ℝ)))*(1/2:ℝ)^j)
      ((32*B*D^(-(1/2:ℝ)))*(1-(1/2:ℝ))⁻¹) :=
    (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left _
  rw [hEq,integral_iUnion hMeas hDisj hInt.integrableOn]
  refine (hSummable.tsum_le_tsum hPiece hGeo.summable).trans_eq ?_
  rw [hGeo.tsum_eq]
  norm_num
  ring

end

end AggarwalHuang
