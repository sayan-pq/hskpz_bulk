module

public import HalfSpaceKPZ.Polymer.BrownianDysonRankThreeEntranceDensity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Pi

/-! # A common Gaussian envelope for the rank-three entrance limit -/

noncomputable section
public section

open Finset MeasureTheory Real Set
open scoped Matrix NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem abs_sub_le_exp_abs_sum (u v : ℝ) : |v-u| ≤ Real.exp (|u|+|v|) := by
  refine (abs_sub _ _).trans ?_
  have h := Real.add_one_le_exp (|u|+|v|)
  linarith

theorem abs_rankThreeEntranceExpSlope_le {ε u v : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (huv : u < v) :
    |rankThreeEntranceExpSlope ε u v| ≤ Real.exp (2*(|u|+|v|)) := by
  have h := exists_hasDerivAt_eq_slope Real.exp Real.exp (show ε*u < ε*v from mul_lt_mul_of_pos_left huv hε)
    Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
  obtain ⟨x,hx,he⟩ := h
  have hxs : x ≤ |u|+|v| := by
    refine hx.2.le.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self v) hε.le
    have h₂ := mul_le_of_le_one_left (abs_nonneg v) hε'
    linarith [abs_nonneg u]
  have hE : rankThreeEntranceExpSlope ε u v = Real.exp x*(v-u) := by
    have hh := (eq_div_iff (sub_ne_zero.mpr (mul_lt_mul_of_pos_left huv hε).ne')).mp he
    rw [rankThreeEntranceExpSlope,div_eq_iff hε.ne',← hh]
    ring
  rw [hE,abs_mul,abs_of_nonneg (Real.exp_nonneg _),show 2*(|u|+|v|) =
    (|u|+|v|)+(|u|+|v|) by ring,Real.exp_add]
  exact mul_le_mul ((Real.exp_le_exp).mpr hxs) (abs_sub_le_exp_abs_sum u v) (abs_nonneg _) (Real.exp_nonneg _)

theorem heatKernel_mul_exp_abs_le (T : ℝ≥0) (hT : 0 < T) (B x : ℝ) :
    heatKernel T x * Real.exp (B*|x|) ≤
      (√(2*Real.pi*(T:ℝ)))⁻¹ * Real.exp ((T:ℝ)*B^2) * Real.exp (-x^2/(4*(T:ℝ))) := by
  have hT' : 0 < (T:ℝ) := NNReal.coe_pos.mpr hT
  simp only [heatKernel_apply,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left ((Real.exp_le_exp).mpr ?_) (by positivity)
  apply sub_nonneg.mp
  have h₀ := sq_nonneg (|x|-2*(T:ℝ)*B)
  have h₁ : 0 ≤ (x^2-4*(T:ℝ)*B*|x|+4*(T:ℝ)^2*B^2)/(4*(T:ℝ)) := by
    apply div_nonneg _ (by positivity)
    rw [show x^2-4*(T:ℝ)*B*|x|+4*(T:ℝ)^2*B^2 = (|x|-2*(T:ℝ)*B)^2 by
      rw [sub_sq,sq_abs]; ring]
    exact h₀
  convert h₁ using 1
  field_simp
  ring

/-- A common integrable envelope, using a Gaussian with twice the heat
variance after absorbing an exponential linear tilt. -/
@[expose] def brownianDysonRankThreeEntranceEnvelope (T : ℝ≥0) (y : Fin 3 → ℝ) : ℝ :=
  let B : ℝ := 2+4/(T:ℝ)
  (1/2:ℝ) * ∏ i, ((√(2*Real.pi*(T:ℝ)))⁻¹ * Real.exp ((T:ℝ)*B^2) * Real.exp (-(y i)^2/(4*(T:ℝ))))

theorem integrable_brownianDysonRankThreeEntranceEnvelope {T : ℝ≥0} (hT : 0 < T) :
    Integrable (brownianDysonRankThreeEntranceEnvelope T) := by
  unfold brownianDysonRankThreeEntranceEnvelope
  apply Integrable.const_mul
  rw [volume_pi]
  apply Integrable.fintype_prod (f := fun (_ : Fin 3) (x : ℝ) ↦
    (√(2*Real.pi*(T:ℝ)))⁻¹ * Real.exp ((T:ℝ)*(2+4/(T:ℝ))^2) * Real.exp (-x^2/(4*(T:ℝ))))
  intro i
  apply Integrable.const_mul
  have h := integrable_exp_neg_mul_sq (b := (4*(T:ℝ))⁻¹) (by positivity)
  convert h using 1
  funext x
  congr 1
  ring

/-- Domination is uniform for all strictly ordered starts of spacing at
most one. It applies on the full arriving space, including outside the chamber. -/
theorem brownianDysonDensity_rankThreeStart_le_envelope {T : ℝ≥0} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (y : Fin 3 → ℝ) :
    brownianDysonDensity T (brownianDysonRankThreeStart ε) y ≤
      ENNReal.ofReal (brownianDysonRankThreeEntranceEnvelope T y) := by
  by_cases hy : StrictMono y
  · have hT' : 0 < (T:ℝ) := NNReal.coe_pos.mpr hT
    let B : ℝ := 2+4/(T:ℝ)
    let S := |y 0|+|y 1|+|y 2|
    let D (i j : Fin 3) := rankThreeEntranceExpSlope ε (y i/(T:ℝ)) (y j/(T:ℝ))
    let h (i : Fin 3) := heatKernel T (y i)
    let E := ∏ i : Fin 3, Real.exp (-(ε*i.val)^2/(2*(T:ℝ)))
    have hE : |E| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)]
      exact Finset.prod_le_one₀ (fun _ _ ↦ Real.exp_nonneg _) fun _ _ ↦
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hV : |(Matrix.vandermonde y).det| ≤ Real.exp (2*S) := by
      rw [det_vandermonde_three,abs_mul,abs_mul,show 2*S = (|y 0|+|y 1|)+(|y 0|+|y 2|)+(|y 1|+|y 2|) by
        unfold S; ring,Real.exp_add,Real.exp_add]
      exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg (abs_sub_le_exp_abs_sum _ _)
        (abs_sub_le_exp_abs_sum _ _) (abs_nonneg _) (Real.exp_nonneg _)) (abs_sub_le_exp_abs_sum _ _)
        (by positivity) (by positivity)
    have hD (i j : Fin 3) (hij : i < j) : |D i j| ≤ Real.exp (2*((|y i|+|y j|)/(T:ℝ))) := by
      have hd := abs_rankThreeEntranceExpSlope_le hε hε' (div_lt_div_of_pos_right (hy hij) hT')
      simpa only [D,abs_div,abs_of_nonneg hT'.le,add_div] using hd
    have hDProd : |D 0 1*D 0 2*D 1 2| ≤ Real.exp (4*S/(T:ℝ)) := by
      rw [abs_mul,abs_mul,show 4*S/(T:ℝ) = 2*((|y 0|+|y 1|)/(T:ℝ))+
        2*((|y 0|+|y 2|)/(T:ℝ))+2*((|y 1|+|y 2|)/(T:ℝ)) by unfold S; ring,Real.exp_add,Real.exp_add]
      exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg (hD 0 1 (by decide)) (hD 0 2 (by decide))
        (abs_nonneg _) (Real.exp_nonneg _)) (hD 1 2 (by decide)) (by positivity) (by positivity)
    have hH (i : Fin 3) : 0 ≤ h i := by unfold h; rw [heatKernel_apply]; positivity
    rw [brownianDysonDensity,ite_eq_left hy]
    apply ENNReal.ofReal_le_ofReal
    rw [brownianDysonTransitionDensity_rankThreeStart T hε.ne']
    change (Matrix.vandermonde y).det / 2 * E * (∏ i, h i) * (D 0 1 * D 0 2 * D 1 2) ≤ _
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),
      abs_of_nonneg (prod_nonneg fun i _ ↦ hH i)]
    calc
      _ ≤ Real.exp (2*S)/2 * 1 * (∏ i, h i) * Real.exp (4*S/(T:ℝ)) := by
        apply mul_le_mul_of_nonneg _ hDProd (mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ hH i))
          (Real.exp_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ ↦ hH i)
        exact mul_le_mul_of_nonneg (div_le_div_of_nonneg_right hV (by norm_num)) hE (by positivity) (by positivity)
      _ = (1/2:ℝ) * ∏ i, h i * Real.exp (B*|y i|) := by
        simp only [Finset.prod_mul_distrib,Fin.prod_univ_three,← Real.exp_add]
        have he : 2*S+4*S/(T:ℝ) = B*|y 0|+B*|y 1|+B*|y 2| := by unfold B S; ring
        rw [← he,Real.exp_add]
        ring
      _ ≤ _ := by
        change (1/2:ℝ) * (∏ i, h i * Real.exp (B*|y i|)) ≤ (1/2:ℝ) * _
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact prod_le_prod₀ (fun i _ ↦ mul_nonneg (hH i) (Real.exp_nonneg _))
          (fun i _ ↦ heatKernel_mul_exp_abs_le T hT B (y i))
  · rw [brownianDysonDensity,ite_eq_right hy]
    exact bot_le

end HalfSpaceKPZ.Polymer
