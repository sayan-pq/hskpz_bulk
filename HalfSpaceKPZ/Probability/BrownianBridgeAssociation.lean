module

public import HalfSpaceKPZ.Probability.BrownianBridgeTimeChange
public import HalfSpaceKPZ.Probability.PositiveAssociation

/-! # Positive association of Brownian and bridge observations -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace HalfSpaceKPZ

/-- Finite Brownian observations are increasing functions of the
independent consecutive increments. -/
theorem isPositivelyAssociated_brownian_positions {n : ℕ} (τ : Fin (n+1) → ℝ≥0)
    (hτ : Monotone τ) (hτ₀ : τ 0 = 0) :
    IsPositivelyAssociated (brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦ fun i ↦ p (τ i))) := by
  let Z (i : Fin n) (p : C(ℝ≥0,ℝ)) := p (τ i.succ)-p (τ i.castSucc)
  have mZ (i : Fin n) : Measurable (Z i) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have mVec : Measurable (fun p i ↦ Z i p) := Measurable.of_eval mZ
  let ν (i : Fin n) := brownianPathLaw.map (Z i)
  have hZ : brownianPathLaw.map (fun p i ↦ Z i p) = Measure.pi ν :=
    (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasIndepIncrements n τ hτ).map_fun_eq_pi_map
      (fun i ↦ (mZ i).aemeasurable)
  let U (z : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
    ∑ j ∈ Finset.range i.val, if hj : j < n then z ⟨j,hj⟩ else 0
  have mU : Measurable U := Measurable.of_eval fun i ↦ Finset.measurable_sum _ fun j _ ↦ by
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have hU : Monotone U := by
    intro z w h i
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [dite_eq_left (show j < n by omega)]
    exact h _
  have hPath : (fun p ↦ U (fun i ↦ Z i p)) =ᵐ[brownianPathLaw]
      (fun p : C(ℝ≥0,ℝ) ↦ fun i ↦ p (τ i)) := by
    filter_upwards [isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero] with p h₀
    funext i
    let f (j : ℕ) : ℝ := if hj : j < n+1 then p (τ ⟨j,hj⟩) else 0
    calc
      _ = ∑ j ∈ Finset.range i.val, (f (j+1)-f j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hjn : j < n := by omega
        simp only [f,Z,dite_eq_left hjn,dite_eq_left (show j+1 < n+1 by omega),dite_eq_left (show j < n+1 by omega)]
        rfl
      _ = _ := by
        rw [Finset.sum_range_sub]
        simp only [f,dite_eq_left i.isLt,dite_eq_left (Nat.zero_lt_succ n)]
        rw [show (⟨0,Nat.zero_lt_succ n⟩ : Fin (n+1)) = 0 from rfl,hτ₀,h₀,sub_zero]
  have hAssoc := (isPositivelyAssociated_pi_fin ν).map mU hU
  rw [← hZ,Measure.map_map mU mVec] at hAssoc
  rwa [← Measure.map_congr hPath]

/-- Interior bridge observations are positively associated. The affine
endpoint interpolation and attenuation have nonnegative coefficients in
the time-changed Brownian observations. -/
theorem isPositivelyAssociated_brownianBridge_positions {T : ℝ≥0} (hT : 0 < T)
    (a b : ℝ) {n : ℕ} (τ : Fin (n+1) → ℝ≥0) (hτ : Monotone τ)
    (hτ₀ : τ 0 = 0) (hτT : ∀ i, τ i < T) :
    IsPositivelyAssociated (brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦
      fun i ↦ brownianBridgePath T a b p (τ i))) := by
  let η (i : Fin (n+1)) := T*τ i/(T-τ i)
  have hT' : 0 < (T:ℝ) := hT
  have hDiff (i : Fin (n+1)) : 0 < (T:ℝ)-(τ i:ℝ) := sub_pos.mpr (hτT i)
  have hη (i : Fin (n+1)) : (η i:ℝ) = (T:ℝ)*(τ i:ℝ)/((T:ℝ)-(τ i:ℝ)) := by
    simp [η,NNReal.coe_sub (hτT i).le]
  have mη : Monotone η := by
    intro i j hij
    show (η i:ℝ) ≤ (η j:ℝ)
    rw [hη,hη]
    apply (div_le_div_iff₀ (hDiff i) (hDiff j)).mpr
    have hij' : (τ i:ℝ) ≤ τ j := hτ hij
    nlinarith [mul_le_mul_of_nonneg_left hij' (sq_nonneg (T:ℝ))]
  have hη₀ : η 0 = 0 := by simp [η,hτ₀]
  have hInv (i : Fin (n+1)) : bridgeTimeOfBrownianTime T (η i) = τ i := by
    apply NNReal.eq
    simp only [bridgeTimeOfBrownianTime,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add,hη]
    have hDen : (T:ℝ)+(T:ℝ)*(τ i:ℝ)/((T:ℝ)-(τ i:ℝ)) ≠ 0 :=
      (add_pos_of_pos_of_nonneg hT' (div_nonneg (mul_nonneg hT'.le (τ i).property) (hDiff i).le)).ne'
    field_simp [hDen,(hDiff i).ne',hT'.ne']
    ring
  let V (z : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
    (1-(τ i:ℝ)/(T:ℝ))*z i+(a+(τ i:ℝ)/(T:ℝ)*(b-a))
  have mV : Measurable V := Measurable.of_eval fun i ↦ ((measurable_pi_apply i).const_mul _).add_const _
  have hV : Monotone V := by
    intro z w h i
    exact add_le_add_left (mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr
      ((div_le_one hT').mpr (hτT i).le))) _
  let E (p : C(ℝ≥0,ℝ)) (i : Fin (n+1)) := p (η i)
  have mE : Measurable E := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval _
  have hAssoc := (isPositivelyAssociated_brownian_positions η mη hη₀).map mV hV
  have ht := (hasLaw_bridgeToBrownianPath hT).map_eq
  change IsPositivelyAssociated ((brownianPathLaw.map E).map V) at hAssoc
  rw [← ht,Measure.map_map mE (measurable_bridgeToBrownianPath hT),Measure.map_map mV
    (mE.comp (measurable_bridgeToBrownianPath hT))] at hAssoc
  have hEq : V ∘ E ∘ bridgeToBrownianPath hT = fun p i ↦ brownianBridgePath T a b p (τ i) := by
    funext p i
    change (1-(τ i:ℝ)/(T:ℝ))*(((T:ℝ)+(η i:ℝ))/(T:ℝ)*
      brownianBridgePath T 0 0 p (bridgeTimeOfBrownianTime T (η i)))+_ = _
    rw [hInv,hη]
    simp only [brownianBridgePath,ContinuousMap.coe_mk,bridge,sub_self,mul_zero,add_zero]
    field_simp [(hDiff i).ne',hT'.ne']
    ring
  rwa [hEq] at hAssoc

end HalfSpaceKPZ
