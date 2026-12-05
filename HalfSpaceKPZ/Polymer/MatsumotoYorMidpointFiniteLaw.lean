module

public import HalfSpaceKPZ.Polymer.MatsumotoYorBrownianGrid
public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointDeterminant

/-! # Exact finite Brownian likelihood of the midpoint shift -/

noncomputable section
public section

open Set MeasureTheory Real ProbabilityTheory
open scoped Matrix NNReal ENNReal Classical

namespace HalfSpaceKPZ.Polymer

/-- The finite Gaussian likelihood changes by the difference of the two
Brownian quadratic costs at the midpoint transform. -/
@[expose] def matsumotoYorMidpointGaussianCost {n : ℕ} (d : ℕ → ℝ) (c : ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (((firstDifferenceMatrix n).mulVec (matsumotoYorMidpointVectorShift d (-c) z) i)^2 -
    ((firstDifferenceMatrix n).mulVec z i)^2) / d i.val

/-- The density of the finite shifted midpoint grid relative to the
unshifted Brownian grid. -/
@[expose] def matsumotoYorMidpointLikelihood {n : ℕ} (d : ℕ → ℝ) (c : ℝ) (z : Fin n → ℝ) : ℝ≥0∞ :=
  if z ∈ matsumotoYorMidpointDomain d c then
    ENNReal.ofReal (exp (-matsumotoYorMidpointGaussianCost d c z) /
      (1-c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) n)) else 0

theorem measurable_matsumotoYorMidpointLikelihood {n : ℕ} (d : ℕ → ℝ) (c : ℝ) :
    Measurable (matsumotoYorMidpointLikelihood (n := n) d c) := by
  let Q := matsumotoYorMidpointGaussianCost (n := n) d c
  let H (z : Fin n → ℝ) := 1-c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) n
  have mQ : Measurable Q := by
    have mG := measurable_matsumotoYorMidpointVectorShift (n := n) d (-c)
    have mDiff := (firstDifferenceMatrix_measurePreserving n).measurable
    apply Finset.measurable_sum
    intro i _
    exact (((((measurable_pi_apply i).comp mDiff).comp mG).pow_const 2).sub
      (((measurable_pi_apply i).comp mDiff).pow_const 2)).div_const (d _)
  have mH : Measurable H := (continuous_matsumotoYorMidpointMass_vector d n).measurable.const_mul c |>.const_sub 1
  have mS : MeasurableSet (matsumotoYorMidpointDomain (n := n) d c) := measurableSet_lt measurable_const mH
  change Measurable (fun z ↦ if z ∈ matsumotoYorMidpointDomain d c then ENNReal.ofReal (exp (-Q z)/H z) else 0)
  exact ((mQ.neg.exp.div mH).ennreal_ofReal).ite mS measurable_const

private theorem heatKernel_half_shift_ratio (v : ℝ≥0) (x y : ℝ) :
    heatKernel (v/2) y = heatKernel (v/2) x * exp (-(y^2-x^2)/(v:ℝ)) := by
  simp only [heatKernel_apply, NNReal.coe_div, NNReal.coe_ofNat]
  rw [mul_assoc (√(2 * π * ((v:ℝ)/2)))⁻¹,←exp_add]
  congr 2
  rw [show 2*((v:ℝ)/2) = v by ring]
  ring

/-- The path density divided by the original Brownian density is the
explicit finite midpoint likelihood. -/
theorem lintegral_matsumotoYorMidpointFiniteLaw {n : ℕ} (τ : Fin (n+1) → ℝ≥0)
    (hτ : StrictMono τ) (hτ₀ : τ 0 = 0)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hdτ : ∀ i : Fin n, d i.val = ((τ i.succ-τ i.castSucc : ℝ≥0):ℝ))
    (c : ℝ) (hc : 0 ≤ c) {f : (Fin n → ℝ) → ℝ≥0∞} (mf : Measurable f) :
    let V (p : C(ℝ≥0,ℝ)) (i : Fin n) := p (τ i.succ)
    (∫⁻ p, f (matsumotoYorMidpointVectorShift d c (V p)) ∂matsumotoYorBrownianLaw) =
      ∫⁻ p, matsumotoYorMidpointLikelihood d c (V p)*f (V p) ∂matsumotoYorBrownianLaw := by
  intro V
  let F := matsumotoYorMidpointVectorShift (n := n) d c
  let G := matsumotoYorMidpointVectorShift (n := n) d (-c)
  let S := matsumotoYorMidpointDomain (n := n) d c
  let Q := matsumotoYorMidpointGaussianCost (n := n) d c
  let L := matsumotoYorMidpointLikelihood (n := n) d c
  let H (z : Fin n → ℝ) := 1-c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) n
  let P (z : Fin n → ℝ) := ∏ i : Fin n, heatKernel ((τ i.succ-τ i.castSucc)/2)
    ((firstDifferenceMatrix n).mulVec z i)
  have mF : Measurable F := measurable_matsumotoYorMidpointVectorShift d c
  have mV : Measurable V := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have mP : Measurable P := by unfold P heatKernel; fun_prop
  have mH : Measurable H := (continuous_matsumotoYorMidpointMass_vector d n).measurable.const_mul c |>.const_sub 1
  have mS : MeasurableSet S := measurableSet_lt measurable_const mH
  have mL : Measurable L := measurable_matsumotoYorMidpointLikelihood d c
  change (∫⁻ p, (f ∘ F) (V p) ∂matsumotoYorBrownianLaw) =
    ∫⁻ p, (L*f) (V p) ∂matsumotoYorBrownianLaw
  rw [←lintegral_map (mf.comp mF) mV,←lintegral_map (mL.mul mf) mV]
  have hLaw : matsumotoYorBrownianLaw.map V = volume.withDensity (fun z ↦ ENNReal.ofReal (P z)) :=
    map_matsumotoYorBrownianLaw_positions τ hτ hτ₀
  rw [hLaw]
  change (∫⁻ z, f (matsumotoYorMidpointVectorShift d c z) ∂volume.withDensity fun z ↦ ENNReal.ofReal (P z)) = _
  rw [lintegral_matsumotoYorMidpointVectorShift d hd c hc mP.ennreal_ofReal mf,
    lintegral_withDensity_eq_lintegral_mul _ mP.ennreal_ofReal (mL.mul mf)]
  have hEq (z : Fin n → ℝ) : P (G z) = P z * exp (-Q z) := by
    let u (i : Fin n) := ((firstDifferenceMatrix n).mulVec z i)^2
    let w (i : Fin n) := ((firstDifferenceMatrix n).mulVec (G z) i)^2
    let q (i : Fin n) := (w i-u i)/d i.val
    have hP (i : Fin n) : heatKernel ((τ i.succ-τ i.castSucc)/2)
        ((firstDifferenceMatrix n).mulVec (G z) i) =
      heatKernel ((τ i.succ-τ i.castSucc)/2) ((firstDifferenceMatrix n).mulVec z i)*exp (-q i) := by
      rw [heatKernel_half_shift_ratio _ ((firstDifferenceMatrix n).mulVec z i)]
      change _ = heatKernel ((τ i.succ-τ i.castSucc)/2) ((firstDifferenceMatrix n).mulVec z i)*
        exp (-((w i-u i)/d i.val))
      rw [hdτ i,neg_div]
    unfold P
    simp_rw [hP,Finset.prod_mul_distrib,←Real.exp_sum,Finset.sum_neg_distrib]
    rfl
  rw [←lintegral_indicator mS]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    change ENNReal.ofReal (H z)⁻¹ * ENNReal.ofReal (P (G z))*f z =
      ENNReal.ofReal (P z)*(L z*f z)
    have hp : 0 ≤ P z := Finset.prod_nonneg fun i _ ↦ heatKernel_nonneg _ _
    have hH : 0 < H z := hz
    have hL : L z = ENNReal.ofReal (exp (-Q z)/H z) := ite_eq_left hz
    rw [hEq,hL,ENNReal.ofReal_mul hp,div_eq_mul_inv,ENNReal.ofReal_mul (exp_pos _).le]
    ac_rfl
  · rw [indicator_of_notMem hz]
    have hL : L z = 0 := ite_eq_right hz
    change 0 = ENNReal.ofReal (P z)*(L z*f z)
    rw [hL,zero_mul,mul_zero]

end HalfSpaceKPZ.Polymer
