module

public import HalfSpaceKPZ.Polymer.BarraquandWangVirtualLeftProduct
public import HalfSpaceKPZ.Polymer.WhittakerBaxterGammaConcentration

/-! # Pointwise removal of the normalized Baxter smoothing of the left profile -/

noncomputable section

public section

open Finset MeasureTheory Real Filter
open scoped ENNReal Topology

set_option maxHeartbeats 500000

namespace HalfSpaceKPZ.Polymer

@[expose] def bwVirtualLeftLaplaceCoefficient {n : ℕ} (p : ℝ) (z : GRSKAnchorDiag (n+1))
    (i : Fin (n+1)) : ℝ :=
  bwVirtualLeftA p z i * exp (-z i)

private theorem integral_bwVirtualLeftScalar_eq_mellin_laplace {n : ℕ} {p : ℝ} (hp : 0 < p)
    (c : Fin (n+1) → ℝ) (z : GRSKAnchorDiag (n+1)) (i : Fin (n+1)) :
    ((Gamma p)⁻¹*exp (p*log p)*exp (-p*z i))*(∫ y, bwVirtualLeftScalar p c z i y) =
      exp (-c i*z i) * ∫ y, exp (-(c i)*y)*exp (-bwVirtualLeftLaplaceCoefficient p z i*exp (-y))
        ∂whittakerGammaLogMeasure p := by
  let S (y : ℝ) := bwVirtualLeftScalar p c z i y
  let F (y : ℝ) := exp (-(c i)*y)*exp (-bwVirtualLeftLaplaceCoefficient p z i*exp (-y))
  let D (y : ℝ) := ENNReal.ofReal (whittakerGammaLogDensity p y)
  let E := (Homeomorph.addRight (z i)).toMeasurableEquiv
  have hE : MeasurePreserving E volume volume := measurePreserving_add_right _ _
  have mD : Measurable D := (measurable_whittakerGammaLogDensity p).ennreal_ofReal
  have hD : ∀ᵐ y ∂(volume : Measure ℝ), D y < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hDre (y : ℝ) : (D y).toReal = whittakerGammaLogDensity p y :=
    ENNReal.toReal_ofReal (whittakerGammaLogDensity_nonneg hp y)
  change _*(∫ y, S y) = exp (-c i*z i)*(∫ y, F y ∂volume.withDensity D)
  rw [← hE.integral_comp' S,integral_withDensity_eq_integral_toReal_smul mD hD,
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change _ * S (y+z i) = exp (-c i*z i)*((D y).toReal • F y)
  rw [hDre,smul_eq_mul]
  unfold S F whittakerGammaLogDensity bwVirtualLeftScalar bwVirtualLeftLaplaceCoefficient bwVirtualLeftB
  have hB : p*exp (-z i)*exp (y+z i) = p*exp y := by
    rw [mul_assoc,← exp_add,show -z i+(y+z i) = y by ring]
  have hA : bwVirtualLeftA p z i*exp (-(y+z i)) =
      bwVirtualLeftA p z i*exp (-z i)*exp (-y) := by
    rw [mul_assoc,← exp_add,show -z i+ -y = -(y+z i) by ring]
  rw [hB,hA]
  simp only [mul_assoc]
  rw [mul_left_comm (exp (-c i*z i)) ((Gamma p)⁻¹)]
  simp only [← exp_add]
  congr 2
  simp only [exp_add]
  ring

/-- Each fixed-endpoint smoothed left profile can be written as a product
of tilted Laplace expectations under the normalized gamma law. -/
theorem bwBaxterSmoothLeft_eq_mellin_laplace_product {n : ℕ} {p : ℝ} (hp : 1 < p)
    (c : Fin (n+1) → ℝ) (hc : ∀ i, 1 < c i) (z : GRSKAnchorDiag (n+1)) :
    bwBaxterSmoothLeft p (bwBareLeftProfile c) z =
      ((∏ i, exp (-c i*z i) * ∫ y, exp (-(c i)*y)*
        exp (-bwVirtualLeftLaplaceCoefficient p z i*exp (-y)) ∂whittakerGammaLogMeasure p : ℝ):ℂ) := by
  rw [(bwBaxterSmoothLeft_bare_product hp c hc z).2]
  congr 1
  simp_rw [← integral_bwVirtualLeftScalar_eq_mellin_laplace (by linarith : 0 < p) c z]
  simp_rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_sum]
  unfold bwVirtualLeftPrefactor bwVirtualLeftGamma
  rw [inv_pow,← Real.exp_natCast_mul]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_sum]
  ring_nf

/-- The normalized Baxter smoothing converges at every fixed output
diagonal. All Mellin tilts are allowed in the limiting argument. -/
theorem tendsto_bwBaxterSmoothLeft_bare_pointwise {n : ℕ}
    (c : Fin (n+1) → ℝ) (hc : ∀ i, 1 < c i) (z : GRSKAnchorDiag (n+1)) :
    Tendsto (fun N : ℕ ↦ bwBaxterSmoothLeft ((N:ℝ)+1) (bwBareLeftProfile c) z) atTop
      (𝓝 (bwBareLeftProfile c z)) := by
  let a₀ (i : Fin (n+1)) := if i.val = 0 then 1/(2*exp (z 0)) else 0
  have hL (i : Fin (n+1)) : Tendsto (fun N : ℕ ↦ bwVirtualLeftLaplaceCoefficient ((N:ℝ)+1) z i)
      atTop (𝓝 (a₀ i)) := by
    unfold bwVirtualLeftLaplaceCoefficient bwVirtualLeftA a₀
    by_cases hi : i.val = 0
    · obtain rfl : i = 0 := Fin.ext hi
      simp only [Fin.val_zero,ite_true,exp_neg,one_div,mul_inv]
      exact tendsto_const_nhds
    · simp only [hi,ite_false]
      have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)+1) atTop atTop :=
        by simpa only [Nat.cast_add,Nat.cast_one] using
          (tendsto_add_atTop_iff_nat 1).mpr (tendsto_natCast_atTop_atTop (R := ℝ))
      have h := (tendsto_inv_atTop_zero.comp hN).const_mul (exp (z (previousIndex i))*exp (-z i))
      simpa only [Function.comp_apply,mul_zero,zero_mul,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h
  have hN₀ (N : ℕ) : 0 < (N:ℝ)+1 := by positivity
  have hM (i : Fin (n+1)) :=
    tendsto_whittakerGammaLogMeasure_mellin_laplace (-(c i))
      (a := fun N : ℕ ↦ bwVirtualLeftLaplaceCoefficient ((N:ℝ)+1) z i) (a₀ := a₀ i)
      (fun N ↦ mul_nonneg (bwVirtualLeftA_pos (hN₀ N) z i).le (exp_nonneg _))
      (by unfold a₀; split_ifs <;> positivity) (hL i)
  have hProd := tendsto_finsetProd (univ : Finset (Fin (n+1))) fun i _ ↦
    (hM i).const_mul (exp (-c i*z i))
  have he' : (∏ i, exp (-c i*z i)*exp (-(a₀ i))) =
      exp (-1/(2*exp (z 0))-(∑ i, c i*z i)) := by
    rw [prod_mul_distrib,← exp_sum,← exp_sum,← exp_add]
    congr 1
    have hs : (∑ i : Fin (n+1), a₀ i) = 1/(2*exp (z 0)) := by
      rw [Fin.sum_univ_succ a₀]
      simp [a₀]
    simp only [neg_mul,sum_neg_distrib,hs]
    ring
  rw [he'] at hProd
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hProd
  have heC : (exp (-1/(2*exp (z 0))-(∑ i, c i*z i)):ℂ) = bwBareLeftProfile c z := by
    unfold bwBareLeftProfile
    exact Complex.ofReal_exp _
  rw [heC] at hC
  refine hC.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  exact (bwBaxterSmoothLeft_eq_mellin_laplace_product (by linarith) c hc z).symm

end HalfSpaceKPZ.Polymer
