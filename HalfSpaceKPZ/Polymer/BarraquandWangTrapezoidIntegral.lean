module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidJointWeight
public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidNormalization

/-! # Exact physical profile representation of the finite trapezoid law -/

noncomputable section

public section

open Finset MeasureTheory Real
open scoped ENNReal

set_option maxHeartbeats 650000

namespace HalfSpaceKPZ.Polymer

private theorem measurable_bwTrapezoidLeftProfile {n : ℕ} (θ α ρ : ℝ) :
    Measurable (bwTrapezoidLeftProfile (n := n) θ α ρ) := by
  unfold bwTrapezoidLeftProfile grskWhittakerTrapezoidLeftProfile
  apply Complex.continuous_exp.measurable.comp
  apply Complex.continuous_ofReal.measurable.comp
  have mA : Measurable (fun d : GRSKAnchorDiag (n+1) ↦
      grskAlternatingLog (grskAnchorDiagArray d) (Fin.last n)) := by
    simp only [grskAlternatingLog,grskAnchorDiagArray,expArray,log_exp]
    exact Finset.measurable_sum _ fun _ _ ↦ (measurable_pi_apply _).const_mul _
  exact ((by fun_prop : Measurable (fun d : GRSKAnchorDiag (n+1) ↦ -1/(2*exp (d 0)))).sub
    ((Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i)).const_mul _)).sub (mA.const_mul _)

theorem measurable_bwTrapezoidJointWeight {n h : ℕ} (θ α ρ u : ℝ) :
    Measurable (bwTrapezoidJointWeight (n := n) (h := h) θ α ρ u) := by
  unfold bwTrapezoidJointWeight
  have mF (e : Fin (h+1)) : Measurable (fun z : BWStrip n h × BWTail n ↦ bwStripDiagonal z.1 e) :=
    (measurable_bwStripDiagonal e).comp measurable_fst
  have mC : Measurable (fun d : GRSKAnchorDiag (n+1) ↦ Complex.exp (((ρ+2*θ)*∑ i, d i:ℝ):ℂ)) :=
    Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.comp
      ((Finset.measurable_sum _ (fun j _ ↦ measurable_pi_apply j)).const_mul _))
  have mP : Measurable (fun z : BWStrip n h × BWTail n ↦ (-bwStripDiagonal z.1 (Fin.last h),z.2)) :=
    (mF (Fin.last h)).neg.prodMk measurable_snd
  have mR : Measurable (fun z : BWStrip n h × BWTail n ↦
      bwRightTailWeight n ((2*θ:ℝ):ℂ) (2*u) (-bwStripDiagonal z.1 (Fin.last h)) z.2) := by
    change Measurable ((fun p : GRSKAnchorDiag (n+1) × BWTail n ↦
      bwRightTailWeight n ((2*θ:ℝ):ℂ) (2*u) p.1 p.2) ∘
      (fun z : BWStrip n h × BWTail n ↦ (-bwStripDiagonal z.1 (Fin.last h),z.2)))
    exact (measurable_bwRightTailWeight n _ _).comp mP
  exact ((((measurable_bwTrapezoidLeftProfile θ α ρ).comp (mF 0)).mul
    ((measurable_bwStripWeight _).comp measurable_fst)).mul (mC.comp (mF (Fin.last h)))).mul mR

theorem bwTrapezoidDensity_isProbabilityMeasure {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) :
    IsProbabilityMeasure (volume.withDensity (grskTrapezoidLogOutputDensity hm hT θ α)) := by
  let _ (p : GRSKTrapezoidLowerIndex T m) :
      IsProbabilityMeasure (inverseGammaMeasure (grskSymmetricShape θ α p.val)) :=
    isProbabilityMeasure_inverseGammaMeasure (grskSymmetricShape_pos hθ hα p.val)
  rw [← map_grskTrapezoidLogSweep_density hm hT hθ hα]
  unfold logGammaArrayLaw
  infer_instance

theorem bwTrapezoidJointWeight_fiber {n h : ℕ} (θ α ρ u : ℝ) (z : BWStrip n h)
    (hz : Integrable (fun q : BWTail n ↦ bwTrapezoidJointWeight θ α ρ u (z,q))) :
    (∫ q : BWTail n, bwTrapezoidJointWeight θ α ρ u (z,q)) =
      bwTrapezoidLeftProfile θ α ρ (bwStripDiagonal z 0) *
        bwStripWeight (ρ+2*θ) z * bwTrapezoidRightProfile θ ρ u (bwStripDiagonal z (Fin.last h)) := by
  let d := bwStripDiagonal z (Fin.last h)
  let C := bwTrapezoidLeftProfile θ α ρ (bwStripDiagonal z 0) * bwStripWeight (ρ+2*θ) z *
    Complex.exp (((ρ+2*θ)*(∑ i, d i):ℝ):ℂ)
  have hC : C ≠ 0 := by
    have hL : bwTrapezoidLeftProfile θ α ρ (bwStripDiagonal z 0) ≠ 0 := Complex.exp_ne_zero _
    have hS : bwStripWeight (ρ+2*θ) z ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ Complex.exp_ne_zero _)
    exact mul_ne_zero (mul_ne_zero hL hS) (Complex.exp_ne_zero _)
  change Integrable (fun q : BWTail n ↦ C * bwRightTailWeight n ((2*θ:ℝ):ℂ) (2*u) (-d) q) at hz
  have ht : Integrable (bwRightTailWeight n ((2*θ:ℝ):ℂ) (2*u) (-d)) := by
    have hi := hz.const_mul C⁻¹
    simpa only [← mul_assoc,inv_mul_cancel₀ hC,one_mul] using hi
  change (∫ q : BWTail n, C * bwRightTailWeight n ((2*θ:ℝ):ℂ) (2*u) (-d) q) = _
  rw [integral_const_mul,integral_bwRightTailWeight_eq_profile _ _ _ _ ht]
  unfold C bwTrapezoidRightProfile
  change _ = _ * (Complex.exp (((ρ+2*θ)*(∑ i, d i):ℝ):ℂ) *
    whittakerRightTrapezoidProfile n ((2*θ:ℝ):ℂ) (2*u) (-d))
  rw [mul_assoc]

/-- Integrating the actual reflected trapezoid gRSK output density gives the
same full-width strip as on the rectangular side, with the tapered boundary
absorbed into the recursive trapezoid right profile. -/
theorem integral_bwTrapezoidDensity_eq_strip {T m : ℕ} (hm : m ≤ T) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) (ρ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    let hM := Int.natCast_nonneg m
    let hTM : (m:ℤ) ≤ T := by exact_mod_cast hm
    ((∫ y, exp (-(u*grskTrapezoidCornerSum (T := (T:ℤ)) hM y)) ∂
      volume.withDensity (grskTrapezoidLogOutputDensity hM hTM θ α)):ℂ) =
      bwGammaNormalization (T+m) (T-m) θ α * bwTrapezoidProfileNormalization (T-m) θ α *
        ∫ z : BWStrip (T-m) (2*m), bwTrapezoidLeftProfile θ α ρ (bwStripDiagonal z 0) *
          bwStripWeight (ρ+2*θ) z * bwTrapezoidRightProfile θ ρ u (bwStripDiagonal z (Fin.last (2*m))) := by
  intro hM hTM
  let Y := GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ
  let D := grskTrapezoidLogOutputDensity hM hTM θ α
  let H (y : Y) := exp (-(u*grskTrapezoidCornerSum (T := (T:ℤ)) hM y))
  let R := ∏ p : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ),
    grskSymmetricScale p.val ^ grskSymmetricShape θ α p.val / Real.Gamma (grskSymmetricShape θ α p.val)
  let A := 2*α*(((T-m+1)/2:ℕ):ℝ)*log 2
  let C := R*exp A
  let F := bwTrapezoidJointWeight (n := T-m) (h := 2*m) θ α ρ u
  let E := (bwTrapezoidStripCoordinates T m hm).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.neg (BWTail (T-m))))
  let _ := bwTrapezoidDensity_isProbabilityMeasure hM hTM hθ hα
  have hR : 0 < R := prod_pos fun p _ ↦ div_pos
    (Real.rpow_pos_of_pos (grskSymmetricScale_pos p.val) _)
    (Real.Gamma_pos_of_pos (grskSymmetricShape_pos hθ hα p.val))
  have hC : 0 < C := mul_pos hR (exp_pos _)
  have mD : Measurable D := measurable_grskTrapezoidLogOutputDensity hM hTM θ α
  have mH : Measurable H := by
    unfold H grskTrapezoidCornerSum
    exact (((Finset.measurable_sum _ (fun _ _ ↦ (measurable_pi_apply _).exp)).const_mul _).const_mul _).neg.exp
  have hH : Integrable H (volume.withDensity D) :=
    (integrable_const (1:ℝ)).mono' mH.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      unfold H
      rw [norm_of_nonneg (exp_nonneg _),exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hu (by unfold grskTrapezoidCornerSum; positivity)))
  have hDtop : ∀ᵐ y ∂(volume : Measure Y), D y < ∞ := ae_of_all _ fun y ↦ ENNReal.ofReal_lt_top
  have hScaled (y : Y) : ((D y).toReal • H y : ℝ) = C*exp (bwTrapezoidOutputExponent hm θ α u y) := by
    unfold D grskTrapezoidLogOutputDensity grskTrapezoidOutputDensity H C
    simp only
    rw [ENNReal.toReal_ofReal (mul_nonneg hR.le (exp_nonneg _)),smul_eq_mul]
    have hi : (grskReflectedTrapezoidLastDiagonal hM hTM).val = T-m := by
      change ((T:ℤ)-(m:ℤ)).toNat = T-m
      omega
    conv_lhs => rw [mul_assoc,← exp_add]
    conv_rhs => rw [mul_assoc,← exp_add]
    unfold A
    simp only [bwTrapezoidOutputExponent,bwTrapezoidPaddedOutput]
    congr 2
    rw [hi]
    ring
  have hDF : (fun y : Y ↦ (((D y).toReal • H y : ℝ):ℂ)) =ᵐ[volume] fun y ↦ (C:ℂ)*F (E y) := by
    filter_upwards [ae_bwTrapezoidJointWeight_eq_outputExponent hm θ α ρ u] with y hy
    change F (E y) = _ at hy
    rw [hScaled,Complex.ofReal_mul,Complex.ofReal_exp,hy]
  have hFcomp : Integrable (F ∘ E) := by
    have hi := (integrable_withDensity_iff_integrable_smul' mD hDtop).mp hH
    have hiC := Complex.ofRealCLM.integrable_comp hi
    change Integrable (fun y : Y ↦ (((D y).toReal • H y : ℝ):ℂ)) at hiC
    have hj := hiC.congr hDF
    have hk := hj.const_mul (C:ℂ)⁻¹
    simpa only [← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hC.ne'),one_mul,Function.comp_def] using hk
  have hE : MeasurePreserving E volume (volume.prod volume) :=
    ((MeasurePreserving.id _).prod (Measure.measurePreserving_neg volume)).comp
      (measurePreserving_bwTrapezoidStripCoordinates T m hm)
  have hF : Integrable F (volume.prod volume) := by
    rwa [← hE.map_eq,integrable_map_measure (measurable_bwTrapezoidJointWeight θ α ρ u).aestronglyMeasurable
      E.measurable.aemeasurable]
  have hFib : (∫ p, F p ∂(volume.prod volume)) =
      ∫ z : BWStrip (T-m) (2*m), bwTrapezoidLeftProfile θ α ρ (bwStripDiagonal z 0) *
        bwStripWeight (ρ+2*θ) z * bwTrapezoidRightProfile θ ρ u (bwStripDiagonal z (Fin.last (2*m))) := by
    rw [integral_prod F hF]
    refine integral_congr_ae ?_
    filter_upwards [hF.prod_right_ae] with z hz
    exact bwTrapezoidJointWeight_fiber θ α ρ u z hz
  have hNC : (C:ℂ) = bwGammaNormalization (T+m) (T-m) θ α * bwTrapezoidProfileNormalization (T-m) θ α := by
    unfold C
    rw [Complex.ofReal_mul,Complex.ofReal_exp]
    have hN := bwTrapezoid_input_normalization hM hTM θ α
    dsimp only at hN
    simpa only [Int.toNat_add (Int.natCast_nonneg _) (Int.natCast_nonneg _),
      Int.toNat_natCast,show ((T:ℤ)-(m:ℤ)).toNat = T-m by omega] using hN
  change (∫ y : Y, (H y:ℂ) ∂volume.withDensity D) = _
  rw [integral_withDensity_eq_integral_toReal_smul mD hDtop (fun y : Y ↦ (H y:ℂ))]
  have hDF' : (fun y : Y ↦ (D y).toReal • (H y:ℂ)) =ᵐ[volume]
      fun y ↦ (C:ℂ)*F (E y) := by
    filter_upwards [hDF] with y hy
    simpa only [Complex.real_smul,smul_eq_mul,Complex.ofReal_mul] using hy
  rw [integral_congr_ae hDF',integral_const_mul,hE.integral_comp' F,hFib,hNC]

/-- The integrated product of the physical trapezoid profiles and the
common strip, with the Gamma normalization factored out. -/
@[expose] def bwTrapezoidStripIntegral (n h : ℕ) (θ α ρ u : ℝ) : ℂ :=
  ∫ z : BWStrip n h, bwTrapezoidLeftProfile θ α ρ (bwStripDiagonal z 0) *
    bwStripWeight (ρ+2*θ) z * bwTrapezoidRightProfile θ ρ u (bwStripDiagonal z (Fin.last h))

/-- The exact original finite trapezoid Laplace transform after integrating
all the coordinates beyond the common full-width strip. -/
theorem wallTailTrapezoidLaplace_eq_strip {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) (ρ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    let n := (T-m).toNat
    let h := (2*m).toNat
    ((∫ w, exp (-(u*wallTailTrapezoidObservable T m w))
      ∂wallTailTrapezoidLaw T m θ (θ+α)):ℂ) =
      bwGammaNormalization (T+m).toNat n θ α * bwTrapezoidProfileNormalization n θ α *
        ∫ z : BWStrip n h, bwTrapezoidLeftProfile θ α ρ (bwStripDiagonal z 0) *
          bwStripWeight (ρ+2*θ) z * bwTrapezoidRightProfile θ ρ u (bwStripDiagonal z (Fin.last h)) := by
  lift T to ℕ using (by omega : 0 ≤ T)
  lift m to ℕ using hm
  rw [integral_complex_ofReal,wallTailTrapezoidLaplace_eq_grsk_integral (Int.natCast_nonneg m) hT hθ hα u]
  have hWidth : ((T:ℤ)-(m:ℤ)).toNat = T-m := by omega
  have hLength : (2*(m:ℤ)).toNat = 2*m := by omega
  have hNorm : ((T:ℤ)+(m:ℤ)).toNat = T+m := by omega
  change _ = bwGammaNormalization ((T:ℤ)+(m:ℤ)).toNat ((T:ℤ)-(m:ℤ)).toNat θ α *
    bwTrapezoidProfileNormalization ((T:ℤ)-(m:ℤ)).toNat θ α *
    bwTrapezoidStripIntegral ((T:ℤ)-(m:ℤ)).toNat (2*(m:ℤ)).toNat θ α ρ u
  rw [hWidth,hLength,hNorm]
  simpa only [integral_complex_ofReal,bwTrapezoidStripIntegral] using
    (integral_bwTrapezoidDensity_eq_strip (T := T) (m := m) (by exact_mod_cast hT) hθ hα ρ hu)

end HalfSpaceKPZ.Polymer
