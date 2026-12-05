module

public import HalfSpaceKPZ.Polymer.HermiteEnsembleGap
public import HalfSpaceKPZ.Polymer.FredholmFiniteMatrixTilt
public import HalfSpaceKPZ.Polymer.AiryOrderedCountLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Signed exponential tilts of a one-time Hermite count -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The covariance of the Hermite modes restricted to an upper ray. -/
@[expose] def hermiteUpperRayCovariance (n : ℕ) (b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  finiteFeatureCovariance (volume.restrict (Ioi b)) (fun i : Fin n ↦ gaussianHermiteFunction i.val)

theorem hermiteUpperRayCovariance_trace (n : ℕ) (b : ℝ) :
    (hermiteUpperRayCovariance n b).trace =
      ∫ y in Ioi b, ∑ i : Fin n, (gaussianHermiteFunction i.val y)^2 := by
  unfold hermiteUpperRayCovariance finiteFeatureCovariance
  rw [integral_finsetSum _ (fun i _ ↦ by simpa only [pow_two] using
    (integrable_gaussianHermiteFunction_mul i.val i.val).restrict (s := Ioi b))]
  simp only [Matrix.trace,Matrix.diag,Matrix.of_apply,pow_two]

/-- The exact one-time Hermite count generating function, valid on both
sides of the unit retention parameter. -/
theorem noncollidingOUStationaryLaw_upperRay_pgf (n : ℕ) (b z : ℝ) :
    (∫ x : Fin n → ℝ, z^(configurationAboveCount x b) ∂noncollidingOUStationaryLaw n) =
      (1+(z-1) • hermiteUpperRayCovariance n b).det := by
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ ↦ volume)
  let w (x : ℝ) := if x ∈ Ioi b then z else 1
  let f (i : Fin n) := gaussianHermiteFunction i.val
  let g (i : Fin n) (x : ℝ) := w x*f i x
  have hW (x : ℝ) : w x = 1+(Ioi b).indicator (fun _ : ℝ ↦ z-1) x := by
    by_cases hx : x ∈ Ioi b
    · dsimp only [w]
      rw [ite_eq_left hx,indicator_of_mem hx]; ring
    · dsimp only [w]
      rw [ite_eq_right hx,indicator_of_notMem hx,add_zero]
  have hP (x : Fin n → ℝ) : (∏ j, w (x j)) = z^configurationAboveCount x b := by
    simp only [w,configurationAboveCount,Set.mem_Ioi,← prod_filter,prod_const]
  have hG (x : Fin n → ℝ) :
      (Matrix.of fun i j ↦ g i (x j)).det = (∏ j, w (x j))*hermiteDet x := by
    unfold g f hermiteDet
    exact Matrix.det_mul_row (fun j ↦ w (x j)) _
  have hi (i j : Fin n) : Integrable (fun x ↦ g i x*f j x) := by
    let H (x : ℝ) := f i x*f j x
    have hH : Integrable H := integrable_gaussianHermiteFunction_mul _ _
    have hHw : Integrable ((Ioi b).indicator (fun x ↦ (z-1)*H x)) :=
      (hH.const_mul _).indicator measurableSet_Ioi
    have hEq : (fun x ↦ g i x*f j x) = fun x ↦ H x+(Ioi b).indicator (fun y ↦ (z-1)*H y) x := by
      funext x
      unfold g H
      rw [hW]
      by_cases hx : x ∈ Ioi b
      · rw [indicator_of_mem hx,indicator_of_mem hx]
        ring
      · rw [indicator_of_notMem hx,indicator_of_notMem hx]
        ring
    rw [hEq]
    exact hH.add hHw
  have hCov : (Matrix.of fun i j : Fin n ↦ ∫ x : ℝ, f i x*g j x) =
      1+(z-1) • hermiteUpperRayCovariance n b := by
    ext i j
    let H (x : ℝ) := f i x*f j x
    have hH : Integrable H := integrable_gaussianHermiteFunction_mul _ _
    have hEq (x : ℝ) : f i x*g j x = H x+(Ioi b).indicator (fun y ↦ (z-1)*H y) x := by
      unfold g H
      rw [hW]
      by_cases hx : x ∈ Ioi b
      · rw [indicator_of_mem hx,indicator_of_mem hx]
        ring
      · rw [indicator_of_notMem hx,indicator_of_notMem hx]
        ring
    simp only [Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      hermiteUpperRayCovariance,finiteFeatureCovariance]
    simp_rw [hEq]
    rw [integral_add hH ((hH.const_mul _).indicator measurableSet_Ioi),integral_indicator measurableSet_Ioi,
      integral_const_mul]
    have he : (∫ x : ℝ, H x) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) (finiteFeatureCovariance_hermite_volume n)
      exact h
    rw [he]
  have hInt := integral_det_mul_det_pi (volume : Measure ℝ) g f hi
  simp only [hG,hP,Fintype.card_fin,hCov] at hInt
  change (∫ x : Fin n → ℝ, (z^configurationAboveCount x b*hermiteDet x)*hermiteDet x ∂μ) =
    (n.factorial:ℝ)*(1+(z-1) • hermiteUpperRayCovariance n b).det at hInt
  have hDensity : noncollidingOUStationaryLaw n =
      μ.withDensity (fun x ↦ ENNReal.ofReal (hermiteDet x^2/(n.factorial:ℝ))) := by
    unfold noncollidingOUStationaryLaw
    simp_rw [noncollidingOUStationaryWeight_div_integral_eq_hermiteDet_sq]
    rfl
  have mD : Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (hermiteDet x^2/(n.factorial:ℝ))) :=
    ((continuous_hermiteDet.measurable.pow_const 2).div_const _).ennreal_ofReal
  rw [hDensity,integral_withDensity_eq_integral_toReal_smul mD (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hNorm : (n.factorial:ℝ) ≠ 0 := by positivity
  have hr (x : Fin n → ℝ) : (0:ℝ) ≤ hermiteDet x^2/(n.factorial:ℝ) :=
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  simp_rw [ENNReal.toReal_ofReal (hr _),smul_eq_mul]
  have e (x : Fin n → ℝ) :
      (hermiteDet x^2/(n.factorial:ℝ))*z^configurationAboveCount x b =
      ((z^configurationAboveCount x b*hermiteDet x)*hermiteDet x)/(n.factorial:ℝ) := by ring
  simp_rw [e]
  rw [integral_div,hInt,mul_comm,mul_div_cancel_right₀ _ hNorm]

/-- Both exponential moment estimates use the same trace of the
restricted Hermite covariance. -/
theorem noncollidingOUStationaryLaw_upperRay_pgf_le (n : ℕ) (b z : ℝ) (hz : 0 ≤ z) :
    (∫ x : Fin n → ℝ, z^(configurationAboveCount x b) ∂noncollidingOUStationaryLaw n) ≤
      Real.exp ((z-1)*(hermiteUpperRayCovariance n b).trace) := by
  let A := hermiteUpperRayCovariance n b
  let f (i : Fin n) := gaussianHermiteFunction i.val
  have hI (i j : Fin n) : Integrable (fun x ↦ f i x*f j x) := integrable_gaussianHermiteFunction_mul _ _
  have hSub := finiteFeatureCovariance_posSemidef_sub
    (μ := volume.restrict (Ioi b)) (ν := volume) Measure.restrict_le_self f hI
  rw [show finiteFeatureCovariance volume f = 1 from finiteFeatureCovariance_hermite_volume n] at hSub
  have hA := finiteFeatureCovariance_posSemidef_sub
    (μ := (0 : Measure ℝ)) (ν := volume.restrict (Ioi b)) (Measure.zero_le _) f
    (fun i j ↦ (hI i j).restrict)
  have hZ : finiteFeatureCovariance (0 : Measure ℝ) f = 0 := by ext i j; simp [finiteFeatureCovariance]
  rw [hZ,sub_zero] at hA
  rw [noncollidingOUStationaryLaw_upperRay_pgf]
  exact det_one_add_smul_le_exp_trace_of_positiveContraction hA hSub (by linarith)

end HalfSpaceKPZ.Polymer
