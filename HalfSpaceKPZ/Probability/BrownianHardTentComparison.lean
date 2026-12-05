module

public import HalfSpaceKPZ.Probability.BrownianHardMidpointTilt
public import HalfSpaceKPZ.Probability.BrownianHardLowerWallMonotonicity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Localized upper comparisons for common hard-bridge tent shifts -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology BigOperators

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private theorem brownianBlockMidpointMean_ge_of_all_above (m : ℕ) {T : ℝ≥0} (hT : 0 < T)
    (q : Fin (m+1) → C(Iic T,ℝ)) {b : ℝ} (hq : q ∈ brownianBlockAllMidpointAbove m hT b) :
    b ≤ brownianBlockMidpointMean m hT q := by
  unfold brownianBlockMidpointMean gaussianVectorMean
  refine (le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)).2 ?_
  calc
    _ = ∑ _ : Fin (m+1), b := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hq i

private theorem ae_brownianHardNearestLowerCompactKernel_mean_above (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (p : BrownianCompactOneLowerParameters m T)
    (hx : StrictAnti p.1.1) (hy : StrictAnti p.1.2)
    (h₀ : p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m))
    (h₁ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m)) :
    ∀ᵐ q ∂brownianHardNearestLowerCompactKernel m σ hT p,
      p.2 ⟨T/2,(div_lt_self hT (by norm_num)).le⟩ ≤ brownianBlockMidpointMean m hT q := by
  let K := brownianHardNearestLowerCompactKernel m σ hT p
  let t : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  let S := brownianBlockAllMidpointAbove m hT (p.2 t)
  have mS : MeasurableSet S := by
    rw [show S = ⋂ i : Fin (m+1), {q : Fin (m+1) → C(Iic T,ℝ) | p.2 t ≤ q i t} by
      ext q
      simp [S,t,brownianBlockAllMidpointAbove]]
    exact MeasurableSet.iInter fun i : Fin (m+1) ↦ measurableSet_le measurable_const
      ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))
  have hOne : K S = 1 := brownianHardNearestLowerCompactKernel_midpointAbove_wall_eq_one m hσ hT p hx hy h₀ h₁
  have hAe : ∀ᵐ q ∂K, q ∈ S := by
    rw [ae_iff]
    change K Sᶜ = 0
    rw [measure_compl mS (measure_ne_top _ _),hOne,measure_univ,tsub_self]
  exact hAe.mono fun q hq ↦ brownianBlockMidpointMean_ge_of_all_above m hT q hq

private theorem integral_inv_smul_map_withDensity_le_of_covariance
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (R : X → Y) (mR : Measurable R) (f : Y → ℝ) (mf : Measurable f)
    (w : X → ℝ) (mw : Measurable w) (hw : ∀ x, 0 < w x) (hw₁ : ∀ x, w x ≤ 1)
    {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc₁ : c ≠ ∞)
    (hCov : (∫ x,w x*f (R x) ∂μ) ≤ (∫ x,w x ∂μ)*(∫ x,f (R x) ∂μ)) :
    let Q := μ.withDensity (fun x ↦ c*ENNReal.ofReal (w x))
    (∫ y,f y ∂(Q univ)⁻¹ • Q.map R) ≤ ∫ x,f (R x) ∂μ := by
  intro Q
  let η := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have mW : Measurable (fun x ↦ ENNReal.ofReal (w x)) := mw.ennreal_ofReal
  have hQ : Q = c • η := withDensity_smul c mW
  have iw : Integrable w μ := (integrable_const (1:ℝ)).mono' mw.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hw x).le]; exact hw₁ x)
  have hInt : 0 < ∫ x,w x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x ↦ (hw x).le) iw).2
    have hSupport : Function.support w = univ := eq_univ_of_forall fun x ↦ (hw x).ne'
    rw [hSupport,measure_univ]
    exact zero_lt_one
  have hη : (η univ).toReal = ∫ x,w x ∂μ := by
    have h := integral_withDensity_eq_integral_toReal_smul (μ := μ) mW
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun _ ↦ (1:ℝ))
    simpa only [η,integral_const,smul_eq_mul,mul_one,measureReal_def,
      ENNReal.toReal_ofReal (le_of_lt (hw _))] using h
  have hNorm : (Q univ)⁻¹ • Q.map R = (η univ)⁻¹ • η.map R := by
    rw [hQ,smul_apply,smul_eq_mul,Measure.map_smul _ mR.aemeasurable,smul_smul,
      ENNReal.mul_inv (Or.inl hc₀) (Or.inl hc₁)]
    congr 1
    rw [mul_right_comm,ENNReal.inv_mul_cancel hc₀ hc₁,one_mul]
  rw [hNorm,integral_smul_measure,integral_map mR.aemeasurable mf.aestronglyMeasurable,
    ENNReal.toReal_inv,smul_eq_mul,hη,
    integral_withDensity_eq_integral_toReal_smul mW (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (le_of_lt (hw _)),smul_eq_mul,inv_mul_eq_div]
  exact (div_le_iff₀ hInt).2 (hCov.trans_eq (mul_comm _ _))

/-- Raising the lower wall by a nonnegative tent changes increasing
finite-query tests by at most the common deterministic tent displacement.
The comparison is independent of the redraw acceptance probability. -/
theorem integral_brownianHardNearestLowerCompactKernel_tentWall_le_shift (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (h : ℝ) (hh : 0 ≤ h)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1))
    (hx : StrictAnti p.1) (hy : StrictAnti p.2) (wall : C(Iic T,ℝ))
    (h₀ : wall ⟨0,mem_Iic.mpr zero_le⟩ < p.1 (Fin.last m))
    (h₁ : wall ⟨T,le_rfl⟩ < p.2 (Fin.last m))
    {J : Type*} [Fintype J] (rank : J → Fin (m+1)) (time : J → Iic T)
    (φ : (J → ℝ) → ℝ) (cφ : Continuous φ) (hφ : Monotone φ) (bφ : ∀ x, φ x ∈ Icc 0 1) :
    let tent := (brownianBridgeMidpointTent T).restrict (Iic T)
    let H (z : Fin (m+1) → C(Iic T,ℝ)) := φ (fun i ↦ z (rank i) (time i))
    (∫ z,H z ∂brownianHardNearestLowerCompactKernel m σ hT (p,wall+h • tent)) ≤
      ∫ z,H (brownianCompactTentShift m T h z) ∂brownianHardNearestLowerCompactKernel m σ hT (p,wall) := by
  intro tent H
  let Q := Fin (m+1) → C(Iic T,ℝ)
  let K := brownianHardNearestLowerCompactKernel m σ hT (p,wall)
  let S := brownianCompactTentShift m T h
  let δ := h/σ
  let v : ℝ≥0 := (T/4)/((m:ℝ≥0)+1)
  let c := δ/(σ*(v:ℝ))
  let b := wall ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  let a := (gaussianVectorMean m p.1+gaussianVectorMean m p.2)/2
  let e := exp (-δ*((b-a)/σ)/(v:ℝ)-δ^2/(2*(v:ℝ)))
  let M := brownianBlockMidpointMean m hT
  let w (z : Q) := exp (-c*(max (M z) b-b))
  let W := K.withDensity (brownianCompactMidpointShiftDensity m σ δ hT p)
  have mS : Measurable S := measurable_brownianCompactTentShift m T h
  have mH : Measurable H := cφ.measurable.comp (Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (time i)).comp (measurable_pi_apply (rank i)))
  have hv : 0 < (v:ℝ) := by unfold v; exact_mod_cast (show 0 < (T/4)/((m:ℝ≥0)+1) by positivity)
  have hC : 0 ≤ c := div_nonneg (div_nonneg hh hσ.le) (mul_nonneg hσ.le hv.le)
  have hσδ : σ*δ = h := by unfold δ; field_simp
  have mw : Measurable w :=
    (((measurable_brownianBlockMidpointMean m hT).max measurable_const).sub_const _ |>.const_mul (-c)).exp
  have hWb (z : Q) : w z ≤ 1 := by
    apply exp_le_one_iff.2
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC)
    exact sub_nonneg.mpr (le_max_right _ _)
  have hW : W = K.withDensity (fun z ↦ ENNReal.ofReal e * ENNReal.ofReal (w z)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_brownianHardNearestLowerCompactKernel_mean_above m hσ hT (p,wall) hx hy h₀ h₁] with z hz
    change b ≤ M z at hz
    unfold w e brownianCompactMidpointShiftDensity
    change ENNReal.ofReal (exp (-(δ*((M z-a)/σ))/(v:ℝ)-δ^2/(2*(v:ℝ)))) =
      ENNReal.ofReal (exp (-δ*((b-a)/σ)/(v:ℝ)-δ^2/(2*(v:ℝ)))) *
        ENNReal.ofReal (exp (-c*(max (M z) b-b)))
    rw [max_eq_left hz,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    congr 2
    unfold c
    field_simp [hσ.ne',hv.ne']
    ring
  let k : Sum J (Fin (m+1)) → Fin (m+1) := Sum.elim rank id
  let t : Sum J (Fin (m+1)) → Iic T :=
    Sum.elim time (fun _ ↦ ⟨T/2,(div_lt_self hT (by norm_num)).le⟩)
  let E (z : Q) (i : Sum J (Fin (m+1))) := z (k i) (t i)
  let f₀ (z : Sum J (Fin (m+1)) → ℝ) := φ (fun i ↦ z (Sum.inl i)+h*tent (time i))
  let g₀ (z : Sum J (Fin (m+1)) → ℝ) :=
    1-exp (-c*(max (gaussianVectorMean m (fun i ↦ z (Sum.inr i))) b-b))
  have cf₀ : Continuous f₀ := cφ.comp (continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).add_const _)
  have cMean : Continuous (fun z : Sum J (Fin (m+1)) → ℝ ↦ gaussianVectorMean m (fun i ↦ z (Sum.inr i))) :=
    (continuous_gaussianVectorMean m).comp (continuous_pi fun i ↦ continuous_apply (Sum.inr i))
  have cg₀ : Continuous g₀ := continuous_const.sub
    (continuous_exp.comp (continuous_const.mul ((cMean.max continuous_const).sub continuous_const)))
  have hf₀ : Monotone f₀ := hφ.comp fun _ _ hUV i ↦ add_le_add_left (hUV (Sum.inl i)) _
  have hMean : Monotone (gaussianVectorMean m) := by
    intro u v huv
    unfold gaussianVectorMean
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ huv i) (by positivity)
  have hg₀ : Monotone g₀ := by
    intro u v huv
    apply sub_le_sub_left _ 1
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hC)
    exact sub_le_sub_right (max_le_max_right _ (hMean (fun i ↦ huv (Sum.inr i)))) _
  have bg₀ (z : Sum J (Fin (m+1)) → ℝ) : g₀ z ∈ Icc 0 1 := by
    constructor
    · apply sub_nonneg.mpr
      apply exp_le_one_iff.2
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (sub_nonneg.mpr (le_max_right _ _))
    · exact sub_le_self _ (exp_pos _).le
  have hF := integral_fkg_brownianHardNearestLowerCompactKernel_finiteTests m hσ hT p hx hy wall h₀ h₁
    k t f₀ g₀ cf₀ cg₀ hf₀ hg₀ (fun _ ↦ bφ _) bg₀
  let f (z : Q) := H (S z)
  have hf : ∀ z, f z ∈ Icc 0 1 := fun _ ↦ bφ _
  have mf : Measurable f := mH.comp mS
  have iF : Integrable f K := (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf x).1]; exact (hf x).2)
  have iW : Integrable w K := (integrable_const (1:ℝ)).mono' mw.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hWb x)
  have iFW : Integrable (fun z ↦ f z*w z) K := iF.mono'
    (mf.mul mw).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      change ‖f x*w x‖ ≤ f x
      rw [Real.norm_of_nonneg (mul_nonneg (hf x).1 (exp_pos _).le)]
      exact mul_le_of_le_one_right (hf x).1 (hWb x))
  change (∫ z,f z ∂K)*(∫ z,1-w z ∂K) ≤ ∫ z,f z*(1-w z) ∂K at hF
  rw [integral_sub (integrable_const _) iW] at hF
  have hDist (z : Q) : f z*(1-w z) = f z-f z*w z := by ring
  simp_rw [hDist] at hF
  rw [integral_sub iF iFW] at hF
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at hF
  have hCov : (∫ z,w z*H (S z) ∂K) ≤ (∫ z,w z ∂K)*(∫ z,H (S z) ∂K) := by
    change (∫ z,w z*f z ∂K) ≤ (∫ z,w z ∂K)*(∫ z,f z ∂K)
    simp_rw [mul_comm (w _) (f _)]
    nlinarith only [hF]
  have hTilt := brownianHardNearestLowerCompactKernel_eq_tentShift_withDensity m hσ δ hT
    (p,wall) hx hy h₀ h₁
  change brownianHardNearestLowerCompactKernel m σ hT (p,wall+(σ*δ) • tent) =
    (W univ)⁻¹ • W.map (brownianCompactTentShift m T (σ*δ)) at hTilt
  rw [hσδ] at hTilt
  rw [hTilt,hW]
  exact integral_inv_smul_map_withDensity_le_of_covariance K S mS H mH w mw
    (fun _ ↦ exp_pos _) hWb (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top hCov

end HalfSpaceKPZ
