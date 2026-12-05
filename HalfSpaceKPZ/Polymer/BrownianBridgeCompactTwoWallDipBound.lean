module

public import HalfSpaceKPZ.Polymer.BrownianBridgeTwoWallDipBound
public import HalfSpaceKPZ.Probability.BrownianSoftTwoWallDisintegration

/-! # Dip bounds for the actual compact scalar soft kernel -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Uniform bound for the actual compact two-wall redraw at any point.
Both endpoints are at least `b` and the upper wall is at least `b+w+1`. -/
theorem eventually_brownianSoftCompactTwoWallKernel_anyDip_le {σ κ b w r : ℝ}
    (hσ : 0 < σ) (hκ : 0 ≤ κ) (hw : 0 < w) (hr : 0 < r) {Tmax : ℝ≥0} (hTmax : 0 < Tmax) :
    ∀ᶠ c : ℝ≥0 in atTop, ∀ {T : ℝ≥0} (hT : 0 < T), T ≤ Tmax →
      ∀ p : BrownianSoftCompactTwoWallData T, b ≤ p.1.1 → b ≤ p.1.2 →
      (∀ s : Iic T, b+w+1 ≤ p.2.1 s) →
      brownianSoftCompactTwoWallKernel σ hT (scaledPrefactorExponentialBridgeHamiltonian κ c) p
        {f | ∃ s : Iic T, f s < b-r} ≤ ENNReal.ofReal
          (exp (-2*r^2/(σ^2*(Tmax:ℝ)))/(exp (-1)*(1-exp (-2*w^2/(σ^2*(Tmax:ℝ)))))) := by
  filter_upwards [eventually_integral_scalarSoftTwoWall_dip_le (b := b) hσ hκ hw hr hTmax] with c hc
  intro T hT hTT p hA hB hU
  let H := scaledPrefactorExponentialBridgeHamiltonian κ c
  let u := scalarBridgeWindowExtend T p.2.1
  let l := scalarBridgeWindowExtend T p.2.2
  let P : BrownianSoftTwoWallData := (p.1,u,l)
  let F := scaledBrownianBridgePath σ T p.1.1 p.1.2
  let ν := scaledBrownianBridgeReferenceMeasure σ T p.1.1 p.1.2
  let W (z : C(ℝ≥0,ℝ)) := brownianSoftTwoWallWeight T H P z
  let S : Set C(Iic T,ℝ) := {f | ∃ s : Iic T, f s < b-r}
  let R := scalarBridgeWindowRestrict T
  let B := R ⁻¹' S
  let D := brownianBridgeDip σ T p.1.1 p.1.2 (b-r)
  let Z := ∫⁻ z, W z ∂ν
  let Q := exp (-2*r^2/(σ^2*(Tmax:ℝ)))/(exp (-1)*(1-exp (-2*w^2/(σ^2*(Tmax:ℝ)))))
  let g (z : C(ℝ≥0,ℝ)) := bridgeSoftWeight T H (F z) u * bridgeSoftWeight T H l (F z)
  have hH (x : ℝ) : 0 ≤ H x := scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _
  have mF : Measurable F := measurable_scaledBrownianBridgePath ..
  have mR : Measurable R := measurable_scalarBridgeWindowRestrict _
  have mS : MeasurableSet S := by
    rw [show S = ⋃ s : Iic T, {f : C(Iic T,ℝ) | f s < b-r} by ext f; simp [S]]
    exact (isOpen_iUnion fun s : Iic T ↦ isOpen_lt (continuous_eval_const s) continuous_const).measurableSet
  have mB : MeasurableSet B := mR mS
  have mW : Measurable W := (measurable_brownianSoftTwoWallWeight _ _).comp measurable_prodMk_left
  have hg (z : C(ℝ≥0,ℝ)) : 0 ≤ g z := mul_nonneg
    (bridgeSoftWeight_mem_Icc T H hH _ _).1 (bridgeSoftWeight_mem_Icc T H hH _ _).1
  have ig : Integrable g brownianPathLaw := by
    have i₀ := integrable_bridgeSoftWeight_on_brownianPathLaw T H hH mF (measurable_const (a := u))
    have i₁ := integrable_bridgeSoftWeight_on_brownianPathLaw T H hH (measurable_const (a := l)) mF
    apply Integrable.of_bound (i₀.aestronglyMeasurable.mul i₁.aestronglyMeasurable) 1
    exact ae_of_all _ fun z ↦ by
      change ‖g z‖ ≤ 1
      rw [Real.norm_of_nonneg (hg z)]
      exact (mul_le_of_le_one_right (bridgeSoftWeight_mem_Icc T H hH _ _).1
        (bridgeSoftWeight_mem_Icc T H hH _ _).2).trans (bridgeSoftWeight_mem_Icc T H hH _ _).2
  have hW (z : C(ℝ≥0,ℝ)) : W (F z) = ENNReal.ofReal (g z) := by
    unfold W brownianSoftTwoWallWeight brownianSoftBridgeInteraction
    exact (ENNReal.ofReal_mul (bridgeSoftWeight_mem_Icc T H hH _ _).1).symm
  have hCu (t : ℝ≥0) : b+w+1 ≤ u t := hU ⟨min t T,min_le_right _ _⟩
  have hBound : (∫ z in D, g z ∂brownianPathLaw) ≤ Q*(∫ z, g z ∂brownianPathLaw) :=
    hc hT hTT _ _ hA hB u l hCu
  have hZ : Z = ENNReal.ofReal (∫ z, g z ∂brownianPathLaw) := by
    unfold Z
    change (∫⁻ z, W z ∂brownianPathLaw.map F) = _
    rw [lintegral_map mW mF]
    simp_rw [hW]
    exact (ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ hg)).symm
  have hQ : 0 ≤ Q := by
    unfold Q
    apply div_nonneg (exp_nonneg _)
    exact mul_nonneg (exp_nonneg _) (sub_nonneg.mpr (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)))))
  have hCut : (∫⁻ z in B, W z ∂ν) ≤ ENNReal.ofReal Q * Z := by
    change (∫⁻ z in B, W z ∂brownianPathLaw.map F) ≤ _
    rw [Measure.restrict_map mF mB,lintegral_map mW mF]
    simp_rw [hW]
    have hSub : F ⁻¹' B ⊆ D := by
      rintro z ⟨s,hs⟩
      exact ⟨s.val,s.property,hs⟩
    refine (lintegral_mono_set hSub).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ig.integrableOn (ae_of_all _ hg),hZ,← ENNReal.ofReal_mul hQ]
    exact ENNReal.ofReal_le_ofReal hBound
  change brownianSoftCompactTwoWallKernel σ hT H p S ≤ _
  rw [brownianSoftCompactTwoWallKernel_apply]
  change ((brownianSoftTwoWallKernel σ hT H P).map R) S ≤ _
  rw [Measure.map_apply mR mS,brownianSoftTwoWallKernel_apply,withDensity_apply _ mB,
    lintegral_const_mul _ mW]
  change Z⁻¹*(∫⁻ z in B, W z ∂ν) ≤ ENNReal.ofReal Q
  refine (mul_le_mul' le_rfl hCut).trans ?_
  rw [← mul_assoc,mul_comm Z⁻¹, mul_assoc]
  exact mul_le_of_le_one_right' (by simp [mul_comm])

end HalfSpaceKPZ.Polymer
