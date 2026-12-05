module

public import HalfSpaceKPZ.Probability.BrownianSoftBlockMidpointReference
public import HalfSpaceKPZ.Probability.BrownianSoftMidpointFiber
import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation

/-! # A low wall exposes the common Gaussian midpoint of a finite Gibbs block -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology BigOperators

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- The empirical mean respects uniform coordinate bounds. -/
theorem abs_gaussianVectorMean_le (m : ℕ) {M : ℝ} (x : Fin (m+1) → ℝ)
    (h : ∀ i, |x i| ≤ M) : |gaussianVectorMean m x| ≤ M := by
  have hN : 0 < (m:ℝ)+1 := by positivity
  unfold gaussianVectorMean
  rw [abs_div,abs_of_pos hN]
  apply (div_le_iff₀ hN).2
  calc
    _ ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (m+1), M := Finset.sum_le_sum fun i _ ↦ h i
    _ = _ := by simp [mul_comm]

private theorem brownianBridgeMidpointTent_le_one (T t : ℝ≥0) :
    brownianBridgeMidpointTent T t ≤ 1 := by
  change 2*min (((min t T:ℝ≥0):ℝ)/(T:ℝ)) (1-((min t T:ℝ≥0):ℝ)/(T:ℝ)) ≤ 1
  set x := ((min t T:ℝ≥0):ℝ)/(T:ℝ)
  linarith only [min_le_left x (1-x),min_le_right x (1-x)]

set_option maxHeartbeats 1000000 in
/-- A sufficiently low lower wall leaves a favorable interval of the
common Gaussian midpoint, uniformly in the internal interactions and in
the ordering of the pinned data. -/
theorem brownianSoftNearestLowerCompactKernel_commonMidpointRise_le_of_lowWall
    (m : ℕ) {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    {M b R : ℝ} (_hM : 0 ≤ M) (hb : 0 < b) {A : ℝ≥0∞} (hA₀ : 0 < A) (hAF : A ≠ ∞)
    (hLow : ∀ u l : C(ℝ≥0,ℝ), (∀ t ≤ T, l t+1 ≤ u t) → A ≤ brownianSoftBridgeInteraction T H u l)
    (p : BrownianCompactOneLowerParameters m T)
    (hPin : |(gaussianVectorMean m p.1.1+gaussianVectorMean m p.1.2)/2| ≤ M)
    (hWall : ∀ s, p.2 s ≤ -(3*M+σ*b+1))
    {S : Set (Fin (m+1) → C(Iic T,ℝ))} (mS : MeasurableSet S)
    (hCap : ∀ q ∈ S, ∀ i s, |q i s| ≤ M)
    (hRise : ∀ q ∈ S, (gaussianVectorMean m p.1.1+gaussianVectorMean m p.1.2)/2+σ*R ≤
      gaussianVectorMean m (fun i ↦ q i ⟨T/2,(div_lt_self hT (by norm_num)).le⟩)) :
    let γ := gaussianReal 0 ((T/4)/((m:ℝ≥0)+1))
    brownianSoftNearestLowerCompactKernel m σ hT H p S ≤ (A*γ (Icc (-b) b))⁻¹*γ (Ici R) := by
  intro γ
  let v : ℝ≥0 := (T/4)/((m:ℝ≥0)+1)
  let ρ := brownianBlockMidpointResidualMeasure m σ T p
  let W := brownianBlockCommonMidpointWeight m σ T H p
  let F := brownianBridgeWindowRestrict (ι := Fin (m+1)) T ∘ brownianBlockMidpointPaths m σ T
  let J := Icc (-b) b
  let g := brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0
  let t₀ : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  have mF : Measurable F := (measurable_brownianBridgeWindowRestrict T).comp (measurable_brownianBlockMidpointPaths m σ T)
  have mW : Measurable W := measurable_brownianBlockCommonMidpointWeight m σ T H p
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_brownianBlockMidpointResidualMeasure m σ T p
  have hV : 0 < v := by unfold v; positivity
  have hWeight (r : BrownianBlockMidpointResidual m) (x y : ℝ) :
      brownianSoftBridgeChainWeight T H (brownianBlockMidpointPaths m σ T (r,x)) =
        brownianSoftBridgeChainWeight T H (brownianBlockMidpointPaths m σ T (r,y)) := by
    have h := commonMidpointChainWeight_shift m σ T H r x (y-x)
    rw [show x+(y-x) = y by ring] at h
    exact h.symm
  have hBin : ∀ᵐ r ∂ρ, γ (Prod.mk r ⁻¹' (F ⁻¹' S)) ≤ γ (Ici R) ∧
      ∀ x, (r,x) ∈ F ⁻¹' S → ∀ y ∈ J, A*W (r,x) ≤ W (r,y) := by
    filter_upwards [ae_brownianBlockMidpointPaths_midpointMean m σ hσ.ne' hT p] with r hr
    constructor
    · apply measure_mono
      intro x hx
      change F (r,x) ∈ S at hx
      have h := hRise (F (r,x)) hx
      change (gaussianVectorMean m p.1.1+gaussianVectorMean m p.1.2)/2+σ*R ≤
        gaussianVectorMean m (fun i ↦ brownianBlockMidpointPaths m σ T (r,x) i (T/2)) at h
      rw [hr x] at h
      exact (mul_le_mul_iff_right₀ hσ).mp (le_of_add_le_add_left h)
    · intro x hx y hy
      change F (r,x) ∈ S at hx
      have hM (i : Fin (m+1)) (s : Iic T) : |F (r,x) i s| ≤ M := hCap _ hx i s
      have hM' := abs_gaussianVectorMean_le m (fun i ↦ F (r,x) i t₀) (fun i ↦ hM i t₀)
      change |gaussianVectorMean m (fun i ↦ brownianBlockMidpointPaths m σ T (r,x) i (T/2))| ≤ M at hM'
      rw [hr x] at hM'
      have hX : |σ*x| ≤ 2*M := by
        have h := abs_sub_le ((gaussianVectorMean m p.1.1+gaussianVectorMean m p.1.2)/2+σ*x)
          (0:ℝ) ((gaussianVectorMean m p.1.1+gaussianVectorMean m p.1.2)/2)
        rw [sub_zero,zero_sub,abs_neg,add_sub_cancel_left] at h
        linarith only [h,hM',hPin]
      have hY : |σ*y| ≤ σ*b := by
        rw [abs_mul,abs_of_pos hσ]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr hy) hσ.le
      have hGap (t : ℝ≥0) (ht : t ≤ T) : g t+1 ≤ brownianBlockMidpointPaths m σ T (r,y) (Fin.last m) t := by
        have hS := (abs_le.mp (hM (Fin.last m) ⟨t,ht⟩)).1
        change -M ≤ brownianBlockMidpointPaths m σ T (r,x) (Fin.last m) t at hS
        have hG : g t = p.2 ⟨t,ht⟩ := by
          change p.2 ⟨min t T,min_le_right _ _⟩ = _
          simp only [min_eq_left ht]
        have hT₀ := brownianBridgeMidpointTent_nonneg hT t
        have hT₁ := brownianBridgeMidpointTent_le_one T t
        have hDelta : -(2*M+σ*b) ≤ σ*(y-x)*brownianBridgeMidpointTent T t := by
          have hAbs : |σ*(y-x)| ≤ 2*M+σ*b := by
            rw [mul_sub]
            exact (abs_sub _ _).trans (by linarith only [hX,hY])
          have hs : |σ*(y-x)*brownianBridgeMidpointTent T t| ≤ 2*M+σ*b := by
            rw [abs_mul,abs_of_nonneg hT₀]
            exact (mul_le_of_le_one_right (abs_nonneg _) hT₁).trans hAbs
          exact (abs_le.mp hs).1
        have hShift := congrArg (fun q : C(ℝ≥0,ℝ) ↦ q t)
          (blockMidpointPaths_shift_tent m σ T r x (y-x) (Fin.last m))
        rw [show x+(y-x) = y by ring] at hShift
        change brownianBlockMidpointPaths m σ T (r,y) (Fin.last m) t =
          brownianBlockMidpointPaths m σ T (r,x) (Fin.last m) t+σ*(y-x)*brownianBridgeMidpointTent T t at hShift
        rw [hShift,hG]
        linarith only [hWall ⟨t,ht⟩,hS,hDelta]
      have hGood := hLow _ g hGap
      have hBad := brownianSoftBridgeInteraction_le_one T H hH
        (brownianBlockMidpointPaths m σ T (r,x) (Fin.last m)) g
      change A*(brownianSoftBridgeChainWeight T H (brownianBlockMidpointPaths m σ T (r,x))*
          brownianSoftBridgeInteraction T H (brownianBlockMidpointPaths m σ T (r,x) (Fin.last m)) g) ≤
        brownianSoftBridgeChainWeight T H (brownianBlockMidpointPaths m σ T (r,y))*
          brownianSoftBridgeInteraction T H (brownianBlockMidpointPaths m σ T (r,y) (Fin.last m)) g
      rw [hWeight r x y,mul_left_comm]
      exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' hBad).trans hGood)
  have hMass := lintegral_indicator_weight_le_of_favorable_bin_smallSection ρ γ (mF mS)
    (measurableSet_Icc (a := -b) (b := b)) mW hBin
  let Z := ∫⁻ z, W z ∂ρ.prod γ
  have hJ : γ J ≠ 0 := by
    intro h
    have hVol := (gaussianReal_absolutelyContinuous' 0 hV.ne') h
    rw [Real.volume_Icc] at hVol
    exact (ENNReal.ofReal_pos.mpr (by linarith only [hb] : 0 < b-(-b))).ne' hVol
  have hP : A*γ J ≠ 0 := (ENNReal.mul_pos hA₀.ne' hJ).ne'
  have hPF : A*γ J ≠ ∞ := ENNReal.mul_ne_top hAF (measure_ne_top _ _)
  rw [brownianSoftNearestLowerCompactKernel_apply_commonMidpoint m σ hT H hH p mS]
  change Z⁻¹*(∫⁻ z in F ⁻¹' S, W z ∂ρ.prod γ) ≤ (A*γ J)⁻¹*γ (Ici R)
  calc
    _ = (A*γ J)⁻¹*((A*γ J)*(∫⁻ z in F ⁻¹' S, W z ∂ρ.prod γ)*Z⁻¹) := by
      rw [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hP hPF,one_mul,mul_comm]
    _ ≤ (A*γ J)⁻¹*(γ (Ici R)*(Z*Z⁻¹)) := by
      rw [← mul_assoc (γ (Ici R))]
      exact mul_le_mul' le_rfl (mul_le_mul' hMass le_rfl)
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_of_le_one_right' (by simp))

end HalfSpaceKPZ
