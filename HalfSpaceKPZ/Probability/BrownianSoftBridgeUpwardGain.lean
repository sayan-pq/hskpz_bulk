module

public import HalfSpaceKPZ.Probability.BrownianBridgeMidpoint
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation

/-! # A relative soft Gibbs weight estimate under an upward bridge shift -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

/-- Lifting a capped bridge gains weight exponentially in the time spent
by its lower wall above the cap, with no normalization in the estimate. -/
theorem bridgeSoftInteraction_upwardGain {T : ℝ≥0} {κ α ε : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    (c : ℝ≥0) (f g u : C(ℝ≥0,ℝ))
    (hU : ∀ s ≤ T, 0 ≤ u s) {S : Set ℝ} (mS : MeasurableSet S) (hS : S ⊆ Icc (0:ℝ) (T:ℝ))
    (hUS : ∀ s ∈ S, α ≤ u s.toNNReal) (hGap : ∀ s ∈ S, ε ≤ g s.toNNReal-f s.toNNReal) :
    ENNReal.ofReal (exp ((volume.real S)*(κ*((c:ℝ)^2*exp ((c:ℝ)*ε))*(1-exp (-(c:ℝ)*α))))) *
        brownianSoftBridgeInteraction T (scaledPrefactorExponentialBridgeHamiltonian κ c) f g ≤
      brownianSoftBridgeInteraction T (scaledPrefactorExponentialBridgeHamiltonian κ c) (f+u) g := by
  let H := scaledPrefactorExponentialBridgeHamiltonian κ c
  let F (t : ℝ) := H (g t.toNNReal-f t.toNNReal)
  let L (t : ℝ) := H (g t.toNNReal-(f+u) t.toNNReal)
  let S₀ := Icc (0:ℝ) (T:ℝ)
  let Q := κ*((c:ℝ)^2*exp ((c:ℝ)*ε))*(1-exp (-(c:ℝ)*α))
  have cF : Continuous F := by unfold F; fun_prop
  have cL : Continuous L := by unfold L; fun_prop
  have iF : IntegrableOn F S₀ := cF.integrableOn_Icc
  have iL : IntegrableOn L S₀ := cL.integrableOn_Icc
  have hDiff (t : ℝ) : F t-L t = F t*(1-exp (-(c:ℝ)*u t.toNNReal)) := by
    have hEq : (c:ℝ)*(g t.toNNReal-(f+u) t.toNNReal) =
      (c:ℝ)*(g t.toNNReal-f t.toNNReal)+(-(c:ℝ)*u t.toNNReal) := by rw [add_apply]; ring
    change κ*((c:ℝ)^2*exp ((c:ℝ)*(g t.toNNReal-f t.toNNReal)))-
      κ*((c:ℝ)^2*exp ((c:ℝ)*(g t.toNNReal-(f+u) t.toNNReal))) = _
    rw [hEq,exp_add]
    change _ = κ*((c:ℝ)^2*exp ((c:ℝ)*(g t.toNNReal-f t.toNNReal)))*(1-exp (-(c:ℝ)*u t.toNNReal))
    ring
  have hOne {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1-exp (-(c:ℝ)*x) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr c.property) hx))
  have hDNon : ∀ᵐ t ∂volume.restrict S₀, 0 ≤ F t-L t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := (T:ℝ)))] with t ht
    rw [hDiff]
    exact mul_nonneg (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _)
      (hOne (hU _ ((Real.toNNReal_le_iff_le_coe).2 ht.2)))
  have hQ (t : ℝ) (ht : t ∈ S) : Q ≤ F t-L t := by
    rw [hDiff]
    apply mul_le_mul _ _ (hOne hα) (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hGap t ht) c.property)) (sq_nonneg _)) hκ
    · exact sub_le_sub_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hUS t ht) (neg_nonpos.mpr c.property))) 1
  have hv : volume S ≠ ∞ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hS)
  have hInt : (volume.real S)*Q ≤ (∫ t in S₀, F t)-(∫ t in S₀, L t) := by
    rw [← integral_sub iF iL]
    calc
      _ = ∫ _ in S, Q := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ t in S, F t-L t := setIntegral_mono_on (integrableOn_const hv) ((iF.sub iL).mono_set hS) mS hQ
      _ ≤ ∫ t in S₀, F t-L t := by
        apply integral_mono_measure (Measure.restrict_mono hS le_rfl) hDNon (iF.sub iL)
  change ENNReal.ofReal (exp ((volume.real S)*Q))*ENNReal.ofReal (exp (-(∫ t in S₀,F t))) ≤
    ENNReal.ofReal (exp (-(∫ t in S₀,L t)))
  rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith only [hInt]))

/-- A relative gain on a fixed reference bin controls the normalized
mass of bad samples. The auxiliary residual law is unrestricted. -/
theorem lintegral_indicator_weight_le_of_favorable_bin {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure X) [IsFiniteMeasure ρ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {S : Set (X × Y)} (mS : MeasurableSet S) {J : Set Y} (mJ : MeasurableSet J)
    {W : X × Y → ℝ≥0∞} (mW : Measurable W) {B : ℝ≥0∞}
    (h : ∀ᵐ x ∂ρ, ∀ y, (x,y) ∈ S → ∀ z ∈ J, B*W (x,y) ≤ W (x,z)) :
    (B*ν J)*(∫⁻ z in S, W z ∂ρ.prod ν) ≤ ∫⁻ z, W z ∂ρ.prod ν := by
  have mI := mW.indicator mS
  have mF : Measurable (fun z ↦ (B*ν J)*S.indicator W z) := measurable_const.mul mI
  rw [← lintegral_indicator mS,← lintegral_const_mul _ mI,lintegral_prod _ mF.aemeasurable,
    lintegral_prod W mW.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  calc
    _ ≤ ∫⁻ _ : Y, (∫⁻ z, W (x,z) ∂ν) ∂ν := by
      apply lintegral_mono
      intro y
      change (B*ν J)*S.indicator W (x,y) ≤ ∫⁻ z, W (x,z) ∂ν
      by_cases hy : (x,y) ∈ S
      · rw [indicator_of_mem hy,show B*ν J*W (x,y) = (B*W (x,y))*ν J from by ac_rfl,← setLIntegral_const]
        refine (lintegral_mono_ae (f := fun _ ↦ B*W (x,y)) (g := fun z ↦ W (x,z)) ?_).trans ?_
        · filter_upwards [ae_restrict_mem mJ (μ := ν)] with z hz
          exact hx y hy z hz
        · exact setLIntegral_le_lintegral _ _
      · rw [indicator_of_notMem hy,mul_zero]
        exact zero_le
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

end HalfSpaceKPZ
