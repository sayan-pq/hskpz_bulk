import AggarwalHuang.SimplePoleBoxIntegral
import AggarwalHuang.MonotoneProjectionShift

/-! # A single cut localizes an unsquared pole to a translated planar pole -/

namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem single_cut_pole_integrable_integral_norm_le
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {R A C β : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (hC : 0 ≤ C)
    {S : Set (ℝ×ℝ)} (hS : MeasurableSet S)
    (hSub : S ⊆ Icc (-R) R ×ˢ Icc (-R) R) (D : ℝ×ℝ → ℝ)
    {F : ℝ×ℝ → 𝔼}
    (hM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict S))
    (hGeom : ∀ p ∈ S, Real.sqrt (p.1^2+(p.2-β)^2) ≤ C*D p)
    (hDom : ∀ p ∈ S, ‖F p‖ ≤ A/D p) :
    IntegrableOn F S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S, ‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 50*A*C*R := by
  let μ : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume
  let B := Icc (-R) R ×ˢ Icc (-R) R
  let J := simplePoleBoxKernel 0 β
  obtain ⟨hJ,hJB⟩ := integrable_simplePoleBoxKernel_and_integral_le hR 0 β
  have hBase : IntegrableOn J B μ := by simpa only [J,B,μ,IntegrableOn,Measure.prod_restrict] using hJ
  have hBaseB : (∫ p in B,J p ∂μ) ≤ 50*R := by simpa only [J,B,μ,Measure.prod_restrict] using hJB
  have hNonneg (p : ℝ×ℝ) : 0 ≤ J p := by dsimp only [J,simplePoleBoxKernel,verticalPoleSlice];positivity
  have hSBound : (∫ p in S,J p ∂μ) ≤ 50*R :=
    (setIntegral_mono_set hBase (ae_of_all _ hNonneg) (ae_of_all _ fun _ h => hSub h)).trans hBaseB
  have hMajor : IntegrableOn (fun p => A*C*J p) S μ := (hBase.mono_set hSub).const_mul (A*C)
  have hNe₀ : ∀ᵐ q : ℝ ∂volume,q ≠ 0 := by
    simpa only [Set.mem_singleton_iff] using (Set.countable_singleton (0:ℝ)).ae_notMem (volume : Measure ℝ)
  have hNe : ∀ᵐ p : ℝ×ℝ ∂μ,p.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae hNe₀
  have hCompare : ∀ᵐ p : ℝ×ℝ ∂μ.restrict S, ‖F p‖ ≤ A*C*J p := by
    filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae hNe] with p hp hpNe
    have hSqrt : 0 < Real.sqrt (p.1^2+(p.2-β)^2) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hpNe) (sq_nonneg _))
    have hD : 0 < D p := by
      by_contra h
      have hProduct := mul_nonpos_of_nonneg_of_nonpos hC (le_of_not_gt h)
      exact hSqrt.not_ge ((hGeom p hp).trans hProduct)
    have hRatio : A/D p ≤ A*C/Real.sqrt (p.1^2+(p.2-β)^2) := by
      apply (div_le_div_iff₀ hD hSqrt).mpr
      have h := mul_le_mul_of_nonneg_left (hGeom p hp) hA
      nlinarith only [h]
    have h := (hDom p hp).trans hRatio
    simpa only [J,simplePoleBoxKernel,verticalPoleSlice,sub_zero,div_eq_mul_inv] using h
  have hI := hMajor.mono' hM hCompare
  refine ⟨hI,?_⟩
  calc
    (∫ p in S,‖F p‖ ∂μ) ≤ ∫ p in S,A*C*J p ∂μ := integral_mono_ae hI.norm hMajor hCompare
    _ = A*C*(∫ p in S,J p ∂μ) := integral_const_mul _ _
    _ ≤ A*C*(50*R) := mul_le_mul_of_nonneg_left hSBound (mul_nonneg hA hC)
    _ = 50*A*C*R := by ring

end
end AggarwalHuang
