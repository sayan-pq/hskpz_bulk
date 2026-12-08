import AggarwalHuang.SmallSupportDysonLocalKernel
import AggarwalHuang.DysonTransverseGaussianPoleIntegral
import AggarwalHuang.SmallSupportDysonTwoSaddleCoordinates

/-!
# The local kernel at two distinct small-support saddles
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory

noncomputable section

def dysonPairTwoSaddleLocalKernelIntegrand {n : ℕ} (t u₁ v₁ u₂ v₂ : ℝ)
    (x : Fin n → ℝ) (p : ℝ×ℝ) : ℂ :=
  let y₁ := dysonGraphEdge t x u₁ v₁
  let y₂ := dysonGraphEdge t x u₂ v₂
  let s₁ := (u₁:ℂ)+(v₁:ℂ)*I
  let s₂ := (u₂:ℂ)+(v₂:ℂ)*I
  let w := dysonPairSaddleRay 1 u₁ v₁ p.1
  let z := dysonPairSaddleRay (-1) u₂ v₂ p.2
  Complex.exp ((finiteDysonPhase t y₁ x w-finiteDysonPhase t y₁ x s₁)-
    (finiteDysonPhase t y₂ x z-finiteDysonPhase t y₂ x s₂))/(w-z)

theorem dysonPairSaddleRay_twoSaddles_sub_eq (u₁ v₁ u₂ v₂ : ℝ) (p : ℝ×ℝ) :
    dysonPairSaddleRay 1 u₁ v₁ p.1-dysonPairSaddleRay (-1) u₂ v₂ p.2 =
      dysonTransverseCoordinate p-(((u₂-u₁:ℝ):ℂ)+((v₂-v₁:ℝ):ℂ)*I) := by
  unfold dysonPairSaddleRay dysonTransverseCoordinate
  push_cast
  ring

/-- The two distinct saddle phases have a common Gaussian majorant,
with its quadratic scale given by the smaller height. -/
theorem norm_smallSupport_dysonPairTwoSaddleLocalKernelIntegrand_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/8) (hv₂' : v₂≤1/8)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) {p : ℝ×ℝ}
    (hp : p∈Icc (-v₁) (1/8-v₁) ×ˢ Icc (-v₂) (1/8-v₂)) :
    ‖dysonPairTwoSaddleLocalKernelIntegrand (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x p‖≤
      dysonTransverseGaussianPole (criticalCount m*min v₁ v₂/40)
        (((u₂-u₁:ℝ):ℂ)+((v₂-v₁:ℝ):ℂ)*I) p := by
  let N := criticalCount m
  let t := N⁻¹
  let y₁ := dysonGraphEdge t x u₁ v₁
  let y₂ := dysonGraphEdge t x u₂ v₂
  let s₁ := (u₁:ℂ)+(v₁:ℂ)*I
  let s₂ := (u₂:ℂ)+(v₂:ℂ)*I
  let w := dysonPairSaddleRay 1 u₁ v₁ p.1
  let z := dysonPairSaddleRay (-1) u₂ v₂ p.2
  have hN : 0<N := criticalCount_pos m
  have ht : 0<t := inv_pos.mpr hN
  have hM₁ : dysonHeightMass x u₁ v₁=t⁻¹ := by rw [show t⁻¹=N from inv_inv N]; exact hMass₁
  have hM₂ : dysonHeightMass x u₂ v₂=t⁻¹ := by rw [show t⁻¹=N from inv_inv N]; exact hMass₂
  have hW := smallSupport_signed_re_finiteDysonPhase_pairRay_le hx ht hu₁ hv₁ hv₁'
    (by norm_num : (1:ℝ)^2=1) hM₁ hp.1
  have hZ := smallSupport_signed_re_finiteDysonPhase_pairRay_le hx ht hu₂ hv₂ hv₂'
    (by norm_num : (-1:ℝ)^2=1) hM₂ hp.2
  rw [show t⁻¹=N from inv_inv N] at hW hZ
  have hPhase : ((finiteDysonPhase t y₁ x w-finiteDysonPhase t y₁ x s₁)-
      (finiteDysonPhase t y₂ x z-finiteDysonPhase t y₂ x s₂)).re≤
        -(N*min v₁ v₂/40)*(p.1^2+p.2^2) := by
    change 1*((finiteDysonPhase t y₁ x w).re-(finiteDysonPhase t y₁ x s₁).re)≤_ at hW
    change (-1)*((finiteDysonPhase t y₂ x z).re-(finiteDysonPhase t y₂ x s₂).re)≤_ at hZ
    have hV₁ := mul_le_mul_of_nonneg_right (min_le_left v₁ v₂) (mul_nonneg hN.le (sq_nonneg p.1))
    have hV₂ := mul_le_mul_of_nonneg_right (min_le_right v₁ v₂) (mul_nonneg hN.le (sq_nonneg p.2))
    have hQ := mul_nonneg hN.le (pow_nonneg (le_max_right p.1 0) 3)
    have hR := mul_nonneg hN.le (pow_nonneg (le_max_right p.2 0) 3)
    simp only [Complex.sub_re]
    nlinarith only [hW,hZ,hV₁,hV₂,hQ,hR]
  unfold dysonPairTwoSaddleLocalKernelIntegrand dysonTransverseGaussianPole
  rw [norm_div,Complex.norm_exp]
  rw [dysonPairSaddleRay_twoSaddles_sub_eq]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hPhase) (norm_nonneg _)

/-- The true local two-observation kernel integral is bounded uniformly
at coincident saddles and by inverse separation at distinct saddles. -/
theorem norm_integral_smallSupport_dysonPairTwoSaddleLocalKernel_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/8) (hv₂' : v₂≤1/8)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) :
    let N := criticalCount m
    let μ := (volume : Measure ℝ).prod volume
    let J := Icc (-v₁) (1/8-v₁) ×ˢ Icc (-v₂) (1/8-v₂)
    let c := (((u₂-u₁:ℝ):ℂ)+((v₂-v₁:ℝ):ℂ)*I)
    let f := J.indicator (dysonPairTwoSaddleLocalKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x)
    Integrable f μ ∧ ‖∫ p : ℝ×ℝ, f p ∂μ‖≤3*Real.pi/Real.sqrt (N*min v₁ v₂/80) ∧
      (c≠0 → ‖∫ p : ℝ×ℝ, f p ∂μ‖≤1120*Real.pi/(N*min v₁ v₂*‖c‖)) := by
  intro N μ J c f
  have hJ : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hN : 0<N := criticalCount_pos m
  have hV : 0<min v₁ v₂ := lt_min hv₁ hv₂
  have hf : AEStronglyMeasurable f μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ hJ
    unfold dysonPairTwoSaddleLocalKernelIntegrand dysonPairSaddleRay finiteDysonPhase dysonGraphEdge
    fun_prop
  have hB : ∀ p : ℝ×ℝ, ‖f p‖≤(1:ℝ)*dysonTransverseGaussianPole (N*min v₁ v₂/40) c p := by
    intro p
    rw [one_mul]
    by_cases hp : p∈J
    · rw [show f p=dysonPairTwoSaddleLocalKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x p from indicator_of_mem hp _]
      exact norm_smallSupport_dysonPairTwoSaddleLocalKernelIntegrand_le hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂ hp
    · rw [show f p=0 from indicator_of_notMem hp _,norm_zero]
      unfold dysonTransverseGaussianPole
      positivity
  obtain ⟨hI,hU,hS⟩ := norm_integral_le_dysonTransverseGaussianPole
    (by positivity : 0<N*min v₁ v₂/40) (by norm_num : (0:ℝ)≤1) c f hf (ae_of_all _ hB)
  refine ⟨hI,?_,fun hc => (hS hc).trans_eq ?_⟩
  · simpa only [one_mul,show N*min v₁ v₂/40/2=N*min v₁ v₂/80 by ring] using hU
  · have hC : 0<‖c‖ := norm_pos_iff.mpr hc
    rw [one_mul]
    field_simp [hN.ne',hV.ne',hC.ne']
    ring

end
end AggarwalHuang
