import AggarwalHuang.SmallSupportDysonTwoSaddleLocalKernel
import AggarwalHuang.SmallSupportDysonConjugateSaddleSeparation

/-!
# The local kernel between the opposite conjugates of two saddles
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000

def dysonPairTwoSaddleCrossKernelIntegrand {n : ℕ} (t u₁ v₁ u₂ v₂ : ℝ)
    (x : Fin n → ℝ) (p : ℝ×ℝ) : ℂ :=
  let y₁ := dysonGraphEdge t x u₁ v₁
  let y₂ := dysonGraphEdge t x u₂ v₂
  let s₁ := (u₁:ℂ)+(v₁:ℂ)*I
  let s₂ := (u₂:ℂ)+(v₂:ℂ)*I
  let w := dysonPairSaddleRay 1 u₁ v₁ p.1
  let z := conj (dysonPairSaddleRay (-1) u₂ v₂ p.2)
  Complex.exp ((finiteDysonPhase t y₁ x w-finiteDysonPhase t y₁ x s₁)-
    (finiteDysonPhase t y₂ x z-finiteDysonPhase t y₂ x s₂))/(w-z)

theorem norm_smallSupport_dysonPairTwoSaddleCrossKernelIntegrand_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) {p : ℝ×ℝ}
    (hp : p∈Icc (-v₁) (1/8-v₁) ×ˢ Icc (-v₂) (1/8-v₂)) :
    ‖dysonPairTwoSaddleCrossKernelIntegrand (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x p‖≤
      (6/(v₁+v₂))*Real.exp (-(criticalCount m*min v₁ v₂/40)*(p.1^2+p.2^2)) := by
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
  have hW := smallSupport_signed_re_finiteDysonPhase_pairRay_le hx ht hu₁ hv₁ (hv₁'.trans (by norm_num : (1/16:ℝ)≤1/8))
    (by norm_num : (1:ℝ)^2=1) hM₁ hp.1
  have hZ := smallSupport_signed_re_finiteDysonPhase_pairRay_le hx ht hu₂ hv₂ (hv₂'.trans (by norm_num : (1/16:ℝ)≤1/8))
    (by norm_num : (-1:ℝ)^2=1) hM₂ hp.2
  rw [show t⁻¹=N from inv_inv N] at hW hZ
  have hZSlit (i : Fin (m+1)) : z-(x i:ℂ)∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hRe : (z-(x i:ℂ)).re=u₂-p.2/2-x i := by simp [z,dysonPairSaddleRay]; ring
    rw [hRe]
    linarith only [hu₂.1,hp.2.2,(abs_le.mp (hx i)).2,hv₂]
  have hPhase : ((finiteDysonPhase t y₁ x w-finiteDysonPhase t y₁ x s₁)-
      (finiteDysonPhase t y₂ x (conj z)-finiteDysonPhase t y₂ x s₂)).re≤
        -(N*min v₁ v₂/40)*(p.1^2+p.2^2) := by
    change 1*((finiteDysonPhase t y₁ x w).re-(finiteDysonPhase t y₁ x s₁).re)≤_ at hW
    change (-1)*((finiteDysonPhase t y₂ x z).re-(finiteDysonPhase t y₂ x s₂).re)≤_ at hZ
    have hV₁ := mul_le_mul_of_nonneg_right (min_le_left v₁ v₂) (mul_nonneg hN.le (sq_nonneg p.1))
    have hV₂ := mul_le_mul_of_nonneg_right (min_le_right v₁ v₂) (mul_nonneg hN.le (sq_nonneg p.2))
    have hQ := mul_nonneg hN.le (pow_nonneg (le_max_right p.1 0) 3)
    have hR := mul_nonneg hN.le (pow_nonneg (le_max_right p.2 0) 3)
    rw [finiteDysonPhase_conj x t y₂ z hZSlit]
    simp only [Complex.sub_re,Complex.conj_re]
    nlinarith only [hW,hZ,hV₁,hV₂,hQ,hR]
  have hDist := smallSupport_pairRay_twoSaddles_conjugate_distance_lower_bound hx hu₁.1 hu₂.1
    hv₁ hv₂ hv₁' hv₂' (hMass₁.trans hMass₂.symm) p.1 p.2
  change (v₁+v₂)/6≤‖w-conj z‖ at hDist
  unfold dysonPairTwoSaddleCrossKernelIntegrand
  rw [norm_div,Complex.norm_exp]
  have hBound := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hPhase) (norm_nonneg (w-conj z))
  refine (hBound.trans (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hDist)).trans_eq ?_
  field_simp [(add_pos hv₁ hv₂).ne']
  congr 1
  dsimp only [N]
  ring

/-- The two opposite-conjugate local sectors have a Gaussian integral
bound with the true two-saddle height dependence. -/
theorem norm_integral_smallSupport_dysonPairTwoSaddleCrossKernel_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) :
    let N := criticalCount m
    let μ := (volume : Measure ℝ).prod volume
    let J := Icc (-v₁) (1/8-v₁) ×ˢ Icc (-v₂) (1/8-v₂)
    let f := J.indicator (dysonPairTwoSaddleCrossKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x)
    Integrable f μ ∧ ‖∫ p : ℝ×ℝ, f p ∂μ‖≤240*Real.pi/(N*min v₁ v₂*(v₁+v₂)) := by
  intro N μ J f
  let a := N*min v₁ v₂/40
  let G (p : ℝ×ℝ) := Real.exp (-a*(p.1^2+p.2^2))
  have hN : 0<N := criticalCount_pos m
  have hV : 0<min v₁ v₂ := lt_min hv₁ hv₂
  have hS : 0<v₁+v₂ := add_pos hv₁ hv₂
  have ha : 0<a := by unfold a; positivity
  have hG (p : ℝ×ℝ) : G p=Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2) := by
    dsimp only [G]
    rw [show -a*(p.1^2+p.2^2)=(-a*p.1^2)+(-a*p.2^2) by ring,Real.exp_add]
  have hGI : Integrable G μ := by
    rw [show G=(fun p : ℝ×ℝ => Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2)) from funext hG]
    exact (integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)
  have hGIntegral : (∫ p : ℝ×ℝ, G p ∂μ)=Real.pi/a := by
    simp_rw [hG]
    rw [integral_prod_mul (fun q : ℝ => Real.exp (-a*q^2)) (fun r : ℝ => Real.exp (-a*r^2)),
      integral_gaussian,← pow_two,Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)]
  have hf : AEStronglyMeasurable f μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ (measurableSet_Icc.prod measurableSet_Icc)
    unfold dysonPairTwoSaddleCrossKernelIntegrand dysonPairSaddleRay finiteDysonPhase dysonGraphEdge
    fun_prop
  have hBound : ∀ p : ℝ×ℝ, ‖f p‖≤(6/(v₁+v₂))*G p := by
    intro p
    by_cases hp : p∈J
    · rw [show f p=dysonPairTwoSaddleCrossKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x p from indicator_of_mem hp _]
      exact norm_smallSupport_dysonPairTwoSaddleCrossKernelIntegrand_le hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂ hp
    · rw [show f p=0 from indicator_of_notMem hp _,norm_zero]
      dsimp only [G]
      positivity
  have hBI := hGI.const_mul (6/(v₁+v₂))
  refine ⟨hBI.mono' hf (ae_of_all _ hBound),
    (norm_integral_le_of_norm_le hBI (ae_of_all _ hBound)).trans_eq ?_⟩
  rw [integral_const_mul,hGIntegral]
  dsimp only [a]
  field_simp [hN.ne',hV.ne',hS.ne']
  ring

end
end AggarwalHuang
