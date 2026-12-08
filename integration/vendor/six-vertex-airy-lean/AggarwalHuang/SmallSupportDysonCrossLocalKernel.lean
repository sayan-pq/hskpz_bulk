import AggarwalHuang.SmallSupportDysonCrossLocalCount
import AggarwalHuang.SmallSupportDysonLocalKernel

/-!
# The simple-pole kernel contribution between opposite conjugate saddles
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000

def dysonPairCrossLocalKernelIntegrand {n : ℕ} (t u v : ℝ) (x : Fin n → ℝ)
    (p : ℝ×ℝ) : ℂ :=
  let w := dysonPairSaddleRay 1 u v p.1
  let z := conj (dysonPairSaddleRay (-1) u v p.2)
  let y := dysonGraphEdge t x u v
  Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x z)/(w-z)

theorem norm_smallSupport_dysonPairCrossLocalKernelIntegrand_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ}
    (hu : u∈Icc (3/4:ℝ) (5/4)) (hv : 0<v) (hv' : v≤1/8)
    (hM : dysonHeightMass x u v=criticalCount m) {p : ℝ×ℝ}
    (hp : p∈(Icc (-v) (1/8-v))×ˢ(Icc (-v) (1/8-v))) :
    ‖dysonPairCrossLocalKernelIntegrand (criticalCount m)⁻¹ u v x p‖≤
      (3/(2*v))*Real.exp (-(criticalCount m*v/40)*(p.1^2+p.2^2)) := by
  let N := criticalCount m
  let t := N⁻¹
  let y := dysonGraphEdge t x u v
  let s := (u:ℂ)+(v:ℂ)*I
  let w := dysonPairSaddleRay 1 u v p.1
  let z := dysonPairSaddleRay (-1) u v p.2
  have hN : 0 < N := criticalCount_pos m
  have ht : 0 < t := inv_pos.mpr hN
  have hMass : dysonHeightMass x u v = t⁻¹ := by rw [show t⁻¹=N from inv_inv N]; exact hM
  have hW := smallSupport_signed_re_finiteDysonPhase_pairRay_le hx ht hu hv hv'
    (by norm_num : (1:ℝ)^2=1) hMass hp.1
  have hZ := smallSupport_signed_re_finiteDysonPhase_pairRay_le hx ht hu hv hv'
    (by norm_num : (-1:ℝ)^2=1) hMass hp.2
  change 1*((finiteDysonPhase t y x w).re-(finiteDysonPhase t y x s).re) ≤ _ at hW
  change (-1)*((finiteDysonPhase t y x z).re-(finiteDysonPhase t y x s).re) ≤ _ at hZ
  rw [show t⁻¹=N from inv_inv N] at hW hZ
  have hZslit (i : Fin (m+1)) : z-(x i:ℂ) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hB := hp.2.2
    have hX := (abs_le.mp (hx i)).2
    have hRe : (z-(x i:ℂ)).re = u-p.2/2-x i := by simp [z,dysonPairSaddleRay]; ring
    rw [hRe]
    linarith only [hu.1,hB,hv,hX]
  have hPhase : (finiteDysonPhase t y x w-finiteDysonPhase t y x (conj z)).re ≤
      -(N*v/40)*(p.1^2+p.2^2) := by
    rw [finiteDysonPhase_conj x t y z hZslit,Complex.sub_re,Complex.conj_re]
    have hQ := mul_nonneg hN.le (pow_nonneg (show 0 ≤ max p.1 0 from le_max_right _ _) 3)
    have hR := mul_nonneg hN.le (pow_nonneg (show 0 ≤ max p.2 0 from le_max_right _ _) 3)
    nlinarith only [hW,hZ,hQ,hR]
  have hDistance := pairRay_conjugate_distance_lower_bound u hv p.1 p.2
  change (2/3:ℝ)*v≤‖w-conj z‖ at hDistance
  have hPole : ‖(w-conj z)⁻¹‖≤3/(2*v) := by
    rw [norm_inv,inv_eq_one_div]
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by positivity) hDistance).trans_eq
      (by field_simp [hv.ne'])
  unfold dysonPairCrossLocalKernelIntegrand
  change ‖Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x (conj z))/(w-conj z)‖≤_
  rw [div_eq_mul_inv,norm_mul,Complex.norm_exp]
  exact (mul_le_mul (Real.exp_le_exp.mpr hPhase) hPole (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
    (by ring)

/-- The cross-conjugate local contribution has an absolutely convergent
Gaussian majorant, with the inverse-time scaling displayed explicitly. -/
theorem norm_integral_smallSupport_dysonPairCrossLocalKernel_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ}
    (hu : u∈Icc (3/4:ℝ) (5/4)) (hv : 0<v) (hv' : v≤1/8)
    (hM : dysonHeightMass x u v=criticalCount m) :
    let μ := (volume : Measure ℝ).prod volume
    let J := (Icc (-v) (1/8-v))×ˢ(Icc (-v) (1/8-v))
    let f := J.indicator (dysonPairCrossLocalKernelIntegrand (criticalCount m)⁻¹ u v x)
    Integrable f μ ∧ ‖∫ p : ℝ×ℝ, f p ∂μ‖≤60*Real.pi/(criticalCount m*v^2) := by
  intro μ J f
  let N := criticalCount m
  let a := N*v/40
  let G (p : ℝ×ℝ) := Real.exp (-a*(p.1^2+p.2^2))
  have hN : 0<N := criticalCount_pos m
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
    unfold dysonPairCrossLocalKernelIntegrand dysonPairSaddleRay finiteDysonPhase dysonGraphEdge
    fun_prop
  have hBound : ∀ p : ℝ×ℝ, ‖f p‖≤(3/(2*v))*G p := by
    intro p
    by_cases hp : p∈J
    · rw [show f p=dysonPairCrossLocalKernelIntegrand (criticalCount m)⁻¹ u v x p from indicator_of_mem hp _]
      exact norm_smallSupport_dysonPairCrossLocalKernelIntegrand_le hx hu hv hv' hM hp
    · rw [show f p=0 from indicator_of_notMem hp _,norm_zero]
      dsimp only [G]
      positivity
  have hBI := hGI.const_mul (3/(2*v))
  refine ⟨hBI.mono' hf (ae_of_all _ hBound),
    (norm_integral_le_of_norm_le hBI (ae_of_all _ hBound)).trans_eq ?_⟩
  rw [integral_const_mul,hGIntegral]
  change (3/(2*v))*(Real.pi/(N*v/40))=60*Real.pi/(N*v^2)
  field_simp [hN.ne',hv.ne']
  ring

/-- Above the cubic edge scale, both conjugate local kernel sectors have
order at most the local density after inverse-time normalization. -/
theorem norm_integral_smallSupport_dysonPairCrossLocalKernel_scaled_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ}
    (hu : u∈Icc (3/4:ℝ) (5/4)) (hv : 0<v) (hv' : v≤1/8)
    (hM : dysonHeightMass x u v=criticalCount m) (hNv : 1≤criticalCount m*v^3) :
    let μ := (volume : Measure ℝ).prod volume
    let J := (Icc (-v) (1/8-v))×ˢ(Icc (-v) (1/8-v))
    let f := J.indicator (dysonPairCrossLocalKernelIntegrand (criticalCount m)⁻¹ u v x)
    Integrable f μ ∧ criticalCount m*‖∫ p : ℝ×ℝ, f p ∂μ‖≤240*criticalCount m*v := by
  intro μ J f
  obtain ⟨hI,hB⟩ := norm_integral_smallSupport_dysonPairCrossLocalKernel_le hx hu hv hv' hM
  refine ⟨hI,?_⟩
  have hN := criticalCount_pos m
  have hInv : 1/v^2≤criticalCount m*v := by
    apply (div_le_iff₀ (sq_pos_of_pos hv)).mpr
    nlinarith only [hNv]
  calc
    criticalCount m*‖∫ p : ℝ×ℝ, f p ∂μ‖≤criticalCount m*(60*Real.pi/(criticalCount m*v^2)) :=
      mul_le_mul_of_nonneg_left hB hN.le
    _ = 60*Real.pi*(1/v^2) := by field_simp [hN.ne',hv.ne']
    _ ≤ 60*Real.pi*(criticalCount m*v) := mul_le_mul_of_nonneg_left hInv (by positivity)
    _ ≤ 240*(criticalCount m*v) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [Real.pi_lt_four]) (mul_pos hN hv).le
    _ = _ := by ring

end
end AggarwalHuang
