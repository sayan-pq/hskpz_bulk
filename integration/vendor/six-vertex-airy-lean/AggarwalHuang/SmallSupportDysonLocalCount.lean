import AggarwalHuang.DysonPairSaddleResolvent
import AggarwalHuang.GaussianPairRemainder
import AggarwalHuang.SmallSupportDysonDensityBounds

/-!
# A uniform bound on the local conjugate-saddle count integral
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Interval

noncomputable section

/-- The simple-pole local count integrand after integration by parts. -/
def dysonPairLocalCountIntegrand {n : ℕ} (t u v : ℝ) (x : Fin n → ℝ)
    (p : ℝ × ℝ) : ℂ :=
  let w := dysonPairSaddleRay 1 u v p.1
  let z := dysonPairSaddleRay (-1) u v p.2
  let y := dysonGraphEdge t x u v
  ((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)/(w-z)*
    Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x z)

/-- The cancellation of the simple pole makes the local majorant
uniform in the saddle height. -/
theorem norm_smallSupport_dysonPairLocalCountIntegrand_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ}
    (hu : u∈Icc (3/4:ℝ) (5/4)) (hv : 0<v) (hv' : v≤1/8)
    (hM : dysonHeightMass x u v=criticalCount m) {p : ℝ × ℝ}
    (hp : p∈(Icc (-v) (1/8-v))×ˢ(Icc (-v) (1/8-v))) :
    ‖dysonPairLocalCountIntegrand (criticalCount m)⁻¹ u v x p‖ ≤
      32*(criticalCount m*(v+|p.1|)*
        Real.exp (-(criticalCount m*v/40)*(p.1^2+p.2^2))) := by
  let N := criticalCount m
  let t := N⁻¹
  let y := dysonGraphEdge t x u v
  let s := (u:ℂ)+(v:ℂ)*I
  let w := dysonPairSaddleRay 1 u v p.1
  let z := dysonPairSaddleRay (-1) u v p.2
  have hN : 0<N := criticalCount_pos m
  have ht : 0<t := inv_pos.mpr hN
  have hMass : dysonHeightMass x u v=t⁻¹ := by rw [show t⁻¹=N from inv_inv N]; exact hM
  have hW := smallSupport_signed_re_finiteDysonPhase_pairRay_le hx ht hu hv hv'
    (by norm_num : (1:ℝ)^2=1) hMass hp.1
  have hZ := smallSupport_signed_re_finiteDysonPhase_pairRay_le hx ht hu hv hv'
    (by norm_num : (-1:ℝ)^2=1) hMass hp.2
  change 1*((finiteDysonPhase t y x w).re-(finiteDysonPhase t y x s).re)≤_ at hW
  change (-1)*((finiteDysonPhase t y x z).re-(finiteDysonPhase t y x s).re)≤_ at hZ
  rw [show t⁻¹=N from inv_inv N] at hW hZ
  have hPhase : (finiteDysonPhase t y x w-finiteDysonPhase t y x z).re ≤
      -(N*v/40)*(p.1^2+p.2^2) := by
    rw [Complex.sub_re]
    have hQ := pow_nonneg (show 0≤max p.1 0 from le_max_right _ _) 3
    have hR := pow_nonneg (show 0≤max p.2 0 from le_max_right _ _) 3
    have hQ' := mul_nonneg hN.le hQ
    have hR' := mul_nonneg hN.le hR
    nlinarith only [hW,hZ,hQ',hR']
  have hD (i : Fin (m+1)) : (1/2:ℝ)≤dysonDistanceSq (u-x i) v := by
    have hu' : |u|≤2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hP (j : Fin (m+1)) : 0<dysonDistanceSq (u-x j) v :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
    have h := (smallSupport_dysonDistanceSq_bounds hx hu' hP hM i).1
    linarith only [h]
  have hReal (i : Fin (m+1)) : (1/2:ℝ)≤u+p.1/2-x i := by
    have hL := hp.1.1
    have hX := (abs_le.mp (hx i)).2
    linarith only [hu.1,hL,hv',hX]
  have hDeriv := norm_dysonPhaseDeriv_div_pairRay_le ht hv hMass hD hReal (r:=p.2)
  change ‖((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)/(w-z)‖≤
    32*((m+1:ℕ):ℝ)*(v+|p.1|) at hDeriv
  have hNVal : ((m+1:ℕ):ℝ)=N := by simp [N,criticalCount]
  rw [hNVal] at hDeriv
  unfold dysonPairLocalCountIntegrand
  change ‖(((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)/(w-z))*
    Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x z)‖≤_
  rw [norm_mul,Complex.norm_exp]
  exact (mul_le_mul hDeriv (Real.exp_le_exp.mpr hPhase) (Real.exp_nonneg _) (by positivity)).trans_eq
    (by ring)

/-- The unnormalized local two-contour integral is uniformly bounded
once the height is above the cubic edge scale. -/
theorem norm_integral_smallSupport_dysonPairLocalCount_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ}
    (hu : u∈Icc (3/4:ℝ) (5/4)) (hv : 0<v) (hv' : v≤1/8)
    (hM : dysonHeightMass x u v=criticalCount m) (hNv : 1≤criticalCount m*v^3) :
    let μ := (volume : Measure ℝ).prod volume
    let J := (Icc (-v) (1/8-v))×ˢ(Icc (-v) (1/8-v))
    let f := J.indicator (dysonPairLocalCountIntegrand (criticalCount m)⁻¹ u v x)
    Integrable f μ ∧ ‖∫ p : ℝ × ℝ, f p ∂μ‖ ≤ 107520*Real.pi := by
  intro μ J f
  have hJ : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hMeas : AEStronglyMeasurable f μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ hJ
    unfold dysonPairLocalCountIntegrand dysonPairSaddleRay finiteDysonPhase dysonGraphEdge
    fun_prop
  have hBound : ∀ p : ℝ × ℝ,
      ‖f p‖≤32*(criticalCount m*(v+|p.1|)*
        Real.exp (-(criticalCount m*v/40)*(p.1^2+p.2^2))) := by
    intro p
    by_cases hp : p∈J
    · rw [show f p=dysonPairLocalCountIntegrand (criticalCount m)⁻¹ u v x p from indicator_of_mem hp _]
      exact norm_smallSupport_dysonPairLocalCountIntegrand_le hx hu hv hv' hM hp
    · rw [show f p=0 from indicator_of_notMem hp _,norm_zero]
      have hN := (criticalCount_pos m).le
      positivity
  obtain ⟨hI,hB⟩ := norm_integral_le_of_saddle_pair_gaussian (criticalCount_pos m) hv hNv
    (by norm_num : (0:ℝ)≤32) f hMeas (ae_of_all _ hBound)
  refine ⟨hI,hB.trans_eq ?_⟩
  ring

end
end AggarwalHuang
