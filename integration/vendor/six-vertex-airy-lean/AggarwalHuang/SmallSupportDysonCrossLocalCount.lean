import AggarwalHuang.SmallSupportDysonLocalCount
import AggarwalHuang.GaussianCrossPairRemainder

/-!
# A uniform count-remainder bound between opposite conjugate saddles
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem pairRay_conjugate_distance_lower_bound (u : ℝ) {v : ℝ} (hv : 0 < v) (q r : ℝ) :
    (2/3:ℝ)*v ≤ ‖dysonPairSaddleRay 1 u v q-conj (dysonPairSaddleRay (-1) u v r)‖ := by
  let z := dysonPairSaddleRay 1 u v q-conj (dysonPairSaddleRay (-1) u v r)
  have hRe : z.re = (q+r)/2 := by
    simp only [z,dysonPairSaddleRay,Complex.sub_re,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      sub_self,add_zero,one_mul,neg_one_mul,Complex.conj_re]
    ring
  have hIm : z.im = 2*v+q+r := by
    simp only [z,dysonPairSaddleRay,Complex.sub_im,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,zero_mul,
      add_zero,zero_add,one_mul,neg_one_mul,Complex.conj_im]
    ring
  have hEq : v = z.im/2-z.re := by rw [hRe,hIm]; ring
  have hI : |z.im/2| ≤ ‖z‖/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm z) (by norm_num)
  have h := (abs_sub (z.im/2) z.re).trans (add_le_add hI (Complex.abs_re_le_norm z))
  rw [← hEq,abs_of_pos hv] at h
  change (2/3:ℝ)*v ≤ ‖z‖
  linarith only [h]

def dysonPairCrossLocalCountIntegrand {n : ℕ} (t u v : ℝ) (x : Fin n → ℝ)
    (p : ℝ × ℝ) : ℂ :=
  let w := dysonPairSaddleRay 1 u v p.1
  let z := conj (dysonPairSaddleRay (-1) u v p.2)
  let y := dysonGraphEdge t x u v
  ((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)/(w-z)*
    Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x z)

theorem norm_smallSupport_dysonPairCrossLocalCountIntegrand_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v : ℝ}
    (hu : u ∈ Icc (3/4:ℝ) (5/4)) (hv : 0 < v) (hv' : v ≤ 1/8)
    (hM : dysonHeightMass x u v = criticalCount m) {p : ℝ × ℝ}
    (hp : p ∈ (Icc (-v) (1/8-v)) ×ˢ (Icc (-v) (1/8-v))) :
    ‖dysonPairCrossLocalCountIntegrand (criticalCount m)⁻¹ u v x p‖ ≤
      24*(criticalCount m*(|p.1|/v)*(v+|p.1|)*
        Real.exp (-(criticalCount m*v/40)*(p.1^2+p.2^2))) := by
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
  have hD (i : Fin (m+1)) : (1/2:ℝ) ≤ dysonDistanceSq (u-x i) v := by
    have hu' : |u| ≤ 2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hP (j : Fin (m+1)) : 0 < dysonDistanceSq (u-x j) v :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
    have h := (smallSupport_dysonDistanceSq_bounds hx hu' hP hM i).1
    linarith only [h]
  have hReal (i : Fin (m+1)) : (1/2:ℝ) ≤ u+p.1/2-x i := by
    have hL := hp.1.1
    have hX := (abs_le.mp (hx i)).2
    linarith only [hu.1,hL,hv',hX]
  have hDeriv := norm_dysonPhaseDeriv_pairRay_le ht hv hMass hD hReal
  change ‖(w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹‖ ≤
    16*((m+1:ℕ):ℝ)*|p.1| *(v+|p.1|) at hDeriv
  have hNVal : ((m+1:ℕ):ℝ) = N := by simp [N,criticalCount]
  rw [hNVal] at hDeriv
  have hDistance := pairRay_conjugate_distance_lower_bound u hv p.1 p.2
  change (2/3:ℝ)*v ≤ ‖w-conj z‖ at hDistance
  have hRatio : ‖((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)/(w-conj z)‖ ≤
      24*N*(|p.1|/v)*(v+|p.1|) := by
    rw [norm_div]
    calc
      _ ≤ (16*N*|p.1| *(v+|p.1|))/‖w-conj z‖ :=
        div_le_div_of_nonneg_right hDeriv (norm_nonneg _)
      _ ≤ (16*N*|p.1| *(v+|p.1|))/((2/3)*v) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hDistance
      _ = _ := by field_simp [hv.ne']; ring
  unfold dysonPairCrossLocalCountIntegrand
  change ‖(((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)/(w-conj z))*
    Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x (conj z))‖ ≤ _
  rw [norm_mul,Complex.norm_exp]
  exact (mul_le_mul hRatio (Real.exp_le_exp.mpr hPhase) (Real.exp_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem norm_integral_smallSupport_dysonPairCrossLocalCount_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v : ℝ}
    (hu : u ∈ Icc (3/4:ℝ) (5/4)) (hv : 0 < v) (hv' : v ≤ 1/8)
    (hM : dysonHeightMass x u v = criticalCount m) (hNv : 1 ≤ criticalCount m*v^3) :
    let μ := (volume : Measure ℝ).prod volume
    let J := (Icc (-v) (1/8-v)) ×ˢ (Icc (-v) (1/8-v))
    let f := J.indicator (dysonPairCrossLocalCountIntegrand (criticalCount m)⁻¹ u v x)
    Integrable f μ ∧ ‖∫ p : ℝ × ℝ, f p ∂μ‖ ≤ 245760*Real.pi := by
  intro μ J f
  have hJ : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hMeas : AEStronglyMeasurable f μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ hJ
    unfold dysonPairCrossLocalCountIntegrand dysonPairSaddleRay finiteDysonPhase dysonGraphEdge
    fun_prop
  have hBound : ∀ p : ℝ × ℝ, ‖f p‖ ≤ 24*(criticalCount m*(|p.1|/v)*(v+|p.1|)*
      Real.exp (-(criticalCount m*v/40)*(p.1^2+p.2^2))) := by
    intro p
    by_cases hp : p ∈ J
    · rw [show f p = dysonPairCrossLocalCountIntegrand (criticalCount m)⁻¹ u v x p from indicator_of_mem hp _]
      exact norm_smallSupport_dysonPairCrossLocalCountIntegrand_le hx hu hv hv' hM hp
    · rw [show f p = 0 from indicator_of_notMem hp _,norm_zero]
      have hN := (criticalCount_pos m).le
      positivity
  obtain ⟨hI,hB⟩ := norm_integral_le_of_saddle_cross_pair_gaussian (criticalCount_pos m) hv hNv
    (by norm_num : (0:ℝ) ≤ 24) f hMeas (ae_of_all _ hBound)
  exact ⟨hI,hB.trans_eq (by ring)⟩

end
end AggarwalHuang
