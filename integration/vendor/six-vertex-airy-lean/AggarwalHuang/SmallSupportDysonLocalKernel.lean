import AggarwalHuang.SmallSupportDysonLocalCount
import AggarwalHuang.GaussianTransversePoleIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian control of the local simple-pole kernel integral
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Interval

noncomputable section

/-- The reciprocal distance of the two crossing rays has a radial
inverse-distance majorant in their two real parameters. -/
theorem norm_inv_pairRay_sub_le_radial (u v q r : ℝ) :
    ‖(dysonPairSaddleRay 1 u v q-dysonPairSaddleRay (-1) u v r)⁻¹‖≤
      2/Real.sqrt (q^2+r^2) := by
  let z := dysonPairSaddleRay 1 u v q-dysonPairSaddleRay (-1) u v r
  have hRe : z.re=(q+r)/2 := by
    dsimp only [z,dysonPairSaddleRay]
    simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,one_mul,neg_one_mul]
    ring
  have hIm : z.im=q-r := by
    dsimp only [z,dysonPairSaddleRay]
    simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add,one_mul,neg_one_mul]
    ring
  have hNorm : ‖z‖^2=((q+r)/2)^2+(q-r)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hRe,hIm]
    ring
  have hRad : Real.sqrt (q^2+r^2)≤2*‖z‖ := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith only [hNorm,sq_nonneg (q-r)]
  by_cases hz : z=0
  · change ‖z⁻¹‖≤_
    rw [hz,inv_zero,norm_zero]
    positivity
  · have hzP : 0<‖z‖ := norm_pos_iff.mpr hz
    have hRadP : 0<Real.sqrt (q^2+r^2) := by
      apply Real.sqrt_pos.mpr
      by_contra hNot
      have hZero : q=0 ∧ r=0 := by
        constructor <;> nlinarith only [not_lt.mp hNot,sq_nonneg q,sq_nonneg r]
      apply hz
      unfold z
      rw [hZero.1,hZero.2]
      simp only [z,dysonPairSaddleRay,mul_zero,add_zero,sub_self]
    change ‖z⁻¹‖≤_
    rw [norm_inv,inv_eq_one_div]
    exact (div_le_div_iff₀ hzP hRadP).mpr (by simpa only [one_mul] using hRad)

def dysonPairLocalKernelIntegrand {n : ℕ} (t u v : ℝ) (x : Fin n → ℝ)
    (p : ℝ×ℝ) : ℂ :=
  let w := dysonPairSaddleRay 1 u v p.1
  let z := dysonPairSaddleRay (-1) u v p.2
  let y := dysonGraphEdge t x u v
  Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x z)/(w-z)

/-- The local off-diagonal contour kernel has an integrable simple
pole at the conjugate saddle crossing. -/
theorem norm_smallSupport_dysonPairLocalKernelIntegrand_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ}
    (hu : u∈Icc (3/4:ℝ) (5/4)) (hv : 0<v) (hv' : v≤1/8)
    (hM : dysonHeightMass x u v=criticalCount m) {p : ℝ×ℝ}
    (hp : p∈(Icc (-v) (1/8-v))×ˢ(Icc (-v) (1/8-v))) :
    ‖dysonPairLocalKernelIntegrand (criticalCount m)⁻¹ u v x p‖≤
      2*gaussianRadialSimplePole (criticalCount m*v/40) p := by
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
  have hPole := norm_inv_pairRay_sub_le_radial u v p.1 p.2
  unfold dysonPairLocalKernelIntegrand
  change ‖Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x z)/(w-z)‖≤_
  rw [div_eq_mul_inv,norm_mul,Complex.norm_exp]
  exact (mul_le_mul (Real.exp_le_exp.mpr hPhase) hPole (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by
    dsimp only [gaussianRadialSimplePole]
    ring)

/-- The complete local simple-pole integral is bounded at the Gaussian
saddle scale, uniformly in the deterministic starting particles. -/
theorem norm_integral_smallSupport_dysonPairLocalKernel_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ}
    (hu : u∈Icc (3/4:ℝ) (5/4)) (hv : 0<v) (hv' : v≤1/8)
    (hM : dysonHeightMass x u v=criticalCount m) :
    let μ := (volume : Measure ℝ).prod volume
    let J := (Icc (-v) (1/8-v))×ˢ(Icc (-v) (1/8-v))
    let f := J.indicator (dysonPairLocalKernelIntegrand (criticalCount m)⁻¹ u v x)
    Integrable f μ ∧ ‖∫ p : ℝ×ℝ, f p ∂μ‖≤
      2*Real.pi*Real.sqrt (Real.pi/(criticalCount m*v/40)) := by
  intro μ J f
  have hJ : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hf : AEStronglyMeasurable f μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ hJ
    unfold dysonPairLocalKernelIntegrand dysonPairSaddleRay finiteDysonPhase dysonGraphEdge
    fun_prop
  have hBound : ∀ p : ℝ×ℝ, ‖f p‖≤2*gaussianRadialSimplePole (criticalCount m*v/40) p := by
    intro p
    by_cases hp : p∈J
    · rw [show f p=dysonPairLocalKernelIntegrand (criticalCount m)⁻¹ u v x p from indicator_of_mem hp _]
      exact norm_smallSupport_dysonPairLocalKernelIntegrand_le hx hu hv hv' hM hp
    · rw [show f p=0 from indicator_of_notMem hp _,norm_zero]
      unfold gaussianRadialSimplePole
      positivity
  exact norm_integral_le_gaussianRadialSimplePole
    (by have := criticalCount_pos m; positivity) (by norm_num : (0:ℝ)≤2) f hf (ae_of_all _ hBound)

theorem saddle_gaussian_simplePole_scale_le {N v : ℝ}
    (hN : 0<N) (hv : 0<v) (hNv : 1≤N*v^3) :
    Real.sqrt (Real.pi/(N*v/40))≤13*v := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (by positivity : 0<N*v/40)).mpr
  rw [show (13*v)^2*(N*v/40)=(169/40:ℝ)*(N*v^3) by ring]
  nlinarith only [hNv,Real.pi_lt_four]

/-- Including the inverse-time kernel prefactor, the local contribution
is bounded by a constant times the local density scale `N*v`. -/
theorem norm_integral_smallSupport_dysonPairLocalKernel_scaled_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ}
    (hu : u∈Icc (3/4:ℝ) (5/4)) (hv : 0<v) (hv' : v≤1/8)
    (hM : dysonHeightMass x u v=criticalCount m) (hNv : 1≤criticalCount m*v^3) :
    let μ := (volume : Measure ℝ).prod volume
    let J := (Icc (-v) (1/8-v))×ˢ(Icc (-v) (1/8-v))
    let f := J.indicator (dysonPairLocalKernelIntegrand (criticalCount m)⁻¹ u v x)
    Integrable f μ ∧ criticalCount m*‖∫ p : ℝ×ℝ, f p ∂μ‖≤104*criticalCount m*v := by
  intro μ J f
  obtain ⟨hI,hB⟩ := norm_integral_smallSupport_dysonPairLocalKernel_le hx hu hv hv' hM
  refine ⟨hI,?_⟩
  have hN := criticalCount_pos m
  have hScale := saddle_gaussian_simplePole_scale_le hN hv hNv
  calc
    criticalCount m*‖∫ p : ℝ×ℝ, f p ∂μ‖≤
        criticalCount m*(2*Real.pi*Real.sqrt (Real.pi/(criticalCount m*v/40))) :=
      mul_le_mul_of_nonneg_left hB hN.le
    _ ≤ criticalCount m*(2*Real.pi*(13*v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hScale (by positivity)) hN.le
    _ = (26*Real.pi)*(criticalCount m*v) := by ring
    _ ≤ 104*(criticalCount m*v) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [Real.pi_lt_four]) (mul_pos hN hv).le
    _ = _ := by ring

end
end AggarwalHuang
