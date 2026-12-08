import AggarwalHuang.DeformedDysonCountContour
import AggarwalHuang.VerticalContourDoublePole
import AggarwalHuang.DysonCircularPhaseResidue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Crossing the vertical contour in the exact count mean
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval Topology

noncomputable section

private theorem abs_mem_zero_pi {θ : ℝ} (hθ : θ∈Icc (-Real.pi) Real.pi) :
    |θ| ∈ Icc 0 Real.pi :=
  ⟨abs_nonneg _,abs_le.mpr hθ⟩

private theorem circle_re_eq_iff {r α θ : ℝ} (hr : 0<r) (hα : α∈Icc 0 Real.pi)
    (hθ : θ∈Icc (-Real.pi) Real.pi) :
    (circleMap (0:ℂ) r θ).re=(circleMap (0:ℂ) r α).re ↔ |θ|=α := by
  rw [re_circleMap_zero,re_circleMap_zero,mul_right_inj' hr.ne',← Real.cos_abs θ]
  exact Real.strictAntiOn_cos.injOn.eq_iff (abs_mem_zero_pi hθ) hα

private theorem circle_re_gt_iff {r α θ : ℝ} (hr : 0<r) (hα : α∈Icc 0 Real.pi)
    (hθ : θ∈Icc (-Real.pi) Real.pi) :
    (circleMap (0:ℂ) r α).re<(circleMap (0:ℂ) r θ).re ↔ |θ|<α := by
  rw [re_circleMap_zero,re_circleMap_zero,mul_lt_mul_iff_right₀ hr,← Real.cos_abs θ]
  exact Real.strictAntiOn_cos.lt_iff_gt hα (abs_mem_zero_pi hθ)

private theorem ae_re_ne_crossing {r α : ℝ} (hr : 0<r) (hα : α∈Icc 0 Real.pi) :
    ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)),
      (circleMap (0:ℂ) r θ).re ≠ (circleMap (0:ℂ) r α).re := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hNot : ∀ᵐ θ : ℝ ∂volume, θ ∉ ({-α,α} : Set ℝ) := by
    rw [ae_iff]
    simp only [not_not,Set.setOf_mem_eq]
    exact ((Set.countable_singleton α).insert (-α)).measure_zero volume
  filter_upwards [hNot] with θ hθ hRange hEq
  have h := (circle_re_eq_iff hr hα (Ioc_subset_Icc_self hRange)).mp hEq
  apply hθ
  rcases le_or_gt 0 θ with hp | hn
  · rw [abs_of_nonneg hp] at h
    exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h)
  · rw [abs_of_neg hn] at h
    exact Set.mem_insert_iff.mpr (Or.inl (by linarith))

/-- The count mean is its residue mass plus the vertical integral moved
to the real coordinate of the upper intersection with the circle. -/
theorem deformedDysonCountMean_eq_crossedContour {n : ℕ} [Nonempty (Fin n)]
    {t r c α : ℝ} (ht : 0<t) (hr : 0<r) (hc : r<c) {x : Fin n → ℝ}
    (hx : StrictMono x) (hX : ∀ i, |x i|<r) (hα : α∈Ioo 0 Real.pi) (y : ℝ) :
    let Z := circleMap (0:ℂ) r
    let b := (Z α).re
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    (deformedDysonCountMean t x y:ℂ) =
      (((finiteDysonPhase t y x (Z α)).im/Real.pi:ℝ):ℂ)+
      (((2*Real.pi:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)*
        ∫ θ : ℝ in -Real.pi..Real.pi, (Z θ*I)*((F (Z θ))⁻¹*
          ∫ a : ℝ, let w := (b:ℂ)+(a:ℂ)*I; F w/(w-Z θ)^2) := by
  intro Z b F
  let A (u a : ℝ) := (u:ℂ)+(a:ℂ)*I
  let J (u θ : ℝ) := (Z θ*I)*((F (Z θ))⁻¹*∫ a : ℝ, F (A u a)/(A u a-Z θ)^2)
  let H (θ : ℝ) := (Z θ*I)*((F (Z θ))⁻¹*deriv F (Z θ))
  let P : ℝ := Real.pi
  let μ := (volume : Measure ℝ).restrict (Ioc (-P) P)
  let H₀ := (Ioc (-α) α).indicator H
  let K : ℂ := ((2*P:ℝ):ℂ)⁻¹*(2*P*I:ℂ)⁻¹
  have hP : 0<P := Real.pi_pos
  have hP' : 0≤2*P := by linarith
  have hP'' : -P≤P := by linarith
  have hPeriodic : Function.Periodic (J c) (2*P) := by
    intro θ
    unfold J
    rw [show Z (θ+2*P)=Z θ from periodic_circleMap _ _ θ]
  have hIntC : Integrable (J c) μ := by
    have hI : IntervalIntegrable (J c) volume 0 (2*P) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hP').2
        (integrableOn_deformedDysonCountMean_separatedContour_verticalFirst ht hr hc hx hX y)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hP'').1
      (hPeriodic.intervalIntegrable₀ (by linarith : 0<2*P) hI _ _)
  have hMean : (deformedDysonCountMean t x y:ℂ)=K*(∫ θ, J c θ ∂μ) := by
    rw [deformedDysonCountMean_eq_separatedContour_verticalFirst ht hr hc hx hX y]
    unfold circleIntegral
    simp only [deriv_circleMap,smul_eq_mul]
    change ((2*P:ℝ):ℂ)⁻¹*((2*P*I:ℂ)⁻¹*∫ θ : ℝ in 0..2*P, J c θ) =
      K*(∫ θ, J c θ ∂μ)
    rw [← mul_assoc]
    change K*(∫ θ : ℝ in 0..2*P, J c θ)=_
    have he := hPeriodic.intervalIntegral_add_eq 0 (-P)
    rw [zero_add,show -P+2*P=P by ring,intervalIntegral.integral_of_le hP''] at he
    rw [he]
  have hF (θ : ℝ) : F (Z θ) ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    have hN : ‖Z θ‖=r := by simp [Z,abs_of_pos hr]
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hN
    exact (hX i).ne hN
  have hH : Continuous H := by
    have hZ := continuous_circleMap (0:ℂ) r
    have hCF : Continuous F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
    have hCD : Continuous (deriv F) := continuous_gaussianInverseHeatIntegrand_deriv _ _ _
    exact (hZ.mul continuous_const).mul (((hCF.comp hZ).inv₀ hF).mul (hCD.comp hZ))
  have hIntH : Integrable H₀ μ := by
    apply Integrable.indicator _ measurableSet_Ioc
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hP'').1 (hH.intervalIntegrable _ _)
  have hDiff : ∀ᵐ θ ∂μ, J c θ-J b θ=((2*P:ℝ):ℂ)*H₀ θ := by
    have hNe := ae_re_ne_crossing hr (Ioo_subset_Icc_self hα)
    have hIn : ∀ᵐ θ ∂μ, θ∈Ioc (-P) P := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hNe,hIn] with θ hne hθ
    have hZ : (Z θ).re<c := (Complex.re_le_norm _).trans_lt (by simpa [Z,abs_of_pos hr] using hc)
    have hShift := integral_gaussianInverseHeatIntegrand_doublePole_sub_eq
      (dysonStartingPolynomial x) ht y b c (Z θ) hne.symm hZ
    change (∫ a, F (A c a)/(A c a-Z θ)^2) -
      (∫ a, F (A b a)/(A b a-Z θ)^2) =
      if b<(Z θ).re then ((2*P:ℝ):ℂ)*deriv F (Z θ) else 0 at hShift
    have hLt : b<(Z θ).re ↔ θ∈Ioc (-α) α := by
      rw [circle_re_gt_iff hr (Ioo_subset_Icc_self hα) (Ioc_subset_Icc_self hθ),abs_lt]
      have hne' : θ ≠ α := by
        intro he
        exact hne (congrArg (fun u => (Z u).re) he)
      exact ⟨fun h => ⟨h.1,h.2.le⟩,fun h => ⟨h.1,lt_of_le_of_ne h.2 hne'⟩⟩
    unfold J
    rw [← mul_sub,← mul_sub,hShift]
    by_cases h : θ∈Ioc (-α) α
    · rw [if_pos (hLt.mpr h),show H₀ θ=H θ from indicator_of_mem h _]
      unfold H
      ring
    · rw [if_neg (hLt.not.mpr h),show H₀ θ=0 from indicator_of_notMem h _,mul_zero,mul_zero,mul_zero]
  have hJB : Integrable (J b) μ := by
    apply (hIntC.sub (hIntH.const_mul ((2*P:ℝ):ℂ))).congr
    filter_upwards [hDiff] with θ hθ
    change J c θ - ((2*P:ℝ):ℂ)*H₀ θ = J b θ
    linear_combination hθ
  have hI := integral_congr_ae hDiff
  rw [integral_sub hIntC hJB,integral_const_mul] at hI
  have hA : (∫ θ, H₀ θ ∂μ) = ∫ θ : ℝ in -α..α, H θ := by
    unfold H₀ μ
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Ioc_subset_Ioc (by linarith [hα.2]) hα.2.le),
      intervalIntegral.integral_of_le (by linarith [hα.1])]
  rw [hA,integral_circle_rightArc_phase_residue x ht hr hα hX y] at hI
  have hCoeff : K*(((2*P:ℝ):ℂ)*((((2*(finiteDysonPhase t y x (Z α)).im):ℝ):ℂ)*I)) =
      (((finiteDysonPhase t y x (Z α)).im/P:ℝ):ℂ) := by
    unfold K
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hP.ne',Complex.I_ne_zero]
  rw [hMean, intervalIntegral.integral_of_le hP'']
  change K*(∫ θ, J c θ ∂μ) = _ + K*(∫ θ, J b θ ∂μ)
  rw [← hCoeff]
  linear_combination K*hI

end
end AggarwalHuang
