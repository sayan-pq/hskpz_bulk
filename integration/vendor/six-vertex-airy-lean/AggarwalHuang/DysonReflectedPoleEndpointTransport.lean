import AggarwalHuang.DysonArcPoleDefectDerivative
import AggarwalHuang.DysonReflectedSimplePolePair

/-! # Transport of a reflected Cauchy integral with a real initial endpoint -/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

set_option maxHeartbeats 1600000 in
private theorem DysonContourArc.integral_inverse_square_eq_endpoints
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) {z : ℂ}
    (hz : z ∉ U.path '' Icc a b) :
    U.integral (fun w => ((w-z)^2)⁻¹) = (z-U.path b)⁻¹ - (z-U.path a)⁻¹ := by
  have hNe (w : ℂ) (hw : w ∈ U.path '' Icc a b) : w-z ≠ 0 :=
    sub_ne_zero.mpr (fun he => hz (he ▸ hw))
  have h := U.integral_eq_sub_of_primitive hab (F := fun w => -(w-z)⁻¹)
    (f := fun w => ((w-z)^2)⁻¹) ?_ ?_
  · convert h using 1
    rw [show U.path b-z = -(z-U.path b) by ring,
      show U.path a-z = -(z-U.path a) by ring, inv_neg, inv_neg, neg_neg, neg_neg]
  · rintro w ⟨r, hr, rfl⟩
    have hNZ : U.path r - z ≠ 0 := hNe _ ⟨r, hr, rfl⟩
    simpa only [Pi.neg_def, Pi.inv_def, one_div, neg_div, neg_neg, id_eq] using
      (((hasDerivAt_id (U.path r)).sub_const z).inv hNZ).neg
  · apply ((continuousOn_id.sub continuousOn_const).pow 2).inv₀
    rintro w ⟨r, hr, rfl⟩
    exact pow_ne_zero 2 (hNe _ ⟨r, hr, rfl⟩)

theorem DysonContourArc.hasDerivAt_reflectedPoleIntegral_of_real_start
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) {z : ℂ}
    (hStart : conj (U.path a) = U.path a)
    (hz : z ∉ U.path '' Icc a b) (hzConj : z ∉ U.conjugate.path '' Icc a b) :
    HasDerivAt (nativeReflectedPoleIntegral U)
      ((z-U.path b)⁻¹ - (z-conj (U.path b))⁻¹) z := by
  have h := (U.hasDerivAt_integral_simplePole hab hz).sub
    (U.conjugate.hasDerivAt_integral_simplePole hab hzConj)
  rw [U.integral_inverse_square_eq_endpoints hab hz,
    U.conjugate.integral_inverse_square_eq_endpoints hab hzConj] at h
  change HasDerivAt (nativeReflectedPoleIntegral U)
    (((z-U.path b)⁻¹ - (z-U.path a)⁻¹) -
      ((z-conj (U.path b))⁻¹ - (z-conj (U.path a))⁻¹)) z at h
  rw [hStart] at h
  convert h using 1
  ring

/-- When the initial endpoint is real, transport of the reflected pole integral
depends only on the final endpoint and its reflection. The paths must stay
disjoint, but their individual principal logarithms need not stay on one branch. -/
theorem DysonContourArc.reflectedPoleIntegral_transport_of_real_start
    {a b p q : ℝ} (hab : a ≤ b) (hpq : p ≤ q)
    (U : DysonContourArc a b) (V : DysonContourArc p q)
    (hStart : conj (U.path a) = U.path a)
    (hAvoid : Disjoint (V.path '' Icc p q) (U.path '' Icc a b))
    (hAvoidConj : Disjoint (V.path '' Icc p q) (U.conjugate.path '' Icc a b)) :
    nativeReflectedPoleIntegral U (V.path q) - nativeReflectedPoleIntegral U (V.path p) =
      V.integral (fun z => (z-U.path b)⁻¹ - (z-conj (U.path b))⁻¹) := by
  have hNo {z : ℂ} (hz : z ∈ V.path '' Icc p q) : z ∉ U.path '' Icc a b :=
    fun hw => Set.disjoint_left.mp hAvoid hz hw
  have hNoConj {z : ℂ} (hz : z ∈ V.path '' Icc p q) : z ∉ U.conjugate.path '' Icc a b :=
    fun hw => Set.disjoint_left.mp hAvoidConj hz hw
  apply Eq.symm
  apply V.integral_eq_sub_of_primitive hpq
    (fun z hz => U.hasDerivAt_reflectedPoleIntegral_of_real_start hab hStart (hNo hz) (hNoConj hz))
  exact ((continuousOn_id.sub continuousOn_const).inv₀ (fun z hz =>
    sub_ne_zero.mpr (fun he => hNo hz ⟨b,right_mem_Icc.mpr hab,he.symm⟩))).sub
      ((continuousOn_id.sub continuousOn_const).inv₀ (fun z hz =>
        sub_ne_zero.mpr (fun he => hNoConj hz ⟨b,right_mem_Icc.mpr hab,he.symm⟩)))

end

end AggarwalHuang
