import AggarwalHuang.DysonTiltedEnclosingContour
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform arclength bounds for the explicit tilted contour
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval Topology ComplexConjugate

noncomputable section

theorem DysonContourArc.velocity_eq_of_eventuallyEq {a b q : ℝ} (δ : DysonContourArc a b)
    (hq : q∈Ioo a b) {W : ℝ → ℂ} {d : ℂ} (hW : HasDerivAt W d q)
    (hEq : δ.path=ᶠ[𝓝 q] W) : δ.velocity q=d := by
  have hD := hW.congr_of_eventuallyEq hEq
  exact ((δ.hasDerivWithinAt_path q hq).derivWithin (uniqueDiffWithinAt_Ioi q)).symm.trans
    (hD.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi q))

theorem norm_tiltedContourArc_velocity_le {r s b α : ℝ} (hr : 0<r) (hs : 0<s)
    (hα : α∈Icc 0 Real.pi) (δ : DysonContourArc (-r) b)
    (hPath : δ.path=joinedContourPath s
      (fun q => circleMap (0:ℂ) r (Real.pi-(Real.pi-α)*(q+r)/(s+r)))
      (fun q => (q:ℂ)+((2*(b-q):ℝ):ℂ)*I))
    {q : ℝ} (hq : q∈Ioo (-r) b) (hqs : q≠s) :
    ‖δ.velocity q‖≤4 := by
  let θ (q : ℝ) := Real.pi-(Real.pi-α)*(q+r)/(s+r)
  let θ' := -(Real.pi-α)/(s+r)
  let L (q : ℝ) := circleMap (0:ℂ) r (θ q)
  let R (q : ℝ) := (q:ℂ)+((2*(b-q):ℝ):ℂ)*I
  have hSR : 0<s+r := add_pos hs hr
  by_cases hLeft : q<s
  · have hTheta : HasDerivAt θ θ' q := by
      have h := (((((hasDerivAt_id q).add_const r).const_mul (Real.pi-α)).div_const (s+r)).const_sub Real.pi)
      simpa only [θ,θ',id_eq,mul_one,neg_div] using h
    have hL : HasDerivAt L ((θ':ℂ)*(circleMap (0:ℂ) r (θ q)*I)) q := by
      simpa only [L,Function.comp_def,smul_eq_mul,real_smul] using
        (hasDerivAt_circleMap (0:ℂ) r (θ q)).scomp q hTheta
    have hNear : δ.path=ᶠ[𝓝 q] L := by
      filter_upwards [Iio_mem_nhds hLeft] with z hz
      rw [hPath]
      exact if_pos (show z<s from hz).le
    rw [δ.velocity_eq_of_eventuallyEq hq hL hNear,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,norm_circleMap_zero,Complex.norm_I,mul_one,abs_of_pos hr]
    have hAbs : |θ'|=(Real.pi-α)/(s+r) := by
      dsimp only [θ']
      rw [abs_div,abs_neg,abs_of_nonneg (sub_nonneg.mpr hα.2),abs_of_pos hSR]
    rw [hAbs,div_mul_eq_mul_div]
    have hBound : (Real.pi-α)*r/(s+r)≤Real.pi := by
      apply (div_le_iff₀ hSR).2
      nlinarith only [mul_nonneg hα.1 hr.le,mul_nonneg Real.pi_pos.le hs.le]
    exact hBound.trans Real.pi_lt_four.le
  · have hRight : s<q := lt_of_le_of_ne (le_of_not_gt hLeft) hqs.symm
    have hR : HasDerivAt R ((1:ℂ)-2*I) q := by
      have h := (hasDerivAt_id q).ofReal_comp.add
        (((((hasDerivAt_id q).const_sub b).const_mul 2).ofReal_comp).mul_const I)
      convert h using 1
      · rfl
      · simp [sub_eq_add_neg]
    have hNear : δ.path=ᶠ[𝓝 q] R := by
      filter_upwards [Ioi_mem_nhds hRight] with z hz
      rw [hPath]
      exact if_neg (not_le.mpr (show s<z from hz))
    rw [δ.velocity_eq_of_eventuallyEq hq hR hNear]
    have h := norm_sub_le (1:ℂ) (2*I)
    norm_num at h ⊢
    exact h.trans (by norm_num)

private theorem norm_conjugate_arc_velocity_eq {a b q : ℝ} (L U : DysonContourArc a b)
    (hP : L.path=(fun q => conj (U.path q))) (hq : q∈Ioo a b) :
    ‖L.velocity q‖=‖U.velocity q‖ := by
  have hD := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt q (U.hasDerivWithinAt_path q hq)
  change HasDerivWithinAt (fun q => conj (U.path q)) (conj (U.velocity q)) (Ioi q) q at hD
  rw [← hP] at hD
  have hV := ((L.hasDerivWithinAt_path q hq).derivWithin (uniqueDiffWithinAt_Ioi q)).symm.trans
    (hD.derivWithin (uniqueDiffWithinAt_Ioi q))
  rw [hV,norm_conj]

theorem tiltedEnclosingContour_arclength_le {r s b α : ℝ} (hr : 0<r) (hs : 0<s)
    (hsb : s<b) (hα : α∈Icc 0 Real.pi) (Γ : DysonEnclosingContour (-r) b)
    (hPath : Γ.upper.path=joinedContourPath s
      (fun q => circleMap (0:ℂ) r (Real.pi-(Real.pi-α)*(q+r)/(s+r)))
      (fun q => (q:ℂ)+((2*(b-q):ℝ):ℂ)*I))
    (hConj : Γ.lower.path=(fun q => conj (Γ.upper.path q))) :
    (∫ q : ℝ in -r..b, ‖Γ.lower.velocity q‖)+
      (∫ q : ℝ in -r..b, ‖Γ.upper.velocity q‖) ≤8*(b+r) := by
  have hab : -r≤b := by linarith only [hr,hs,hsb]
  have hN : ∀ᵐ q : ℝ ∂volume, q∉({-r,b,s}:Set ℝ) := by
    rw [ae_iff]
    simp only [not_not,Set.setOf_mem_eq]
    exact (((Set.countable_singleton s).insert b).insert (-r)).measure_zero volume
  have hBounds : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Icc (-r) b)),
      ‖Γ.lower.velocity q‖≤4 ∧ ‖Γ.upper.velocity q‖≤4 := by
    filter_upwards [ae_restrict_of_ae hN,ae_restrict_mem measurableSet_Icc] with q hq hRange
    have hqA : q≠ -r := by intro he; exact hq (by simp [he])
    have hqB : q≠b := by intro he; exact hq (by simp [he])
    have hqS : q≠s := by intro he; exact hq (by simp [he])
    have hI : q∈Ioo (-r) b := ⟨lt_of_le_of_ne hRange.1 hqA.symm,lt_of_le_of_ne hRange.2 hqB⟩
    have hU := norm_tiltedContourArc_velocity_le hr hs hα Γ.upper hPath hI hqS
    have hL := norm_conjugate_arc_velocity_eq Γ.lower Γ.upper hConj hI
    exact ⟨hL ▸ hU,hU⟩
  have hLI := intervalIntegral.integral_mono_ae_restrict hab Γ.lower.intervalIntegrable_velocity.norm
    (intervalIntegrable_const (c:=(4:ℝ))) (hBounds.mono (fun _ h => h.1))
  have hUI := intervalIntegral.integral_mono_ae_restrict hab Γ.upper.intervalIntegrable_velocity.norm
    (intervalIntegrable_const (c:=(4:ℝ))) (hBounds.mono (fun _ h => h.2))
  rw [intervalIntegral.integral_const] at hLI hUI
  simp only [smul_eq_mul] at hLI hUI
  nlinarith only [hLI,hUI]

end
end AggarwalHuang
