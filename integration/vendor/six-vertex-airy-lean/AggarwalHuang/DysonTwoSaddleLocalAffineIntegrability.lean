import AggarwalHuang.DysonTwoSaddleLocalAffineIntegral
import AggarwalHuang.DysonPairRightPositiveCount

/-!
# Integrability of the actual two-saddle local contour coordinates
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

theorem intervalIntegrable_dysonPairTwoSaddleLocal_affine {u v₁ v₂ h : ℝ}
    (hh : 0≤h) (f : ℝ×ℝ → ℂ)
    (hf : Integrable ((Icc (-v₁) (h-v₁) ×ˢ Icc (-v₂) (h-v₂)).indicator f)
      ((volume : Measure ℝ).prod volume)) :
    IntervalIntegrable (fun q : ℝ => ∫ a in (0:ℝ)..h, f (a-v₁,2*(u-q))) volume
      (u-h/2+v₂/2) (u+v₂/2) := by
  let A := -v₁
  let B := h-v₁
  let C := -v₂
  let D := h-v₂
  have hAB : A≤B := by dsimp only [A,B]; linarith only [hh]
  have hCD : C≤D := by dsimp only [C,D]; linarith only [hh]
  have hJ : MeasurableSet (Icc A B ×ˢ Icc C D) := measurableSet_Icc.prod measurableSet_Icc
  have hFI : Integrable f ((volume.restrict (Icc A B)).prod (volume.restrict (Icc C D))) := by
    rw [Measure.prod_restrict]
    exact (integrable_indicator_iff hJ).mp hf
  let G (r : ℝ) := ∫ Q in A..B, f (Q,r)
  have hG : IntervalIntegrable G volume C D := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hCD enorm_ne_top).mpr
    have h := hFI.integral_prod_right
    change IntegrableOn (fun r : ℝ => ∫ Q in Icc A B, f (Q,r)) (Icc C D) volume at h
    simpa only [G,intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc] using h
  have hComp := (hG.comp_sub_left (2*u)).comp_mul_left (c:=2)
  have hInner (q : ℝ) : (∫ a in (0:ℝ)..h, f (a-v₁,2*(u-q)))=G (2*u-2*q) := by
    have h := intervalIntegral.integral_comp_sub_right (a:=0) (b:=h)
      (fun Q : ℝ => f (Q,2*(u-q))) v₁
    rw [zero_sub] at h
    have hArg : 2*(u-q)=2*u-2*q := by ring
    simpa only [G,A,B,hArg] using h
  simp_rw [hInner]
  convert hComp.symm using 1 <;> dsimp only [C,D] <;> ring

theorem twoSaddle_right_positive_transfer {u v₁ v₂ : ℝ} (K : ℝ×ℝ → ℂ)
    (C : ℂ) (g : ℝ → ℂ)
    (hI : Integrable ((Icc (-v₁) (1/8-v₁) ×ˢ Icc (-v₂) (1/8-v₂)).indicator K)
      ((volume : Measure ℝ).prod volume))
    (hEq : ∀ q∈Ioo (u-1/16+v₂/2) (u+v₂/2),
      g q=C*(∫ a in (0:ℝ)..(1/8:ℝ), K (a-v₁,2*(u-q)))) :
    IntegrableOn g (Ioc (u-1/16+v₂/2) (u+v₂/2)) ∧
      (∫ q in Ioc (u-1/16+v₂/2) (u+v₂/2), g q)=
        ∫ q in (u-1/16+v₂/2)..(u+v₂/2), ∫ a in (0:ℝ)..(1/8:ℝ), C*K (a-v₁,2*(u-q)) := by
  have hRaw := (intervalIntegrable_dysonPairTwoSaddleLocal_affine (u:=u) (v₁:=v₁) (v₂:=v₂)
    (by norm_num : (0:ℝ)≤1/8) K hI).const_mul C
  norm_num only [show (1/8:ℝ)/2=1/16 by norm_num] at hRaw
  have hab : u-1/16+v₂/2≤u+v₂/2 := by linarith
  have hRawI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hRaw
  refine ⟨hRawI.congr (ae_eq_restrict_Ioc_of_eqOn_Ioo hEq).symm,?_⟩
  rw [← intervalIntegral.integral_of_le hab,intervalIntegral_eq_of_eqOn_Ioo hab hEq]
  simp_rw [intervalIntegral.integral_const_mul]

end
end AggarwalHuang
