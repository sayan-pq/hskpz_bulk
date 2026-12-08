import AggarwalHuang.DysonContourArcs

/-!
# Integrability of bounded kernels with native contour velocities

The specified velocities of two native arcs are integrable.  A
measurable bounded kernel on their compact path images therefore has
an integrable velocity-weighted product on the parameter rectangle.
Fubini identifies this product with the two native contour integrals.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped ENNReal

noncomputable section

theorem DysonContourArc.integrable_product_of_bounded_kernel
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    (K : ℂ × ℂ → ℂ) (hK : Measurable K) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,‖K (γ.path q,δ.path r)‖ ≤ M) :
    let J := (Icc a b) ×ˢ (Icc c d)
    let F := J.indicator (fun p : ℝ × ℝ => γ.velocity p.1*δ.velocity p.2*K (γ.path p.1,δ.path p.2))
    Integrable F ((volume : Measure ℝ).prod volume) ∧
      (∫ p : ℝ × ℝ,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        M*(∫ q in a..b,‖γ.velocity q‖)*(∫ r in c..d,‖δ.velocity r‖) := by
  intro J F
  let A := Icc a b
  let B := Icc c d
  let vg := A.indicator γ.velocity
  let vd := B.indicator δ.velocity
  let pg := A.piecewise γ.path (fun _ => 0)
  let pd := B.piecewise δ.path (fun _ => 0)
  have hA : MeasurableSet A := measurableSet_Icc
  have hB : MeasurableSet B := measurableSet_Icc
  have hVg : Integrable vg volume := (integrable_indicator_iff hA).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp γ.intervalIntegrable_velocity)
  have hVd : Integrable vd volume := (integrable_indicator_iff hB).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hcd enorm_ne_top).mp δ.intervalIntegrable_velocity)
  have hPg : Measurable pg := γ.continuousOn_path.measurable_piecewise continuousOn_const hA
  have hPd : Measurable pd := δ.continuousOn_path.measurable_piecewise continuousOn_const hB
  have hKernel : Measurable (fun p : ℝ × ℝ => K (pg p.1,pd p.2)) :=
    hK.comp ((hPg.comp measurable_fst).prodMk (hPd.comp measurable_snd))
  have hF : F=fun p : ℝ × ℝ => vg p.1*vd p.2*K (pg p.1,pd p.2) := by
    funext p
    by_cases hg : p.1 ∈ A
    · by_cases hd : p.2 ∈ B
      · have hp : p ∈ J := ⟨hg,hd⟩
        simp only [F,indicator_of_mem hp,vg,vd,indicator_of_mem hg,indicator_of_mem hd,
          pg,pd,piecewise_eq_of_mem _ _ _ hg,piecewise_eq_of_mem _ _ _ hd]
      · have hp : p ∉ J := fun hp => hd hp.2
        simp only [F,indicator_of_notMem hp,vg,vd,indicator_of_notMem hd,mul_zero,zero_mul]
    · have hp : p ∉ J := fun hp => hg hp.1
      simp only [F,indicator_of_notMem hp,vg,indicator_of_notMem hg,zero_mul]
  have hVel : Integrable (fun p : ℝ × ℝ => vg p.1*vd p.2) ((volume : Measure ℝ).prod volume) :=
    hVg.mul_prod hVd
  have hMeas : AEStronglyMeasurable F ((volume : Measure ℝ).prod volume) := by
    rw [hF]
    exact hVel.aestronglyMeasurable.mul hKernel.aestronglyMeasurable
  let G (p : ℝ × ℝ) := M*(‖vg p.1‖*‖vd p.2‖)
  have hG : Integrable G ((volume : Measure ℝ).prod volume) :=
    (hVg.norm.mul_prod hVd.norm).const_mul M
  have hNorm (p : ℝ × ℝ) : ‖F p‖ ≤ G p := by
    by_cases hg : p.1 ∈ A
    · by_cases hd : p.2 ∈ B
      · have hp : p ∈ J := ⟨hg,hd⟩
        simp only [F,indicator_of_mem hp,G,vg,vd,indicator_of_mem hg,indicator_of_mem hd,norm_mul]
        exact (mul_le_mul_of_nonneg_left (hBound p.1 hg p.2 hd)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
      · have hp : p ∉ J := fun hp => hd hp.2
        simp only [F,indicator_of_notMem hp,norm_zero]
        exact mul_nonneg hM (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · have hp : p ∉ J := fun hp => hg hp.1
      simp only [F,indicator_of_notMem hp,norm_zero]
      exact mul_nonneg hM (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hInt : Integrable F ((volume : Measure ℝ).prod volume) := hG.mono' hMeas (ae_of_all _ hNorm)
  have hL1g : (∫ q : ℝ,‖vg q‖) = ∫ q in a..b,‖γ.velocity q‖ := by
    have hEq : (fun q : ℝ => ‖vg q‖)=A.indicator (fun q => ‖γ.velocity q‖) := by
      funext q
      by_cases hq : q ∈ A <;> simp [vg,hq]
    rw [hEq,integral_indicator hA,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]
  have hL1d : (∫ r : ℝ,‖vd r‖) = ∫ r in c..d,‖δ.velocity r‖ := by
    have hEq : (fun r : ℝ => ‖vd r‖)=B.indicator (fun r => ‖δ.velocity r‖) := by
      funext r
      by_cases hr : r ∈ B <;> simp [vd,hr]
    rw [hEq,integral_indicator hB,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hcd]
  refine ⟨hInt,(integral_mono_ae hInt.norm hG (ae_of_all _ hNorm)).trans_eq ?_⟩
  change (∫ p : ℝ × ℝ,M*(‖vg p.1‖*‖vd p.2‖) ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_const_mul,integral_prod_mul (fun q => ‖vg q‖) (fun r => ‖vd r‖),hL1g,hL1d]
  ring

theorem DysonContourArc.integral_integral_eq_rectangle
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d) (K : ℂ × ℂ → ℂ)
    (hI : Integrable (((Icc a b) ×ˢ (Icc c d)).indicator
      (fun p : ℝ × ℝ => γ.velocity p.1*δ.velocity p.2*K (γ.path p.1,δ.path p.2)))
      ((volume : Measure ℝ).prod volume)) :
    δ.integral (fun z => γ.integral (fun w => K (w,z))) =
      ∫ p : ℝ × ℝ,(((Icc a b) ×ˢ (Icc c d)).indicator
        (fun p : ℝ × ℝ => γ.velocity p.1*δ.velocity p.2*K (γ.path p.1,δ.path p.2))) p
        ∂((volume : Measure ℝ).prod volume) := by
  let F (p : ℝ × ℝ) := γ.velocity p.1*δ.velocity p.2*K (γ.path p.1,δ.path p.2)
  have hJ : MeasurableSet ((Icc a b) ×ˢ (Icc c d)) := measurableSet_Icc.prod measurableSet_Icc
  have hFI : Integrable F ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact (integrable_indicator_iff hJ).mp hI
  change _ = ∫ p : ℝ × ℝ,(((Icc a b) ×ˢ (Icc c d)).indicator F) p ∂_
  rw [integral_indicator hJ,← Measure.prod_restrict,integral_prod_symm F hFI]
  unfold DysonContourArc.integral
  simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,
    ← integral_Icc_eq_integral_Ioc,← integral_const_mul]
  congr 1
  funext r
  congr 1
  funext q
  dsimp only [F]
  ring

theorem DysonContourArc.norm_integral_integral_le_of_bounded_kernel
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    (K : ℂ × ℂ → ℂ) (hK : Measurable K) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,‖K (γ.path q,δ.path r)‖ ≤ M) :
    ‖δ.integral (fun z => γ.integral (fun w => K (w,z)))‖ ≤
      M*(∫ q in a..b,‖γ.velocity q‖)*(∫ r in c..d,‖δ.velocity r‖) := by
  obtain ⟨hI,hL1⟩ := γ.integrable_product_of_bounded_kernel hab hcd δ K hK hM hBound
  rw [γ.integral_integral_eq_rectangle hab hcd δ K hI]
  exact (norm_integral_le_integral_norm _).trans hL1

end
end AggarwalHuang
