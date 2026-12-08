import AggarwalHuang.RealProjectionCornerCauchy
import AggarwalHuang.DysonStraightCrossCoreGeometry
import AggarwalHuang.DysonCappedFarVelocityBound
import AggarwalHuang.DysonLocalPhaseBounds

/-! # Actual shared-cutoff Cauchy integrability for the straight core and left capped arm -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000

private theorem signed_ne_of_upper_ne {w z : ℂ} (hw : 0 ≤ w.im) (hz : 0 ≤ z.im)
    (hNe : w ≠ z) (e f : Bool) : dysonConjugateIf e w ≠ dysonConjugateIf f z := by
  have h := norm_sub_le_norm_conjugateIf_sub hw hz e f
  intro he
  rw [he,sub_self,norm_zero] at h
  apply hNe
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

theorem DysonDescentGraphPhaseData.straight_core_left_signed_cauchy_integrable_and_avoidance
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 8000000 ≤ P)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwn : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p) :
    let r := dysonResidueRadialCutoff x u v P
    ∀ zR : ℂ,0 < zR.im → ‖zR-stieltjesSpectralPoint u v‖ ≤ 3*r → (S (-r)).re<zR.re →
    ∀ (T : ℝ) (GA GB : VerticalGraph) (C : DysonRealCappedFarArcPair S GA GB r T),
      (S (-T)).re<(S (-r)).re → ∀ e f : Bool,
    let K := straightDysonContourArc (S (-r)) zR
    let μ := ((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume.restrict (Icc (-T-1) (-r)))
    Integrable (fun p : ℝ×ℝ => (dysonConjugateIf e (K.path p.1)-dysonConjugateIf f (C.leftArc.path p.2))⁻¹) μ ∧
      (∀ᵐ p : ℝ×ℝ ∂μ,dysonConjugateIf e (K.path p.1) ≠ dysonConjugateIf f (C.leftArc.path p.2)) ∧
      (∀ q ∈ Icc (0:ℝ) 1,∀ p ∈ Icc (-T-1) (-r),0 < q ∨ p < -r →
        dysonConjugateIf e (K.path q) ≠ dysonConjugateIf f (C.leftArc.path p)) := by
  intro r zR hzR hLocal hGap T GA GB C hRemote e f K μ
  let κ := ‖dysonSaddleHessian x u v‖
  let eps := (P^2)⁻¹
  let g := zR.re-(S (-r)).re
  let s := stieltjesSpectralPoint u v
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let F := fun q : ℝ×ℝ => (dysonConjugateIf e (K.path q.1)-dysonConjugateIf f (S q.2))⁻¹
  let FC := fun q : ℝ×ℝ => (dysonConjugateIf e (K.path q.1)-dysonConjugateIf f (C.leftArc.path q.2))⁻¹
  have hP0 : 0 < P := by linarith only [hP]
  have hP₁ : 1000000 ≤ P := by linarith only [hP]
  have hP₈ : 1000000 ≤ P/8 := by linarith only [hP]
  have hg : 0 < g := sub_pos.mpr hGap
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change κ*r^2/2=eps at hScale
  have heps : 0 < eps := by dsimp only [eps];positivity
  obtain ⟨hrBig,hScaleBig⟩ := dysonResidueRadialCutoff_properties x u hv (show 0 < P/8 by positivity)
  have hInv : ((P/8)^2)⁻¹=64*eps := by dsimp only [eps];field_simp [hP0.ne'];ring
  rw [hInv] at hScaleBig
  have hBig : dysonResidueRadialCutoff x u v (P/8)=8*r := by
    have hSq : (dysonResidueRadialCutoff x u v (P/8))^2=(8*r)^2 := by
      apply mul_left_cancel₀ hκ.ne'
      change κ*(dysonResidueRadialCutoff x u v (P/8))^2=κ*(8*r)^2
      nlinarith only [hScale,hScaleBig]
    nlinarith only [hSq,hr,hrBig]
  have hGrowth := D.radial_core_real_growth k hBand hP₈ S hS hZero hUpper hPhase hOwn
  rw [hBig] at hGrowth
  have hStartNorm : ‖S (-r)-s‖ ≤ 2*r := by
    exact (D.radial_core_vertical_count_point_bound (c := (S (-r)).re+1) k hBand hP₁ S hUpper hPhase
      (by rw [abs_neg,abs_of_pos hr]) (lt_add_one _)).1
  have hCondition := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k
    (hBand.trans (by norm_num : (1/4:ℝ) ≤ 1/2))
  have hRadius := phase_radius_budget_of_conditioning hP₁ hκ hv hr.le hScale hCondition
  have hSmall : 3*r ≤ v/400 := by linarith only [hRadius.2.1,hr]
  have hKLocal (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : ‖K.path q-s‖ ≤ 3*r := by
    have hA : S (-r) ∈ closedBall s (3*r) := by rw [mem_closedBall,dist_eq_norm];linarith only [hStartNorm,hr]
    have hB : zR ∈ closedBall s (3*r) := by simpa only [mem_closedBall,dist_eq_norm] using hLocal
    have h := (convex_closedBall s (3*r)).add_smul_sub_mem hA hB hq
    simpa only [K,straightDysonContourArc,Complex.real_smul,mem_closedBall,dist_eq_norm] using h
  have hKU (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : 0 < (K.path q).im := by
    by_cases hq0 : q=0
    · subst q
      simpa only [K,straightDysonContourArc_start] using hUpper (-r)
    · have hqPos : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hq0)
      have hPos := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hq.2) (hUpper (-r)).le) (mul_pos hqPos hzR)
      simpa only [K,straightDysonContourArc,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero,Complex.sub_im] using (show 0 < (S (-r)).im+q*(zR.im-(S (-r)).im) by nlinarith only [hPos])
  have hKPhase (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : ‖Φ (K.path q)-Φ s‖ ≤ 18*eps := by
    have h := norm_finiteDysonPhase_sub_critical_le_local_square x ht hv hMass hSmall (hKLocal q hq)
    change ‖Φ (K.path q)-Φ s‖ ≤ κ*(3*r)^2 at h
    nlinarith only [h,hScale]
  have hNearGap (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (p : ℝ) (hp : p ∈ Icc (-(8*r)) (-r)) :
      g*q+(1/4:ℝ)*(-r-p) ≤ (K.path q).re-(S p).re := by
    have hG := hGrowth p ⟨hp.1,by linarith only [hp.2,hr]⟩ (-r)
      ⟨by linarith only [hr],by linarith only [hr]⟩ hp.2
    dsimp only [K,straightDysonContourArc,g]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
    nlinarith only [hG]
  have hFarNo (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (p : ℝ) (hp : p ≤ -(8*r)) : K.path q ≠ S p := by
    intro he
    have hAbs : 8*r ≤ |p| := by rw [abs_of_nonpos (by linarith only [hp,hr])];linarith only [hp]
    have hSq : (8*r)^2 ≤ p^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ 8*r) hAbs 2
    have hBigPhase : 64*eps ≤ κ*p^2/2 := by
      have h := mul_le_mul_of_nonneg_left hSq hκ.le
      nlinarith only [h,hScale]
    have hP : ‖Φ (S p)-Φ s‖=κ*p^2/2 := by
      dsimp only [Φ,s]
      rw [hPhase,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hK := hKPhase q hq
    rw [he,hP] at hK
    linarith only [hK,hBigPhase,heps]
  have hRadNo (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (p : ℝ) (hp : p ≤ -r)
      (hAway : 0 < q ∨ p < -r) : dysonConjugateIf e (K.path q) ≠ dysonConjugateIf f (S p) := by
    apply signed_ne_of_upper_ne (hKU q hq).le (hUpper p).le
    by_cases hpFar : p ≤ -(8*r)
    · exact hFarNo q hq p hpFar
    · have hpNear : p ∈ Icc (-(8*r)) (-r) := ⟨(lt_of_not_ge hpFar).le,hp⟩
      have hG := hNearGap q hq p hpNear
      have hPositive : 0 < g*q+(1/4:ℝ)*(-r-p) := by
        rcases hAway with hqPos|hpStrict
        · exact add_pos_of_pos_of_nonneg (mul_pos hg hqPos) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp))
        · exact add_pos_of_nonneg_of_pos (mul_nonneg hg.le hq.1) (mul_pos (by norm_num) (sub_pos.mpr hpStrict))
      intro he
      rw [he,sub_self] at hG
      exact hPositive.not_ge hG
  have hCapNo (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (p : ℝ) (hp : p ∈ Icc (-T-1) (-T)) :
      dysonConjugateIf e (K.path q) ≠ dysonConjugateIf f (C.leftArc.path p) := by
    apply signed_ne_of_upper_ne (hKU q hq).le (C.left_data p ⟨hp.1,by linarith only [hp.2,C.order]⟩).1
    intro he
    have hRe := congrArg Complex.re he
    rw [C.left_cap p hp,verticalLinePoint_re] at hRe
    have hKRe : (S (-r)).re ≤ (K.path q).re := by
      change (S (-r)).re ≤ (S (-r)+(q:ℂ)*(zR-S (-r))).re
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
      have hPos := mul_nonneg hq.1 hg.le
      dsimp only [g] at hPos
      linarith only [hPos]
    linarith only [hRemote,hKRe,hRe]
  have hNo (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (p : ℝ) (hp : p ∈ Icc (-T-1) (-r))
      (hAway : 0 < q ∨ p < -r) : dysonConjugateIf e (K.path q) ≠ dysonConjugateIf f (C.leftArc.path p) := by
    by_cases hpCap : p ≤ -T
    · exact hCapNo q hq p ⟨hp.1,hpCap⟩
    · rw [C.left_radial p ⟨(lt_of_not_ge hpCap).le,hp.2⟩]
      exact hRadNo q hq p hp.2 hAway
  have hNear := real_projection_corner_signed_cauchy_integrable hr hg (by norm_num : (0:ℝ)<1/4)
    K.path S (by unfold K straightDysonContourArc;fun_prop) hS.measurable
    (fun q hq => (hKU q hq).le) (fun p _ => (hUpper p).le) hNearGap e f
  have hNearI : IntegrableOn F (Icc (0:ℝ) 1 ×ˢ Icc (-(8*r)) (-r)) (volume.prod volume) := by
    simpa only [F,IntegrableOn,Measure.prod_restrict] using hNear.1
  have hFC : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc (-T) (-(8*r))) := by
    apply (((continuous_dysonConjugateIf e).comp_continuousOn
      (K.continuousOn_path.comp continuousOn_fst (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (-T) (-(8*r))) => hp.1))).sub
      ((continuous_dysonConjugateIf f).comp_continuousOn (hS.continuousOn.comp continuousOn_snd (mapsTo_univ _ _)))).inv₀
    intro p hp
    exact sub_ne_zero.mpr (signed_ne_of_upper_ne (hKU _ hp.1).le (hUpper _).le (hFarNo _ hp.1 _ hp.2.2) e f)
  have hFarI : IntegrableOn F (Icc (0:ℝ) 1 ×ˢ Icc (-T) (-(8*r))) (volume.prod volume) :=
    hFC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hRadSub : Icc (0:ℝ) 1 ×ˢ Icc (-T) (-r) ⊆
      (Icc (0:ℝ) 1 ×ˢ Icc (-(8*r)) (-r)) ∪ (Icc (0:ℝ) 1 ×ˢ Icc (-T) (-(8*r))) := by
    intro p hp
    rcases le_total p.2 (-(8*r)) with h|h
    · exact Or.inr ⟨hp.1,hp.2.1,h⟩
    · exact Or.inl ⟨hp.1,h,hp.2.2⟩
  have hRadI : IntegrableOn F (Icc (0:ℝ) 1 ×ˢ Icc (-T) (-r)) (volume.prod volume) := (hNearI.union hFarI).mono_set hRadSub
  have hRadActualI : IntegrableOn FC (Icc (0:ℝ) 1 ×ˢ Icc (-T) (-r)) (volume.prod volume) :=
    hRadI.congr_fun (fun p hp => by dsimp only [F,FC];rw [C.left_radial p.2 hp.2]) (measurableSet_Icc.prod measurableSet_Icc)
  have hCapC : ContinuousOn C.leftArc.path (Icc (-T-1) (-T)) :=
    C.leftArc.continuousOn_path.mono (Icc_subset_Icc le_rfl (by linarith only [C.order]))
  have hCapFC : ContinuousOn FC (Icc (0:ℝ) 1 ×ˢ Icc (-T-1) (-T)) := by
    apply (((continuous_dysonConjugateIf e).comp_continuousOn
      (K.continuousOn_path.comp continuousOn_fst (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (-T-1) (-T)) => hp.1))).sub
      ((continuous_dysonConjugateIf f).comp_continuousOn (hCapC.comp continuousOn_snd (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (-T-1) (-T)) => hp.2)))).inv₀
    intro p hp
    exact sub_ne_zero.mpr (hCapNo _ hp.1 _ hp.2)
  have hCapI : IntegrableOn FC (Icc (0:ℝ) 1 ×ˢ Icc (-T-1) (-T)) (volume.prod volume) :=
    hCapFC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hUnion := hCapI.union hRadActualI
  have hUnionSet : (Icc (0:ℝ) 1 ×ˢ Icc (-T-1) (-T)) ∪ (Icc (0:ℝ) 1 ×ˢ Icc (-T) (-r))=
      Icc (0:ℝ) 1 ×ˢ Icc (-T-1) (-r) := by
    rw [←prod_union,Icc_union_Icc_eq_Icc (by linarith : -T-1 ≤ -T) (by linarith only [C.order])]
  rw [hUnionSet,IntegrableOn,←Measure.prod_restrict] at hUnion
  have hMem : ∀ᵐ p : ℝ×ℝ ∂μ,p ∈ Icc (0:ℝ) 1 ×ˢ Icc (-T-1) (-r) := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hNeCut : ∀ᵐ p : ℝ×ℝ ∂μ,p.2 ≠ -r := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_of_ae (by simpa only [Set.mem_singleton_iff] using (Set.countable_singleton (-r)).ae_notMem (volume : Measure ℝ)))
  refine ⟨hUnion,?_,hNo⟩
  filter_upwards [hMem,hNeCut] with p hp hNe
  exact hNo _ hp.1 _ hp.2 (Or.inr (lt_of_le_of_ne hp.2.2 hNe))

end
end AggarwalHuang
