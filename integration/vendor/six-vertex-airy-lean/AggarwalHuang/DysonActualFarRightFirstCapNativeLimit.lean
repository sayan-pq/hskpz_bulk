import AggarwalHuang.DysonActualFarLeftSecondCapNativeLimitMetadata
import AggarwalHuang.CapProductSecondNegation

/-! # Actual right first-cap limits from source reflection -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

private theorem measurable_combined_cap_pullback
    (K : ℂ × ℂ → ℂ) (hK : Measurable K) (U : ℝ) (S : ℝ → ℂ)
    (hS : Continuous S) (e f sw : Bool) :
    Measurable (fun p : ℝ×ℝ =>
      (dysonConjugateIf e I*dysonConjugateIf f (deriv S p.2))*
      K (if sw then (dysonConjugateIf f (S p.2),dysonConjugateIf e ((U:ℂ)+(p.1:ℂ)*I)) else
        (dysonConjugateIf e ((U:ℂ)+(p.1:ℂ)*I),dysonConjugateIf f (S p.2)))) := by
  have hLine : Continuous (fun p : ℝ×ℝ => (U:ℂ)+(p.1:ℂ)*I) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have hPair : Measurable (fun p : ℝ×ℝ =>
      (dysonConjugateIf e ((U:ℂ)+(p.1:ℂ)*I),dysonConjugateIf f (S p.2))) :=
    ((continuous_dysonConjugateIf e).comp hLine).measurable.prodMk
      (((continuous_dysonConjugateIf f).comp hS).measurable.comp measurable_snd)
  have hD : Measurable (fun p : ℝ×ℝ => dysonConjugateIf e I*dysonConjugateIf f (deriv S p.2)) :=
    measurable_const.mul ((continuous_dysonConjugateIf f).measurable.comp ((measurable_deriv S).comp measurable_snd))
  cases sw
  · exact hD.mul (hK.comp hPair)
  · exact hD.mul (hK.comp (hPair.snd.prodMk hPair.fst))

theorem measurable_dysonCombinedVerticalCapKernel {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL U : ℝ)
    (S : ℝ → ℂ) (hS : Continuous S) (e f first : Bool) :
    Measurable ((if first then dysonCombinedFirstVerticalCapKernel else dysonCombinedSecondVerticalCapKernel)
      x GA GB t a b cR cL U S e f) := by
  cases first
  · exact measurable_combined_cap_pullback
      (fun z : ℂ × ℂ => dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z.1 z.2)
      (measurable_dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL)
      U S hS e f true
  · exact measurable_combined_cap_pullback
      (fun z : ℂ × ℂ => dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z.1 z.2)
      (measurable_dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL)
      U S hS e f false

theorem bounded_graph_signed_vertical_cap_avoiding
    (G : VerticalGraph) {B U : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B) (hU : B < U)
    (e : Bool) (y : ℝ) :
    (G.path (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)).im).re ≠
      (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)).re := by
  have hR : (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)).re=U := by cases e <;> simp [dysonConjugateIf]
  have h := (le_abs_self (G.path (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)).im).re).trans (hB _)
  rw [hR]
  exact (h.trans_lt hU).ne

theorem dyson_far_radial_signed_graph_avoiding {m : ℕ}
    (x : Fin (m+1) → ℝ) {t ug vg us vs A P : ℝ}
    (ht : 0 < t) (hvg : 0 < vg) (hvs : 0 < vs)
    (hMg : dysonHeightMass x ug vg=t⁻¹) (hMs : dysonHeightMass x us vs=t⁻¹)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hg : |dysonGraphEdge t x ug vg| ≤ P) (hs : |dysonGraphEdge t x us vs| ≤ P)
    (hShift : |dysonGraphEdge t x ug vg-dysonGraphEdge t x us vs| ≤ (10000*P^10)⁻¹)
    (D : DysonBoundedDescentGraphMetadata x t ug vg)
    (S : ℝ → ℂ) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x us vs) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x us vs) x (stieltjesSpectralPoint us vs)+
        ((‖dysonSaddleHessian x us vs‖*r^2/2:ℝ):ℂ))
    (left f : Bool) {r : ℝ} (hr : r ∈ radialFarArm (dysonResidueRadialCutoff x us vs P) left) :
    (D.graph.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re := by
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hR,hScale⟩ := dysonResidueRadialCutoff_properties x us hvs hP0
  have hAbs : dysonResidueRadialCutoff x us vs P ≤ |r| := by
    cases left
    · exact (le_of_lt hr).trans (le_abs_self _)
    · have hr' : r < -dysonResidueRadialCutoff x us vs P := hr
      exact (show dysonResidueRadialCutoff x us vs P ≤ -r by linarith only [hr']).trans (neg_le_abs _)
  have hSq := pow_le_pow_left₀ hR.le hAbs 2
  rw [sq_abs] at hSq
  have hCut : (P^2)⁻¹ ≤ ‖dysonSaddleHessian x us vs‖*r^2/2 := by
    rw [←hScale]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (norm_nonneg _)) (by norm_num)
  have hNe := dyson_mixed_radial_graph_ne_of_phase_cutoff x ht hvg hvs hMg hMs hP hN hT hInv
    hA hAP hX hg hs hShift D.graph D.phase S hUpper hPhase hCut
  cases f
  · exact hNe
  · simpa only [dysonConjugateIf,if_true,Complex.conj_im,D.reflection,Complex.conj_re] using hNe

theorem radial_far_arm_neg_preimage (R : ℝ) (left : Bool) :
    (fun r : ℝ => -r) ⁻¹' radialFarArm R (!left)=radialFarArm R left := by
  ext r
  cases left <;> simp [radialFarArm]

theorem neg_conjugate_radial_phase {n : ℕ} (x : Fin n → ℝ) {t u v : ℝ}
    (hv : 0 < v) (S : ℝ → ℂ) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (r : ℝ) :
    finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u) v) (fun i => -x i) (-conj (S (-r)))=
      finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u) v) (fun i => -x i)
        (stieltjesSpectralPoint (-u) v)+((‖dysonSaddleHessian (fun i => -x i) (-u) v‖*r^2/2:ℝ):ℂ) := by
  have hs : 0 < (stieltjesSpectralPoint u v).im := by simpa only [stieltjesSpectralPoint_im] using hv
  have hPoint : stieltjesSpectralPoint (-u) v= -conj (stieltjesSpectralPoint u v) := by
    simp only [stieltjesSpectralPoint,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  rw [dysonGraphEdge_neg_source,hPoint,finiteDysonPhase_neg_conj_source x t _ (hUpper (-r)),
    finiteDysonPhase_neg_conj_source x t _ hs,hPhase,dysonSaddleHessian_neg_source,Complex.norm_conj]
  simp only [map_add,Complex.conj_ofReal,neg_sq]
  ring

theorem dyson_actual_far_right_first_cap_native_mass_tendsto_zero_of_metadata {m : ℕ}
    (x : Fin (m+1) → ℝ) {t ua va ub vb A P : ℝ}
    (ht : 0 < t) (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va=t⁻¹) (hMassb : dysonHeightMass x ub vb=t⁻¹)
    (ka : ℕ)
    (hBanda : |(finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)).im-
      Real.pi*((ka:ℝ)+1/2)| ≤ 1/4)
    (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hTime : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x ua va| ≤ P) (hb : |dysonGraphEdge t x ub vb| ≤ P)
    (hab : dysonGraphEdge t x ub vb ≤ dysonGraphEdge t x ua va)
    (hShift : |dysonGraphEdge t x ua va-dysonGraphEdge t x ub vb| ≤ (10000*P^10)⁻¹)
    (DA : DysonBoundedDescentGraphMetadata x t ua va)
    (DB : DysonBoundedDescentGraphMetadata x t ub vb)
    (Se : ℝ → ℂ) (hSe : Continuous Se) (hSeU : ∀ r,0 < (Se r).im)
    (hSeP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ub vb) x (Se r)=
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)+
        ((‖dysonSaddleHessian x ub vb‖*r^2/2:ℝ):ℂ))
    (hSeRight : Tendsto (fun r => (Se r).re) atTop atTop)
    (So : ℝ → ℂ) (hSoD : Differentiable ℝ So) (hSoDC : Continuous (deriv So))
    (hSo0 : So 0=stieltjesSpectralPoint ua va) (hSoU : ∀ r,0 < (So r).im)
    (hSoP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ua va) x (So r)=
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
        ((‖dysonSaddleHessian x ua va‖*r^2/2:ℝ):ℂ))
    (hSoLeft : Tendsto (fun r => (So r).re) atBot atBot)
    (hSoRight : Tendsto (fun r => (So r).re) atTop atTop)
    (cR cL : ℝ → ℝ)
    (hLines : ∀ᶠ T in atTop,cL T < (Se T).re ∧ (Se T).re < cR T ∧
      ∀ r ∈ Icc (-T) T,cL T < (So r).re ∧ (So r).re < cR T)
    (outerLeft e f : Bool) :
    let Z := fun T => Se T
    let J := fun T => radialFarArm (dysonResidueRadialCutoff x ua va P) outerLeft ∩
      Icc (-T) T ∩ {r | (So r).re ≤ (Z T).re/2}
    let μ := fun T => (volume.restrict (Icc 0 (Z T).im)).prod (volume.restrict (J T))
    let F := fun T => dysonCombinedFirstVerticalCapKernel x DA.graph DB.graph t
      (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T) (Z T).re So e f
    (∀ᶠ T in atTop,Integrable (F T) (μ T)) ∧
    Tendsto (fun T => ∫ p,‖F T p‖ ∂μ T) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ p,F T p ∂μ T) atTop (𝓝 0) := by
  intro Z J μ F
  let xm := fun i => -x i
  let SeM := fun r => -conj (Se (-r))
  let SoM := fun r => -conj (So (-r))
  let R := dysonResidueRadialCutoff x ua va P
  let ZM := fun T => SeM (-T)
  let JM := fun T => radialFarArm R (!outerLeft) ∩ Icc (-T) T ∩
    {r | (ZM T).re/2 ≤ (SoM r).re}
  let FM := fun T => dysonCombinedSecondVerticalCapKernel xm DB.graph.negConj DA.graph.negConj t
    (-dysonGraphEdge t x ub vb) (-dysonGraphEdge t x ua va) (-cL T) (-cR T) (ZM T).re SoM e f
  have hMa : dysonHeightMass xm (-ua) va=t⁻¹ := by simpa only [xm,dysonHeightMass_neg_source] using hMassa
  have hMb : dysonHeightMass xm (-ub) vb=t⁻¹ := by simpa only [xm,dysonHeightMass_neg_source] using hMassb
  have hBandM := dyson_saddle_quarter_band_neg_source x ht hva hMassa hX ka hBanda
  have hSeMC : Continuous SeM := (Complex.continuous_conj.comp (hSe.comp continuous_neg)).neg
  have hSeMU : ∀ r,0 < (SeM r).im := fun r => by simpa only [SeM,Complex.neg_im,Complex.conj_im,neg_neg] using hSeU (-r)
  have hSeMP := neg_conjugate_radial_phase x hvb Se hSeU hSeP
  have hSeML : Tendsto (fun r => (SeM r).re) atBot atBot := by
    have h := tendsto_neg_atTop_atBot.comp (hSeRight.comp tendsto_neg_atBot_atTop)
    simpa only [SeM,Function.comp_def,Complex.neg_re,Complex.conj_re] using h
  have hSoMD : Differentiable ℝ SoM :=
    (Complex.conjCLE.differentiable.comp (hSoD.comp differentiable_neg)).neg
  have hSoMDC : Continuous (deriv SoM) := by
    have hEq : deriv SoM=fun r => conj (deriv So (-r)) := funext (negConj_radial_deriv So hSoD)
    rw [hEq]
    exact Complex.continuous_conj.comp (hSoDC.comp continuous_neg)
  have hSoM0 : SoM 0=stieltjesSpectralPoint (-ua) va := by
    simp only [SoM,neg_zero,hSo0,stieltjesSpectralPoint,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  obtain ⟨_,hSoMU,hSoMP,hSoMR,hSoML⟩ := dyson_neg_conjugate_radial_phase_and_ends x hva So hSoD.continuous hSoU hSoP hSoRight hSoLeft
  have hLinesM : ∀ᶠ T in atTop,(-cR T) < (SeM (-T)).re ∧ (SeM (-T)).re < -cL T ∧
      ∀ r ∈ Icc (-T) T,(-cR T) < (SoM r).re ∧ (SoM r).re < -cL T := by
    filter_upwards [hLines] with T hT
    simp only [SeM,SoM,neg_neg,Complex.neg_re,Complex.conj_re]
    refine ⟨by linarith only [hT.2.1],by linarith only [hT.1],?_⟩
    intro r hr
    have h := hT.2.2 (-r) ⟨by linarith only [hr.2],by linarith only [hr.1]⟩
    exact ⟨by linarith only [h.2],by linarith only [h.1]⟩
  have hLeft := dyson_actual_far_left_second_cap_native_mass_tendsto_zero_of_metadata xm ht hvb hva hMb hMa
    ((m+1)-(ka+1)) hBandM hP hN hTime hInv hA hAP
    (fun i => by simpa only [xm,abs_neg] using hX i)
    (by simpa only [xm,dysonGraphEdge_neg_source,abs_neg] using hb)
    (by simpa only [xm,dysonGraphEdge_neg_source,abs_neg] using ha)
    (by simpa only [xm,dysonGraphEdge_neg_source,neg_le_neg_iff] using hab)
    (by simpa only [xm,dysonGraphEdge_neg_source,neg_sub_neg,abs_sub_comm] using hShift)
    (DB.negConj hvb) (DA.negConj hva) SeM hSeMC hSeMU hSeMP hSeML
    SoM hSoMD hSoMDC hSoM0 hSoMU hSoMP hSoML hSoMR
    (fun T => -cL T) (fun T => -cR T) hLinesM (!outerLeft) e f
  have hLeft' : (∀ᶠ T in atTop,Integrable (FM T)
      ((volume.restrict (Icc 0 (Z T).im)).prod (volume.restrict (JM T)))) ∧
      Tendsto (fun T => ∫ p,‖FM T p‖ ∂((volume.restrict (Icc 0 (Z T).im)).prod (volume.restrict (JM T)))) atTop (𝓝 0) := by
    constructor
    · simpa only [FM,JM,ZM,Z,SeM,neg_neg,Complex.neg_im,Complex.conj_im,xm,
        DysonBoundedDescentGraphMetadata.negConj,dysonGraphEdge_neg_source,
        dysonResidueRadialCutoff,dysonSaddleHessian_neg_source,Complex.norm_conj,R] using hLeft.1
    · simpa only [FM,JM,ZM,Z,SeM,neg_neg,Complex.neg_im,Complex.conj_im,xm,
        DysonBoundedDescentGraphMetadata.negConj,dysonGraphEdge_neg_source,
        dysonResidueRadialCutoff,dysonSaddleHessian_neg_source,Complex.norm_conj,R] using hLeft.2.1
  have hJ (T : ℝ) : (fun r : ℝ => -r) ⁻¹' JM T=J T := by
    ext r
    have hArm := congrArg (fun S : Set ℝ => r ∈ S) (radial_far_arm_neg_preimage R outerLeft)
    simp only [mem_preimage] at hArm
    simp only [mem_preimage,JM,J,ZM,Z,SeM,SoM,neg_neg,Complex.neg_re,Complex.conj_re,
      mem_inter_iff,mem_Icc,mem_setOf_eq,and_assoc]
    rw [hArm]
    constructor <;> rintro ⟨hA,hLo,hHi,hG⟩
    · exact ⟨hA,by linarith only [hHi],by linarith only [hLo],by linarith only [hG]⟩
    · exact ⟨hA,by linarith only [hHi],by linarith only [hLo],by linarith only [hG]⟩
  have hJM (T : ℝ) : MeasurableSet (JM T) :=
    ((measurableSet_radialFarArm R (!outerLeft)).inter measurableSet_Icc).inter
      (measurableSet_le measurable_const (Complex.continuous_re.comp hSoMD.continuous).measurable)
  have hOffA (r : ℝ) (hr : r ∈ radialFarArm R outerLeft) :
      (DA.graph.path (dysonConjugateIf f (So r)).im).re ≠ (dysonConjugateIf f (So r)).re :=
    dyson_far_radial_signed_graph_avoiding x ht hva hva hMassa hMassa (by linarith only [hP]) hN hTime hInv
      hA hAP hX ha ha (by rw [sub_self,abs_zero];positivity) DA So hSoU hSoP outerLeft f hr
  have hOffB (r : ℝ) (hr : r ∈ radialFarArm R outerLeft) :
      (DB.graph.path (dysonConjugateIf f (So r)).im).re ≠ (dysonConjugateIf f (So r)).re :=
    dyson_far_radial_signed_graph_avoiding x ht hvb hva hMassb hMassa (by linarith only [hP]) hN hTime hInv
      hA hAP hX hb ha (by simpa only [abs_sub_comm] using hShift) DB So hSoU hSoP outerLeft f hr
  have hLargeA : ∀ᶠ T in atTop,DA.realBound < (Z T).re := hSeRight.eventually_gt_atTop DA.realBound
  have hLargeB : ∀ᶠ T in atTop,DB.realBound < (Z T).re := hSeRight.eventually_gt_atTop DB.realBound
  have hData : ∀ᶠ T in atTop,Integrable (F T) (μ T) ∧
      (∫ p,‖F T p‖ ∂μ T)=∫ p,‖FM T p‖ ∂((volume.restrict (Icc 0 (Z T).im)).prod (volume.restrict (JM T))) := by
    filter_upwards [hLeft'.1,hLargeA,hLargeB,hLines] with T hI hLA hLB hLine
    have hMeas : AEStronglyMeasurable (F T) (μ T) :=
      (measurable_dysonCombinedVerticalCapKernel x DA.graph DB.graph t _ _ _ _ _ So hSoD.continuous e f true).aestronglyMeasurable
    have hNorm : ∀ᵐ p : ℝ×ℝ ∂μ T,‖F T p‖=‖FM T (p.1,-p.2)‖ := by
      have hJMeas : MeasurableSet (J T) := by rw [←hJ T];exact (hJM T).preimage measurable_neg
      have hMem : ∀ᵐ p : ℝ×ℝ ∂μ T,p.2 ∈ J T :=
        (Measure.ae_prod_iff_ae_ae (hJMeas.preimage measurable_snd)).2
          (ae_of_all _ fun _ => ae_restrict_mem hJMeas)
      filter_upwards [hMem] with p hp
      have h := norm_dysonCombinedCapKernel_neg_conj_source x DA.graph DB.graph t
        (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T)
        (Z T).re So hSoD e f true p.1 p.2
        (bounded_graph_signed_vertical_cap_avoiding DA.graph DA.bounded_re hLA e p.1)
        (hOffA p.2 hp.1.1)
        (bounded_graph_signed_vertical_cap_avoiding DB.graph DB.bounded_re hLB e p.1)
        (hOffB p.2 hp.1.1) (ne_of_gt hLine.2.1) (ne_of_gt (hLine.2.2 p.2 hp.1.2).2)
        (ne_of_lt hLine.1) (ne_of_lt (hLine.2.2 p.2 hp.1.2).1)
      simpa only [F,FM,xm,SoM,ZM,SeM,Z,neg_neg,Complex.neg_re,Complex.conj_re,if_true] using h.symm
    have h := cap_product_second_negation_integrable_integral_norm
      (volume.restrict (Icc 0 (Z T).im)) (JM T) (hJM T) (F T) (FM T) hI
      (by simpa only [hJ T] using hMeas) (by simpa only [hJ T] using hNorm)
    simpa only [hJ T,μ] using h
  have hMass : Tendsto (fun T => ∫ p,‖F T p‖ ∂μ T) atTop (𝓝 0) :=
    hLeft'.2.congr' (hData.mono fun _ h => h.2.symm)
  exact ⟨hData.mono fun _ h => h.1,hMass,
    squeeze_zero_norm' (Eventually.of_forall fun _ => norm_integral_le_integral_norm _) hMass⟩

end
end AggarwalHuang
