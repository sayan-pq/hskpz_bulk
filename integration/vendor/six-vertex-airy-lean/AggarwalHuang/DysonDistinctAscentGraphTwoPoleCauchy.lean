import AggarwalHuang.DysonDistinctAscentCauchyReciprocity
import AggarwalHuang.GaussianGraphCauchyMeasurable
import AggarwalHuang.VerticalGraphCompactArcFubini
import AggarwalHuang.DysonCovarianceCrossResidueAlgebra
import AggarwalHuang.DysonNativeNinePieceIntegral

/-! # Genuine graph-two-pole Cauchy integrability on distinct ascent arcs -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem VerticalGraph.exists_gaussian_twoPole_compact_arcs_bound {a b c d : ℝ}
    (G : VerticalGraph) {L M : ℝ} (hL : ∀ y,|(G.path y).re| ≤ L)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hGU : ∀ q ∈ Icc a b,∀ y,G.path y ≠ U.path q)
    (hGV : ∀ r ∈ Icc c d,∀ y,G.path y ≠ V.path r)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ q ∈ Icc a b,∀ r ∈ Icc c d,
      ‖gaussianTwoPoleGraphIntegral G p t E (U.path q) (V.path r)‖ ≤ C := by
  obtain ⟨K₁,hK₁,hInv₁⟩ := G.exists_inverse_norm_bound_compact_arc U hGU
  obtain ⟨K₂,hK₂,hInv₂⟩ := G.exists_inverse_norm_bound_compact_arc V hGV
  let N := fun y => G.velocity y*gaussianInverseHeatIntegrand p t E (G.path y)
  have hN : Integrable N := G.integrable_gaussian_numerator hL hVel hM p ht E
  let C := (∫ y,‖N y‖)*(K₁*K₂)
  refine ⟨C,mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (by positivity),?_⟩
  intro q hq r hr
  have hBound (y : ℝ) :
      ‖G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/
        ((G.path y-U.path q)*(G.path y-V.path r)))‖ ≤ ‖N y‖*(K₁*K₂) := by
    simp only [div_eq_mul_inv,mul_inv_rev,norm_mul]
    have h := mul_le_mul (hInv₁ q hq y) (hInv₂ r hr y) (norm_nonneg _) (by linarith only [hK₁])
    dsimp only [N]
    simp only [norm_mul]
    have h' := mul_le_mul_of_nonneg_left h
      (mul_nonneg (norm_nonneg (G.velocity y)) (norm_nonneg (gaussianInverseHeatIntegrand p t E (G.path y))))
    convert h' using 1; ring
  exact (norm_integral_le_of_norm_le (hN.norm.mul_const (K₁*K₂)) (ae_of_all _ hBound)).trans_eq
    (integral_mul_const (K₁*K₂) (fun y => ‖N y‖))

theorem VerticalGraph.integrable_gaussian_twoPole_cauchy_weighted_arcs {a b c d : ℝ}
    (G : VerticalGraph) {L M : ℝ} (hL : ∀ y,|(G.path y).re| ≤ L)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUV : ContinuousOn U.velocity (Icc a b)) (hVV : ContinuousOn V.velocity (Icc c d))
    (hGU : ∀ q ∈ Icc a b,∀ y,G.path y ≠ U.path q)
    (hGV : ∀ r ∈ Icc c d,∀ y,G.path y ≠ V.path r)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (Q : ℂ × ℂ → ℂ)
    (hQC : ContinuousOn Q ((U.path '' Icc a b) ×ˢ (V.path '' Icc c d)))
    (hBase : Integrable (fun w : ℝ × ℝ => (U.path w.1-V.path w.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)))) :
    Integrable (fun w : ℝ × ℝ => U.velocity w.1*V.velocity w.2*Q (U.path w.1,V.path w.2)*
      gaussianTwoPoleGraphIntegral G p t E (U.path w.1) (V.path w.2)/(U.path w.1-V.path w.2))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  let J := Icc a b ×ˢ Icc c d
  let ν := ((volume : Measure ℝ).prod volume).restrict J
  let T := fun w : ℝ × ℝ => U.velocity w.1*V.velocity w.2*Q (U.path w.1,V.path w.2)
  have hPathC : ContinuousOn (fun w : ℝ × ℝ => (U.path w.1,V.path w.2)) J :=
    (U.continuousOn_path.comp continuousOn_fst (fun w (hw : w ∈ J) => hw.1)).prodMk
      (V.continuousOn_path.comp continuousOn_snd (fun w (hw : w ∈ J) => hw.2))
  have hTC : ContinuousOn T J :=
    ((hUV.comp continuousOn_fst (fun w (hw : w ∈ J) => hw.1)).mul
      (hVV.comp continuousOn_snd (fun w (hw : w ∈ J) => hw.2))).mul
      (hQC.comp hPathC (fun w hw => ⟨mem_image_of_mem _ hw.1,mem_image_of_mem _ hw.2⟩))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hTC.norm
  obtain ⟨C,hC,hBound⟩ := G.exists_gaussian_twoPole_compact_arcs_bound hL hVel hM U V hGU hGV p ht E
  let PU := (Icc a b).piecewise U.path (fun _ => 0)
  let PV := (Icc c d).piecewise V.path (fun _ => 0)
  have hPU : Measurable PU := U.continuousOn_path.measurable_piecewise continuousOn_const measurableSet_Icc
  have hPV : Measurable PV := V.continuousOn_path.measurable_piecewise continuousOn_const measurableSet_Icc
  let JG : ℂ × ℂ → ℂ := fun z => gaussianTwoPoleGraphIntegral G p t E z.1 z.2
  have hJG : Measurable JG := G.measurable_gaussian_twoPole_integral p t E
  have hJM : Measurable (fun w : ℝ × ℝ => JG (PU w.1,PV w.2)) :=
    hJG.comp ((hPU.comp measurable_fst).prodMk (hPV.comp measurable_snd))
  have hJAE : AEStronglyMeasurable
      (fun w : ℝ × ℝ => gaussianTwoPoleGraphIntegral G p t E (U.path w.1) (V.path w.2)) ν := by
    change AEStronglyMeasurable (fun w : ℝ × ℝ => JG (U.path w.1,V.path w.2)) ν
    apply hJM.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with w hw
    simp only [PU,PV,piecewise_eq_of_mem _ _ _ hw.1,piecewise_eq_of_mem _ _ _ hw.2]
  have hMeas : AEStronglyMeasurable
      (fun w : ℝ × ℝ => T w*gaussianTwoPoleGraphIntegral G p t E (U.path w.1) (V.path w.2)) ν :=
    (hTC.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).mul hJAE
  have hBase' : Integrable (fun w : ℝ × ℝ => (U.path w.1-V.path w.2)⁻¹) ν := by
    simpa only [ν,J,Measure.prod_restrict] using hBase
  have hBoundAE : ∀ᵐ w : ℝ × ℝ ∂ν,
      ‖T w*gaussianTwoPoleGraphIntegral G p t E (U.path w.1) (V.path w.2)‖ ≤ (max B 0)*C := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with w hw
    rw [norm_mul]
    exact mul_le_mul ((hB (mem_image_of_mem _ hw)).trans (le_max_left _ _))
      (hBound w.1 hw.1 w.2 hw.2) (norm_nonneg _) (le_max_right _ _)
  have hI := hBase'.mul_bdd hMeas hBoundAE
  simpa only [T,ν,J,div_eq_mul_inv,Measure.prod_restrict,mul_comm,mul_left_comm,mul_assoc] using hI

theorem DysonContourArc.integrable_compact_cauchy_of_avoiding {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hNo : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,U.path q ≠ V.path r) :
    Integrable (fun w : ℝ × ℝ => (U.path w.1-V.path w.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  rw [Measure.prod_restrict]
  have hC : ContinuousOn (fun w : ℝ × ℝ => (U.path w.1-V.path w.2)⁻¹) (Icc a b ×ˢ Icc c d) :=
    ((U.continuousOn_path.comp continuousOn_fst (fun w (hw : w ∈ Icc a b ×ˢ Icc c d) => hw.1)).sub
      (V.continuousOn_path.comp continuousOn_snd (fun w (hw : w ∈ Icc a b ×ˢ Icc c d) => hw.2))).inv₀
      (fun w hw => sub_ne_zero.mpr (hNo w.1 hw.1 w.2 hw.2))
  exact hC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem DysonContourArc.integrable_reflected_cauchy_from_upper {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUU : ∀ q ∈ Icc a b,0 < (U.path q).im) (hVU : ∀ r ∈ Icc c d,0 < (V.path r).im)
    (hBase : Integrable (fun w : ℝ × ℝ => (U.path w.1-V.path w.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)))) (e f : Bool) :
    Integrable (fun w : ℝ × ℝ =>
      ((if e then U.conjugate else U).path w.1-(if f then V.conjugate else V).path w.2)⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  cases e <;> cases f
  · exact hBase
  · apply U.integrable_compact_cauchy_of_avoiding V.conjugate
    intro q hq r hr he
    have h := congrArg Complex.im he
    change (U.path q).im= -(V.path r).im at h
    linarith only [h,hUU q hq,hVU r hr]
  · apply U.conjugate.integrable_compact_cauchy_of_avoiding V
    intro q hq r hr he
    have h := congrArg Complex.im he
    change -(U.path q).im=(V.path r).im at h
    linarith only [h,hUU q hq,hVU r hr]
  · have hConj := Complex.conjCLE.toContinuousLinearMap.integrable_comp hBase
    apply hConj.congr
    exact ae_of_all _ fun w => by
      change conj ((U.path w.1-V.path w.2)⁻¹)=(conj (U.path w.1)-conj (V.path w.2))⁻¹
      rw [map_inv₀,map_sub]

def gaussianGraphCauchyMultiplier {n : ℕ} (x : Fin n → ℝ) (t E₁ E₂ δ : ℝ)
    (p₁ p₂ : ℕ) (z : ℂ × ℂ) : ℂ :=
  Complex.exp ((δ:ℂ)*(z.1-z.2))/
    ((gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E₁ z.1)^p₁*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E₂ z.2)^p₂)

theorem measurable_gaussianGraphCauchyMultiplier {n : ℕ} (x : Fin n → ℝ)
    (t E₁ E₂ δ : ℝ) (p₁ p₂ : ℕ) : Measurable (gaussianGraphCauchyMultiplier x t E₁ E₂ δ p₁ p₂) := by
  unfold gaussianGraphCauchyMultiplier
  have hF₁ := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E₁).continuous.measurable
  have hF₂ := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E₂).continuous.measurable
  exact (Complex.measurable_exp.comp (measurable_const.mul (measurable_fst.sub measurable_snd))).div
    (((hF₁.comp measurable_fst).pow_const p₁).mul ((hF₂.comp measurable_snd).pow_const p₂))

theorem continuousOn_gaussianGraphCauchyMultiplier_nonreal {n : ℕ} (x : Fin n → ℝ)
    (t E₁ E₂ δ : ℝ) (p₁ p₂ : ℕ) :
    ContinuousOn (gaussianGraphCauchyMultiplier x t E₁ E₂ δ p₁ p₂)
      {z : ℂ × ℂ | z.1.im ≠ 0 ∧ z.2.im ≠ 0} := by
  have hF₁ := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E₁).continuous
  have hF₂ := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E₂).continuous
  apply (Complex.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_snd))).continuousOn.div
    (((hF₁.comp continuous_fst).pow p₁).mul ((hF₂.comp continuous_snd).pow p₂)).continuousOn
  intro z hz
  exact mul_ne_zero
    (pow_ne_zero p₁ (gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E₁ z.1
      (fun i he => hz.1 (by rw [he,Complex.ofReal_im]))))
    (pow_ne_zero p₂ (gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E₂ z.2
      (fun i he => hz.2 (by rw [he,Complex.ofReal_im]))))

theorem dyson_distinct_ascent_graph_twoPole_cauchy_integrable
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b c d : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (Egraph Eleft Eright δ : ℝ) (pLeft pRight : ℕ) (G : VerticalGraph) {L M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ L) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (hGW : ∀ q ∈ Icc a b,
      (G.path (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).im).re ≠
        (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re)
    (hGZ : ∀ r ∈ Icc c d,
      (G.path (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).im).re ≠
        (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).re) :
    let A := dysonGlobalAscentArc x ht hv₁ hMass₁ W hWUpper hWPhase ha hab
    let B := dysonGlobalAscentArc x ht hv₂ hMass₂ Z hZUpper hZPhase hc hcd
    let K := fun z v => gaussianGraphCauchyMultiplier x t Eleft Eright δ pLeft pRight (z,v)*
      gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t Egraph z v/(z-v)
    ∀ e f : Bool,
      Integrable (dysonNativeProductKernel (if e then A.conjugate else A) (if f then B.conjugate else B) K)
        ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) ∧
      Integrable (dysonNativeProductKernel (if e then A.conjugate else A) (if f then B.conjugate else B) K)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  intro A B K e f
  obtain ⟨hBase,-,-⟩ := dyson_distinct_ascent_finite_cauchy_integrable_and_ae_noncollision
    x ht hv₁ hv₂ hMass₁ hMass₂ hObs W Z hWUpper hZUpper hWPhase hZPhase ha hab hc hcd
  have hAV : ContinuousOn A.velocity (Icc a b) :=
    (continuousOn_positiveCurveExtension_steep_velocity x ht hv₁ hMass₁ (σ:=1)
      (by norm_num) W hWUpper (fun q => by simpa only [Complex.ofReal_one,mul_one] using hWPhase q)).mono
        (fun q hq => ha.trans_le hq.1)
  have hBV : ContinuousOn B.velocity (Icc c d) :=
    (continuousOn_positiveCurveExtension_steep_velocity x ht hv₂ hMass₂ (σ:=1)
      (by norm_num) Z hZUpper (fun q => by simpa only [Complex.ofReal_one,mul_one] using hZPhase q)).mono
        (fun r hr => hc.trans_le hr.1)
  have hAU (q : ℝ) (hq : q ∈ Icc a b) : 0 < (A.path q).im := by
    have hq0 := ha.trans_le hq.1
    simpa only [A,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos W _ hq0]
      using hWUpper ⟨q,hq0⟩
  have hBU (r : ℝ) (hr : r ∈ Icc c d) : 0 < (B.path r).im := by
    have hr0 := hc.trans_le hr.1
    simpa only [B,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos Z _ hr0]
      using hZUpper ⟨r,hr0⟩
  let Ae := if e then A.conjugate else A
  let Bf := if f then B.conjugate else B
  have hAeV : ContinuousOn Ae.velocity (Icc a b) := by
    cases e
    · exact hAV
    · exact Complex.continuous_conj.comp_continuousOn hAV
  have hBfV : ContinuousOn Bf.velocity (Icc c d) := by
    cases f
    · exact hBV
    · exact Complex.continuous_conj.comp_continuousOn hBV
  have hAeIm (q : ℝ) (hq : q ∈ Icc a b) : (Ae.path q).im ≠ 0 := by
    cases e
    · exact (hAU q hq).ne'
    · exact neg_ne_zero.mpr (hAU q hq).ne'
  have hBfIm (r : ℝ) (hr : r ∈ Icc c d) : (Bf.path r).im ≠ 0 := by
    cases f
    · exact (hBU r hr).ne'
    · exact neg_ne_zero.mpr (hBU r hr).ne'
  have hGA (q : ℝ) (hq : q ∈ Icc a b) : (G.path (A.path q).im).re ≠ (A.path q).re := hGW q hq
  have hGB (r : ℝ) (hr : r ∈ Icc c d) : (G.path (B.path r).im).re ≠ (B.path r).re := hGZ r hr
  have hSepStar (z : ℂ) (hz : (G.path z.im).re ≠ z.re) :
      (G.path (conj z).im).re ≠ (conj z).re := by
    simpa only [Complex.conj_im,hReflection,Complex.conj_re] using hz
  have hGAe (q : ℝ) (hq : q ∈ Icc a b) : ∀ y,G.path y ≠ Ae.path q := by
    apply G.path_ne
    cases e
    · exact hGA q hq
    · exact hSepStar _ (hGA q hq)
  have hGBf (r : ℝ) (hr : r ∈ Icc c d) : ∀ y,G.path y ≠ Bf.path r := by
    apply G.path_ne
    cases f
    · exact hGB r hr
    · exact hSepStar _ (hGB r hr)
  have hQC : ContinuousOn (gaussianGraphCauchyMultiplier x t Eleft Eright δ pLeft pRight)
      ((Ae.path '' Icc a b) ×ˢ (Bf.path '' Icc c d)) := by
    apply (continuousOn_gaussianGraphCauchyMultiplier_nonreal x t Eleft Eright δ pLeft pRight).mono
    rintro ⟨z,v⟩ ⟨⟨q,hq,rfl⟩,⟨r,hr,rfl⟩⟩
    exact ⟨hAeIm q hq,hBfIm r hr⟩
  have hBaseSigned := A.integrable_reflected_cauchy_from_upper B hAU hBU hBase e f
  have hI := G.integrable_gaussian_twoPole_cauchy_weighted_arcs hBound hVel hM Ae Bf hAeV hBfV hGAe hGBf
    (dysonStartingPolynomial x) ht Egraph (gaussianGraphCauchyMultiplier x t Eleft Eright δ pLeft pRight)
    hQC hBaseSigned
  have hNative : Integrable (dysonNativeProductKernel Ae Bf K)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    apply hI.congr
    exact ae_of_all _ fun p => by
      dsimp only [dysonNativeProductKernel,K]
      simp only [div_eq_mul_inv]
      ring
  refine ⟨hNative,?_⟩
  rw [Measure.prod_restrict] at hNative ⊢
  have hSub : Ioc a b ×ˢ Ioc c d ⊆ Icc a b ×ˢ Icc c d :=
    fun p hp => ⟨⟨hp.1.1.le,hp.1.2⟩,⟨hp.2.1.le,hp.2.2⟩⟩
  exact hNative.mono_measure (Measure.restrict_mono hSub le_rfl)

end
end AggarwalHuang
