import AggarwalHuang.DysonFiniteLeftPrincipalCorrection

namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

def nativeFourReflectedDoubleIntegral {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (K : ℂ → ℂ → ℂ) : ℂ :=
  U.integral (fun z => V.integral (K z))-
    U.integral (fun z => V.conjugate.integral (K z))-
    U.conjugate.integral (fun z => V.integral (K z))+
    U.conjugate.integral (fun z => V.conjugate.integral (K z))

theorem DysonContourArc.double_integral_cross_coefficient_of_ae
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d) (K R E : ℂ → ℂ → ℂ) (α : ℂ)
    (hR : Integrable (dysonNativeProductKernel U V R)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hE : Integrable (dysonNativeProductKernel V U E)
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))))
    (hEq : ∀ᵐ p : ℝ×ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      K (U.path p.1) (V.path p.2)=α*(R (U.path p.1) (V.path p.2)+E (V.path p.2) (U.path p.1))) :
    Integrable (dysonNativeProductKernel U V K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) ∧
    U.integral (fun z => V.integral (K z))=
      α*(V.integral (fun v => U.integral (fun z => R z v))+
        U.integral (fun z => V.integral (fun v => E v z))) := by
  obtain ⟨hET,_⟩ := V.transpose_product_integrable_and_double_integral_eq U hcd hab E hE
  have hPoint : dysonNativeProductKernel U V K =ᵐ[
      (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))]
      (fun p => α*(dysonNativeProductKernel U V R p+
        dysonNativeProductKernel U V (fun z v => E v z) p)) := by
    filter_upwards [hEq] with p hp
    dsimp only [dysonNativeProductKernel]
    rw [hp]
    ring
  have hI : Integrable (dysonNativeProductKernel U V K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) :=
    ((hR.add hET).const_mul α).congr hPoint.symm
  refine ⟨hI,?_⟩
  rw [U.double_integral_eq_product V hab hcd K hI]
  have hAdd := integral_add hR hET
  rw [integral_congr_ae hPoint,integral_const_mul,hAdd,
    ←U.double_integral_eq_product V hab hcd R hR,
    ←U.double_integral_eq_product V hab hcd (fun z v => E v z) hET,
    (U.transpose_product_integrable_and_double_integral_eq V hab hcd R hR).2]

theorem nativeFourReflectedDoubleIntegral_eq_original_colored_pair_of_ae
    {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ) (G : VerticalGraph)
    {l₁ u₁ l₂ u₂ : ℝ} (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂)
    (hU : l₁ ≤ u₁) (hV : l₂ ≤ u₂) (K : ℂ → ℂ → ℂ) (α : ℂ)
    (hR : ∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V)
        (dysonRationalGraphCrossKernel x t a G))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hE : ∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then V.conjugate else V) (if f then U.conjugate else U)
        (dysonExponentialGraphCrossKernel x t a b G))
      ((volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁))))
    (hEq : ∀ e f : Bool,∀ᵐ p : ℝ×ℝ ∂((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))),
      K ((if e then U.conjugate else U).path p.1) ((if f then V.conjugate else V).path p.2)=
        α*(dysonRationalGraphCrossKernel x t a G
          ((if e then U.conjugate else U).path p.1) ((if f then V.conjugate else V).path p.2)+
          dysonExponentialGraphCrossKernel x t a b G
          ((if f then V.conjugate else V).path p.2) ((if e then U.conjugate else U).path p.1))) :
    (∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) K)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) ∧
    nativeFourReflectedDoubleIntegral U V K=α*nativeOriginalColoredGraphCrossPair x t a b G U V := by
  have hAll (e f : Bool) := (if e then U.conjugate else U).double_integral_cross_coefficient_of_ae
    (if f then V.conjugate else V) hU hV K _ _ α (hR e f) (hE f e) (hEq e f)
  refine ⟨fun e f => (hAll e f).1,?_⟩
  have h00 := (hAll false false).2
  have h01 := (hAll false true).2
  have h10 := (hAll true false).2
  have h11 := (hAll true true).2
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  unfold nativeFourReflectedDoubleIntegral
  rw [h00,h01,h10,h11,
    nativeOriginalColoredGraphCrossPair_eq_reflection_sum x t a b G U V hU hV hR hE]
  ring

theorem dyson_distinct_ascent_left_graph_residue_integrable_eq_principal_correction
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b c d : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hOrder : dysonGraphEdge t x u₁ v₁ < dysonGraphEdge t x u₂ v₂)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (G : VerticalGraph) {L M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ L) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (hWLeft : ∀ q ∈ Icc a b,
      (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re <
        (G.path (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).im).re)
    (hZLeft : ∀ r ∈ Icc c d,
      (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).re <
        (G.path (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).im).re)
    (GB : VerticalGraph) (hReflectB : ∀ y,GB.path (-y)=conj (GB.path y)) (cL : ℝ)
    (hWB : ∀ q ∈ Icc a b,
      (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re <
        (GB.path (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).im).re)
    (hZB : ∀ r ∈ Icc c d,
      (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).re <
        (GB.path (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).im).re)
    (hWL : ∀ q ∈ Icc a b,cL < (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re)
    (hZL : ∀ r ∈ Icc c d,cL < (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).re) :
    let E := dysonGraphEdge t x u₂ v₂
    let E' := dysonGraphEdge t x u₁ v₁
    let A := dysonGlobalAscentArc x ht hv₁ hMass₁ W hWUpper hWPhase ha hab
    let B := dysonGlobalAscentArc x ht hv₂ hMass₂ Z hZUpper hZPhase hc hcd
    let K := dysonCovarianceGraphResidueCrossOuterKernel x G GB t E E' cL
    (∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then A.conjugate else A) (if f then B.conjugate else B) K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) ∧
    nativeFourReflectedDoubleIntegral A B K=
      -(2*Real.pi*I:ℂ)*(t:ℂ)^2*
        (nativeOriginalColoredPrincipalPair x t E E' G A B+
          nativeOriginalColoredBranchCorrectionPair x t E E' G A B) := by
  intro E E' A B K
  obtain ⟨hR,hE⟩ := dyson_distinct_ascent_colored_graph_cross_products_integrable
    x ht hv₁ hv₂ hMass₁ hMass₂ hOrder W Z hWUpper hZUpper hWPhase hZPhase ha hab hc hcd
    G hBound hVel hM hReflection hWLeft hZLeft
  have hUpperA (q : ℝ) (hq : q ∈ Icc a b) : 0 < (A.path q).im := by
    have hq0 := ha.trans_le hq.1
    simpa only [A,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos W _ hq0]
      using hWUpper ⟨q,hq0⟩
  have hUpperB (q : ℝ) (hq : q ∈ Icc c d) : 0 < (B.path q).im := by
    have hq0 := hc.trans_le hq.1
    simpa only [B,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos Z _ hq0]
      using hZUpper ⟨q,hq0⟩
  have hLeftConj (z : ℂ) (hz : z.re < (GB.path z.im).re) (e : Bool) :
      (dysonConjugateIf e z).re < (GB.path (dysonConjugateIf e z).im).re := by
    cases e <;> simpa only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,
      Complex.conj_re,Complex.conj_im,hReflectB] using hz
  have hNode (z : ℂ) (hz : 0 < z.im) (e : Bool) : ∀ i,dysonConjugateIf e z ≠ (x i:ℂ) := by
    intro i hEq
    have hIm := congrArg Complex.im hEq
    cases e
    · change z.im=0 at hIm
      linarith only [hIm,hz]
    · change -z.im=0 at hIm
      linarith only [hIm,hz]
  have hAE (e f : Bool) : ∀ᵐ p : ℝ×ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      K ((if e then A.conjugate else A).path p.1) ((if f then B.conjugate else B).path p.2)=
        (-(2*Real.pi*I:ℂ)*(t:ℂ)^2)*
          (dysonRationalGraphCrossKernel x t E G
            ((if e then A.conjugate else A).path p.1) ((if f then B.conjugate else B).path p.2)+
          dysonExponentialGraphCrossKernel x t E E' G
            ((if f then B.conjugate else B).path p.2) ((if e then A.conjugate else A).path p.1)) := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hq : p.1 ∈ Icc a b := ⟨hp.1.1.le,hp.1.2⟩
    have hr : p.2 ∈ Icc c d := ⟨hp.2.1.le,hp.2.2⟩
    have hPathA : (if e then A.conjugate else A).path p.1=dysonConjugateIf e (A.path p.1) := by
      cases e <;> rfl
    have hPathB : (if f then B.conjugate else B).path p.2=dysonConjugateIf f (B.path p.2) := by
      cases f <;> rfl
    rw [hPathA,hPathB]
    apply dysonCovarianceGraphResidueCrossOuterKernel_eq_left_rational_exponential x G GB ht E E' cL
      _ _ (hNode _ (hUpperA p.1 hq) e) (hNode _ (hUpperB p.2 hr) f)
    · cases e <;> simpa only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_re] using! hWL p.1 hq
    · cases f <;> simpa only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_re] using! hZL p.2 hr
    · exact hLeftConj _ (hWB p.1 hq) e
    · exact hLeftConj _ (hZB p.2 hr) f
  obtain ⟨hIK,hEq⟩ := nativeFourReflectedDoubleIntegral_eq_original_colored_pair_of_ae x t E E' G A B hab hcd
    K (-(2*Real.pi*I:ℂ)*(t:ℂ)^2) hR hE hAE
  obtain ⟨_,_,_,_,hPrincipal⟩ := dyson_distinct_ascent_left_principal_integrable_and_eq_correction
    x ht hv₁ hv₂ hMass₁ hMass₂ hOrder W Z hWUpper hZUpper hWPhase hZPhase ha hab hc hcd
    G hBound hVel hM hReflection hWLeft hZLeft
  exact ⟨hIK,hEq.trans (congrArg (fun z => -(2*Real.pi*I:ℂ)*(t:ℂ)^2*z) hPrincipal)⟩

end
end AggarwalHuang
