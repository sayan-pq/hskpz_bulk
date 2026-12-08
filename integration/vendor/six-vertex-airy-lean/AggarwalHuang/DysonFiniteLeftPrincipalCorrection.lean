import AggarwalHuang.DysonNativePrincipalCorrectionIntegral
import AggarwalHuang.DysonColoredPrincipalArmIdentity
import AggarwalHuang.DysonDistinctAscentGraphTwoPoleCauchy
import AggarwalHuang.DysonOriginalColoredAscentCorrection

/-! # Exact finite left-arm principal terms and their reflected corrections -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def nativeReflectedInnerSlice {a b : ℝ} (U : DysonContourArc a b)
    (K : ℂ → ℂ → ℂ) (v : ℂ) : ℂ :=
  U.integral (fun z => K z v)-U.conjugate.integral (fun z => K z v)

theorem DysonContourArc.transpose_product_integrable_and_double_integral_eq
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d) (K : ℂ → ℂ → ℂ)
    (hI : Integrable (dysonNativeProductKernel U V K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    Integrable (dysonNativeProductKernel V U (fun v z => K z v))
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))) ∧
    U.integral (fun z => V.integral (K z))=
      V.integral (fun v => U.integral (fun z => K z v)) := by
  have hAE : dysonNativeProductKernel V U (fun v z => K z v)=ᵐ[
      (volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))]
      (fun p => dysonNativeProductKernel U V K p.swap) :=
    ae_of_all _ fun p => by dsimp only [dysonNativeProductKernel,Prod.swap];ring
  have hNew := hI.swap.congr hAE.symm
  refine ⟨hNew,?_⟩
  rw [U.double_integral_eq_product V hab hcd K hI,
    V.double_integral_eq_product U hcd hab (fun v z => K z v) hNew]
  calc
    _ = ∫ p,dysonNativeProductKernel U V K p.swap
        ∂(volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b)) :=
      (integral_prod_swap _).symm
    _ = _ := integral_congr_ae hAE.symm

theorem DysonContourArc.integral_reflectedInnerSlice_eq_sub
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d) (K : ℂ → ℂ → ℂ)
    (hI : Integrable (dysonNativeProductKernel U V K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hIS : Integrable (dysonNativeProductKernel U.conjugate V K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    V.integral (nativeReflectedInnerSlice U K)=
      V.integral (fun v => U.integral (fun z => K z v))-
        V.integral (fun v => U.conjugate.integral (fun z => K z v)) := by
  have h₁ := U.intervalIntegrable_reverse_outer_of_product_integrable V hab hcd K hI
  have h₂ := U.conjugate.intervalIntegrable_reverse_outer_of_product_integrable V hab hcd K hIS
  unfold DysonContourArc.integral nativeReflectedInnerSlice
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub h₁ h₂

theorem DysonContourArc.reflected_principal_integrable_and_integral_eq_of_ae_slice
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d) (K : ℂ → ℂ → ℂ) (P C : ℂ → ℂ)
    (hI : Integrable (dysonNativeProductKernel U V K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hIS : Integrable (dysonNativeProductKernel U.conjugate V K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hC : IntervalIntegrable (fun r => V.velocity r*C (V.path r)) volume c d)
    (hEq : ∀ᵐ r ∂volume.restrict (Ioc c d),
      nativeReflectedInnerSlice U K (V.path r)=P (V.path r)+C (V.path r)) :
    IntervalIntegrable (fun r => V.velocity r*P (V.path r)) volume c d ∧
      V.integral (nativeReflectedInnerSlice U K)=V.integral P+V.integral C := by
  have h₁ := U.intervalIntegrable_reverse_outer_of_product_integrable V hab hcd K hI
  have h₂ := U.conjugate.intervalIntegrable_reverse_outer_of_product_integrable V hab hcd K hIS
  have hR : IntervalIntegrable
      (fun r => V.velocity r*nativeReflectedInnerSlice U K (V.path r)) volume c d := by
    simpa only [nativeReflectedInnerSlice,mul_sub] using h₁.sub h₂
  exact V.integrable_principal_and_integral_eq_of_ae_slice hcd
    (nativeReflectedInnerSlice U K) P C hR hC hEq

theorem DysonContourArc.ae_reflected_path_avoids_inner_images_of_upper
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hU : ∀ q ∈ Icc a b,0 < (U.path q).im)
    (hV : ∀ r ∈ Icc c d,0 < (V.path r).im)
    (hNo : ∀ᵐ r ∂volume.restrict (Icc c d),∀ q ∈ Icc a b,U.path q ≠ V.path r)
    (f : Bool) :
    ∀ᵐ r ∂volume.restrict (Ioc c d),
      (if f then V.conjugate else V).path r ∉ U.path '' Icc a b ∧
      (if f then V.conjugate else V).path r ∉ U.conjugate.path '' Icc a b := by
  have hNo' := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hNo
  filter_upwards [hNo',ae_restrict_mem measurableSet_Ioc] with r hr hrI
  have hrC : r ∈ Icc c d := ⟨hrI.1.le,hrI.2⟩
  cases f
  · constructor
    · rintro ⟨q,hq,he⟩
      exact hr q hq he
    · rintro ⟨q,hq,he⟩
      have hi := congrArg Complex.im he
      change -(U.path q).im=(V.path r).im at hi
      linarith only [hi,hU q hq,hV r hrC]
  · constructor
    · rintro ⟨q,hq,he⟩
      have hi := congrArg Complex.im he
      change (U.path q).im= -(V.path r).im at hi
      linarith only [hi,hU q hq,hV r hrC]
    · rintro ⟨q,hq,he⟩
      apply hr q hq
      have he' := congrArg conj he
      change conj (conj (U.path q))=conj (conj (V.path r)) at he'
      simpa using he'


def nativeOriginalColoredPrincipalPair {n : ℕ} (x : Fin n → ℝ)
    (t E E' : ℝ) (G : VerticalGraph) {a b c d : ℝ}
    (A : DysonContourArc a b) (B : DysonContourArc c d) : ℂ :=
  (B.integral (nativePrincipalRationalGraphArm x t E G A)-
    B.conjugate.integral (nativePrincipalRationalGraphArm x t E G A))+
  (A.integral (nativePrincipalExponentialGraphArm x t E E' G B)-
    A.conjugate.integral (nativePrincipalExponentialGraphArm x t E E' G B))

def nativeOriginalColoredGraphCrossPair {n : ℕ} (x : Fin n → ℝ)
    (t E E' : ℝ) (G : VerticalGraph) {a b c d : ℝ}
    (A : DysonContourArc a b) (B : DysonContourArc c d) : ℂ :=
  (B.integral (nativeReflectedInnerSlice A (dysonRationalGraphCrossKernel x t E G))-
    B.conjugate.integral (nativeReflectedInnerSlice A (dysonRationalGraphCrossKernel x t E G)))+
  (A.integral (nativeReflectedInnerSlice B (dysonExponentialGraphCrossKernel x t E E' G))-
    A.conjugate.integral (nativeReflectedInnerSlice B (dysonExponentialGraphCrossKernel x t E E' G)))

theorem nativeOriginalColoredGraphCrossPair_eq_reflection_sum {n : ℕ} (x : Fin n → ℝ)
    (t E E' : ℝ) (G : VerticalGraph) {a b c d : ℝ}
    (A : DysonContourArc a b) (B : DysonContourArc c d) (hab : a ≤ b) (hcd : c ≤ d)
    (hR : ∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then A.conjugate else A) (if f then B.conjugate else B)
        (dysonRationalGraphCrossKernel x t E G))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hE : ∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then B.conjugate else B) (if f then A.conjugate else A)
        (dysonExponentialGraphCrossKernel x t E E' G))
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b)))) :
    nativeOriginalColoredGraphCrossPair x t E E' G A B=
      ((B.integral (fun v => A.integral (fun z => dysonRationalGraphCrossKernel x t E G z v))-
        B.integral (fun v => A.conjugate.integral (fun z => dysonRationalGraphCrossKernel x t E G z v)))-
      (B.conjugate.integral (fun v => A.integral (fun z => dysonRationalGraphCrossKernel x t E G z v))-
        B.conjugate.integral (fun v => A.conjugate.integral (fun z => dysonRationalGraphCrossKernel x t E G z v))))+
      ((A.integral (fun v => B.integral (fun z => dysonExponentialGraphCrossKernel x t E E' G z v))-
        A.integral (fun v => B.conjugate.integral (fun z => dysonExponentialGraphCrossKernel x t E E' G z v)))-
      (A.conjugate.integral (fun v => B.integral (fun z => dysonExponentialGraphCrossKernel x t E E' G z v))-
        A.conjugate.integral (fun v => B.conjugate.integral (fun z => dysonExponentialGraphCrossKernel x t E E' G z v)))) := by
  unfold nativeOriginalColoredGraphCrossPair
  rw [A.integral_reflectedInnerSlice_eq_sub B hab hcd _ (hR false false) (hR true false),
    A.integral_reflectedInnerSlice_eq_sub B.conjugate hab hcd _ (hR false true) (hR true true),
    B.integral_reflectedInnerSlice_eq_sub A hcd hab _ (hE false false) (hE true false),
    B.integral_reflectedInnerSlice_eq_sub A.conjugate hcd hab _ (hE false true) (hE true true)]

/-- The low-observation arc is `A`, and the high-observation arc is `B`. -/
theorem dyson_distinct_ascent_colored_graph_cross_products_integrable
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
        (G.path (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).im).re) :
    let E := dysonGraphEdge t x u₂ v₂
    let E' := dysonGraphEdge t x u₁ v₁
    let A := dysonGlobalAscentArc x ht hv₁ hMass₁ W hWUpper hWPhase ha hab
    let B := dysonGlobalAscentArc x ht hv₂ hMass₂ Z hZUpper hZPhase hc hcd
    (∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then A.conjugate else A) (if f then B.conjugate else B)
        (dysonRationalGraphCrossKernel x t E G))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) ∧
    (∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then B.conjugate else B) (if f then A.conjugate else A)
        (dysonExponentialGraphCrossKernel x t E E' G))
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b)))) := by
  intro E E' A B
  have hObs := ne_of_lt hOrder
  have hGW (q : ℝ) (hq : q ∈ Icc a b) :
      (G.path (A.path q).im).re ≠ (A.path q).re := ne_of_gt (hWLeft q hq)
  have hGZ (r : ℝ) (hr : r ∈ Icc c d) :
      (G.path (B.path r).im).re ≠ (B.path r).re := ne_of_gt (hZLeft r hr)
  have hAU (q : ℝ) (hq : q ∈ Icc a b) : 0 < (A.path q).im := by
    have hq0 := ha.trans_le hq.1
    simpa only [A,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos W _ hq0]
      using hWUpper ⟨q,hq0⟩
  have hRSource := dyson_distinct_ascent_graph_twoPole_cauchy_integrable
    x ht hv₁ hv₂ hMass₁ hMass₂ hObs W Z hWUpper hZUpper hWPhase hZPhase ha hab hc hcd
    E E E 0 0 1 G hBound hVel hM hReflection hGW hGZ
  have hRProd (e f : Bool) : Integrable
      (dysonNativeProductKernel (if e then A.conjugate else A) (if f then B.conjugate else B)
        (dysonRationalGraphCrossKernel x t E G))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    apply (hRSource e f).2.congr
    exact ae_of_all _ fun p => by
      dsimp only [dysonNativeProductKernel,gaussianGraphCauchyMultiplier,dysonRationalGraphCrossKernel]
      simp only [pow_zero,pow_one,one_mul,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_div]
      rfl
  have hESource := dyson_distinct_ascent_graph_twoPole_cauchy_integrable
    x ht hv₂ hv₁ hMass₂ hMass₁ hObs.symm Z W hZUpper hWUpper hZPhase hWPhase hc hcd ha hab
    E E E ((E-E')/t) 0 1 G hBound hVel hM hReflection hGZ hGW
  have hEProd (e f : Bool) : Integrable
      (dysonNativeProductKernel (if e then B.conjugate else B) (if f then A.conjugate else A)
        (dysonExponentialGraphCrossKernel x t E E' G))
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))) := by
    apply (hESource e f).2.congr
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hpA : p.2 ∈ Icc a b := ⟨hp.2.1.le,hp.2.2⟩
    have hNodes : ∀ i,(if f then A.conjugate else A).path p.2 ≠ (x i:ℂ) := by
      intro i he
      have hi := congrArg Complex.im he
      cases f
      · change (A.path p.2).im=0 at hi
        linarith only [hi,hAU p.2 hpA]
      · change -(A.path p.2).im=0 at hi
        linarith only [hi,hAU p.2 hpA]
    dsimp only [dysonNativeProductKernel]
    rw [dysonExponentialGraphCrossKernel_eq_tilt_rational x ht E E' G _ _ hNodes]
    dsimp only [gaussianGraphCauchyMultiplier,dysonRationalGraphCrossKernel]
    simp only [pow_zero,pow_one,one_mul,div_eq_mul_inv]
    ring
  exact ⟨hRProd,hEProd⟩

set_option maxHeartbeats 3600000 in
theorem dyson_distinct_ascent_left_principal_integrable_and_eq_correction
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
        (G.path (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).im).re) :
    let E := dysonGraphEdge t x u₂ v₂
    let E' := dysonGraphEdge t x u₁ v₁
    let A := dysonGlobalAscentArc x ht hv₁ hMass₁ W hWUpper hWPhase ha hab
    let B := dysonGlobalAscentArc x ht hv₂ hMass₂ Z hZUpper hZPhase hc hcd
    IntervalIntegrable (fun r => B.velocity r*nativePrincipalRationalGraphArm x t E G A (B.path r)) volume c d ∧
    IntervalIntegrable (fun r => B.conjugate.velocity r*nativePrincipalRationalGraphArm x t E G A (B.conjugate.path r)) volume c d ∧
    IntervalIntegrable (fun q => A.velocity q*nativePrincipalExponentialGraphArm x t E E' G B (A.path q)) volume a b ∧
    IntervalIntegrable (fun q => A.conjugate.velocity q*nativePrincipalExponentialGraphArm x t E E' G B (A.conjugate.path q)) volume a b ∧
    nativeOriginalColoredGraphCrossPair x t E E' G A B=
      nativeOriginalColoredPrincipalPair x t E E' G A B+
        nativeOriginalColoredBranchCorrectionPair x t E E' G A B := by
  intro E E' A B
  have hObs := ne_of_lt hOrder
  have hGW (q : ℝ) (hq : q ∈ Icc a b) :
      (G.path (A.path q).im).re ≠ (A.path q).re := ne_of_gt (hWLeft q hq)
  have hGZ (r : ℝ) (hr : r ∈ Icc c d) :
      (G.path (B.path r).im).re ≠ (B.path r).re := ne_of_gt (hZLeft r hr)
  have hAU (q : ℝ) (hq : q ∈ Icc a b) : 0 < (A.path q).im := by
    have hq0 := ha.trans_le hq.1
    simpa only [A,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos W _ hq0]
      using hWUpper ⟨q,hq0⟩
  have hBU (r : ℝ) (hr : r ∈ Icc c d) : 0 < (B.path r).im := by
    have hr0 := hc.trans_le hr.1
    simpa only [B,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos Z _ hr0]
      using hZUpper ⟨r,hr0⟩
  have hSepConj (z : ℂ) (h : (G.path z.im).re ≠ z.re) :
      (G.path (conj z).im).re ≠ (conj z).re := by
    simpa only [Complex.conj_im,hReflection,Complex.conj_re] using h
  obtain ⟨hRProd,hEProd⟩ := dyson_distinct_ascent_colored_graph_cross_products_integrable
    x ht hv₁ hv₂ hMass₁ hMass₂ hOrder W Z hWUpper hZUpper hWPhase hZPhase ha hab hc hcd
    G hBound hVel hM hReflection hWLeft hZLeft
  obtain ⟨_,hNoAB,_⟩ := dyson_distinct_ascent_finite_cauchy_integrable_and_ae_noncollision
    x ht hv₁ hv₂ hMass₁ hMass₂ hObs W Z hWUpper hZUpper hWPhase hZPhase ha hab hc hcd
  obtain ⟨_,hNoBA,_⟩ := dyson_distinct_ascent_finite_cauchy_integrable_and_ae_noncollision
    x ht hv₂ hv₁ hMass₂ hMass₁ hObs.symm Z W hZUpper hWUpper hZPhase hWPhase hc hcd ha hab
  have hNoAB' : ∀ᵐ r ∂volume.restrict (Icc c d),∀ q ∈ Icc a b,A.path q ≠ B.path r := by
    filter_upwards [hNoAB] with r hr
    exact fun q hq => hr q (ha.trans_le hq.1)
  have hNoBA' : ∀ᵐ q ∂volume.restrict (Icc a b),∀ r ∈ Icc c d,B.path r ≠ A.path q := by
    filter_upwards [hNoBA] with q hq
    exact fun r hr => hq r (hc.trans_le hr.1)
  obtain ⟨hCR,hCRS,hCE,hCES,_⟩ := dyson_original_colored_distinct_ascent_correction_integrable_and_eq
    x ht hv₁ hv₂ hMass₁ hMass₂ hObs W Z hWUpper hZUpper hWPhase hZPhase ha hab hc hcd
    E E' G hBound hVel hM hReflection hGW hGZ
  have hR (f : Bool) :
      IntervalIntegrable (fun r => (if f then B.conjugate else B).velocity r*
        nativePrincipalRationalGraphArm x t E G A ((if f then B.conjugate else B).path r)) volume c d ∧
      (if f then B.conjugate else B).integral (nativeReflectedInnerSlice A (dysonRationalGraphCrossKernel x t E G))=
        (if f then B.conjugate else B).integral (nativePrincipalRationalGraphArm x t E G A)+
        (if f then B.conjugate else B).integral (normalizedRationalGraphBranchCorrection x t E G A) := by
    refine A.reflected_principal_integrable_and_integral_eq_of_ae_slice
      (if f then B.conjugate else B) hab hcd (dysonRationalGraphCrossKernel x t E G)
      (nativePrincipalRationalGraphArm x t E G A) (normalizedRationalGraphBranchCorrection x t E G A)
      (hRProd false f) (hRProd true f) ?_ ?_
    · cases f
      · exact hCR
      · exact hCRS
    · have hAvoid := A.ae_reflected_path_avoids_inner_images_of_upper B hAU hBU hNoAB' f
      filter_upwards [hAvoid,ae_restrict_mem measurableSet_Ioc] with r hr hrI
      have hrC : r ∈ Icc c d := ⟨hrI.1.le,hrI.2⟩
      apply native_rational_graph_cross_slice_eq_principal_add_correction x ht E hab G A
        hBound hVel hM hReflection ((if f then B.conjugate else B).path r) _
        (fun q hq => hWLeft q hq) hr.1 hr.2
      cases f
      · exact hGZ r hrC
      · exact hSepConj _ (hGZ r hrC)
  have hE (f : Bool) :
      IntervalIntegrable (fun q => (if f then A.conjugate else A).velocity q*
        nativePrincipalExponentialGraphArm x t E E' G B ((if f then A.conjugate else A).path q)) volume a b ∧
      (if f then A.conjugate else A).integral (nativeReflectedInnerSlice B (dysonExponentialGraphCrossKernel x t E E' G))=
        (if f then A.conjugate else A).integral (nativePrincipalExponentialGraphArm x t E E' G B)+
        (if f then A.conjugate else A).integral (normalizedExponentialGraphBranchCorrection x t E E' G B) := by
    refine B.reflected_principal_integrable_and_integral_eq_of_ae_slice
      (if f then A.conjugate else A) hcd hab (dysonExponentialGraphCrossKernel x t E E' G)
      (nativePrincipalExponentialGraphArm x t E E' G B) (normalizedExponentialGraphBranchCorrection x t E E' G B)
      (hEProd false f) (hEProd true f) ?_ ?_
    · cases f
      · exact hCE
      · exact hCES
    · have hAvoid := B.ae_reflected_path_avoids_inner_images_of_upper A hBU hAU hNoBA' f
      filter_upwards [hAvoid,ae_restrict_mem measurableSet_Ioc] with q hq hqI
      have hqC : q ∈ Icc a b := ⟨hqI.1.le,hqI.2⟩
      apply native_exponential_graph_cross_slice_eq_principal_add_correction x ht E E' hOrder hcd G B
        hBound hVel hM hReflection ((if f then A.conjugate else A).path q) _
        (fun r hr => hZLeft r hr) hq.1 hq.2
      cases f
      · exact hGW q hqC
      · exact hSepConj _ (hGW q hqC)
  refine ⟨(hR false).1,(hR true).1,(hE false).1,(hE true).1,?_⟩
  unfold nativeOriginalColoredGraphCrossPair nativeOriginalColoredPrincipalPair nativeOriginalColoredBranchCorrectionPair
  have hR0 := (hR false).2
  have hR1 := (hR true).2
  have hE0 := (hE false).2
  have hE1 := (hE true).2
  simp only [Bool.false_eq_true, ↓reduceIte] at hR0 hR1 hE0 hE1
  rw [hR0,hR1,hE0,hE1]
  ring

end
end AggarwalHuang
