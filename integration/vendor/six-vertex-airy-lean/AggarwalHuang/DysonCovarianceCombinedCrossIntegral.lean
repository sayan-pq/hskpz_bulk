import AggarwalHuang.DysonCovarianceFourTermsIntegral

/-! # The combined cross contribution on finite native covariance contours

The combined cross kernel inherits absolute integrability from the genuine
whole kernel, graph-graph kernel and residue-residue kernel.  The two cross
terms need not be split into individually integrable kernels.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
noncomputable section

def dysonCovarianceCombinedCrossOuterKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z w : ℂ) : ℂ :=
  dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL z w+
    dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR z w

theorem DysonContourArc.double_integral_combined_middle_of_eq
    {l₁ u₁ l₂ u₂ : ℝ} (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂)
    (hU : l₁ ≤ u₁) (hV : l₂ ≤ u₂) (F A C R : ℂ → ℂ → ℂ)
    (hEq : ∀ z w,F z w=A z w+C z w+R z w)
    (hF : Integrable (dysonNativeProductKernel U V F)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hA : Integrable (dysonNativeProductKernel U V A)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hR : Integrable (dysonNativeProductKernel U V R)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) :
    Integrable (dysonNativeProductKernel U V C)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) ∧
    U.integral (fun z => V.integral (F z))=
      U.integral (fun z => V.integral (A z))+
      U.integral (fun z => V.integral (C z))+
      U.integral (fun z => V.integral (R z)) := by
  have hPoint (p : ℝ×ℝ) : dysonNativeProductKernel U V C p=
      dysonNativeProductKernel U V F p-dysonNativeProductKernel U V A p-
        dysonNativeProductKernel U V R p := by
    dsimp only [dysonNativeProductKernel]
    rw [hEq]
    ring
  have hC : Integrable (dysonNativeProductKernel U V C)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) :=
    ((hF.sub hA).sub hR).congr (ae_of_all _ fun p => (hPoint p).symm)
  refine ⟨hC,?_⟩
  rw [U.double_integral_eq_product V hU hV F hF,
    U.double_integral_eq_product V hU hV A hA,
    U.double_integral_eq_product V hU hV C hC,
    U.double_integral_eq_product V hU hV R hR]
  have hPoint' (p : ℝ×ℝ) : dysonNativeProductKernel U V F p=
      dysonNativeProductKernel U V A p+dysonNativeProductKernel U V C p+
        dysonNativeProductKernel U V R p := by
    dsimp only [dysonNativeProductKernel]
    rw [hEq]
    ring
  rw [integral_congr_ae (ae_of_all _ hPoint')]
  have hAdd1 := integral_add (hA.add hC) hR
  have hAdd2 := integral_add hA hC
  simp only [Pi.add_apply] at hAdd1 hAdd2
  rw [hAdd1,hAdd2]

theorem dysonCovarianceGraphResidueOuterKernel_native_combined_cross {n : ℕ}
    {l₁ u₁ l₂ u₂ : ℝ} (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂)
    (hU : l₁ ≤ u₁) (hV : l₂ ≤ u₂)
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ)
    (hFull : Integrable (dysonNativeProductKernel U V
      (dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hGG : Integrable (dysonNativeProductKernel U V (dysonCovarianceGraphGraphOuterKernel x GA GB t a b))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hRR : Integrable (dysonNativeProductKernel U V (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) :
    Integrable (dysonNativeProductKernel U V (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) ∧
    U.integral (fun z => V.integral (dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL z))=
      U.integral (fun z => V.integral (dysonCovarianceGraphGraphOuterKernel x GA GB t a b z))+
      U.integral (fun z => V.integral (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z))+
      U.integral (fun z => V.integral (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z)) := by
  apply U.double_integral_combined_middle_of_eq V hU hV _ _ _ _ _ hFull hGG hRR
  intro z w
  rw [dysonCovarianceGraphResidueOuterKernel_eq_four_terms]
  unfold dysonCovarianceCombinedCrossOuterKernel
  ring

theorem DysonContourArc.covarianceTwoPole_combined_cross_decomposition
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E₁ E₂ : ℝ)
    {L U cR cL : ℝ} (hRight : U < cR) (hLeft : cL < L)
    (hγReal : ∀ r ∈ Icc a b, (γ.path r).re ∈ Icc L U)
    (hδReal : ∀ s ∈ Icc c d, (δ.path s).re ∈ Icc L U)
    (hγNodes : ∀ r ∈ Icc a b, ∀ i, γ.path r ≠ (x i:ℂ))
    (hδNodes : ∀ s ∈ Icc c d, ∀ i, δ.path s ≠ (x i:ℂ))
    (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y, |(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y, ‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y, |(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y, ‖GB.velocity y‖ ≤ MB)
    (hAvoid : γ.AEAvoidsTwoGraphs δ GA GB)
    (hGG : Integrable (dysonNativeProductKernel γ δ (dysonCovarianceGraphGraphOuterKernel x GA GB t E₁ E₂))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hRR : Integrable (dysonNativeProductKernel γ δ (dysonCovarianceResidueOuterKernel x GA GB t E₁ E₂ cR cL))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    Integrable (dysonNativeProductKernel γ δ (dysonCovarianceCombinedCrossOuterKernel x GA GB t E₁ E₂ cR cL))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) ∧
    γ.integral (fun z => δ.integral (dysonCovarianceTwoPoleOuterKernel x t E₁ E₂ cR cL z))=
      γ.integral (fun z => δ.integral (dysonCovarianceGraphGraphOuterKernel x GA GB t E₁ E₂ z))+
      γ.integral (fun z => δ.integral (dysonCovarianceCombinedCrossOuterKernel x GA GB t E₁ E₂ cR cL z))+
      γ.integral (fun z => δ.integral (dysonCovarianceResidueOuterKernel x GA GB t E₁ E₂ cR cL z)) := by
  obtain ⟨hFull,_,hTransfer⟩ := γ.covarianceTwoPole_graphResidue_substitution hab hcd δ x ht E₁ E₂
    hRight hLeft hγReal hδReal hγNodes hδNodes GA GB hBA hVA hMA hBB hVB hMB hAvoid
  have hFull' : Integrable (dysonNativeProductKernel γ δ
      (dysonCovarianceGraphResidueOuterKernel x GA GB t E₁ E₂ cR cL)) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    unfold dysonNativeProductKernel
    exact hFull
  obtain ⟨hCross,hEq⟩ := dysonCovarianceGraphResidueOuterKernel_native_combined_cross γ δ hab hcd
    x GA GB t E₁ E₂ cR cL hFull' hGG hRR
  exact ⟨hCross,hTransfer.trans hEq⟩

theorem dysonCovarianceGraphResidueOuterKernel_native_combined_cross_two_real_sectors {n : ℕ}
    {l₁ u₁ l₂ u₂ : ℝ} (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂)
    (hU : l₁ ≤ u₁) (hV : l₂ ≤ u₂)
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ)
    (hFull : ∀ e : Bool,Integrable (dysonNativeProductKernel U (if e then V.conjugate else V)
      (dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hGG : ∀ e : Bool,Integrable (dysonNativeProductKernel U (if e then V.conjugate else V)
      (dysonCovarianceGraphGraphOuterKernel x GA GB t a b))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hRR : ∀ e : Bool,Integrable (dysonNativeProductKernel U (if e then V.conjugate else V)
      (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) :
    (∀ e : Bool,Integrable (dysonNativeProductKernel U (if e then V.conjugate else V)
      (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) ∧
    (U.integral (fun z => V.integral (dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL z))-
      U.integral (fun z => V.conjugate.integral (dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL z)))=
    (U.integral (fun z => V.integral (dysonCovarianceGraphGraphOuterKernel x GA GB t a b z))-
      U.integral (fun z => V.conjugate.integral (dysonCovarianceGraphGraphOuterKernel x GA GB t a b z)))+
    (U.integral (fun z => V.integral (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z))-
      U.integral (fun z => V.conjugate.integral (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z)))+
    (U.integral (fun z => V.integral (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z))-
      U.integral (fun z => V.conjugate.integral (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z))) := by
  have hAll (e : Bool) := dysonCovarianceGraphResidueOuterKernel_native_combined_cross
    U (if e then V.conjugate else V) hU hV x GA GB t a b cR cL (hFull e) (hGG e) (hRR e)
  refine ⟨fun e => (hAll e).1,?_⟩
  have hOrdinary := (hAll false).2
  have hReflected := (hAll true).2
  simp only [Bool.false_eq_true,if_false,if_true] at hOrdinary hReflected
  rw [hOrdinary,hReflected]
  ring


def dysonNativeTwoRealSector {a₁ b₁ a₂ b₂ : ℝ}
    (Γ₁ : DysonEnclosingContour a₁ b₁) (Γ₂ : DysonEnclosingContour a₂ b₂)
    (K : ℂ → ℂ → ℂ) : ℂ :=
  Γ₁.upper.integral (fun z => Γ₂.upper.integral (K z))-
    Γ₁.upper.integral (fun z => Γ₂.lower.integral (K z))

theorem deformedDysonCountCovariance_eq_combined_cross_sectors
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Γ₁ : DysonEnclosingContour a₁ b₁) (Γ₂ : DysonEnclosingContour a₂ b₂)
    (hΓ₁ : Γ₁.lower = Γ₁.upper.conjugate) (hΓ₂ : Γ₂.lower = Γ₂.upper.conjugate)
    {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ} (hx : StrictMono x)
    (hInside₁ : ∀ i, x i ∈ Ioo a₁ b₁) (hInside₂ : ∀ i, x i ∈ Ioo a₂ b₂)
    {t r cR cL a b L U : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hcR : r < cR) (hcL : cL < -r) (hCircle : ∀ i, |x i| < r) (hab : b ≤ a)
    (hRight : U < cR) (hLeft : cL < L)
    (hΓ₁Lower : ∀ s ∈ Icc a₁ b₁, (Γ₁.lower.path s).re ∈ Icc L U)
    (hΓ₁Upper : ∀ s ∈ Icc a₁ b₁, (Γ₁.upper.path s).re ∈ Icc L U)
    (hΓ₂Lower : ∀ s ∈ Icc a₂ b₂, (Γ₂.lower.path s).re ∈ Icc L U)
    (hΓ₂Upper : ∀ s ∈ Icc a₂ b₂, (Γ₂.upper.path s).re ∈ Icc L U)
    (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y, |(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y, ‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y, |(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y, ‖GB.velocity y‖ ≤ MB)
    (hAvoidUU : Γ₁.upper.AEAvoidsTwoGraphs Γ₂.upper GA GB)
    (hAvoidUL : Γ₁.upper.AEAvoidsTwoGraphs Γ₂.lower GA GB)
    (hGG : ∀ e : Bool,Integrable (dysonNativeProductKernel Γ₁.upper (if e then Γ₂.lower else Γ₂.upper)
      (dysonCovarianceGraphGraphOuterKernel x GA GB t a b)) ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))))
    (hRR : ∀ e : Bool,Integrable (dysonNativeProductKernel Γ₁.upper (if e then Γ₂.lower else Γ₂.upper)
      (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL)) ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂)))) :
    (∀ e : Bool,Integrable (dysonNativeProductKernel Γ₁.upper (if e then Γ₂.lower else Γ₂.upper)
      (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL)) ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂)))) ∧
    (covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ))
      (dysonMotionMeasure t ⟨x,hx.monotone⟩):ℂ) =
      ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
        ((2*(dysonNativeTwoRealSector Γ₁ Γ₂ (dysonCovarianceGraphGraphOuterKernel x GA GB t a b)+
          dysonNativeTwoRealSector Γ₁ Γ₂ (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL)+
          dysonNativeTwoRealSector Γ₁ Γ₂ (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL)).re:ℝ):ℂ) := by
  have hΓ₁U (s : ℝ) (hs : s ∈ Icc a₁ b₁) (i : Fin n) : Γ₁.upper.path s ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInside₁ i) Γ₁.upper_start Γ₁.upper_end
      (fun u hu => (Γ₁.upper_im_pos u hu).ne') ⟨s,hs,he⟩
  have hΓ₂U (s : ℝ) (hs : s ∈ Icc a₂ b₂) (i : Fin n) : Γ₂.upper.path s ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInside₂ i) Γ₂.upper_start Γ₂.upper_end
      (fun u hu => (Γ₂.upper_im_pos u hu).ne') ⟨s,hs,he⟩
  have hΓ₂L (s : ℝ) (hs : s ∈ Icc a₂ b₂) (i : Fin n) : Γ₂.lower.path s ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInside₂ i) Γ₂.lower_start Γ₂.lower_end
      (fun u hu => (Γ₂.lower_im_neg u hu).ne) ⟨s,hs,he⟩
  have hGGU := hGG false
  have hGGL := hGG true
  have hRRU := hRR false
  have hRRL := hRR true
  simp only [Bool.false_eq_true,if_false,if_true] at hGGU hGGL hRRU hRRL
  have hUU := Γ₁.upper.covarianceTwoPole_combined_cross_decomposition hab₁.le hab₂.le Γ₂.upper
    x ht a b hRight hLeft hΓ₁Upper hΓ₂Upper hΓ₁U hΓ₂U GA GB hBA hVA hMA hBB hVB hMB hAvoidUU hGGU hRRU
  have hUL := Γ₁.upper.covarianceTwoPole_combined_cross_decomposition hab₁.le hab₂.le Γ₂.lower
    x ht a b hRight hLeft hΓ₁Upper hΓ₂Lower hΓ₁U hΓ₂L GA GB hBA hVA hMA hBB hVB hMB hAvoidUL hGGL hRRL
  refine ⟨?_,?_⟩
  · intro e
    cases e
    · exact hUU.1
    · exact hUL.1
  · have hCov := deformedDysonCountCovariance_eq_two_real_sectors hab₁ hab₂ Γ₁ Γ₂ hΓ₁ hΓ₂
      hx hInside₁ hInside₂ ht hr hcR hcL hCircle hab hRight hLeft
      hΓ₁Lower hΓ₁Upper hΓ₂Lower hΓ₂Upper
    change _ = _*((2*(Γ₁.upper.integral (fun z₁ => Γ₂.upper.integral (fun z₂ =>
        dysonCovarianceTwoPoleOuterKernel x t a b cR cL z₁ z₂))-
      Γ₁.upper.integral (fun z₁ => Γ₂.lower.integral (fun z₂ =>
        dysonCovarianceTwoPoleOuterKernel x t a b cR cL z₁ z₂))).re:ℝ):ℂ) at hCov
    rw [hUU.2,hUL.2] at hCov
    rw [hCov]
    congr 3
    unfold dysonNativeTwoRealSector
    simp only [Complex.add_re,Complex.sub_re]
    ring

end
end AggarwalHuang
