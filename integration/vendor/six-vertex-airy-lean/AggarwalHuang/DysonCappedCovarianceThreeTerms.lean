import AggarwalHuang.DysonCappedCombinedCovarianceFormula
import AggarwalHuang.DysonCappedCombinedCovarianceAvoidance

/-! # Exact finite covariance = graph product + combined cross term + residues

All kernels use the same actual enclosing paths and exterior lines. Only the
genuine graph-product L1 input is retained in this intermediate native lemma;
the original Gaussian and combined terms supply residue-product L1 internally.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
noncomputable section
set_option maxHeartbeats 3200000

theorem DysonCappedCombinedCovarianceData.finite_graph_cross_residue_decomposition {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa)
    (ht : 0 < t) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume) (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume) (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (hAvoid : ∀ e f : Bool,(if e then C.first.upper.conjugate else C.first.upper).AEAvoidsTwoGraphs
      (if f then C.second.upper.conjugate else C.second.upper) GA GB)
    (hGG : ∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then C.first.upper.conjugate else C.first.upper) (if f then C.second.upper.conjugate else C.second.upper)
      (dysonCovarianceGraphGraphOuterKernel x GA GB t a b))
      ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod (volume.restrict (Ioc (S_a (-T)).re (S_a T).re)))) :
    ∀ e f : Bool,
    let U := if e then C.first.upper.conjugate else C.first.upper
    let V := if f then C.second.upper.conjugate else C.second.upper
    Integrable (dysonNativeProductKernel U V (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod (volume.restrict (Ioc (S_a (-T)).re (S_a T).re))) ∧
    Integrable (dysonNativeProductKernel U V (dysonCovarianceTwoPoleOuterKernel x t a b cR cL))
      ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod (volume.restrict (Ioc (S_a (-T)).re (S_a T).re))) ∧
    U.integral (fun z => V.integral (dysonCovarianceTwoPoleOuterKernel x t a b cR cL z))=
      U.integral (fun z => V.integral (dysonCovarianceGraphGraphOuterKernel x GA GB t a b z))+
      U.integral (fun z => V.integral (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z))+
      U.integral (fun z => V.integral (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z)) := by
  have hFirst : (S_b (-T)).re < (S_b T).re := (C.first_nodes 0).1.trans (C.first_nodes 0).2
  have hSecond : (S_a (-T)).re < (S_a T).re := (C.second_nodes 0).1.trans (C.second_nodes 0).2
  obtain ⟨L,R,hL,hR,hFU,hSU⟩ := C.first.upper.exists_common_strict_real_window C.second.upper
    C.first_real_window C.second_real_window
  have hReal₁ (e : Bool) : ∀ r ∈ Icc (S_b (-T)).re (S_b T).re,
      ((if e then C.first.upper.conjugate else C.first.upper).path r).re ∈ Icc L R := by
    cases e
    · exact hFU
    · simpa only [DysonContourArc.conjugate,Complex.conj_re,if_true] using hFU
  have hReal₂ (f : Bool) : ∀ r ∈ Icc (S_a (-T)).re (S_a T).re,
      ((if f then C.second.upper.conjugate else C.second.upper).path r).re ∈ Icc L R := by
    cases f
    · exact hSU
    · simpa only [DysonContourArc.conjugate,Complex.conj_re,if_true] using hSU
  have hNodes₁ (e : Bool) : ∀ r ∈ Icc (S_b (-T)).re (S_b T).re,∀ i,
      (if e then C.first.upper.conjugate else C.first.upper).path r ≠ (x i:ℂ) := by
    cases e
    · intro r hr i he
      exact realNode_not_mem_arc (C.first_nodes i) C.first.upper_start C.first.upper_end
        (fun q hq => (C.first.upper_im_pos q hq).ne') ⟨r,hr,he⟩
    · intro r hr i he
      have he' : C.first.lower.path r=(x i:ℂ) := by
        simpa only [C.first_reflection,if_true] using he
      exact realNode_not_mem_arc (C.first_nodes i) C.first.lower_start C.first.lower_end
        (fun q hq => (C.first.lower_im_neg q hq).ne) ⟨r,hr,he'⟩
  have hNodes₂ (f : Bool) : ∀ r ∈ Icc (S_a (-T)).re (S_a T).re,∀ i,
      (if f then C.second.upper.conjugate else C.second.upper).path r ≠ (x i:ℂ) := by
    cases f
    · intro r hr i he
      exact realNode_not_mem_arc (C.second_nodes i) C.second.upper_start C.second.upper_end
        (fun q hq => (C.second.upper_im_pos q hq).ne') ⟨r,hr,he⟩
    · intro r hr i he
      have he' : C.second.lower.path r=(x i:ℂ) := by
        simpa only [C.second_reflection,if_true] using he
      exact realNode_not_mem_arc (C.second_nodes i) C.second.lower_start C.second.lower_end
        (fun q hq => (C.second.lower_im_neg q hq).ne) ⟨r,hr,he'⟩
  intro e f U V
  obtain ⟨hGR,_,hTransfer⟩ := U.covarianceTwoPole_graphResidue_substitution hFirst.le hSecond.le V x ht a b hR hL
    (hReal₁ e) (hReal₂ f) (hNodes₁ e) (hNodes₂ f) GA GB hBA hVA hMA hBB hVB hMB (hAvoid e f)
  have hGR' : Integrable (dysonNativeProductKernel U V (dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod (volume.restrict (Ioc (S_a (-T)).re (S_a T).re))) := hGR
  have hRR : Integrable (dysonNativeProductKernel U V (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod (volume.restrict (Ioc (S_a (-T)).re (S_a T).re))) :=
    ((hGR'.sub (hGG e f)).sub (C.product_integrable e f)).congr (Filter.Eventually.of_forall fun p => by
    dsimp only [Pi.sub_apply,dysonNativeProductKernel]
    rw [dysonCovarianceGraphResidueOuterKernel_eq_four_terms]
    unfold dysonCovarianceCombinedCrossOuterKernel
    ring)
  have hOriginal := U.integrable_covarianceTwoPole_product hFirst.le hSecond.le V x ht a b hR hL
    (hReal₁ e) (hReal₂ f) (hNodes₁ e) (hNodes₂ f)
  have hParts := dysonCovarianceGraphResidueOuterKernel_native_combined_cross U V hFirst.le hSecond.le
    x GA GB t a b cR cL hGR' (hGG e f) hRR
  exact ⟨hRR,hOriginal,hTransfer.trans hParts.2⟩

theorem DysonCappedCombinedCovarianceData.covariance_eq_graph_residue_physical_four_nine {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (hx : StrictMono x) (hab : b ≤ a)
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa)
    (ht : 0 < t) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume) (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume) (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (hAvoid : ∀ e f : Bool,(if e then C.first.upper.conjugate else C.first.upper).AEAvoidsTwoGraphs
      (if f then C.second.upper.conjugate else C.second.upper) GA GB)
    (hGG : ∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then C.first.upper.conjugate else C.first.upper) (if f then C.second.upper.conjugate else C.second.upper)
      (dysonCovarianceGraphGraphOuterKernel x GA GB t a b))
      ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod (volume.restrict (Ioc (S_a (-T)).re (S_a T).re)))) :
    let GG := dysonCovarianceGraphGraphOuterKernel x GA GB t a b
    let RR := dysonCovarianceResidueOuterKernel x GA GB t a b cR cL
    let K := dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL
    let N := fun e f => ∑ i : Fin 3×Fin 3,dysonPhysicalContourProductTerm S_b S_a hDb hDCb hDa hDCa
      (-T) T (-T) T (S_b (-T)) (S_b T) (S_a (-T)) (S_a T) e f K i.1 i.2
    (covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ))
      (dysonMotionMeasure t ⟨x,hx.monotone⟩):ℂ)=
      ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
        (C.first.integral (fun z => C.second.integral (GG z))+
          C.first.integral (fun z => C.second.integral (RR z))+
            (N false false-N false true-N true false+N true true)) := by
  intro GG RR K N
  have hFirst : (S_b (-T)).re < (S_b T).re := (C.first_nodes 0).1.trans (C.first_nodes 0).2
  have hSecond : (S_a (-T)).re < (S_a T).re := (C.second_nodes 0).1.trans (C.second_nodes 0).2
  have hParts := C.finite_graph_cross_residue_decomposition ht hBA hVA hMA hBB hVB hMB hAvoid hGG
  have hRR (e f : Bool) := (hParts e f).1
  have hFull (e f : Bool) := (hParts e f).2.1
  have h00 := (hParts false false).2.2
  have h01 := (hParts false true).2.2
  have h10 := (hParts true false).2.2
  have h11 := (hParts true true).2.2
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  have hF := C.first.integral_integral_eq_four_reflected_of_product_integrable C.second hFirst.le hSecond.le
    C.first_reflection C.second_reflection (dysonCovarianceTwoPoleOuterKernel x t a b cR cL) hFull
  have hG := C.first.integral_integral_eq_four_reflected_of_product_integrable C.second hFirst.le hSecond.le
    C.first_reflection C.second_reflection GG hGG
  have hR := C.first.integral_integral_eq_four_reflected_of_product_integrable C.second hFirst.le hSecond.le
    C.first_reflection C.second_reflection RR hRR
  have hK := C.first.integral_integral_eq_four_reflected_of_product_integrable C.second hFirst.le hSecond.le
    C.first_reflection C.second_reflection K C.product_integrable
  have hAll : C.first.integral (fun z => C.second.integral (dysonCovarianceTwoPoleOuterKernel x t a b cR cL z))=
      C.first.integral (fun z => C.second.integral (GG z))+
      C.first.integral (fun z => C.second.integral (RR z))+
      C.first.integral (fun z => C.second.integral (K z)) := by
    rw [hF,hG,hR,hK]
    unfold nativeFourReflectedDoubleIntegral
    rw [h00,h01,h10,h11]
    dsimp only [GG,RR,K]
    ring
  rw [C.covariance_eq_enclosing_twoPole hx ht hab,hAll,C.enclosing_combined_integral_eq_physical_four_nine]


end
end AggarwalHuang
