import AggarwalHuang.DysonMorseGraphResidueJumpBound
import AggarwalHuang.QuadraticPhaseTripleTransfer
import AggarwalHuang.DysonSignedPhaseCycleCore

/-! # Reflected jump kernels on the actual three global phase branches -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

def dysonSignedGraphResidueJumpPhaseKernel {n : ℕ} (x : Fin n → ℝ) (GB : VerticalGraph)
    (t a b : ℝ) (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) (eW f₁ f₂ : Bool) (p : ThreeParameterPoint) : ℂ :=
  let w := positiveCurveExtension W sₐ p.1
  let z₁ := positiveCurveExtension Z₁ sᵦ p.2.1
  let z₂ := positiveCurveExtension Z₂ sₐ p.2.2
  dysonConjugateIf eW (-(deriv (finiteDysonPhase t a x) w)⁻¹)*
    dysonConjugateIf f₁ ((deriv (finiteDysonPhase t b x) z₁)⁻¹)*
    dysonConjugateIf f₂ ((deriv (finiteDysonPhase t a x) z₂)⁻¹)*
      dysonSignedGraphResidueJumpPointKernel x GB t a b w z₁ z₂ eW f₁ f₂

theorem measurable_dysonSignedGraphResidueJumpPhaseKernel {n : ℕ} (x : Fin n → ℝ) (GB : VerticalGraph)
    (t a b : ℝ) (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) (eW f₁ f₂ : Bool) :
    Measurable (dysonSignedGraphResidueJumpPhaseKernel x GB t a b W Z₁ Z₂ sₐ sᵦ eW f₁ f₂) := by
  have hW := measurable_positiveComplexCurveExtension W sₐ
  have hZ₁ := measurable_positiveComplexCurveExtension Z₁ sᵦ
  have hZ₂ := measurable_positiveComplexCurveExtension Z₂ sₐ
  have hDa := measurable_deriv (finiteDysonPhase t a x)
  have hDb := measurable_deriv (finiteDysonPhase t b x)
  have hPoint := (measurable_dysonSignedGraphResidueJumpPointKernel x GB t a b eW f₁ f₂).comp
    ((hW.comp measurable_fst).prodMk ((hZ₁.comp measurable_snd.fst).prodMk (hZ₂.comp measurable_snd.snd)))
  unfold dysonSignedGraphResidueJumpPhaseKernel
  exact ((((continuous_dysonConjugateIf eW).measurable.comp
      (hDa.comp (hW.comp measurable_fst)).inv.neg).mul
    ((continuous_dysonConjugateIf f₁).measurable.comp (hDb.comp (hZ₁.comp measurable_snd.fst)).inv)).mul
      ((continuous_dysonConjugateIf f₂).measurable.comp (hDa.comp (hZ₂.comp measurable_snd.snd)).inv)).mul hPoint

theorem norm_signed_graph_residue_jump_phase_quadratic_pullback_eq {n : ℕ}
    (x : Fin n → ℝ) (GB : VerticalGraph) (t a b κ : ℝ) (hκ : 0 < κ)
    (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ) (eW f₁ f₂ : Bool) (p : ThreeParameterPoint)
    (hW : positiveCurveExtension W sₐ (dysonRadialPhaseParameter κ p.1)=dysonMorseRay G₂ e p.1)
    (hZ₁ : positiveCurveExtension Z₁ sᵦ (dysonRadialPhaseParameter κ p.2.1)=dysonMorseRay G₁ (I*d) p.2.1)
    (hZ₂ : positiveCurveExtension Z₂ sₐ (dysonRadialPhaseParameter κ p.2.2)=dysonMorseRay G₂ (I*e) p.2.2)
    (hV₁ : ‖deriv (dysonMorseRay G₂ e) p.1‖=κ*|p.1| *
      ‖(deriv (finiteDysonPhase t a x) (dysonMorseRay G₂ e p.1))⁻¹‖)
    (hV₂ : ‖deriv (dysonMorseRay G₁ (I*d)) p.2.1‖=κ*|p.2.1| *
      ‖(deriv (finiteDysonPhase t b x) (dysonMorseRay G₁ (I*d) p.2.1))⁻¹‖)
    (hV₃ : ‖deriv (dysonMorseRay G₂ (I*e)) p.2.2‖=κ*|p.2.2| *
      ‖(deriv (finiteDysonPhase t a x) (dysonMorseRay G₂ (I*e) p.2.2))⁻¹‖) :
    ‖|(κ*p.1)*(κ*p.2.1)*(κ*p.2.2)| •
      dysonSignedGraphResidueJumpPhaseKernel x GB t a b W Z₁ Z₂ sₐ sᵦ eW f₁ f₂
        (threeParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
          (dysonRadialPhaseParameter κ) p)‖=
      ‖dysonMorseSignedGraphResidueJumpKernel x GB t a b G₁ G₂ d e eW f₁ f₂ p‖ := by
  simp only [dysonSignedGraphResidueJumpPhaseKernel,threeParameterMap,Prod.map_fst,Prod.map_snd,norm_smul,
    Real.norm_eq_abs,abs_abs,norm_mul,norm_neg,norm_dysonConjugateIf,hW,hZ₁,hZ₂,
    dysonMorseSignedGraphResidueJumpKernel,hV₁,hV₂,hV₃,abs_mul,abs_of_pos hκ]
  ring

theorem dyson_signed_phase_graph_residue_jump_core_integrable_integral_norm_le_log {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P)
    (F : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P)
    (hShift : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁|=(10000*P^10)⁻¹)
    (GB : VerticalGraph)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hEven : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU : ∀ q,0 < (W q).im) (hZ₁U : ∀ q,0 < (Z₁ q).im) (hZ₂U : ∀ q,0 < (Z₂ q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hZ₁P : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z₁ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZ₂P : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₂ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ)) (eW f₁ f₂ : Bool) :
    let K := dysonSignedGraphResidueJumpPhaseKernel x GB t (dysonGraphEdge t x u₂ v₂)
      (dysonGraphEdge t x u₁ v₁) W Z₁ Z₂ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁) eW f₁ f₂
    let Q := 100*(P^2)⁻¹
    IntegrableOn K (Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) threeParameterVolume ∧
      (∫ p in Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),‖K p‖ ∂threeParameterVolume) ≤ 300000000000*Real.log P := by
  intro K Q
  let κ := F.coefficient
  let R := 10*F.radius
  let G₁ := F.leftChart
  let G₂ := F.rightChart
  let d := F.leftDirection
  let e := F.rightDirection
  let L := dysonMorseSignedGraphResidueJumpKernel x GB t (dysonGraphEdge t x u₂ v₂)
    (dysonGraphEdge t x u₁ v₁) G₁ G₂ d e eW f₁ f₂
  have hκ : 0 < κ := F.coefficient_pos
  have hR : 0 < R := mul_pos (by norm_num) F.radius_pos
  have hQ : 0 < Q := by
    dsimp only [Q]
    have hP0 : 0 < P := by linarith only [hP]
    positivity
  have hRQ : κ*R^2/2=Q := by dsimp only [κ,R,Q];nlinarith only [F.scale]
  have hB₁ := hBand₁.trans_lt (by norm_num : (1/4:ℝ) < 1/2)
  have hB₂ := hBand₂.trans_lt (by norm_num : (1/4:ℝ) < 1/2)
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by dsimp only [d];rw [F.left_unit];norm_num
  have heU : ‖e‖ ≤ (8/7:ℝ) := F.right_norm
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIeU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using heU
  have hDesc : dysonSaddleHessian x u₂ v₂*e^2=(((-1:ℝ)*κ:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg] using F.right_hessian
  have hAsc₁ : dysonSaddleHessian x u₁ v₁*(I*d)^2=(((1:ℝ)*κ:ℝ):ℂ) := by
    have h := F.left_hessian
    dsimp only [d,κ]
    rw [mul_pow,I_sq]
    push_cast at h ⊢
    linear_combination -h
  have hAsc₂ : dysonSaddleHessian x u₂ v₂*(I*e)^2=(((1:ℝ)*κ:ℝ):ℂ) := by
    have h := F.right_hessian
    dsimp only [e,κ]
    rw [mul_pow,I_sq]
    push_cast at h ⊢
    linear_combination -h
  obtain ⟨ε₁,hε₁,hRay₁⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂ hB₂
    (Or.inr rfl) F.right_map F.right_source F.right_target hκ hDesc heU hR.le F.local_right hQ hRQ.ge W hWU
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hWP q)
  obtain ⟨ε₂,hε₂,hRay₂⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁ hB₁
    (Or.inl rfl) F.left_map F.left_source F.left_target hκ hAsc₁ hIdU hR.le F.local_left hQ hRQ.ge Z₁ hZ₁U
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₁P q)
  obtain ⟨ε₃,hε₃,hRay₃⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂ hB₂
    (Or.inl rfl) F.right_map F.right_source F.right_target hκ hAsc₂ hIeU hR.le F.local_right hQ hRQ.ge Z₂ hZ₂U
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₂P q)
  obtain ⟨s₁,hBind₁⟩ := exists_signed_interval_quadratic_ray hκ hR W (stieltjesSpectralPoint u₂ v₂) G₂ e hε₁
    (by intro p hp hSmall;exact hRay₁ p hp (hSmall.trans_eq hRQ))
  obtain ⟨s₂,hBind₂⟩ := exists_signed_interval_quadratic_ray hκ hR Z₁ (stieltjesSpectralPoint u₁ v₁) G₁ (I*d) hε₂
    (by intro p hp hSmall;exact hRay₂ p hp (hSmall.trans_eq hRQ))
  obtain ⟨s₃,hBind₃⟩ := exists_signed_interval_quadratic_ray hκ hR Z₂ (stieltjesSpectralPoint u₂ v₂) G₂ (I*e) hε₃
    (by intro p hp hSmall;exact hRay₃ p hp (hSmall.trans_eq hRQ))
  obtain ⟨hPhysical,hPhysicalB⟩ := dysonMorse_signed_graph_residue_jump_integrable_integral_norm_le_log x ht hv₁ hv₂
    hMass₁ hMass₂ hP hN hT F hShift GB hGraph hEven eW f₁ f₂
  have hLI : IntegrableOn L (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) threeParameterVolume := by
    simpa only [L,R,G₁,G₂,d,e,threeParameterVolume,IntegrableOn,Measure.prod_restrict] using hPhysical
  have hLB : (∫ p in Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R),‖L p‖ ∂threeParameterVolume) ≤ 300000000000*Real.log P := by
    simpa only [L,R,G₁,G₂,d,e,threeParameterVolume,Measure.prod_restrict] using hPhysicalB
  have hKM : Measurable K := measurable_dysonSignedGraphResidueJumpPhaseKernel x GB t _ _ W Z₁ Z₂ _ _ eW f₁ f₂
  have hMapM : Measurable (threeParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
      (dysonRadialPhaseParameter κ)) := by unfold threeParameterMap dysonRadialPhaseParameter;fun_prop
  have hJacM : Measurable (fun p : ThreeParameterPoint => |(κ*p.1)*(κ*p.2.1)*(κ*p.2.2)|) := by fun_prop
  have hPullM : AEStronglyMeasurable (fun p : ThreeParameterPoint => |(κ*p.1)*(κ*p.2.1)*(κ*p.2.2)| •
      K (threeParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
        (dysonRadialPhaseParameter κ) p))
      (threeParameterVolume.restrict (morseSignedOpenInterval R s₁ ×ˢ
        (morseSignedOpenInterval R s₂ ×ˢ morseSignedOpenInterval R s₃))) :=
    (hJacM.smul (hKM.comp hMapM)).aestronglyMeasurable
  have hDom (p : ThreeParameterPoint) (hp : p ∈ morseSignedOpenInterval R s₁ ×ˢ
      (morseSignedOpenInterval R s₂ ×ˢ morseSignedOpenInterval R s₃)) :
      ‖|(κ*p.1)*(κ*p.2.1)*(κ*p.2.2)| • K
        (threeParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
          (dysonRadialPhaseParameter κ) p)‖ ≤ ‖L p‖ := by
    have hp₁ := morseSignedOpenInterval_subset_Icc hR.le s₁ hp.1
    have hp₂ := morseSignedOpenInterval_subset_Icc hR.le s₂ hp.2.1
    have hp₃ := morseSignedOpenInterval_subset_Icc hR.le s₃ hp.2.2
    have hN (s : Bool) (z : ℝ) (hz : z ∈ morseSignedOpenInterval R s) : z ≠ 0 := by
      cases s
      · exact hz.2.ne
      · exact hz.1.ne'
    have hV₁ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ G₂ F.right_map F.right_source F.right_target
      heU F.local_right (abs_le.mpr hp₁) hκ (Or.inr rfl) hDesc (hN s₁ p.1 hp.1)
    have hV₂ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G₁ F.left_map F.left_source F.left_target
      hIdU F.local_left (abs_le.mpr hp₂) hκ (Or.inl rfl) hAsc₁ (hN s₂ p.2.1 hp.2.1)
    have hV₃ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ G₂ F.right_map F.right_source F.right_target
      hIeU F.local_right (abs_le.mpr hp₃) hκ (Or.inl rfl) hAsc₂ (hN s₃ p.2.2 hp.2.2)
    exact (norm_signed_graph_residue_jump_phase_quadratic_pullback_eq x GB t _ _ κ hκ W Z₁ Z₂ _ _ G₁ G₂ d e eW f₁ f₂ p
      (hBind₁ p.1 hp.1) (hBind₂ p.2.1 hp.2.1) (hBind₃ p.2.2 hp.2.2) hV₁ hV₂ hV₃).le
  obtain ⟨hI,hB⟩ := quadraticPhase_triple_image_integrable_norm_le hκ hR le_rfl s₁ s₂ s₃ K L hLI hLB hPullM hDom
  rw [hRQ] at hI hB
  exact ⟨hI,hB⟩

theorem dyson_halfPhase_window_signed_graph_residue_jump_phase_core_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹) (GB : VerticalGraph)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t b x (GB.path y)).im=(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t b x (GB.path y)).re ≤ (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re)
    (hEven : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU : ∀ q,0 < (W q).im) (hZ₁U : ∀ q,0 < (Z₁ q).im) (hZ₂U : ∀ q,0 < (Z₂ q).im)
    (hWP : ∀ q,finiteDysonPhase t a x (W q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZ₁P : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂P : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ)) (eW f₁ f₂ : Bool) :
    let K := dysonSignedGraphResidueJumpPhaseKernel x GB t a b W Z₁ Z₂
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) eW f₁ f₂
    let Q := 100*(P^2)⁻¹
    IntegrableOn K (Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) threeParameterVolume ∧
      (∫ p in Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),‖K p‖ ∂threeParameterVolume) ≤ 300000000000*Real.log P := by
  intro K Q
  have hApply (F : DysonLocalFarMorseFrame x t u₂ v₂ u₁ v₁ P)
      (hB₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
      (hB₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4) :
      IntegrableOn K (Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) threeParameterVolume ∧
        (∫ p in Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),‖K p‖ ∂threeParameterVolume) ≤ 300000000000*Real.log P := by
    have h := dyson_signed_phase_graph_residue_jump_core_integrable_integral_norm_le_log x ht hv₂ hv₁ hMass₂ hMass₁ k k
      (by simpa only [hGraph₂] using hB₂) (by simpa only [hGraph₁] using hB₁) hP hN hT F
      (by simpa only [hGraph₁,hGraph₂,abs_sub_comm] using hShift) GB
      (by simpa only [hGraph₂] using hGraph) hEven W Z₁ Z₂ hWU hZ₁U hZ₂U
      (by simpa only [hGraph₁] using hWP) (by simpa only [hGraph₂] using hZ₁P) (by simpa only [hGraph₁] using hZ₂P) eW f₁ f₂
    simpa only [hGraph₁,hGraph₂] using h
  rcases le_total a b with hab|hba
  · obtain ⟨_F,R,hB₁,hB₂⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
      hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hShift
    exact hApply R hB₁ hB₂
  · obtain ⟨F,_R,hB₂,hB₁⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
      hv₂ hv₁ hMass₂ hMass₁ hGraph₂ hGraph₁ hP hN hT hInv hba hb ha (by simpa only [abs_sub_comm] using hShift)
    exact hApply F hB₁ hB₂

end
end AggarwalHuang
