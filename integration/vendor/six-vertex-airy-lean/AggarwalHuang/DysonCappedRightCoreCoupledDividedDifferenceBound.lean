import AggarwalHuang.DysonCappedLeftCoreDividedDifferenceBound
import AggarwalHuang.DysonExteriorRightCoupledBranchReflection
import AggarwalHuang.DysonArcAeReversalTransport
import AggarwalHuang.DysonRadialSourceReversal
import AggarwalHuang.DysonRadialCoreVerticalCountBound

/-! # The actual capped right core divided difference stays coupled to its phase gradient -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 4000000

theorem DysonDescentGraphPhaseData.capped_right_core_coupled_divided_difference_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (A : ℝ) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p)
    (hRight : Tendsto (fun p => (S p).re) atTop atTop) :
    let r := dysonResidueRadialCutoff x u v P
    let U := c1DysonContourArc S hS hSD (-r) r
    ∀ᶠ T : ℝ in atTop,∀ (G : VerticalGraph) (C : DysonRealCappedFarArcPair S G D.graph r T),
      ∀ cL cR : ℝ,cL < u-4*r → u+4*r < cR →
      (∀ q ∈ Icc r (T+1),cL < (C.rightArc.path q).re ∧ (C.rightArc.path q).re < cR) →
      ‖nativeReflectedDividedDifferencePair U C.rightArc
        (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) cR z-
          (2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t (dysonGraphEdge t x u v) z)‖ ≤
        (10^33:ℝ)*(Real.log P)^5 := by
  intro r U
  let Sm := fun p => -conj (S (-p))
  obtain ⟨hSm,hSmD,hSm0,hSmU,hSmP,hSmC,hSmL⟩ :=
    D.negConj_reversed_radial_data S hS hSD hZero hUpper hPhase hOwnCut hRight
  have hBandN := dyson_saddle_quarter_band_neg_source x ht hv hMass hX k hBand
  have hrN : dysonResidueRadialCutoff (fun i => -x i) (-u) v P=r := by
    dsimp only [dysonResidueRadialCutoff,r]
    rw [dysonSaddleHessian_neg_source,Complex.norm_conj]
  have hXn (i : Fin (m+1)) : |(-x i)| ≤ A := by simpa only [abs_neg] using hX i
  have hEn : |dysonGraphEdge t (fun i => -x i) (-u) v| ≤ P := by
    simpa only [dysonGraphEdge_neg_source,abs_neg] using hE
  have hBase := D.negConj.capped_left_core_exterior_divided_difference_bound
    ((m+1)-(k+1)) hBandN hP A hN hT hInv hA hAP hXn hEn
    Sm hSm hSmD hSm0 hSmU hSmP hSmC hSmL
  dsimp only at hBase
  rw [hrN] at hBase
  simp only [dysonGraphEdge_neg_source] at hBase
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv (by linarith only [hP] : 0 < P)).1
  have hOrd : -r ≤ r := by linarith only [hr]
  filter_upwards [hBase,hRight.eventually (eventually_gt_atTop A)] with T hBase hFar
  intro G C cL cR hCL hCR hExterior
  obtain ⟨Cm,hLM,hRM⟩ := DysonRealCappedFarArcPair.exists_negConj_reversed S hS hSD C
  let QN := fun z => I*dysonVerticalCountKernel (fun i => -x i) t (-(dysonGraphEdge t x u v)) (-cL) z
  have hBound := hBase G.negConj Cm (-cL) (by linarith only [hCL]) (by
    intro q hq
    rw [hLM q hq]
    simpa only [Complex.neg_re,Complex.conj_re] using neg_lt_neg
      (hExterior (-q) ⟨by linarith only [hq.2],by linarith only [hq.1]⟩).1)
  have hCore (z : ℂ) (hz : z ∈ U.path '' Icc (-r) r) :
      cL < z.re ∧ z.re < cR ∧ ∀ i,z ≠ (x i:ℂ) := by
    obtain ⟨p,hp,rfl⟩ := hz
    have hPoint := (D.radial_core_vertical_count_point_bound (c := (S p).re+1) k hBand hP
      S hUpper hPhase (abs_le.mpr hp) (lt_add_one _)).1
    have hRe := (Complex.abs_re_le_norm (S p-stieltjesSpectralPoint u v)).trans hPoint
    rw [Complex.sub_re,stieltjesSpectralPoint_re] at hRe
    refine ⟨?_,?_,?_⟩
    · change cL < (S p).re
      linarith only [(abs_le.mp hRe).1,hCL,hr]
    · change (S p).re < cR
      linarith only [(abs_le.mp hRe).2,hCR,hr]
    · intro i he
      have h := congrArg Complex.im he
      exact (hUpper p).ne' (by simpa only [U,c1DysonContourArc,Complex.ofReal_im] using h)
  have hFarMeta (z : ℂ) (hz : z ∈ C.rightArc.path '' Icc r (T+1)) :
      cL < z.re ∧ z.re < cR ∧ ∀ i,z ≠ (x i:ℂ) := by
    obtain ⟨q,hq,rfl⟩ := hz
    refine ⟨(hExterior q hq).1,(hExterior q hq).2,?_⟩
    intro i he
    by_cases hqT : q ≤ T
    · have h := congrArg Complex.im he
      rw [C.right_radial q ⟨hq.1,hqT⟩,Complex.ofReal_im] at h
      exact (hUpper q).ne' h
    · have h := congrArg Complex.re he
      rw [C.right_cap q ⟨le_of_not_ge hqT,hq.2⟩,verticalLinePoint_re,Complex.ofReal_re] at h
      have hxi := (le_abs_self (x i)).trans (hX i)
      rw [←h] at hxi
      exact (not_le_of_gt hFar) hxi
  have hReflect := nativeReflectedDividedDifferencePair_right_coupled_source_reflection x ht
    (dysonGraphEdge t x u v) cL cR hOrd (by linarith only [C.order]) U C.rightArc hCore hFarMeta
  rw [hReflect,Complex.norm_conj]
  have hRev := (C.core_left_pairs_negConj_reversed hS hSD hr.le hSm hSmD Cm hLM hRM QN).1
  rw [←hRev]
  exact hBound

end
end AggarwalHuang
