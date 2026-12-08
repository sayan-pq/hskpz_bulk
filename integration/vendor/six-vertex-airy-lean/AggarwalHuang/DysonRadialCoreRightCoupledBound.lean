import AggarwalHuang.DysonExteriorRightCoupledReflection
import AggarwalHuang.DysonRadialCoreCountSelfPairBound
import AggarwalHuang.DysonDescentGraphSourceReflection
import AggarwalHuang.DysonNegConjugateAscentArc

/-! # The complete right count and phase jump have a source-proved core self bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem DysonDescentGraphPhaseData.radial_core_right_coupled_self_pair_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P cL cR : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hLeft : cL < u-4*dysonResidueRadialCutoff x u v P)
    (hRight : u+4*dysonResidueRadialCutoff x u v P < cR) :
    let r := dysonResidueRadialCutoff x u v P
    let C := c1DysonContourArc S hDiff hDeriv (-r) r
    ‖nativeReflectedDividedDifferencePair C C
      (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) cR z-
        (2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t (dysonGraphEdge t x u v) z)‖ ≤ 5120000 := by
  intro r C
  let xn := fun i => -x i
  let Sn := fun p => -conj (S p)
  have hDSn (p : ℝ) : HasDerivAt Sn (-conj (deriv S p)) p := by
    have h := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p (hDiff p).hasDerivAt).neg
    simpa only [Sn,Function.comp_def,Complex.conjCLE_apply] using h
  have hDiffN : Differentiable ℝ Sn := fun p => (hDSn p).differentiableAt
  have hContN : Continuous (deriv Sn) := by
    rw [show deriv Sn=(fun p => -conj (deriv S p)) from funext fun p => (hDSn p).deriv]
    exact (Complex.continuous_conj.comp hDeriv).neg
  have hUpperN (p : ℝ) : 0 < (Sn p).im := by
    simpa only [Sn,Complex.neg_im,Complex.conj_im,neg_neg] using hUpper p
  have hPhaseN (p : ℝ) : finiteDysonPhase t (dysonGraphEdge t xn (-u) v) xn (Sn p)=
      finiteDysonPhase t (dysonGraphEdge t xn (-u) v) xn (stieltjesSpectralPoint (-u) v)+
        ((‖dysonSaddleHessian xn (-u) v‖*p^2/2:ℝ):ℂ) := by
    have hs : 0 < (stieltjesSpectralPoint u v).im := by simpa only [stieltjesSpectralPoint_im] using hv
    dsimp only [xn,Sn]
    rw [dysonGraphEdge_neg_source,stieltjesSpectralPoint_neg_re,
      finiteDysonPhase_neg_conj_source x t _ (hUpper p),finiteDysonPhase_neg_conj_source x t _ hs,
      hPhase p,dysonSaddleHessian_neg_source,Complex.norm_conj]
    simp only [map_add,Complex.conj_ofReal]
    ring
  let A := ∑ i : Fin (m+1),|x i|
  have hX (i : Fin (m+1)) : |x i| ≤ A :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  have hBandN := dyson_saddle_quarter_band_neg_source x ht hv hMass hX k hBand
  have hrN : dysonResidueRadialCutoff xn (-u) v P=r := by
    dsimp only [dysonResidueRadialCutoff,xn,r]
    rw [dysonSaddleHessian_neg_source,Complex.norm_conj]
  have hBound := D.negConj.radial_core_count_self_pair_bound ((m+1)-(k+1)) hBandN hP
    Sn hDiffN hContN hUpperN hPhaseN (c := -cL) (by rw [hrN];linarith only [hLeft])
  have hBN := hBound.2
  change ‖nativeReflectedDividedDifferencePair
    (c1DysonContourArc Sn hDiffN hContN (-dysonResidueRadialCutoff xn (-u) v P) (dysonResidueRadialCutoff xn (-u) v P))
    (c1DysonContourArc Sn hDiffN hContN (-dysonResidueRadialCutoff xn (-u) v P) (dysonResidueRadialCutoff xn (-u) v P))
    (fun z => I*dysonVerticalCountKernel xn t (dysonGraphEdge t xn (-u) v) (-cL) z)‖ ≤ 5120000 at hBN
  rw [hrN] at hBN
  have hC : c1DysonContourArc Sn hDiffN hContN (-r) r=C.negConj := by
    apply DysonContourArc.eq_of_path_velocity_eq
    · rfl
    · funext p
      exact (hDSn p).deriv
  rw [hC] at hBN
  have hr := (dysonResidueRadialCutoff_properties x u hv (show 0 < P by linarith only [hP])).1
  change 0 < r at hr
  have hOrder : -r ≤ r := by linarith only [hr]
  have hMeta (z : ℂ) (hz : z ∈ C.path '' Icc (-r) r) :
      cL < z.re ∧ z.re < cR ∧ ∀ i,z ≠ (x i:ℂ) := by
    obtain ⟨p,hp,rfl⟩ := hz
    have hPoint := (D.radial_core_vertical_count_point_bound (c := (S p).re+1) k hBand hP
      S hUpper hPhase (abs_le.mpr hp) (lt_add_one _)).1
    have hRe := (Complex.abs_re_le_norm (S p-stieltjesSpectralPoint u v)).trans hPoint
    rw [Complex.sub_re,stieltjesSpectralPoint_re] at hRe
    refine ⟨?_,?_,?_⟩
    · change cL < (S p).re
      linarith only [(abs_le.mp hRe).1,hLeft,hr]
    · change (S p).re < cR
      linarith only [(abs_le.mp hRe).2,hRight,hr]
    · intro i he
      have h := congrArg Complex.im he
      exact (hUpper p).ne' (by simpa only [C,c1DysonContourArc,Complex.ofReal_im] using h)
  have hPair := nativeReflectedDividedDifferencePair_right_coupled_source_reflection x ht
    (dysonGraphEdge t x u v) cL cR hOrder hOrder C C hMeta hMeta
  rw [hPair,Complex.norm_conj]
  simpa only [xn,dysonGraphEdge_neg_source] using hBN

end
end AggarwalHuang
