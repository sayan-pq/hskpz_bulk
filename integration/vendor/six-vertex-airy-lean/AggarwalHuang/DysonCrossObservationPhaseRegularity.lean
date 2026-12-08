import AggarwalHuang.DysonAscentHeightExceptionalSet
import AggarwalHuang.DysonSteepPhaseCycle

/-! # Different actual observations give meromorphic nonzero-imaginary phase coordinates almost everywhere -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1300000

theorem im_finiteDysonPhase_cross_observation {n : ℕ} (x : Fin n → ℝ)
    (t a b : ℝ) (z : ℂ) :
    (finiteDysonPhase t a x z).im=(finiteDysonPhase t b x z).im+((b-a)/t)*z.im := by
  rw [im_finiteDysonPhase_eq_linear_height_add_args x t a z,
    im_finiteDysonPhase_eq_linear_height_add_args x t b z]
  ring

theorem dyson_cross_observation_ascent_phase_regularity {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v a l r : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (ha : a ≠ dysonGraphEdge t x u v) (offset : ℂ)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hl : 0 < l) (hlr : l ≤ r) :
    let V := positiveCurveExtension W (stieltjesSpectralPoint u v)
    let ψ := fun q => finiteDysonPhase t a x (V q)-offset
    Measurable ψ ∧ ContinuousOn ψ (Icc l r) ∧
      MeromorphicOn (fun q => (ψ q).im) (uIcc l r) ∧
      ∀ᵐ q ∂(volume : Measure ℝ).restrict (Icc l r),(ψ q).im ≠ 0 := by
  intro V ψ
  let b := dysonGraphEdge t x u v
  let s := stieltjesSpectralPoint u v
  let H := fun q => (V q).im
  let k := (b-a)/t
  let c := (finiteDysonPhase t b x s).im-offset.im
  have hk : k ≠ 0 := div_ne_zero (sub_ne_zero.mpr ha.symm) ht.ne'
  have hOwn (q : ℝ) : (finiteDysonPhase t b x (V q)).im=(finiteDysonPhase t b x s).im := by
    by_cases hq : 0 < q
    · rw [show V q=W ⟨q,hq⟩ from positiveCurveExtension_of_pos W s hq,hPhase]
      simp only [Complex.add_im,Complex.ofReal_im,add_zero,b,s]
    · rw [show V q=s from positiveCurveExtension_of_nonpos W s (not_lt.mp hq)]
  have hAffine (q : ℝ) : (ψ q).im=c+k*H q := by
    change (finiteDysonPhase t a x (V q)-offset).im=c+k*H q
    rw [Complex.sub_im,im_finiteDysonPhase_cross_observation x t a b (V q),hOwn q]
    dsimp only [c,k,H]
    ring
  have hVM : Measurable V := measurable_positiveComplexCurveExtension W s
  have hVC : ContinuousOn V (Icc l r) := (continuousOn_positiveCurveExtension_Ioi W s).mono
    (fun q hq => hl.trans_le hq.1)
  have hVU (q : ℝ) (hq : q ∈ Icc l r) : 0 < (V q).im := by
    have hq0 := hl.trans_le hq.1
    rw [show V q=W ⟨q,hq0⟩ from positiveCurveExtension_of_pos W s hq0]
    exact hUpper ⟨q,hq0⟩
  have hψC : ContinuousOn ψ (Icc l r) :=
    ((differentiableOn_finiteDysonPhase_upper x ht a).continuousOn.comp hVC hVU).sub continuousOn_const
  have hHAnalytic : AnalyticOnNhd ℝ H (Ioi 0) := analyticOnNhd_im_finiteDysonPhase_curve x ht hv hMass
    (by norm_num : (1:ℝ) ≠ 0) W hUpper (fun q => by simpa only [one_mul] using hPhase q)
  have hSub : uIcc l r ⊆ Ioi (0:ℝ) := by
    rw [uIcc_of_le hlr]
    exact fun q hq => hl.trans_le hq.1
  have hAffineAnalytic : AnalyticOnNhd ℝ (fun q => c+k*H q) (uIcc l r) :=
    (analyticOnNhd_const.add (analyticOnNhd_const.mul hHAnalytic)).mono hSub
  have hψMero : MeromorphicOn (fun q => (ψ q).im) (uIcc l r) := by
    rw [show (fun q => (ψ q).im)=(fun q => c+k*H q) from funext hAffine]
    exact hAffineAnalytic.meromorphicOn
  refine ⟨((measurable_finiteDysonPhase x t a).comp hVM).sub measurable_const,hψC,hψMero,?_⟩
  have hHAE := (dyson_ascent_height_meromorphic_and_ae_ne_on_positive_interval x ht hv hMass
    W hUpper hPhase hl hlr (-c/k)).2
  filter_upwards [hHAE] with q hq
  rw [hAffine q]
  intro hZero
  apply hq
  change H q= -c/k
  apply (eq_div_iff hk).mpr
  nlinarith only [hZero]

end
end AggarwalHuang
