import AggarwalHuang.DysonNegConjugatePhaseCurve
import AggarwalHuang.DysonArcNegConjugate

/-! # The actual finite phase arc under source reflection -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem stieltjesSpectralPoint_neg_re (u v : ℝ) :
    stieltjesSpectralPoint (-u) v= -conj (stieltjesSpectralPoint u v) := by
  simp only [stieltjesSpectralPoint,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem negConjugatePhaseCurve_ascent_phase {m : ℕ} (x : Fin (m+1) → ℝ)
    (t u v : ℝ) (hv : 0 < v) (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)) :
    ∀ q,finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u) v) (fun i => -x i)
      (negConjugatePhaseCurve W q)=
      finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u) v) (fun i => -x i)
        (stieltjesSpectralPoint (-u) v)+(q.val:ℂ) := by
  have h := negConjugatePhaseCurve_phase x t (dysonGraphEdge t x u v) 1
    (show 0 < (stieltjesSpectralPoint u v).im by simpa only [stieltjesSpectralPoint_im] using hv)
    W hUpper (fun q => by simpa only [one_mul] using hPhase q)
  intro q
  simpa only [dysonGraphEdge_neg_source,stieltjesSpectralPoint_neg_re,one_mul] using h q

theorem positiveCurveExtension_negConjugatePhaseCurve (W : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (q : ℝ) :
    positiveCurveExtension (negConjugatePhaseCurve W) (-conj s) q=
      -conj (positiveCurveExtension W s q) := by
  by_cases hq : 0 < q
  · simp only [positiveCurveExtension_of_pos W s hq,
      positiveCurveExtension_of_pos (negConjugatePhaseCurve W) (-conj s) hq]
    rfl
  · simp only [positiveCurveExtension_of_nonpos _ _ (le_of_not_gt hq)]

theorem DysonContourArc.eq_of_path_velocity_eq {a b : ℝ} (U V : DysonContourArc a b)
    (hP : U.path=V.path) (hV : U.velocity=V.velocity) : U=V := by
  cases U
  cases V
  cases hP
  cases hV
  rfl

theorem dysonGlobalAscentArc_negConjugate {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v a b : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) :
    let hMassN : dysonHeightMass (fun i => -x i) (-u) v=t⁻¹ := by
      simpa only [dysonHeightMass_neg_source] using hMass
    dysonGlobalAscentArc (fun i => -x i) ht hv hMassN (negConjugatePhaseCurve W)
      (negConjugatePhaseCurve_upper W hUpper) (negConjugatePhaseCurve_ascent_phase x t u v hv W hUpper hPhase) ha hab=
      (dysonGlobalAscentArc x ht hv hMass W hUpper hPhase ha hab).negConj := by
  intro hMassN
  let U := dysonGlobalAscentArc x ht hv hMass W hUpper hPhase ha hab
  let V := dysonGlobalAscentArc (fun i => -x i) ht hv hMassN (negConjugatePhaseCurve W)
    (negConjugatePhaseCurve_upper W hUpper) (negConjugatePhaseCurve_ascent_phase x t u v hv W hUpper hPhase) ha hab
  have hPath : V.path=fun q => -conj (U.path q) := by
    funext q
    exact (congrArg (fun s => positiveCurveExtension (negConjugatePhaseCurve W) s q)
      (stieltjesSpectralPoint_neg_re u v)).trans (positiveCurveExtension_negConjugatePhaseCurve W _ q)
  apply V.eq_of_path_velocity_eq U.negConj hPath
  funext q
  by_cases hq : 0 < q
  · have hDU : HasDerivAt U.path (U.velocity q) q := by
      simpa only [U,dysonGlobalAscentArc,dysonGlobalSteepArc_path,dysonGlobalSteepArc_velocity,
        Complex.ofReal_one,mul_one,one_mul] using
        hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass (σ:=1) (by norm_num) W hUpper
          (fun z => by simpa only [Complex.ofReal_one,mul_one] using hPhase z) hq
    have hDV : HasDerivAt V.path (V.velocity q) q := by
      simpa only [V,dysonGlobalAscentArc,dysonGlobalSteepArc_path,dysonGlobalSteepArc_velocity,
        Complex.ofReal_one,mul_one,one_mul] using
        hasDerivAt_positiveCurveExtension_of_steepPhase (fun i => -x i) ht hv hMassN (σ:=1) (by norm_num)
          (negConjugatePhaseCurve W) (negConjugatePhaseCurve_upper W hUpper)
          (fun z => by simpa only [Complex.ofReal_one,mul_one] using
            negConjugatePhaseCurve_ascent_phase x t u v hv W hUpper hPhase z) hq
    have hDNeg := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt q hDU).neg
    have hNeg : HasDerivAt V.path (-conj (U.velocity q)) q := by
      change HasDerivAt (fun r => -conj (U.path r)) (-conj (U.velocity q)) q at hDNeg
      rw [←hPath] at hDNeg
      exact hDNeg
    exact hDV.unique hNeg
  · have hq' : q ≤ 0 := le_of_not_gt hq
    have hD₁ := (deriv_finiteDysonPhase_eq_zero_iff_eq_saddle x ht hv hMass
      (show 0 < (stieltjesSpectralPoint u v).im by simpa only [stieltjesSpectralPoint_im] using hv)).mpr rfl
    have hD₂ := (deriv_finiteDysonPhase_eq_zero_iff_eq_saddle (fun i => -x i) ht hv hMassN
      (show 0 < (stieltjesSpectralPoint (-u) v).im by simpa only [stieltjesSpectralPoint_im] using hv)).mpr rfl
    simp only [V,U,dysonGlobalAscentArc,dysonGlobalSteepArc_velocity,
      DysonContourArc.negConj_velocity,positiveCurveExtension_of_nonpos _ _ hq',hD₁,hD₂,
      inv_zero,mul_zero,map_zero,neg_zero]

end
end AggarwalHuang
