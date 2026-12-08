import AggarwalHuang.DysonSmoothArcReversal
import AggarwalHuang.DysonGlobalSteepArcs

namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

 theorem continuousOn_dysonGlobalAscentArc_velocity {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v a b : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (dysonGlobalAscentArc x ht hv hMass W hUpper hPhase ha hab).velocity (Icc a b) := by
  have h := continuousOn_positiveCurveExtension_steep_velocity x ht hv hMass (σ:=1) (by norm_num)
    W hUpper (fun q => by simpa only [Complex.ofReal_one,mul_one] using hPhase q)
  exact h.mono (fun q hq => ha.trans_le hq.1)

theorem hasDerivAt_dysonGlobalAscentArc_path {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v a b : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) :
    ∀ q ∈ Icc a b,HasDerivAt (dysonGlobalAscentArc x ht hv hMass W hUpper hPhase ha hab).path
      ((dysonGlobalAscentArc x ht hv hMass W hUpper hPhase ha hab).velocity q) q := by
  intro q hq
  exact hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass (σ:=1) (by norm_num)
    W hUpper (fun q => by simpa only [Complex.ofReal_one,mul_one] using hPhase q) (ha.trans_le hq.1)

def dysonReversedGlobalAscentArc {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v a b : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) : DysonContourArc a b :=
  (dysonGlobalAscentArc x ht hv hMass W hUpper hPhase ha hab).reversed hab
    (continuousOn_dysonGlobalAscentArc_velocity x ht hv hMass W hUpper hPhase ha hab)
    (hasDerivAt_dysonGlobalAscentArc_path x ht hv hMass W hUpper hPhase ha hab)

theorem dysonReversedGlobalAscentArc_integral {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v a b : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) (f : ℂ → ℂ) :
    (dysonReversedGlobalAscentArc x ht hv hMass W hUpper hPhase ha hab).integral f=
      -(dysonGlobalAscentArc x ht hv hMass W hUpper hPhase ha hab).integral f :=
  DysonContourArc.integral_reversed _ _ _ _ f

end
end AggarwalHuang
