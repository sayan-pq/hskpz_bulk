import AggarwalHuang.DysonMorseComplementCurveRegularity

/-! # Native compact arcs of the actual global steep phase branches -/

namespace AggarwalHuang

open Complex Set

noncomputable section

def dysonGlobalSteepArc {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hσ : σ ≠ 0)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : DysonContourArc a b := by
  let s := stieltjesSpectralPoint u v
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let Z := positiveCurveExtension W s
  have hPos (q : ℝ) (hq : q ∈ Icc a b) : 0 < q := ha.trans_le hq.1
  have hCont : ContinuousOn Z (Icc a b) :=
    (continuousOn_positiveCurveExtension_Ioi W s).mono (fun q hq => hPos q hq)
  have hU (q : ℝ) (hq : q ∈ Icc a b) : 0 < (Z q).im := by
    simpa only [Z,positiveCurveExtension_of_pos W s (hPos q hq)] using hUpper ⟨q,hPos q hq⟩
  have hOff (q : ℝ) (hq : q ∈ Icc a b) : Z q ≠ s :=
    steep_positiveCurveExtension_ne_saddle x t _ σ hσ s W hPhase (hPos q hq)
  have hP (q : ℝ) (hq : q ∈ Icc a b) : Φ (Z q)=Φ s+(q:ℂ)*(σ:ℂ) := by
    rw [show Z q=W ⟨q,hPos q hq⟩ from positiveCurveExtension_of_pos W s (hPos q hq)]
    exact hPhase ⟨q,hPos q hq⟩
  exact dysonPhaseLiftArc x ht hv hMass hab Z hCont hU hOff (Φ s) (σ:ℂ) hP

@[simp] theorem dysonGlobalSteepArc_path {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hσ : σ ≠ 0)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (dysonGlobalSteepArc x ht hv hMass hσ W hUpper hPhase ha hab).path=
      positiveCurveExtension W (stieltjesSpectralPoint u v) := rfl

@[simp] theorem dysonGlobalSteepArc_velocity {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hσ : σ ≠ 0)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (dysonGlobalSteepArc x ht hv hMass hσ W hUpper hPhase ha hab).velocity=
      fun q => (σ:ℂ)*(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
        (positiveCurveExtension W (stieltjesSpectralPoint u v) q))⁻¹ := rfl

def dysonGlobalDescentArc {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : DysonContourArc a b :=
  dysonGlobalSteepArc x ht hv hMass (σ := -1) (by norm_num) W hUpper (fun q => by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hPhase q) ha hab

def dysonGlobalAscentArc {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : DysonContourArc a b :=
  dysonGlobalSteepArc x ht hv hMass (σ := 1) (by norm_num) W hUpper (fun q => by
    simpa only [Complex.ofReal_one,mul_one] using hPhase q) ha hab

end
end AggarwalHuang
