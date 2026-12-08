import AggarwalHuang.DysonReflectedAscentTailIntegral
import AggarwalHuang.RadialPhaseBranchRealEnds

/-! # Uniform reflected ascent tail bounds from the genuine left real end -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

theorem eventually_dyson_reflected_left_ascent_tail_integrable_bound
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (hP : 0 < P) (hN : ((m+1:ℕ):ℝ) ≤ P) (hT : t ≤ P)
    (hSource : ∀ i,|x i| ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (hθ : 0 ≤ (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hLeft : Tendsto (fun q =>
      (positiveCurveExtension W (stieltjesSpectralPoint u v) q).re) atTop atBot)
    (B : ℝ) :
    let U := positiveCurveExtension W (stieltjesSpectralPoint u v)
    let V := fun q => (deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (U q))⁻¹
    ∀ᶠ a in atTop,0 < a ∧ ∀ w : ℂ,|w.re| ≤ B →
      IntegrableOn (fun q => V q/(w-U q)-conj (V q)/(w-conj (U q))) (Ioi a) volume ∧
      (∫ q in Ioi a,‖V q/(w-U q)-conj (V q)/(w-conj (U q))‖) ≤
        24*t*((m+1:ℕ):ℝ)*Real.pi/(-(U a).re)^2 := by
  intro U V
  let R := max (3*P) (2*|B|)
  have hEvent : ∀ᶠ q in atTop,(U q).re ≤ -R :=
    hLeft.eventually (eventually_le_atBot (-R))
  obtain ⟨M,hM⟩ := eventually_atTop.mp hEvent
  filter_upwards [eventually_ge_atTop (max M 1)] with a ha
  have ha0 : 0 < a := zero_lt_one.trans_le ((le_max_right M 1).trans ha)
  refine ⟨ha0,fun w hw => ?_⟩
  have hFar (q : ℝ) (hq : q ∈ Ici a) : (U q).re ≤ -R :=
    hM q (((le_max_left M 1).trans ha).trans hq)
  have hR : 3*P ≤ R := le_max_left _ _
  have hwR : |w.re| ≤ R/2 := by
    have hBR : 2*|B| ≤ R := le_max_right _ _
    linarith only [hw,hBR,le_abs_self B]
  have h := dyson_reflected_left_ascent_tail_integrable_integral_norm_le x ht hv hMass
    hP hN hT hSource hE hθ W hUpper hPhase ha0 hR hFar w hwR
  exact ⟨h.1,h.2.2⟩

theorem tendsto_reflected_ascent_left_tail_budget_zero
    (U : ℝ → ℂ) (hLeft : Tendsto (fun q => (U q).re) atTop atBot) (C : ℝ) :
    Tendsto (fun q => C/(-(U q).re)^2) atTop (𝓝 0) := by
  have hU : Tendsto (fun q => -(U q).re) atTop atTop :=
    tendsto_neg_atBot_atTop.comp hLeft
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (α:=ℝ) (show (2:ℕ)≠0 by decide)).comp hU)

end
end AggarwalHuang
