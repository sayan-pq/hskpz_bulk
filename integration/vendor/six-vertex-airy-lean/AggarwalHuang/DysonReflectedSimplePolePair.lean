import AggarwalHuang.DysonReflectedDividedDifferenceChain

/-! # Explicit source-pole contributions to the finite reflected divided-difference pair -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

def nativeReflectedPoleIntegral {a b : ℝ} (U : DysonContourArc a b) (s : ℂ) : ℂ :=
  U.integral (fun z => (z-s)⁻¹)-U.conjugate.integral (fun z => (z-s)⁻¹)

theorem dslope_simplePole {c s z w : ℂ} (hz : z ≠ s) (hw : w ≠ s) :
    dslope (fun v : ℂ => c/(v-s)) z w= -c/((z-s)*(w-s)) := by
  by_cases hzw : z=w
  · subst w
    rw [dslope_same]
    have hD := ((hasDerivAt_const z c).div ((hasDerivAt_id z).sub_const s) (sub_ne_zero.mpr hz)).deriv
    change deriv (fun v : ℂ => c/(v-s)) z = _ at hD
    simpa only [id_eq,zero_mul,mul_one,zero_sub,pow_two] using hD
  · rw [dslope_of_ne _ (Ne.symm hzw),slope_def_field]
    field_simp [sub_ne_zero.mpr hz,sub_ne_zero.mpr hw,sub_ne_zero.mpr (Ne.symm hzw)]
    ring

theorem nativeDividedDifferencePair_simplePole
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (A s : ℂ)
    (hU : s ∉ U.path '' Icc a b) (hV : s ∉ V.path '' Icc c d) :
    nativeDividedDifferencePair U V (fun z => A/(z-s))=
      -A*U.integral (fun z => (z-s)⁻¹)*V.integral (fun z => (z-s)⁻¹) := by
  have hInner {v : ℂ} (hv : v ≠ s) :
      U.integral (fun z => dslope (fun z => A/(z-s)) z v)=
        (-A*(v-s)⁻¹)*U.integral (fun z => (z-s)⁻¹) := by
    change (∫ q in a..b,U.velocity q*dslope (fun z => A/(z-s)) (U.path q) v)=_
    calc
      _ = ∫ q in a..b,(-A*(v-s)⁻¹)*(U.velocity q*(U.path q-s)⁻¹) := by
        apply intervalIntegral.integral_congr
        intro q hq
        rw [uIcc_of_le hab] at hq
        dsimp only
        have hNoq : U.path q ≠ s := fun he => hU ⟨q,hq,he⟩
        rw [dslope_simplePole hNoq hv]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  change (∫ r in c..d,V.velocity r*U.integral (fun z => dslope (fun z => A/(z-s)) z (V.path r)))=_
  calc
    _ = ∫ r in c..d,(-A*U.integral (fun z => (z-s)⁻¹))*(V.velocity r*(V.path r-s)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hcd] at hr
      dsimp only
      have hNor : V.path r ≠ s := fun he => hV ⟨r,hr,he⟩
      rw [hInner hNor]
      ring
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem nativeReflectedDividedDifferencePair_simplePole
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (A s : ℂ)
    (hU : s ∉ U.path '' Icc a b) (hV : s ∉ V.path '' Icc c d)
    (hUS : s ∉ U.conjugate.path '' Icc a b) (hVS : s ∉ V.conjugate.path '' Icc c d) :
    nativeReflectedDividedDifferencePair U V (fun z => A/(z-s))=
      -A*nativeReflectedPoleIntegral U s*nativeReflectedPoleIntegral V s := by
  unfold nativeReflectedDividedDifferencePair nativeReflectedPoleIntegral
  rw [nativeDividedDifferencePair_simplePole hab hcd U V A s hU hV,
    nativeDividedDifferencePair_simplePole hab hcd U V.conjugate A s hU hVS,
    nativeDividedDifferencePair_simplePole hab hcd U.conjugate V A s hUS hV,
    nativeDividedDifferencePair_simplePole hab hcd U.conjugate V.conjugate A s hUS hVS]
  ring

theorem nativeReflectedPoleIntegral_eq_endpoint_logs_of_upper
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) (s : ℝ)
    (hUpper : ∀ q ∈ Icc a b,0 < (U.path q).im) :
    nativeReflectedPoleIntegral U (s:ℂ)=
      (Complex.log (U.path b-(s:ℂ))-Complex.log (U.path a-(s:ℂ)))-
        (Complex.log (conj (U.path b)-(s:ℂ))-Complex.log (conj (U.path a)-(s:ℂ))) := by
  have hUS : ∀ q ∈ Icc a b,(1:ℂ)*(U.path q-(s:ℂ)) ∈ Complex.slitPlane := by
    intro q hq
    apply Complex.mem_slitPlane_iff.mpr
    right
    simpa only [one_mul,Complex.sub_im,Complex.ofReal_im,sub_zero] using (hUpper q hq).ne'
  have hLS : ∀ q ∈ Icc a b,(1:ℂ)*(U.conjugate.path q-(s:ℂ)) ∈ Complex.slitPlane := by
    intro q hq
    apply Complex.mem_slitPlane_iff.mpr
    right
    simp only [one_mul]
    change (conj (U.path q)-(s:ℂ)).im ≠ 0
    simpa only [Complex.sub_im,Complex.conj_im,Complex.ofReal_im,sub_zero,neg_ne_zero] using (hUpper q hq).ne'
  unfold nativeReflectedPoleIntegral
  rw [U.integral_simplePole_of_slit hab (s:ℂ) 1 one_ne_zero hUS,
    U.conjugate.integral_simplePole_of_slit hab (s:ℂ) 1 one_ne_zero hLS]
  simp only [one_mul]
  rfl

end
end AggarwalHuang
