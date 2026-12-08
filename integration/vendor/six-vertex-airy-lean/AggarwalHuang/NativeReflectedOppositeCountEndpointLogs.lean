import AggarwalHuang.DysonArcBranchDefectReciprocity
import AggarwalHuang.DysonReflectedDividedDifferenceChain
import AggarwalHuang.NativeReflectedCauchyRectangle

/-! # Opposite real-capped divided differences reduce to fixed endpoint logarithms -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

private theorem weighted_cauchy_outer_sub {a b c d j k : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (W : DysonContourArc j k)
    (H : ℂ → ℂ) (hH : Measurable H) (hHC : ContinuousOn H (W.path '' Icc j k))
    (hUW : ∀ p ∈ Icc a b,∀ r ∈ Icc j k,U.path p ≠ W.path r)
    (hVW : ∀ q ∈ Icc c d,∀ r ∈ Icc j k,V.path q ≠ W.path r) :
    W.integral (fun w => H w*U.integral (fun u => (u-w)⁻¹))-
      W.integral (fun w => H w*V.integral (fun v => (v-w)⁻¹))=
      W.integral (fun w => H w*(U.integral (fun u => (u-w)⁻¹)-V.integral (fun v => (v-w)⁻¹))) := by
  have hIU := U.intervalIntegrable_weighted_cauchy_outer hab hjk W H hH hHC hUW
  have hIV := V.intervalIntegrable_weighted_cauchy_outer hcd hjk W H hH hHC hVW
  change (∫ r in j..k,W.velocity r*(H (W.path r)*U.integral (fun u => (u-W.path r)⁻¹)))-
    (∫ r in j..k,W.velocity r*(H (W.path r)*V.integral (fun v => (v-W.path r)⁻¹)))=
    ∫ r in j..k,W.velocity r*(H (W.path r)*(U.integral (fun u => (u-W.path r)⁻¹)-V.integral (fun v => (v-W.path r)⁻¹)))
  rw [←intervalIntegral.integral_sub hIU hIV]
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp only
  ring

def nativeOppositeEndpointLogPair {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) : ℂ :=
  U.integral (fun z => H z*(Complex.log (V.path c-z)-Complex.log (conj (V.path c)-z)))-
    U.conjugate.integral (fun z => H z*(Complex.log (V.path c-z)-Complex.log (conj (V.path c)-z)))-
    V.integral (fun w => H w*(Complex.log (w-U.path b)-Complex.log (w-conj (U.path b))))+
    V.conjugate.integral (fun w => H w*(Complex.log (w-U.path b)-Complex.log (w-conj (U.path b))))

theorem native_reflected_opposite_real_caps_pair_eq_endpoint_logs
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hH : Measurable H)
    (hHC_U : ∀ e : Bool,ContinuousOn H ((if e then U.conjugate else U).path '' Icc a b))
    (hHC_V : ∀ f : Bool,ContinuousOn H ((if f then V.conjugate else V).path '' Icc c d))
    (hRealU : (U.path a).im=0) (hRealV : (V.path d).im=0)
    (hSlit : ∀ e f : Bool,∀ p ∈ Icc a b,∀ q ∈ Icc c d,
      (if f then conj (V.path q) else V.path q)-(if e then conj (U.path p) else U.path p) ∈ Complex.slitPlane) :
    nativeReflectedDividedDifferencePair U V H=nativeOppositeEndpointLogPair U V H := by
  let A (e : Bool) := if e then U.conjugate else U
  let B (f : Bool) := if f then V.conjugate else V
  have hSlit' (e f : Bool) (p : ℝ) (hp : p ∈ Icc a b) (q : ℝ) (hq : q ∈ Icc c d) :
      (B f).path q-(A e).path p ∈ Complex.slitPlane := by
    cases e <;> cases f
    · exact hSlit false false p hp q hq
    · exact hSlit false true p hp q hq
    · exact hSlit true false p hp q hq
    · exact hSlit true true p hp q hq
  have hNo (e f : Bool) : ∀ p ∈ Icc a b,∀ q ∈ Icc c d,(A e).path p ≠ (B f).path q := by
    intro p hp q hq he
    have h := Complex.slitPlane_ne_zero (hSlit' e f p hp q hq)
    change (B f).path q-(A e).path p ≠ 0 at h
    exact h (sub_eq_zero.mpr he.symm)
  have hRecip (e f : Bool) := (A e).cauchy_reciprocity_finite hab hcd (B f) H hH (hHC_U e) (hHC_V f) (hNo e f)
  have hUa : conj (U.path a)=U.path a := by apply Complex.ext <;> simp [hRealU]
  have hVd : conj (V.path d)=V.path d := by apply Complex.ext <;> simp [hRealV]
  have hInnerU (f : Bool) (q : ℝ) (hq : q ∈ Icc c d) :
      U.integral (fun u => (u-(B f).path q)⁻¹)-U.conjugate.integral (fun u => (u-(B f).path q)⁻¹)=
        Complex.log ((B f).path q-U.path b)-Complex.log ((B f).path q-conj (U.path b)) := by
    have h0 := U.integral_simplePole_of_slit hab ((B f).path q) (-1) (by norm_num)
      (fun p hp => by simpa only [A, Bool.false_eq_true, ite_false, neg_one_mul, neg_sub] using hSlit' false f p hp q hq)
    have h1 := U.conjugate.integral_simplePole_of_slit hab ((B f).path q) (-1) (by norm_num)
      (fun p hp => by simpa only [A, Bool.true_eq, ite_true, neg_one_mul, neg_sub] using hSlit' true f p hp q hq)
    rw [h0,h1]
    simp only [neg_one_mul,neg_sub,DysonContourArc.conjugate,hUa]
    ring
  have hInnerV (e : Bool) (p : ℝ) (hp : p ∈ Icc a b) :
      V.integral (fun w => (w-(A e).path p)⁻¹)-V.conjugate.integral (fun w => (w-(A e).path p)⁻¹)=
        -(Complex.log (V.path c-(A e).path p)-Complex.log (conj (V.path c)-(A e).path p)) := by
    have h0 := V.integral_simplePole_of_slit hcd ((A e).path p) 1 (by norm_num)
      (fun q hq => by simpa only [B, Bool.false_eq_true, ite_false, one_mul] using hSlit' e false p hp q hq)
    have h1 := V.conjugate.integral_simplePole_of_slit hcd ((A e).path p) 1 (by norm_num)
      (fun q hq => by simpa only [B, Bool.true_eq, ite_true, one_mul] using hSlit' e true p hp q hq)
    rw [h0,h1]
    simp only [one_mul,DysonContourArc.conjugate,hVd]
    ring
  have hGroupU (f : Bool) :
      (B f).integral (fun w => H w*U.integral (fun u => (u-w)⁻¹))-
        (B f).integral (fun w => H w*U.conjugate.integral (fun u => (u-w)⁻¹))=
      (B f).integral (fun w => H w*(Complex.log (w-U.path b)-Complex.log (w-conj (U.path b)))) := by
    rw [weighted_cauchy_outer_sub hab hab hcd U U.conjugate (B f) H hH (hHC_V f) (hNo false f) (hNo true f)]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hcd] at hq
    change (B f).velocity q*(H ((B f).path q)*_)=_
    rw [hInnerU f q hq]
  have hGroupV (e : Bool) :
      (A e).integral (fun z => H z*V.integral (fun w => (w-z)⁻¹))-
        (A e).integral (fun z => H z*V.conjugate.integral (fun w => (w-z)⁻¹))=
      -(A e).integral (fun z => H z*(Complex.log (V.path c-z)-Complex.log (conj (V.path c)-z))) := by
    rw [weighted_cauchy_outer_sub hcd hcd hab V V.conjugate (A e) H hH (hHC_U e)
      (fun q hq p hp => (hNo e false p hp q hq).symm) (fun q hq p hp => (hNo e true p hp q hq).symm)]
    change (∫ p in a..b,(A e).velocity p*(H ((A e).path p)*
      (V.integral (fun w => (w-(A e).path p)⁻¹)-V.conjugate.integral (fun w => (w-(A e).path p)⁻¹))))=
      -(∫ p in a..b,(A e).velocity p*(H ((A e).path p)*
        (Complex.log (V.path c-(A e).path p)-Complex.log (conj (V.path c)-(A e).path p))))
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le hab] at hp
    change (A e).velocity p*(H ((A e).path p)*
      (V.integral (fun w => (w-(A e).path p)⁻¹)-V.conjugate.integral (fun w => (w-(A e).path p)⁻¹)))=_
    rw [hInnerV e p hp]
    ring
  have h00 := hRecip false false
  have h01 := hRecip false true
  have h10 := hRecip true false
  have h11 := hRecip true true
  have hU0 := hGroupU false
  have hU1 := hGroupU true
  have hV0 := hGroupV false
  have hV1 := hGroupV true
  unfold nativeReflectedDividedDifferencePair nativeDividedDifferencePair nativeOppositeEndpointLogPair
  simp only [A,B,Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11 hU0 hU1 hV0 hV1
  linear_combination h00-h01-h10+h11-hU0+hU1-hV0+hV1

end
end AggarwalHuang
