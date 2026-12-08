import AggarwalHuang.NativeReflectedOppositeCountEndpointLogs

/-! # The full opposite-arm side jump remains an explicit finite endpoint corner -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

private theorem native_integral_mul_side_add {a b : ℝ} (hab : a ≤ b)
    (U : DysonContourArc a b) (F H L : ℂ → ℂ) (C : ℂ)
    (hHC : ContinuousOn H (U.path '' Icc a b)) (hLC : ContinuousOn L (U.path '' Icc a b))
    (hEq : ∀ z ∈ U.path '' Icc a b,F z=H z+C) :
    U.integral (fun z => F z*L z)=U.integral (fun z => H z*L z)+C*U.integral L := by
  have hIH : IntervalIntegrable (fun p => U.velocity p * (H (U.path p) * L (U.path p))) volume a b :=
    U.intervalIntegrable_integrand hab (hHC.mul hLC)
  have hIL := U.intervalIntegrable_integrand hab hLC
  change (∫ p in a..b,U.velocity p*(F (U.path p)*L (U.path p)))=
    (∫ p in a..b,U.velocity p*(H (U.path p)*L (U.path p)))+C*(∫ p in a..b,U.velocity p*L (U.path p))
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hIH (hIL.const_mul C)]
  apply intervalIntegral.integral_congr
  intro p hp
  rw [uIcc_of_le hab] at hp
  dsimp only
  rw [hEq _ (mem_image_of_mem _ hp)]
  ring

theorem native_reflected_opposite_real_caps_pair_eq_endpoint_logs_add_side_jump
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (F H : ℂ → ℂ) (C : ℂ)
    (hF : Measurable F)
    (hHC_U : ∀ e : Bool,ContinuousOn H ((if e then U.conjugate else U).path '' Icc a b))
    (hHC_V : ∀ f : Bool,ContinuousOn H ((if f then V.conjugate else V).path '' Icc c d))
    (hLeft : ∀ e : Bool,∀ z ∈ (if e then U.conjugate else U).path '' Icc a b,F z=H z)
    (hRight : ∀ f : Bool,∀ w ∈ (if f then V.conjugate else V).path '' Icc c d,F w=H w+C)
    (hRealU : (U.path a).im=0) (hRealV : (V.path d).im=0)
    (hSlit : ∀ e f : Bool,∀ p ∈ Icc a b,∀ q ∈ Icc c d,
      (if f then conj (V.path q) else V.path q)-(if e then conj (U.path p) else U.path p) ∈ Complex.slitPlane) :
    nativeReflectedDividedDifferencePair U V F=
      nativeOppositeEndpointLogPair U V H+C*reflectedCauchyCorner (V.path c) (U.path b) := by
  let A (e : Bool) := if e then U.conjugate else U
  let B (f : Bool) := if f then V.conjugate else V
  let L := fun w => Complex.log (w-U.path b)-Complex.log (w-conj (U.path b))
  let P := fun w => complexCauchySecondPrimitive (w-U.path b)-complexCauchySecondPrimitive (w-conj (U.path b))
  have hFC_U (e : Bool) : ContinuousOn F ((A e).path '' Icc a b) :=
    (hHC_U e).congr (fun z hz => hLeft e z hz)
  have hFC_V (f : Bool) : ContinuousOn F ((B f).path '' Icc c d) :=
    ((hHC_V f).add continuousOn_const).congr (fun w hw => hRight f w hw)
  have hEq := native_reflected_opposite_real_caps_pair_eq_endpoint_logs hab hcd U V F hF hFC_U hFC_V hRealU hRealV hSlit
  have hD (f : Bool) : ∀ w ∈ (B f).path '' Icc c d,HasDerivAt P (L w) w := by
    rintro w ⟨q,hq,rfl⟩
    have h0 : (B f).path q-U.path b ∈ Complex.slitPlane := by
      cases f
      · exact hSlit false false b ⟨hab,le_rfl⟩ q hq
      · exact hSlit false true b ⟨hab,le_rfl⟩ q hq
    have h1 : (B f).path q-conj (U.path b) ∈ Complex.slitPlane := by
      cases f
      · exact hSlit true false b ⟨hab,le_rfl⟩ q hq
      · exact hSlit true true b ⟨hab,le_rfl⟩ q hq
    have hD0 : HasDerivAt (fun w => complexCauchySecondPrimitive (w-U.path b))
        (Complex.log ((B f).path q-U.path b)) ((B f).path q) := by
      simpa only [Function.comp_def,id_eq,mul_one] using (hasDerivAt_complexCauchySecondPrimitive h0).comp
        ((B f).path q) ((hasDerivAt_id ((B f).path q)).sub_const (U.path b))
    have hD1 : HasDerivAt (fun w => complexCauchySecondPrimitive (w-conj (U.path b)))
        (Complex.log ((B f).path q-conj (U.path b))) ((B f).path q) := by
      simpa only [Function.comp_def,id_eq,mul_one] using (hasDerivAt_complexCauchySecondPrimitive h1).comp
        ((B f).path q) ((hasDerivAt_id ((B f).path q)).sub_const (conj (U.path b)))
    exact hD0.sub hD1
  have hLC (f : Bool) : ContinuousOn L ((B f).path '' Icc c d) := by
    intro w hw
    have hLog0 : w-U.path b ∈ Complex.slitPlane := by
      obtain ⟨q,hq,rfl⟩ := hw
      cases f
      · exact hSlit false false b ⟨hab,le_rfl⟩ q hq
      · exact hSlit false true b ⟨hab,le_rfl⟩ q hq
    have hLog1 : w-conj (U.path b) ∈ Complex.slitPlane := by
      obtain ⟨q,hq,rfl⟩ := hw
      cases f
      · exact hSlit true false b ⟨hab,le_rfl⟩ q hq
      · exact hSlit true true b ⟨hab,le_rfl⟩ q hq
    have hCont0 : ContinuousAt (fun z : ℂ => z-U.path b) w := continuousAt_id.sub continuousAt_const
    have hCont1 : ContinuousAt (fun z : ℂ => z-conj (U.path b)) w := continuousAt_id.sub continuousAt_const
    exact (((Complex.hasDerivAt_log hLog0).continuousAt.comp (f:=fun z : ℂ => z-U.path b) hCont0).sub
      ((Complex.hasDerivAt_log hLog1).continuousAt.comp (f:=fun z : ℂ => z-conj (U.path b)) hCont1)).continuousWithinAt
  have hI (f : Bool) := native_integral_mul_side_add hcd (B f) F H L C (hHC_V f) (hLC f) (hRight f)
  have hPrimitive (f : Bool) := (B f).integral_eq_sub_of_primitive hcd (hD f) (hLC f)
  have hReal : conj (V.path d)=V.path d := by apply Complex.ext <;> simp [hRealV]
  have hCorner : -V.integral L+V.conjugate.integral L=reflectedCauchyCorner (V.path c) (U.path b) := by
    have hP0 := hPrimitive false
    have hP1 := hPrimitive true
    simp only [B,Bool.false_eq_true,if_false,if_true] at hP0 hP1
    rw [hP0,hP1]
    dsimp only [P]
    simp only [DysonContourArc.conjugate,hReal]
    unfold reflectedCauchyCorner
    ring
  have hLeftEq (e : Bool) :
      (A e).integral (fun z => F z*(Complex.log (V.path c-z)-Complex.log (conj (V.path c)-z)))=
        (A e).integral (fun z => H z*(Complex.log (V.path c-z)-Complex.log (conj (V.path c)-z))) := by
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le hab] at hp
    change (A e).velocity p*(F ((A e).path p)*_)=_
    rw [hLeft e _ (mem_image_of_mem _ hp)]
  rw [hEq]
  unfold nativeOppositeEndpointLogPair
  have hL0 := hLeftEq false
  have hL1 := hLeftEq true
  have hI0 := hI false
  have hI1 := hI true
  simp only [A,B,L,Bool.false_eq_true,if_false,if_true] at hL0 hL1 hI0 hI1
  rw [hL0,hL1,hI0,hI1]
  dsimp only [L] at hCorner
  linear_combination C*hCorner

end
end AggarwalHuang
