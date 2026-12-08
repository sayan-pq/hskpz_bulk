import AggarwalHuang.DysonGraphCountCorrectionFourEndpointIdentity

/-! # Real finishing endpoints cancel before endpoint-log norm estimates -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

private theorem endpoint_log_pair_sub {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hEnd : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*Complex.log (V.path r-U.path b))) volume c d)
    (hStart : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*Complex.log (V.path r-U.path a))) volume c d) :
    nativeEndpointLogPair U V H=
      V.integral (fun v => H v*Complex.log (v-U.path b))-
      V.integral (fun v => H v*Complex.log (v-U.path a)) := by
  unfold nativeEndpointLogPair DysonContourArc.integral
  rw [←intervalIntegral.integral_sub hEnd hStart]
  exact intervalIntegral.integral_congr fun r _ => by ring

private theorem native_log_norm_bound {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (H : ℂ → ℂ) (z : ℂ) {B : ℝ}
    (_hI : IntervalIntegrable (fun r => U.velocity r*(H (U.path r)*Complex.log (U.path r-z))) volume a b)
    (hM : (∫ r in a..b,‖U.velocity r*(H (U.path r)*Complex.log (U.path r-z))‖) ≤ B) :
    ‖U.integral (fun v => H v*Complex.log (v-z))‖ ≤ B :=
  (intervalIntegral.norm_integral_le_integral_norm hab).trans hM

theorem nativeReflectedEndpointLogPair_real_finished_eq_cutoff_logs {a b c d A B : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hFinishU : U.path b=(A:ℂ)) (hFinishV : V.path d=(B:ℂ))
    (hCutI : ∀ e f : Bool,
      let X := if e then U.conjugate else U
      let Y := if f then V.conjugate else V
      IntervalIntegrable (fun r => Y.velocity r*(H (Y.path r)*Complex.log (Y.path r-X.path a))) volume c d ∧
      IntervalIntegrable (fun q => X.velocity q*(H (X.path q)*Complex.log (X.path q-Y.path c))) volume a b)
    (hRealI : ∀ e : Bool,
      IntervalIntegrable (fun r => (if e then V.conjugate else V).velocity r*
        (H ((if e then V.conjugate else V).path r)*Complex.log ((if e then V.conjugate else V).path r-(A:ℂ)))) volume c d ∧
      IntervalIntegrable (fun q => (if e then U.conjugate else U).velocity q*
        (H ((if e then U.conjugate else U).path q)*Complex.log ((if e then U.conjugate else U).path q-(B:ℂ)))) volume a b) :
    nativeReflectedEndpointLogPair U V H=
      -((V.integral (fun v => H v*Complex.log (v-U.path a))-
        V.integral (fun v => H v*Complex.log (v-conj (U.path a)))-
        V.conjugate.integral (fun v => H v*Complex.log (v-U.path a))+
        V.conjugate.integral (fun v => H v*Complex.log (v-conj (U.path a))))+
      (U.integral (fun u => H u*Complex.log (u-V.path c))-
        U.integral (fun u => H u*Complex.log (u-conj (V.path c)))-
        U.conjugate.integral (fun u => H u*Complex.log (u-V.path c))+
        U.conjugate.integral (fun u => H u*Complex.log (u-conj (V.path c))))) := by
  have hEq (e f : Bool) :
      nativeEndpointLogPair (if e then U.conjugate else U) (if f then V.conjugate else V) H=
        (if f then V.conjugate else V).integral (fun v => H v*Complex.log (v-(A:ℂ)))-
        (if f then V.conjugate else V).integral (fun v => H v*Complex.log
          (v-(if e then conj (U.path a) else U.path a))) := by
    have hAS : (if e then U.conjugate else U).path b=(A:ℂ) := by
      cases e <;> simp only [Bool.false_eq_true,if_false,if_true,DysonContourArc.conjugate,hFinishU,Complex.conj_ofReal]
    have hAE : (if e then U.conjugate else U).path a=(if e then conj (U.path a) else U.path a) := by
      cases e <;> rfl
    have h := endpoint_log_pair_sub (if e then U.conjugate else U) (if f then V.conjugate else V) H
      (by simpa only [hAS] using (hRealI f).1) (hCutI e f).1
    simpa only [hAS,hAE] using h
  have hEq' (e f : Bool) :
      nativeEndpointLogPair (if f then V.conjugate else V) (if e then U.conjugate else U) H=
        (if e then U.conjugate else U).integral (fun u => H u*Complex.log (u-(B:ℂ)))-
        (if e then U.conjugate else U).integral (fun u => H u*Complex.log
          (u-(if f then conj (V.path c) else V.path c))) := by
    have hBS : (if f then V.conjugate else V).path d=(B:ℂ) := by
      cases f <;> simp only [Bool.false_eq_true,if_false,if_true,DysonContourArc.conjugate,hFinishV,Complex.conj_ofReal]
    have hBE : (if f then V.conjugate else V).path c=(if f then conj (V.path c) else V.path c) := by
      cases f <;> rfl
    have h := endpoint_log_pair_sub (if f then V.conjugate else V) (if e then U.conjugate else U) H
      (by simpa only [hBS] using (hRealI e).2) (hCutI e f).2
    simpa only [hBS,hBE] using h
  have h00 := hEq false false
  have h01 := hEq false true
  have h10 := hEq true false
  have h11 := hEq true true
  have g00 := hEq' false false
  have g01 := hEq' false true
  have g10 := hEq' true false
  have g11 := hEq' true true
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11 g00 g01 g10 g11
  unfold nativeReflectedEndpointLogPair
  rw [h00,h01,h10,h11,g00,g01,g10,g11]
  ring

theorem norm_nativeReflectedEndpointLogPair_real_finished_le_eight {a b c d A B M : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hFinishU : U.path b=(A:ℂ)) (hFinishV : V.path d=(B:ℂ))
    (hCutI : ∀ e f : Bool,
      let X := if e then U.conjugate else U
      let Y := if f then V.conjugate else V
      IntervalIntegrable (fun r => Y.velocity r*(H (Y.path r)*Complex.log (Y.path r-X.path a))) volume c d ∧
      IntervalIntegrable (fun q => X.velocity q*(H (X.path q)*Complex.log (X.path q-Y.path c))) volume a b)
    (hCutM : ∀ e f : Bool,
      let X := if e then U.conjugate else U
      let Y := if f then V.conjugate else V
      (∫ r in c..d,‖Y.velocity r*(H (Y.path r)*Complex.log (Y.path r-X.path a))‖) ≤ M ∧
      (∫ q in a..b,‖X.velocity q*(H (X.path q)*Complex.log (X.path q-Y.path c))‖) ≤ M)
    (hRealI : ∀ e : Bool,
      IntervalIntegrable (fun r => (if e then V.conjugate else V).velocity r*
        (H ((if e then V.conjugate else V).path r)*Complex.log ((if e then V.conjugate else V).path r-(A:ℂ)))) volume c d ∧
      IntervalIntegrable (fun q => (if e then U.conjugate else U).velocity q*
        (H ((if e then U.conjugate else U).path q)*Complex.log ((if e then U.conjugate else U).path q-(B:ℂ)))) volume a b) :
    ‖nativeReflectedEndpointLogPair U V H‖ ≤ 8*M := by
  rw [nativeReflectedEndpointLogPair_real_finished_eq_cutoff_logs U V H hFinishU hFinishV hCutI hRealI,norm_neg]
  have hv (e f : Bool) := native_log_norm_bound hcd (if f then V.conjugate else V) H
    ((if e then U.conjugate else U).path a) (hCutI e f).1 (hCutM e f).1
  have hu (e f : Bool) := native_log_norm_bound hab (if e then U.conjugate else U) H
    ((if f then V.conjugate else V).path c) (hCutI e f).2 (hCutM e f).2
  have hv00 := hv false false
  have hv01 := hv false true
  have hv10 := hv true false
  have hv11 := hv true true
  have hu00 := hu false false
  have hu01 := hu false true
  have hu10 := hu true false
  have hu11 := hu true true
  simp only [Bool.false_eq_true,if_false,if_true,DysonContourArc.conjugate] at hv00 hv01 hv10 hv11 hu00 hu01 hu10 hu11
  calc
    _ ≤ (‖V.integral (fun v => H v*Complex.log (v-U.path a))‖+
        ‖V.integral (fun v => H v*Complex.log (v-conj (U.path a)))‖+
        ‖V.conjugate.integral (fun v => H v*Complex.log (v-U.path a))‖+
        ‖V.conjugate.integral (fun v => H v*Complex.log (v-conj (U.path a)))‖)+
      (‖U.integral (fun u => H u*Complex.log (u-V.path c))‖+
        ‖U.integral (fun u => H u*Complex.log (u-conj (V.path c)))‖+
        ‖U.conjugate.integral (fun u => H u*Complex.log (u-V.path c))‖+
        ‖U.conjugate.integral (fun u => H u*Complex.log (u-conj (V.path c)))‖) := by
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl))
        ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)))
    _ ≤ 8*M := by
      dsimp only [DysonContourArc.conjugate]
      linarith only [hv00,hv01,hv10,hv11,hu00,hu01,hu10,hu11]

end
end AggarwalHuang
