import AggarwalHuang.NativeReflectedOppositeCountEndpointLogs

/-! # Genuine endpoint-log masses bound the two-color finite opposite-arm pair -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

private theorem native_sub_product_log_norm_le_four {a b : ℝ} (hab : a ≤ b)
    (U : DysonContourArc a b) (H L : Bool → ℂ → ℂ) {B : ℝ}
    (hI : ∀ i j : Bool,IntervalIntegrable (fun r => U.velocity r*(H i (U.path r)*L j (U.path r))) volume a b)
    (hB : ∀ i j : Bool,(∫ r in a..b,‖U.velocity r*(H i (U.path r)*L j (U.path r))‖) ≤ B) :
    ‖U.integral (fun z => (H false z-H true z)*(L false z-L true z))‖ ≤ 4*B := by
  let F (i j : Bool) := fun r => U.velocity r*(H i (U.path r)*L j (U.path r))
  have hEq : U.integral (fun z => (H false z-H true z)*(L false z-L true z))=
      (∫ r in a..b,F false false r)-(∫ r in a..b,F true false r)-
        (∫ r in a..b,F false true r)+(∫ r in a..b,F true true r) := by
    rw [←intervalIntegral.integral_sub (hI false false) (hI true false),
      ←intervalIntegral.integral_sub ((hI false false).sub (hI true false)) (hI false true),
      ←intervalIntegral.integral_add (((hI false false).sub (hI true false)).sub (hI false true)) (hI true true)]
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp only [F]
    ring
  have hN (i j : Bool) : ‖∫ r in a..b,F i j r‖ ≤ B :=
    (intervalIntegral.norm_integral_le_integral_norm hab).trans (hB i j)
  rw [hEq]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hN false false) (hN true false)))
      (hN false true))) (hN true true)).trans (by ring_nf;exact le_rfl))

theorem norm_nativeOppositeEndpointLogPair_sub_le_sixteen
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : Bool → ℂ → ℂ) {B : ℝ}
    (hLeftI : ∀ i e j : Bool,IntervalIntegrable
      (fun r => (if e then U.conjugate else U).velocity r*
        (H i ((if e then U.conjugate else U).path r)*
          Complex.log ((if j then conj (V.path c) else V.path c)-(if e then U.conjugate else U).path r))) volume a b)
    (hLeftB : ∀ i e j : Bool,(∫ r in a..b,
      ‖(if e then U.conjugate else U).velocity r*
        (H i ((if e then U.conjugate else U).path r)*
          Complex.log ((if j then conj (V.path c) else V.path c)-(if e then U.conjugate else U).path r))‖) ≤ B)
    (hRightI : ∀ i f j : Bool,IntervalIntegrable
      (fun r => (if f then V.conjugate else V).velocity r*
        (H i ((if f then V.conjugate else V).path r)*
          Complex.log ((if f then V.conjugate else V).path r-(if j then conj (U.path b) else U.path b)))) volume c d)
    (hRightB : ∀ i f j : Bool,(∫ r in c..d,
      ‖(if f then V.conjugate else V).velocity r*
        (H i ((if f then V.conjugate else V).path r)*
          Complex.log ((if f then V.conjugate else V).path r-(if j then conj (U.path b) else U.path b)))‖) ≤ B) :
    ‖nativeOppositeEndpointLogPair U V (fun z => H false z-H true z)‖ ≤ 16*B := by
  have hLeft (e : Bool) := native_sub_product_log_norm_le_four hab (if e then U.conjugate else U) H
    (fun j z => Complex.log ((if j then conj (V.path c) else V.path c)-z))
    (fun i j => hLeftI i e j) (fun i j => hLeftB i e j)
  have hRight (f : Bool) := native_sub_product_log_norm_le_four hcd (if f then V.conjugate else V) H
    (fun j z => Complex.log (z-(if j then conj (U.path b) else U.path b)))
    (fun i j => hRightI i f j) (fun i j => hRightB i f j)
  have hL0 := hLeft false
  have hL1 := hLeft true
  have hR0 := hRight false
  have hR1 := hRight true
  simp only [Bool.false_eq_true,if_false,if_true] at hL0 hL1 hR0 hR1
  unfold nativeOppositeEndpointLogPair
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hL0 hL1)) hR0)) hR1).trans
      (by ring_nf;exact le_rfl))

end
end AggarwalHuang
