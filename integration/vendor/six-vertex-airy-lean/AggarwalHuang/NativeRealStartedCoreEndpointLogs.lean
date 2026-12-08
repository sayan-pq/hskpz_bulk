import AggarwalHuang.DysonBoundedVelocityReflectedBranchReciprocity

/-! # Real closing endpoints cancel before estimating a core-to-far interaction -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

def nativeCoreFarFixedEndpointLogPair {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) : ℂ :=
  V.integral (fun z => H z*(Complex.log (z-U.path b)-Complex.log (z-U.path a)-
    Complex.log (z-conj (U.path b))+Complex.log (z-conj (U.path a))))-
  V.conjugate.integral (fun z => H z*(Complex.log (z-U.path b)-Complex.log (z-U.path a)-
    Complex.log (z-conj (U.path b))+Complex.log (z-conj (U.path a))))+
  U.integral (fun z => H z*(Complex.log (z-V.path d)-Complex.log (z-conj (V.path d))))-
  U.conjugate.integral (fun z => H z*(Complex.log (z-V.path d)-Complex.log (z-conj (V.path d))))


def NativeEndpointLogIntegrable {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) : Prop :=
  ∀ e f : Bool,
    let A := if e then U.conjugate else U
    let B := if f then V.conjugate else V
    IntervalIntegrable (fun r => B.velocity r*(H (B.path r)*
      (Complex.log (B.path r-A.path b)-Complex.log (B.path r-A.path a)))) volume c d ∧
    IntervalIntegrable (fun q => A.velocity q*(H (A.path q)*
      (Complex.log (A.path q-B.path d)-Complex.log (A.path q-B.path c)))) volume a b

theorem native_endpoint_log_pairs_eq_fixed_of_real_start
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hReal : (V.path c).im=0) (hLog : NativeEndpointLogIntegrable U V H) :
    ((nativeEndpointLogPair U V H+nativeEndpointLogPair V U H)-
      (nativeEndpointLogPair U V.conjugate H+nativeEndpointLogPair V.conjugate U H)-
      (nativeEndpointLogPair U.conjugate V H+nativeEndpointLogPair V U.conjugate H)+
      (nativeEndpointLogPair U.conjugate V.conjugate H+nativeEndpointLogPair V.conjugate U.conjugate H))=
      nativeCoreFarFixedEndpointLogPair U V H := by
  have hUU := hLog false false
  have hUL := hLog false true
  have hLU := hLog true false
  have hLL := hLog true true
  simp only [Bool.false_eq_true,↓reduceIte] at hUU hUL hLU hLL
  have hConj : conj (V.path c)=V.path c := by apply Complex.ext <;> simp [hReal]
  have hFar0 : nativeEndpointLogPair U V H-nativeEndpointLogPair U.conjugate V H=
      V.integral (fun z => H z*(Complex.log (z-U.path b)-Complex.log (z-U.path a)-
        Complex.log (z-conj (U.path b))+Complex.log (z-conj (U.path a)))) := by
    unfold nativeEndpointLogPair DysonContourArc.integral
    dsimp only
    rw [←intervalIntegral.integral_sub hUU.1 hLU.1]
    apply intervalIntegral.integral_congr
    intro q hq
    change V.velocity q*(H (V.path q)*(Complex.log (V.path q-U.path b)-Complex.log (V.path q-U.path a)))-
      V.velocity q*(H (V.path q)*(Complex.log (V.path q-conj (U.path b))-Complex.log (V.path q-conj (U.path a))))=_
    ring
  have hFar1 : nativeEndpointLogPair U V.conjugate H-nativeEndpointLogPair U.conjugate V.conjugate H=
      V.conjugate.integral (fun z => H z*(Complex.log (z-U.path b)-Complex.log (z-U.path a)-
        Complex.log (z-conj (U.path b))+Complex.log (z-conj (U.path a)))) := by
    unfold nativeEndpointLogPair DysonContourArc.integral
    dsimp only
    rw [←intervalIntegral.integral_sub hUL.1 hLL.1]
    apply intervalIntegral.integral_congr
    intro q hq
    change V.conjugate.velocity q*(H (V.conjugate.path q)*(Complex.log (V.conjugate.path q-U.path b)-Complex.log (V.conjugate.path q-U.path a)))-
      V.conjugate.velocity q*(H (V.conjugate.path q)*(Complex.log (V.conjugate.path q-conj (U.path b))-Complex.log (V.conjugate.path q-conj (U.path a))))=_
    ring
  have hCore0 : nativeEndpointLogPair V U H-nativeEndpointLogPair V.conjugate U H=
      U.integral (fun z => H z*(Complex.log (z-V.path d)-Complex.log (z-conj (V.path d)))) := by
    unfold nativeEndpointLogPair DysonContourArc.integral
    dsimp only
    rw [←intervalIntegral.integral_sub hUU.2 hUL.2]
    apply intervalIntegral.integral_congr
    intro q hq
    change U.velocity q*(H (U.path q)*(Complex.log (U.path q-V.path d)-Complex.log (U.path q-V.path c)))-
      U.velocity q*(H (U.path q)*(Complex.log (U.path q-conj (V.path d))-Complex.log (U.path q-conj (V.path c))))=_
    rw [hConj]
    ring
  have hCore1 : nativeEndpointLogPair V U.conjugate H-nativeEndpointLogPair V.conjugate U.conjugate H=
      U.conjugate.integral (fun z => H z*(Complex.log (z-V.path d)-Complex.log (z-conj (V.path d)))) := by
    unfold nativeEndpointLogPair DysonContourArc.integral
    dsimp only
    rw [←intervalIntegral.integral_sub hLU.2 hLL.2]
    apply intervalIntegral.integral_congr
    intro q hq
    change U.conjugate.velocity q*(H (U.conjugate.path q)*(Complex.log (U.conjugate.path q-V.path d)-Complex.log (U.conjugate.path q-V.path c)))-
      U.conjugate.velocity q*(H (U.conjugate.path q)*(Complex.log (U.conjugate.path q-conj (V.path d))-Complex.log (U.conjugate.path q-conj (V.path c))))=_
    rw [hConj]
    ring
  unfold nativeCoreFarFixedEndpointLogPair
  linear_combination hFar0-hFar1+hCore0-hCore1

end
end AggarwalHuang
