import AggarwalHuang.NativeRealStartedCoreEndpointLogs
import AggarwalHuang.DysonSignedSteepPolePair

/-! # Twelve fixed endpoint-log masses control the full core-to-far boundary term -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

private theorem native_four_term_norm_le {a b B : ℝ} (hab : a ≤ b)
    (U : DysonContourArc a b) (H : ℂ → ℂ) (L : Bool → Bool → ℂ → ℂ)
    (hI : ∀ i j : Bool,IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*L i j (U.path q))) volume a b)
    (hB : ∀ i j : Bool,(∫ q in a..b,‖U.velocity q*(H (U.path q)*L i j (U.path q))‖) ≤ B) :
    ‖U.integral (fun z => H z*(L false false z-L true false z-L false true z+L true true z))‖ ≤ 4*B := by
  let F (i j : Bool) := fun q => U.velocity q*(H (U.path q)*L i j (U.path q))
  have hEq : U.integral (fun z => H z*(L false false z-L true false z-L false true z+L true true z))=
      (∫ q in a..b,F false false q)-(∫ q in a..b,F true false q)-
        (∫ q in a..b,F false true q)+(∫ q in a..b,F true true q) := by
    rw [←intervalIntegral.integral_sub (hI false false) (hI true false),
      ←intervalIntegral.integral_sub ((hI false false).sub (hI true false)) (hI false true),
      ←intervalIntegral.integral_add (((hI false false).sub (hI true false)).sub (hI false true)) (hI true true)]
    apply intervalIntegral.integral_congr
    intro q hq
    dsimp only [F]
    ring
  have hN (i j : Bool) : ‖∫ q in a..b,F i j q‖ ≤ B :=
    (intervalIntegral.norm_integral_le_integral_norm hab).trans (hB i j)
  rw [hEq]
  have h₁ := norm_sub_le (∫ q in a..b,F false false q) (∫ q in a..b,F true false q)
  have h₂ := norm_sub_le ((∫ q in a..b,F false false q)-(∫ q in a..b,F true false q)) (∫ q in a..b,F false true q)
  have h₃ := norm_add_le ((∫ q in a..b,F false false q)-(∫ q in a..b,F true false q)-(∫ q in a..b,F false true q)) (∫ q in a..b,F true true q)
  linarith only [h₁,h₂,h₃,hN false false,hN true false,hN false true,hN true true]

private theorem native_two_term_norm_le {a b B : ℝ} (hab : a ≤ b)
    (U : DysonContourArc a b) (H : ℂ → ℂ) (L : Bool → ℂ → ℂ)
    (hI : ∀ j : Bool,IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*L j (U.path q))) volume a b)
    (hB : ∀ j : Bool,(∫ q in a..b,‖U.velocity q*(H (U.path q)*L j (U.path q))‖) ≤ B) :
    ‖U.integral (fun z => H z*(L false z-L true z))‖ ≤ 2*B := by
  have hEq : U.integral (fun z => H z*(L false z-L true z))=
      U.integral (fun z => H z*L false z)-U.integral (fun z => H z*L true z) := by
    unfold DysonContourArc.integral
    rw [←intervalIntegral.integral_sub (hI false) (hI true)]
    apply intervalIntegral.integral_congr
    intro q hq
    dsimp only
    ring
  have hN (j : Bool) : ‖U.integral (fun z => H z*L j z)‖ ≤ B :=
    (intervalIntegral.norm_integral_le_integral_norm hab).trans (hB j)
  rw [hEq]
  exact (norm_sub_le _ _).trans (by linarith only [hN false,hN true])

theorem norm_nativeCoreFarFixedEndpointLogPair_le
    {a b c d BF BC : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hFarI : ∀ e i j : Bool,IntervalIntegrable
      (fun q => (if e then V.conjugate else V).velocity q*
        (H ((if e then V.conjugate else V).path q)*
          Complex.log ((if e then V.conjugate else V).path q-dysonConjugateIf j (U.path (if i then a else b))))) volume c d)
    (hFarB : ∀ e i j : Bool,(∫ q in c..d,
      ‖(if e then V.conjugate else V).velocity q*
        (H ((if e then V.conjugate else V).path q)*
          Complex.log ((if e then V.conjugate else V).path q-dysonConjugateIf j (U.path (if i then a else b))))‖) ≤ BF)
    (hCoreI : ∀ e j : Bool,IntervalIntegrable
      (fun q => (if e then U.conjugate else U).velocity q*
        (H ((if e then U.conjugate else U).path q)*
          Complex.log ((if e then U.conjugate else U).path q-dysonConjugateIf j (V.path d)))) volume a b)
    (hCoreB : ∀ e j : Bool,(∫ q in a..b,
      ‖(if e then U.conjugate else U).velocity q*
        (H ((if e then U.conjugate else U).path q)*
          Complex.log ((if e then U.conjugate else U).path q-dysonConjugateIf j (V.path d)))‖) ≤ BC) :
    ‖nativeCoreFarFixedEndpointLogPair U V H‖ ≤ 8*BF+4*BC := by
  have hFar (e : Bool) := native_four_term_norm_le hcd (if e then V.conjugate else V) H
    (fun i j z => Complex.log (z-dysonConjugateIf j (U.path (if i then a else b))))
    (fun i j => hFarI e i j) (fun i j => hFarB e i j)
  have hCore (e : Bool) := native_two_term_norm_le hab (if e then U.conjugate else U) H
    (fun j z => Complex.log (z-dysonConjugateIf j (V.path d)))
    (fun j => hCoreI e j) (fun j => hCoreB e j)
  have hF0 := hFar false
  have hF1 := hFar true
  have hC0 := hCore false
  have hC1 := hCore true
  simp only [dysonConjugateIf,Bool.false_eq_true,↓reduceIte] at hF0 hF1 hC0 hC1
  let A := V.integral (fun z => H z*(Complex.log (z-U.path b)-Complex.log (z-U.path a)-
    Complex.log (z-conj (U.path b))+Complex.log (z-conj (U.path a))))
  let B := V.conjugate.integral (fun z => H z*(Complex.log (z-U.path b)-Complex.log (z-U.path a)-
    Complex.log (z-conj (U.path b))+Complex.log (z-conj (U.path a))))
  let C := U.integral (fun z => H z*(Complex.log (z-V.path d)-Complex.log (z-conj (V.path d))))
  let D := U.conjugate.integral (fun z => H z*(Complex.log (z-V.path d)-Complex.log (z-conj (V.path d))))
  change ‖A-B+C-D‖ ≤ 8*BF+4*BC
  have h₁ := norm_sub_le A B
  have h₂ := norm_add_le (A-B) C
  have h₃ := norm_sub_le (A-B+C) D
  have hA : ‖A‖ ≤ 4*BF := hF0
  have hB : ‖B‖ ≤ 4*BF := hF1
  have hC : ‖C‖ ≤ 2*BC := hC0
  have hD : ‖D‖ ≤ 2*BC := hC1
  linarith only [h₁,h₂,h₃,hA,hB,hC,hD]

end
end AggarwalHuang
