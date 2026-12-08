import AggarwalHuang.NativeCoreFarEndpointLogBounds

/-! # Fixed-log source data supplies the complete endpoint L1 at a real cap start -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

theorem NativeCoreFarEndpointLogBounds.endpointLogIntegrable
    {a b c d BF BC : ℝ} (hab : a ≤ b)
    {U : DysonContourArc a b} {V : DysonContourArc c d} {H : ℂ → ℂ}
    (h : NativeCoreFarEndpointLogBounds U V H BF BC)
    (hReal : (V.path c).im=0)
    (hHU : ∀ e : Bool,ContinuousOn H ((if e then U.conjugate else U).path '' Icc a b))
    (hNonreal : ∀ e : Bool,∀ p ∈ Icc a b,((if e then U.conjugate else U).path p).im ≠ 0) :
    NativeEndpointLogIntegrable U V H := by
  intro e f
  let A : DysonContourArc a b := if e then U.conjugate else U
  let B : DysonContourArc c d := if f then V.conjugate else V
  have hStart : (B.path c).im=0 := by
    cases f <;> simpa only [B,Bool.false_eq_true,if_false,if_true,DysonContourArc.conjugate,Complex.conj_im,neg_eq_zero] using hReal
  have hLogCont : ContinuousOn (fun z => Complex.log (z-B.path c)) (A.path '' Icc a b) := by
    rintro z ⟨q,hq,rfl⟩
    have hIm : (A.path q-B.path c).im ≠ 0 := by
      simpa only [Complex.sub_im,hStart,sub_zero] using hNonreal e q hq
    have hSub : ContinuousAt (fun z : ℂ => z-B.path c) (A.path q) :=
      continuousAt_id.sub continuousAt_const
    have hLog : ContinuousAt Complex.log (A.path q-B.path c) :=
      continuousAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inr hIm))
    exact (ContinuousAt.comp' (f := fun z : ℂ => z-B.path c) (x := A.path q) hLog hSub).continuousWithinAt
  have hRemote := A.intervalIntegrable_integrand hab ((hHU e).mul hLogCont)
  have hFar := (h.far_integrable f false e).sub (h.far_integrable f true e)
  have hCore := (h.core_integrable e f).sub hRemote
  constructor
  · apply hFar.congr
    intro q hq
    cases e <;> cases f <;> dsimp only [A,B,dysonConjugateIf,Bool.false_eq_true] <;>
      simp only [Bool.false_eq_true,↓reduceIte,DysonContourArc.conjugate,Pi.mul_apply] <;> ring
  · apply hCore.congr
    intro q hq
    cases e <;> cases f <;> dsimp only [A,B,dysonConjugateIf,Bool.false_eq_true] <;>
      simp only [Bool.false_eq_true,↓reduceIte,DysonContourArc.conjugate,Pi.mul_apply] <;> ring

end
end AggarwalHuang
