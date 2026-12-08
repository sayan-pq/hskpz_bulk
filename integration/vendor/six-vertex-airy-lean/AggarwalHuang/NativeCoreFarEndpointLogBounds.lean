import AggarwalHuang.NativeCoreFarEndpointLogNormBound

/-! # Genuine fixed-log integrability and mass data retained by source consumers -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

structure NativeCoreFarEndpointLogBounds {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) (BF BC : ℝ) : Prop where
  far_integrable : ∀ e i j : Bool,IntervalIntegrable
      (fun q => (if e then V.conjugate else V).velocity q*
        (H ((if e then V.conjugate else V).path q)*
          Complex.log ((if e then V.conjugate else V).path q-dysonConjugateIf j (U.path (if i then a else b))))) volume c d
  far_mass_le : ∀ e i j : Bool,(∫ q in c..d,
      ‖(if e then V.conjugate else V).velocity q*
        (H ((if e then V.conjugate else V).path q)*
          Complex.log ((if e then V.conjugate else V).path q-dysonConjugateIf j (U.path (if i then a else b))))‖) ≤ BF
  core_integrable : ∀ e j : Bool,IntervalIntegrable
      (fun q => (if e then U.conjugate else U).velocity q*
        (H ((if e then U.conjugate else U).path q)*
          Complex.log ((if e then U.conjugate else U).path q-dysonConjugateIf j (V.path d)))) volume a b
  core_mass_le : ∀ e j : Bool,(∫ q in a..b,
      ‖(if e then U.conjugate else U).velocity q*
        (H ((if e then U.conjugate else U).path q)*
          Complex.log ((if e then U.conjugate else U).path q-dysonConjugateIf j (V.path d)))‖) ≤ BC

theorem NativeCoreFarEndpointLogBounds.norm_le {a b c d BF BC : ℝ}
    {U : DysonContourArc a b} {V : DysonContourArc c d} {H : ℂ → ℂ}
    (h : NativeCoreFarEndpointLogBounds U V H BF BC) (hab : a ≤ b) (hcd : c ≤ d) :
    ‖nativeCoreFarFixedEndpointLogPair U V H‖ ≤ 8*BF+4*BC :=
  norm_nativeCoreFarFixedEndpointLogPair_le hab hcd U V H
    h.far_integrable h.far_mass_le h.core_integrable h.core_mass_le

end
end AggarwalHuang
