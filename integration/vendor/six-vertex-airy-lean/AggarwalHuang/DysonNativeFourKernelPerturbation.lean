import AggarwalHuang.DysonSourceCombinedCrossIntrinsicCoreBound

/-! # Native four-sheet perturbations derive the missing kernel's true L1 -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonContourArc.four_reflected_kernel_eq_add_of_integrable_error
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d) (F G E : ℂ → ℂ → ℂ)
    (hEq : ∀ z w,F z w=G z w+E z w)
    (hFI : ∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hEI : ∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) E)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    (∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) G)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) ∧
      nativeFourReflectedDoubleIntegral U V F=
        nativeFourReflectedDoubleIntegral U V G+nativeFourReflectedDoubleIntegral U V E := by
  have hGI (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) G)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    apply ((hFI e f).sub (hEI e f)).congr
    exact ae_of_all _ fun p => by dsimp only [Pi.sub_apply,Pi.add_apply,dysonNativeProductKernel];rw [hEq];ring
  have hSlice (e f : Bool) :
      (if e then U.conjugate else U).integral (fun z => (if f then V.conjugate else V).integral (F z))=
      (if e then U.conjugate else U).integral (fun z => (if f then V.conjugate else V).integral (G z))+
        (if e then U.conjugate else U).integral (fun z => (if f then V.conjugate else V).integral (E z)) := by
    rw [(if e then U.conjugate else U).double_integral_eq_product (if f then V.conjugate else V) hab hcd F (hFI e f),
      (if e then U.conjugate else U).double_integral_eq_product (if f then V.conjugate else V) hab hcd G (hGI e f),
      (if e then U.conjugate else U).double_integral_eq_product (if f then V.conjugate else V) hab hcd E (hEI e f),
      ←integral_add (hGI e f) (hEI e f)]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by dsimp only [Pi.sub_apply,Pi.add_apply,dysonNativeProductKernel];rw [hEq];ring
  refine ⟨hGI,?_⟩
  have h00 := hSlice false false
  have h01 := hSlice false true
  have h10 := hSlice true false
  have h11 := hSlice true true
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  unfold nativeFourReflectedDoubleIntegral
  rw [h00,h01,h10,h11]
  ring

end
end AggarwalHuang
