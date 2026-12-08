import AggarwalHuang.DysonNativeReflectedPVLimit
import AggarwalHuang.NativeReflectedTruncatedPole

/-! # Outer-integral representation of the actual reflected principal-value approximation -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2300000

theorem DysonContourArc.truncatedReflectedPole_conj {a b : ℝ}
    (U : DysonContourArc a b) (q η : ℝ) (z : ℂ) :
    U.truncatedReflectedPole q η (conj z) = -conj (U.truncatedReflectedPole q η z) := by
  unfold DysonContourArc.truncatedReflectedPole
  rw [←integral_conj,←integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    by_cases h : η < |p-q|
    · simp only [if_pos h,map_sub,map_mul,Complex.conj_inv,Complex.conj_conj]
      ring
    · simp only [if_neg h,map_zero,neg_zero]

theorem nativeTruncatedCauchyPair_sub_first_conjugate_eq_integral {a b η : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (U V : DysonContourArc a b) (H : ℂ → ℂ)
    (hH : ContinuousOn H (V.path '' Icc a b))
    (hOff : ∀ p ∈ Icc a b,∀ q ∈ Icc a b,p ≠ q → U.path p ≠ V.path q)
    (hOffC : ∀ p ∈ Icc a b,∀ q ∈ Icc a b,p ≠ q → U.conjugate.path p ≠ V.path q) :
    nativeTruncatedCauchyPair U V H η-nativeTruncatedCauchyPair U.conjugate V H η =
      ∫ q in Ioc a b,V.velocity q*H (V.path q)*U.truncatedReflectedPole q η (V.path q) := by
  have hF := U.integrable_truncated_cauchy_pair hab hη V H hH hOff
  have hG := U.conjugate.integrable_truncated_cauchy_pair hab hη V H hH hOffC
  let F := symmetricParameterTruncation η (fun p : ℝ×ℝ =>
    U.velocity p.1*V.velocity p.2*H (V.path p.2)/(U.path p.1-V.path p.2))
  let G := symmetricParameterTruncation η (fun p : ℝ×ℝ =>
    U.conjugate.velocity p.1*V.velocity p.2*H (V.path p.2)/(U.conjugate.path p.1-V.path p.2))
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  unfold nativeTruncatedCauchyPair
  change (∫ p,F p ∂μ.prod μ)-(∫ p,G p ∂μ.prod μ)=_
  rw [←integral_sub hF hG]
  change (∫ p,(F-G) p ∂μ.prod μ)=_
  rw [integral_prod_symm _ (hF.sub hG)]
  apply integral_congr_ae
  exact ae_of_all _ fun q => by
    unfold DysonContourArc.truncatedReflectedPole
    dsimp only
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      by_cases h : η < |p-q|
      · simp only [Pi.sub_apply,symmetricParameterTruncation,if_pos h]
        change U.velocity p*V.velocity q*H (V.path q)/(U.path p-V.path q)-
          conj (U.velocity p)*V.velocity q*H (V.path q)/(conj (U.path p)-V.path q)=_
        simp only [div_eq_mul_inv]
        ring
      · simp only [Pi.sub_apply,symmetricParameterTruncation,if_neg h,sub_self,mul_zero]

theorem norm_nativeReflectedDividedDifferenceSelf_le_of_truncated_outer_majorant
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) {H : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hH : DifferentiableOn ℂ H S)
    (hU : U.path '' Icc a b ⊆ S) (hUC : U.conjugate.path '' Icc a b ⊆ S)
    (hAvoid : ∀ e f : Bool,∀ p ∈ Icc a b,∀ q ∈ Icc a b,p ≠ q →
      (if e then U.conjugate else U).path p ≠ (if f then U.conjugate else U).path q)
    (M : ℝ → ℝ) (hMI : IntegrableOn M (Ioc a b))
    (hDom : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), ∀ e : Bool,
      let V := if e then U.conjugate else U
      ∀ᵐ q ∂(volume.restrict (Ioc a b)),
        ‖V.velocity q*H (V.path q)‖*‖U.truncatedReflectedPole q η (U.path q)‖ ≤ M q) :
    ‖nativeReflectedDividedDifferencePair U U H‖ ≤ 4*(∫ q in Ioc a b,M q) := by
  have hBound : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ),
      ‖nativeTruncatedReflectedCauchySelf U H η‖ ≤ 2*(∫ q in Ioc a b,M q) := by
    filter_upwards [hDom,self_mem_nhdsWithin] with η hDomη hη
    have h₁ := nativeTruncatedCauchyPair_sub_first_conjugate_eq_integral hab hη U U H
      (hH.continuousOn.mono hU) (hAvoid false false) (hAvoid true false)
    have h₂ := nativeTruncatedCauchyPair_sub_first_conjugate_eq_integral hab hη U U.conjugate H
      (hH.continuousOn.mono hUC) (hAvoid false true) (hAvoid true true)
    have hEq : nativeTruncatedReflectedCauchySelf U H η =
        (nativeTruncatedCauchyPair U U H η-nativeTruncatedCauchyPair U.conjugate U H η)-
        (nativeTruncatedCauchyPair U U.conjugate H η-nativeTruncatedCauchyPair U.conjugate U.conjugate H η) := by
      unfold nativeTruncatedReflectedCauchySelf
      ring
    have hB₁ : ‖∫ q in Ioc a b,U.velocity q*H (U.path q)*U.truncatedReflectedPole q η (U.path q)‖ ≤
        ∫ q in Ioc a b,M q := norm_integral_le_of_norm_le hMI ((hDomη false).mono fun q hq => by
          rw [norm_mul]
          exact hq)
    have hB₂ : ‖∫ q in Ioc a b,U.conjugate.velocity q*H (U.conjugate.path q)*
        U.truncatedReflectedPole q η (U.conjugate.path q)‖ ≤ ∫ q in Ioc a b,M q :=
      norm_integral_le_of_norm_le hMI ((hDomη true).mono fun q hq => by
        rw [norm_mul,show U.conjugate.path q=conj (U.path q) from rfl,
        U.truncatedReflectedPole_conj,norm_neg,Complex.norm_conj]
        exact hq)
    rw [hEq,h₁,h₂]
    exact (norm_sub_le _ _).trans (by linarith only [hB₁,hB₂])
  have h := norm_nativeReflectedDividedDifferenceSelf_le_of_truncated_cauchy_bound hab U hS hH hU hUC hAvoid hBound
  exact h.trans_eq (by ring)

end
end AggarwalHuang
