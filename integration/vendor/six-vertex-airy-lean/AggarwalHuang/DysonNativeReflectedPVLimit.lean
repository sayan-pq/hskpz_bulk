import AggarwalHuang.DysonNativeTruncatedDividedDifference

/-! # Four-sheet reflected self-pairs are limits of symmetric truncated Cauchy currents -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem nativeTruncatedCauchyPair_eq_outer_integral
    {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) (U V : DysonContourArc a b) (H : ℂ → ℂ)
    (hHV : ContinuousOn H (V.path '' Icc a b))
    (hAvoid : ∀ p ∈ Icc a b,∀ q ∈ Icc a b,p ≠ q → U.path p ≠ V.path q) :
    nativeTruncatedCauchyPair U V H η=
      ∫ q in Ioc a b,V.velocity q*H (V.path q)*
        (∫ p in Ioc a b,if η < |p-q| then U.velocity p/(U.path p-V.path q) else 0) := by
  have hI := U.integrable_truncated_cauchy_pair hab hη V H hHV hAvoid
  unfold nativeTruncatedCauchyPair
  rw [integral_prod_symm _ hI]
  apply integral_congr_ae
  exact ae_of_all _ fun q => by
    dsimp only
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      by_cases h : η < |p-q|
      · simp only [symmetricParameterTruncation,if_pos h]
        ring
      · simp only [symmetricParameterTruncation,if_neg h,mul_zero]

def nativeTruncatedReflectedCauchySelf {a b : ℝ} (U : DysonContourArc a b) (H : ℂ → ℂ) (η : ℝ) : ℂ :=
  nativeTruncatedCauchyPair U U H η-nativeTruncatedCauchyPair U U.conjugate H η-
    nativeTruncatedCauchyPair U.conjugate U H η+nativeTruncatedCauchyPair U.conjugate U.conjugate H η

def nativeTruncatedReflectedDividedDifferenceSelf {a b : ℝ} (U : DysonContourArc a b) (H : ℂ → ℂ) (η : ℝ) : ℂ :=
  nativeTruncatedDividedDifferencePair U U H η-nativeTruncatedDividedDifferencePair U U.conjugate H η-
    nativeTruncatedDividedDifferencePair U.conjugate U H η+nativeTruncatedDividedDifferencePair U.conjugate U.conjugate H η

theorem nativeTruncatedReflectedDividedDifferenceSelf_eq_neg_two_cauchy
    {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) (U : DysonContourArc a b) (H : ℂ → ℂ)
    (hH : ∀ e : Bool,ContinuousOn H ((if e then U.conjugate else U).path '' Icc a b))
    (hAvoid : ∀ e f : Bool,∀ p ∈ Icc a b,∀ q ∈ Icc a b,p ≠ q →
      (if e then U.conjugate else U).path p ≠ (if f then U.conjugate else U).path q) :
    nativeTruncatedReflectedDividedDifferenceSelf U H η=
      (-2:ℂ)*nativeTruncatedReflectedCauchySelf U H η := by
  have h00 := nativeTruncatedDividedDifferencePair_eq_neg_cauchy_pair hab hη U U H (hH false) (hH false) (hAvoid false false)
  have h01 := nativeTruncatedDividedDifferencePair_eq_neg_cauchy_pair hab hη U U.conjugate H (hH false) (hH true) (hAvoid false true)
  have h10 := nativeTruncatedDividedDifferencePair_eq_neg_cauchy_pair hab hη U.conjugate U H (hH true) (hH false) (hAvoid true false)
  have h11 := nativeTruncatedDividedDifferencePair_eq_neg_cauchy_pair hab hη U.conjugate U.conjugate H (hH true) (hH true) (hAvoid true true)
  unfold nativeTruncatedReflectedDividedDifferenceSelf nativeTruncatedReflectedCauchySelf
  rw [h00,h01,h10,h11]
  ring

theorem tendsto_nativeTruncatedReflectedDividedDifferenceSelf
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) {H : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hH : DifferentiableOn ℂ H S)
    (hU : U.path '' Icc a b ⊆ S) (hUC : U.conjugate.path '' Icc a b ⊆ S) :
    Tendsto (nativeTruncatedReflectedDividedDifferenceSelf U H) (𝓝[>] (0:ℝ))
      (𝓝 (nativeReflectedDividedDifferencePair U U H)) := by
  exact (((tendsto_nativeTruncatedDividedDifferencePair hab U U hS hH hU hU).sub
    (tendsto_nativeTruncatedDividedDifferencePair hab U U.conjugate hS hH hU hUC)).sub
    (tendsto_nativeTruncatedDividedDifferencePair hab U.conjugate U hS hH hUC hU)).add
    (tendsto_nativeTruncatedDividedDifferencePair hab U.conjugate U.conjugate hS hH hUC hUC)

theorem tendsto_neg_two_nativeTruncatedReflectedCauchySelf
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) {H : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hH : DifferentiableOn ℂ H S)
    (hU : U.path '' Icc a b ⊆ S) (hUC : U.conjugate.path '' Icc a b ⊆ S)
    (hAvoid : ∀ e f : Bool,∀ p ∈ Icc a b,∀ q ∈ Icc a b,p ≠ q →
      (if e then U.conjugate else U).path p ≠ (if f then U.conjugate else U).path q) :
    Tendsto (fun η => (-2:ℂ)*nativeTruncatedReflectedCauchySelf U H η) (𝓝[>] (0:ℝ))
      (𝓝 (nativeReflectedDividedDifferencePair U U H)) := by
  have hL := tendsto_nativeTruncatedReflectedDividedDifferenceSelf hab U hS hH hU hUC
  apply hL.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hHOn (e : Bool) : ContinuousOn H ((if e then U.conjugate else U).path '' Icc a b) := by
    cases e
    · exact hH.continuousOn.mono hU
    · exact hH.continuousOn.mono hUC
  exact nativeTruncatedReflectedDividedDifferenceSelf_eq_neg_two_cauchy hab hη U H hHOn hAvoid

theorem norm_nativeReflectedDividedDifferenceSelf_le_of_truncated_cauchy_bound
    {a b B : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) {H : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hH : DifferentiableOn ℂ H S)
    (hU : U.path '' Icc a b ⊆ S) (hUC : U.conjugate.path '' Icc a b ⊆ S)
    (hAvoid : ∀ e f : Bool,∀ p ∈ Icc a b,∀ q ∈ Icc a b,p ≠ q →
      (if e then U.conjugate else U).path p ≠ (if f then U.conjugate else U).path q)
    (hBound : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ),‖nativeTruncatedReflectedCauchySelf U H η‖ ≤ B) :
    ‖nativeReflectedDividedDifferencePair U U H‖ ≤ 2*B := by
  apply le_of_tendsto (tendsto_neg_two_nativeTruncatedReflectedCauchySelf hab U hS hH hU hUC hAvoid).norm
  filter_upwards [hBound] with η hη
  simpa only [norm_mul,norm_neg,norm_ofNat] using mul_le_mul_of_nonneg_left hη (by norm_num : (0:ℝ) ≤ 2)

end
end AggarwalHuang
