import AggarwalHuang.NativeReflectedTruncatedPole

/-! # Exact partition of the truncated reflected pole into two ordinary tails and a diagonal -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

theorem DysonContourArc.truncatedReflectedPole_eq_tails_add_local
    {a b c d q η : ℝ} (hac : a ≤ c) (hcq : c < q) (hqd : q < d) (hdb : d ≤ b)
    (hη : 0 < η) (U : DysonContourArc a b) (hVel : ContinuousOn U.velocity (Icc a b))
    {z : ℂ}
    (hNo : ∀ p ∈ Icc a b, p ≠ q → U.path p ≠ z)
    (hNoC : ∀ p ∈ Icc a b, p ≠ q → U.conjugate.path p ≠ z)
    (hLeft : ∀ p ∈ Ioo a c, η < |p-q|) (hRight : ∀ p ∈ Ioo d b, η < |p-q|) :
    let hcd := (hcq.trans hqd).le
    let L := U.subarc le_rfl hac (hcd.trans hdb)
    let M := U.subarc hac hcd hdb
    let R := U.subarc (hac.trans hcd) hdb le_rfl
    U.truncatedReflectedPole q η z = nativeReflectedPoleIntegral L z+
      M.truncatedReflectedPole q η z+nativeReflectedPoleIntegral R z := by
  intro hcd L M R
  let F₁ (p : ℝ) := U.velocity p*(U.path p-z)⁻¹
  let F₂ (p : ℝ) := conj (U.velocity p)*(conj (U.path p)-z)⁻¹
  let F (p : ℝ) := F₁ p-F₂ p
  let A := Icc a b \ ({q}:Set ℝ)
  have hVC : ContinuousOn U.velocity A := hVel.mono diff_subset
  have hP : ContinuousOn U.path A := U.continuousOn_path.mono diff_subset
  have hPC : ContinuousOn U.conjugate.path A := U.conjugate.continuousOn_path.mono diff_subset
  have hF₁ : ContinuousOn F₁ A := hVC.mul
    ((hP.sub continuousOn_const).inv₀ (fun p hp => sub_ne_zero.mpr (hNo p hp.1 hp.2)))
  have hF₂ : ContinuousOn F₂ A := (continuous_conj.comp_continuousOn hVC).mul
    ((hPC.sub continuousOn_const).inv₀ (fun p hp => sub_ne_zero.mpr (hNoC p hp.1 hp.2)))
  have hF : ContinuousOn F A := hF₁.sub hF₂
  have hZ {i j : ℝ} (hij : i ≤ j) (hai : a ≤ i) (hjb : j ≤ b)
      (hOff : ∀ p ∈ Icc i j, p ≠ q) (hNoMask : ∀ p ∈ Ioo i j, η < |p-q|) :
      (∫ p in Ioc i j, if η < |p-q| then F p else 0)=
        nativeReflectedPoleIntegral (U.subarc hai hij hjb) z := by
    have hSub : Icc i j ⊆ A := fun p hp => ⟨Icc_subset_Icc hai hjb hp,hOff p hp⟩
    have hI₁ : IntervalIntegrable F₁ volume i j := (hF₁.mono hSub).intervalIntegrable_of_Icc hij
    have hI₂ : IntervalIntegrable F₂ volume i j := (hF₂.mono hSub).intervalIntegrable_of_Icc hij
    have hEq : (∫ p in Ioc i j,if η < |p-q| then F p else 0) = ∫ p in i..j,F p := by
      rw [intervalIntegral.integral_of_le hij,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo (fun p hp => if_pos (hNoMask p hp))
    rw [hEq]
    dsimp only [F]
    rw [intervalIntegral.integral_sub hI₁ hI₂]
    rfl
  have hL := hZ hac le_rfl (hcd.trans hdb) (fun p hp => (hp.2.trans_lt hcq).ne) hLeft
  have hR := hZ hdb (hac.trans hcd) le_rfl (fun p hp => (hqd.trans_le hp.1).ne') hRight
  have hEq := integral_symmetric_truncation_eq_add_partitions hac hcq hqd hdb hη F hF
  rw [hL,hR] at hEq
  exact hEq

end
end AggarwalHuang
