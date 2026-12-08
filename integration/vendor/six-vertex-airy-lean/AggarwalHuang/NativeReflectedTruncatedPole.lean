import AggarwalHuang.DysonReflectedPoleEndpointBound
import AggarwalHuang.SymmetricCauchyIntegralBound
import AggarwalHuang.DysonContourSubarcs

/-! # Reflected simple poles with a symmetric diagonal truncation -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def DysonContourArc.truncatedReflectedPole {a b : ℝ}
    (U : DysonContourArc a b) (q η : ℝ) (z : ℂ) : ℂ :=
  ∫ p in Ioc a b, if η < |p-q| then
    U.velocity p*(U.path p-z)⁻¹-conj (U.velocity p)*(conj (U.path p)-z)⁻¹ else 0

theorem DysonContourArc.norm_truncatedReflectedPole_sub_phaseDifference_le
    {a b q η : ℝ} (ha : a < q) (hb : q < b) (hη : 0 < η)
    (U : DysonContourArc a b) (hVel : ContinuousOn U.velocity (Icc a b))
    {z : ℂ} (hz : 0 < z.im) (hUpper : ∀ p ∈ Icc a b, 0 ≤ (U.path p).im)
    (hAvoid : ∀ p ∈ Icc a b, p ≠ q → U.path p ≠ z) :
    ‖U.truncatedReflectedPole q η z-
      (∫ p in Ioc a b,if η < |p-q| then
        U.velocity p*((U.path p-z)⁻¹-(U.path p-conj z)⁻¹) else 0)‖ ≤ 8*Real.pi := by
  let L := q-min η (q-a)
  let R := q+min η (b-q)
  let F (p : ℝ) := U.velocity p*(U.path p-z)⁻¹-conj (U.velocity p)*(conj (U.path p)-z)⁻¹
  let K (p : ℝ) := U.velocity p*((U.path p-z)⁻¹-(U.path p-conj z)⁻¹)
  have hLq : L < q := sub_lt_self _ (lt_min hη (sub_pos.mpr ha))
  have hqR : q < R := lt_add_of_pos_right _ (lt_min hη (sub_pos.mpr hb))
  have haL : a ≤ L := by dsimp only [L]; linarith only [min_le_right η (q-a)]
  have hRb : R ≤ b := by dsimp only [R]; linarith only [min_le_right η (b-q)]
  have hPC : ContinuousOn U.path (Icc a b \ {q}) := U.continuousOn_path.mono diff_subset
  have hVC : ContinuousOn U.velocity (Icc a b \ {q}) := hVel.mono diff_subset
  have hInv : ContinuousOn (fun p => (U.path p-z)⁻¹) (Icc a b \ {q}) :=
    (hPC.sub continuousOn_const).inv₀ fun p hp => sub_ne_zero.mpr (hAvoid p hp.1 hp.2)
  have hOpp (p : ℝ) (hp : p ∈ Icc a b) : U.path p ≠ conj z := by
    intro h
    have hi := congrArg Complex.im h
    rw [Complex.conj_im] at hi
    linarith only [hi,hUpper p hp,hz]
  have hInvC : ContinuousOn (fun p => (conj (U.path p)-z)⁻¹) (Icc a b \ {q}) :=
    ((continuous_conj.comp_continuousOn hPC).sub continuousOn_const).inv₀ fun p hp =>
      sub_ne_zero.mpr fun he => hOpp p hp.1 (by
        change conj (U.path p)=z at he
        simpa only [Complex.conj_conj] using congrArg conj he)
  have hInvO : ContinuousOn (fun p => (U.path p-conj z)⁻¹) (Icc a b \ {q}) :=
    (hPC.sub continuousOn_const).inv₀ fun p hp => sub_ne_zero.mpr (hOpp p hp.1)
  have hF : ContinuousOn F (Icc a b \ {q}) := (hVC.mul hInv).sub ((continuous_conj.comp_continuousOn hVC).mul hInvC)
  have hK : ContinuousOn K (Icc a b \ {q}) := hVC.mul (hInv.sub hInvO)
  have hUniform {c d : ℝ} (hcd : c ≤ d) (hac : a ≤ c) (hdb : d ≤ b)
      (hSafe : ∀ p ∈ Icc c d, p ≠ q) :
      ‖(∫ p in c..d,F p)-∫ p in c..d,K p‖ ≤ 4*Real.pi := by
    let V := U.subarc hac hcd hdb
    have hWithin : Icc c d ⊆ Icc a b \ {q} := fun p hp =>
      ⟨Icc_subset_Icc hac hdb hp,hSafe p hp⟩
    have hI₁ : IntervalIntegrable (fun p => U.velocity p*(U.path p-z)⁻¹) volume c d :=
      ((hVC.mul hInv).mono hWithin).intervalIntegrable_of_Icc hcd
    have hI₂ : IntervalIntegrable (fun p => conj (U.velocity p)*(conj (U.path p)-z)⁻¹) volume c d :=
      (((continuous_conj.comp_continuousOn hVC).mul hInvC).mono hWithin).intervalIntegrable_of_Icc hcd
    have hRef : (∫ p in c..d,F p) = nativeReflectedPoleIntegral V z := by
      dsimp only [F]
      rw [intervalIntegral.integral_sub hI₁ hI₂]
      rfl
    rw [hRef]
    exact V.norm_reflectedPoleIntegral_sub_cauchy_difference_le hcd hz
      (fun p hp => hUpper p (hWithin hp).1) (by
        rintro ⟨p,hp,he⟩
        exact hAvoid p (hWithin hp).1 (hSafe p hp) he)
  have hLeft := hUniform haL le_rfl (hLq.le.trans hb.le) (fun p hp => (hp.2.trans_lt hLq).ne)
  have hRight := hUniform hRb (ha.le.trans hqR.le) le_rfl (fun p hp => (hqR.trans_le hp.1).ne')
  change ‖(∫ p in Ioc a b, if η < |p-q| then F p else 0)-
    (∫ p in Ioc a b, if η < |p-q| then K p else 0)‖ ≤ _
  rw [integral_symmetric_truncation_eq_intervals ha hb hη F hF,
    integral_symmetric_truncation_eq_intervals ha hb hη K hK]
  change ‖((∫ p in a..L,F p)+∫ p in R..b,F p)-((∫ p in a..L,K p)+∫ p in R..b,K p)‖ ≤ _
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith only [hLeft,hRight])

end
end AggarwalHuang
