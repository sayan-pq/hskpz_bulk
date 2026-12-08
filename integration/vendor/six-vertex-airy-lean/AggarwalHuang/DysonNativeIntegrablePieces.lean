import AggarwalHuang.DysonContourSubarcs

/-! # Native contour additivity from genuine piece integrability -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 900000

theorem DysonContourArc.integrable_integral_eq_two_pieces {a c b : ℝ}
    (J : DysonContourArc a b) (hac : a ≤ c) (hcb : c ≤ b)
    (L : DysonContourArc a c) (R : DysonContourArc c b)
    (hL : EqOn L.path J.path (Icc a c)) (hR : EqOn R.path J.path (Icc c b))
    (f : ℂ → ℂ)
    (hIL : IntervalIntegrable (fun q => L.velocity q*f (L.path q)) volume a c)
    (hIR : IntervalIntegrable (fun q => R.velocity q*f (R.path q)) volume c b) :
    IntervalIntegrable (fun q => J.velocity q*f (J.path q)) volume a b ∧
      J.integral f=L.integral f+R.integral f := by
  have hNo (r : ℝ) : ∀ᵐ q : ℝ ∂volume,q ≠ r := ae_iff.mpr (by simp)
  have hLeft : IntervalIntegrable (fun q => J.velocity q*f (J.path q)) volume a c := by
    apply hIL.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,ae_restrict_of_ae (hNo c)] with q hq hNe
    rw [uIoc_of_le hac] at hq
    have hD := (J.subarc le_rfl hac hcb).velocity_eq_of_path_eqOn L hL ⟨hq.1,lt_of_le_of_ne hq.2 hNe⟩
    change L.velocity q=J.velocity q at hD
    rw [hD,hL ⟨hq.1.le,hq.2⟩]
  have hRight : IntervalIntegrable (fun q => J.velocity q*f (J.path q)) volume c b := by
    apply hIR.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,ae_restrict_of_ae (hNo b)] with q hq hNe
    rw [uIoc_of_le hcb] at hq
    have hD := (J.subarc hac hcb le_rfl).velocity_eq_of_path_eqOn R hR ⟨hq.1,lt_of_le_of_ne hq.2 hNe⟩
    change R.velocity q=J.velocity q at hD
    rw [hD,hR ⟨hq.1.le,hq.2⟩]
  have hLeftIntegral : (∫ q in a..c,J.velocity q*f (J.path q))=L.integral f :=
    ((J.subarc le_rfl hac hcb).integral_eq_of_path_eqOn hac L hL f).symm
  have hRightIntegral : (∫ q in c..b,J.velocity q*f (J.path q))=R.integral f :=
    ((J.subarc hac hcb le_rfl).integral_eq_of_path_eqOn hcb R hR f).symm
  refine ⟨hLeft.trans hRight,?_⟩
  exact (intervalIntegral.integral_add_adjacent_intervals hLeft hRight).symm.trans
    (congrArg₂ (·+·) hLeftIntegral hRightIntegral)

theorem DysonContourArc.integrable_integral_eq_three_pieces {a c d b : ℝ}
    (J : DysonContourArc a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (L : DysonContourArc a c) (M : DysonContourArc c d) (R : DysonContourArc d b)
    (hL : EqOn L.path J.path (Icc a c)) (hM : EqOn M.path J.path (Icc c d))
    (hR : EqOn R.path J.path (Icc d b)) (f : ℂ → ℂ)
    (hIL : IntervalIntegrable (fun q => L.velocity q*f (L.path q)) volume a c)
    (hIM : IntervalIntegrable (fun q => M.velocity q*f (M.path q)) volume c d)
    (hIR : IntervalIntegrable (fun q => R.velocity q*f (R.path q)) volume d b) :
    IntervalIntegrable (fun q => J.velocity q*f (J.path q)) volume a b ∧
      J.integral f=L.integral f+M.integral f+R.integral f := by
  let K := J.subarc le_rfl (hac.trans hcd) hdb
  have hFirst := K.integrable_integral_eq_two_pieces hac hcd L M hL hM f hIL hIM
  have hLast := J.integrable_integral_eq_two_pieces (hac.trans hcd) hdb K R (fun _ _ => rfl) hR f hFirst.1 hIR
  refine ⟨hLast.1,?_⟩
  rw [hLast.2,hFirst.2]

end
end AggarwalHuang
