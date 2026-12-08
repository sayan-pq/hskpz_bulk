import AggarwalHuang.HalfQuarticMovingEndpointTail

/-! # Absolute logarithmic moment at the moving endpoint -/
namespace AggarwalHuang
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

private theorem abs_log_min_one_le_abs_log (x : ℝ) : |Real.log (min 1 x)| ≤ |Real.log x| := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h,Real.log_one,abs_zero]
    exact abs_nonneg _

theorem halfQuartic_clipped_upper_log_eventually_integrable_integral_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℝ in atTop,
      let F := fun q : ℝ => halfExponentialQuarticPoleWeight q*|Real.log (min 1 (Q-q))|
      IntegrableOn F (Ioo ε Q) volume ∧ (∫ q in Ioo ε Q,F q) ≤ 1 := by
  let R := fun Q : ℝ => (1/2)*Q
  let W := halfExponentialQuarticPoleWeight
  have hR : Tendsto R atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have hFamily := tendsto_halfQuartic_large_endpoint_tail_of_polynomial_growth R (fun Q => Q) (fun _ => 0)
    hR (A:=0) (B:=2) 0 1 (by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with Q hQ
      refine ⟨hQ,le_rfl,by simp,?_⟩
      dsimp only [R]
      rw [pow_one]
      linarith only [])
  filter_upwards [hFamily.1,hFamily.2.eventually_lt_const (by norm_num : (0:ℝ) < 1),
    hR.eventually_ge_atTop 1] with Q hFI hFB hR1
  intro F
  let L := fun q : ℝ => W q*(0+11*q+|Real.log (|q-Q|)|)
  let G := (Ioi (R Q)).indicator L
  have hGI : Integrable G := hFI.integrable_indicator measurableSet_Ioi
  have hL0 (p : ℝ) (hp : p ∈ Ioi (R Q)) : 0 ≤ L p := by
    have hp0 := (zero_lt_one.trans_le hR1).trans hp
    exact mul_nonneg (halfExponentialQuarticPoleWeight_nonneg hp0.le) (by positivity)
  have hG0 : 0 ≤ᵐ[volume] G := ae_of_all _ fun p => by
    change 0 ≤ G p
    by_cases hp : p ∈ Ioi (R Q)
    · rw [show G p=L p from indicator_of_mem hp _]; exact hL0 p hp
    · rw [show G p=0 from indicator_of_notMem hp _]
  have hDom (p : ℝ) (hp : p ∈ Ioo ε Q) : F p ≤ G p := by
    by_cases hR : p ∈ Ioi (R Q)
    · rw [show G p=L p from indicator_of_mem hR _]
      dsimp only [F,L,W]
      apply mul_le_mul_of_nonneg_left _ (halfExponentialQuarticPoleWeight_nonneg (hε.trans hp.1).le)
      have h := abs_log_min_one_le_abs_log (Q-p)
      rw [abs_of_neg (sub_neg.mpr hp.2),neg_sub]
      linarith only [h,hε,hp.1]
    · rw [show G p=0 from indicator_of_notMem hR _]
      have hPr : p ≤ R Q := le_of_not_gt hR
      have hSmall : 1 ≤ Q-p := by dsimp only [R] at hPr hR1; linarith only [hPr,hR1]
      simp only [F,min_eq_left hSmall,Real.log_one,abs_zero,mul_zero,le_refl]
  have hFM : Measurable F := by dsimp only [F,halfExponentialQuarticPoleWeight]; fun_prop
  have hI : IntegrableOn F (Ioo ε Q) := hGI.integrableOn.mono' hFM.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun p hp => by
      rw [Real.norm_of_nonneg (mul_nonneg (halfExponentialQuarticPoleWeight_nonneg (hε.trans hp.1).le) (abs_nonneg _))]
      exact hDom p hp)
  have hBG : (∫ p,G p) ≤ 1 := by
    rw [show G=(Ioi (R Q)).indicator L from rfl,integral_indicator measurableSet_Ioi]
    exact hFB.le
  exact ⟨hI,(integral_mono_ae hI hGI.integrableOn ((ae_restrict_mem measurableSet_Ioo).mono hDom)).trans
    ((setIntegral_le_integral hGI hG0).trans hBG)⟩

end
end AggarwalHuang
