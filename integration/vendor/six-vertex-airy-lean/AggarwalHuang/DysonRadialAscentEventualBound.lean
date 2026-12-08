import AggarwalHuang.DysonQuadraticAscentArclength
import AggarwalHuang.DysonPhaseFarInjectivity

/-! # Actual radial ascents eventually bound their whole finite core on the right -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

theorem eventually_right_endpoint_bounds_left_of_eventual_monotone
    (f : ℝ → ℝ) (hCont : Continuous f) (hLeft : Tendsto f atBot atBot)
    (hRight : Tendsto f atTop atTop) {K : ℝ} (hMono : MonotoneOn f (Ici K)) :
    ∀ᶠ T : ℝ in atTop,∀ r ≤ T,f r ≤ f T := by
  obtain ⟨a,ha⟩ := eventually_atBot.mp ((tendsto_atBot.mp hLeft) (f K-1))
  let c := min a K
  obtain ⟨q,hq,hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (min_le_right a K))
    (hCont.continuousOn : ContinuousOn f (Icc c K))
  filter_upwards [eventually_ge_atTop K,hRight.eventually_ge_atTop (max (f q) (f K))]
    with T hTK hTF
  intro r hr
  by_cases hc : r ≤ c
  · exact (le_trans (ha r (hc.trans (min_le_left a K))) (by
      have h := (le_max_right (f q) (f K)).trans hTF
      linarith only [h]))
  · by_cases hK : r ≤ K
    · exact (hMax ⟨le_of_not_ge hc,hK⟩).trans ((le_max_left _ _).trans hTF)
    · exact hMono (le_of_not_ge hK) hTK hr

theorem dyson_radial_ascent_re_deriv_nonneg_far_right {n : ℕ} (x : Fin n → ℝ)
    {t E R κ : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ) (hX : ∀ i,|x i| ≤ R) (hE : |E| ≤ R)
    (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t E x (S r)=offset+((κ*r^2/2:ℝ):ℂ))
    (r : ℝ) (hr : 0 ≤ r) (hFar : R+1 < (S r).re) :
    0 ≤ (deriv S r).re := by
  let G := finiteDysonPhaseGradient x t E (S r)
  have hSlit (i : Fin n) : S r-(x i:ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr
    (Or.inr (by simpa only [sub_im,ofReal_im,sub_zero] using (hUpper r).ne'))
  have hGD : deriv (finiteDysonPhase t E x) (S r)=G := by
    exact (hasDerivAt_finiteDysonPhase x ht E (S r) hSlit).deriv
  have hG : 0 < G.re := (inv_pos.mpr ht).trans_le
    (by simpa only [hGD] using inv_time_le_re_deriv_finiteDysonPhase_far_right x ht hX hE (hUpper r) hFar)
  have hG0 : G ≠ 0 := by intro h;rw [h] at hG;exact (lt_irrefl 0 hG)
  have hD : deriv S r=((κ*r:ℝ):ℂ)/G := (eq_div_iff hG0).mpr
    (dyson_quadratic_ascent_derivative_identity x ht E offset S hDiff hUpper hPhase r)
  simp only [hD,div_re,ofReal_re,ofReal_im,zero_mul,zero_div,add_zero]
  exact div_nonneg (mul_nonneg (mul_nonneg hκ hr) hG.le) (normSq_nonneg G)

theorem eventually_dyson_radial_ascent_core_bounded_right {n : ℕ} (x : Fin n → ℝ)
    {t E R κ : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ) (hX : ∀ i,|x i| ≤ R) (hE : |E| ≤ R)
    (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t E x (S r)=offset+((κ*r^2/2:ℝ):ℂ))
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) :
    ∀ᶠ T : ℝ in atTop,∀ r ∈ Icc (-T) T,(S r).re ≤ (S T).re := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (0:ℝ)).and (hRight.eventually_gt_atTop (R+1)))
  have hReDiff (r : ℝ) : HasDerivAt (fun q => (S q).re) (deriv S r).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hDiff r).hasDerivAt
  have hMono : MonotoneOn (fun r => (S r).re) (Ici K) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici K)
      (Complex.continuous_re.comp hDiff.continuous).continuousOn
    · intro r hr
      exact (hReDiff r).hasDerivWithinAt
    · intro r hr
      have hKr : K ≤ r := interior_subset hr
      exact dyson_radial_ascent_re_deriv_nonneg_far_right x ht hκ hX hE offset S hDiff hUpper hPhase
        r (hK r hKr).1 (hK r hKr).2
  filter_upwards [eventually_right_endpoint_bounds_left_of_eventual_monotone
    (fun r => (S r).re) (Complex.continuous_re.comp hDiff.continuous) hLeft hRight hMono] with T hT
  intro r hr
  exact hT r hr.2

end
end AggarwalHuang
