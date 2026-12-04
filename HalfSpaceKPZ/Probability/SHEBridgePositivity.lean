module

public import HalfSpaceKPZ.Probability.MollifiedBridgeChaos
public import HalfSpaceKPZ.Probability.WhiteNoiseWickInverseMoment
import Mathlib.Tactic.Positivity

/-! # Inverse moments for the coupled stochastic heat kernels -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

private theorem inversePowerMoment_smul_le (c : ℝ) (hc : 0 < c) (q : ℕ)
    (X : Lp ℝ 2 whiteNoiseLaw) :
    inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑(c • X)) =
      (ENNReal.ofReal c)⁻¹ ^ q * inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑X) := by
  unfold inversePowerMoment
  have h := (Lp.coeFn_smul c X).mono fun _ hh ↦ congrArg (fun x : ℝ ↦ (ENNReal.ofReal x)⁻¹ ^ (q:ℝ)) hh
  rw [lintegral_congr_ae h]
  simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc.le,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hc).ne') (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.rpow_natCast, mul_pow]
  have hM : Measurable (fun ω ↦ (ENNReal.ofReal (X ω))⁻¹ ^ q) :=
    ((Lp.stronglyMeasurable X).measurable.ennreal_ofReal.inv).pow_const _
  rw [lintegral_const_mul _ hM]

/-- A normalized deterministic heat-kernel bridge determines inverse
moments of the associated stochastic kernel. Both bounds on the weighted
chaos series are independent of the mollification scale. -/
theorem inversePowerMoment_sheChaosKernel_le {p : ℝ → ℝ → ℝ → ℝ} {a b : SpaceTime}
    (H : ∀ T, GaussianKernelBound p T) (hp : HasHeatSemigroup p)
    (hInt : ∀ s t x y, 0 < s → 0 < t → Integrable (fun w ↦ p s x w * p t w y))
    (hab : a.2 < b.2) (hpos : 0 < p (b.2-a.2) a.1 b.1)
    {A B : ℝ} (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (h₂ : (∑' n, ‖sheChaosTerm (H (b.2-a.2)) hab n‖) ≤ p (b.2-a.2) a.1 b.1 * A)
    (h₄ : (∑' n, (√(2:ℝ))^n * ‖sheChaosTerm (H (b.2-a.2)) hab n‖) ≤ p (b.2-a.2) a.1 b.1 * B)
    (q : ℕ) :
    inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑(sheChaosKernel (H (b.2-a.2)) hab)) ≤
      (ENNReal.ofReal (p (b.2-a.2) a.1 b.1))⁻¹ ^ q * wickInverseMomentBound (A^2+1) (B^2+1) q := by
  obtain ⟨P,U,hP,hU,_,hLaw⟩ := exists_continuous_bridge H hp hInt hab hpos
  let _ : IsProbabilityMeasure P := hP
  let Γ (d : Ioo a.2 b.2 → ℝ) (u : ℝ) := U u d
  have hΓ : Measurable (Function.uncurry Γ) := hU.comp measurable_swap
  let r (k : ℕ) := (1/2:ℝ)^k
  have hr (k : ℕ) : 0 < r k := pow_pos (by norm_num) k
  let ρ (k : ℕ) := SpatialMollifier.uniform (r k) (hr k)
  let V (n k : ℕ) := (ρ k).shiftLawPi n
  let X (k : ℕ) := ∑' n, orderedWienerIntegral n
    (smoothOrderedWienerTest (V n k) (kernelChainTest (H (b.2-a.2)) hab n))
  let z := p (b.2-a.2) a.1 b.1
  have hlim : Tendsto X atTop (𝓝 (sheChaosKernel (H (b.2-a.2)) hab)) :=
    tendsto_tsum_smooth_sheChaosKernel (H _) hab V (fun _ ↦ r)
      (fun _ ↦ tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun n k ↦ (ρ k).ae_norm_le_shiftLawPi n (hr k).le
        (fun _ h ↦ SpatialMollifier.uniform_eq_zero_of_lt_abs (hr k) h))
  apply inversePowerMoment_le_of_tendstoInMeasure (X := fun n ↦ ⇑(X n)) (q:ℝ)
    (fun _ ↦ (Lp.stronglyMeasurable _).measurable.aemeasurable)
    (tendstoInMeasure_of_tendsto_Lp hlim)
  intro n
  let f := bridgePathNoiseTest (ρ n) hab hΓ
  have he : X n = z • ∫ d, whiteNoiseWickExpL2 (f d) ∂P :=
    tsum_smooth_kernelChainTest_eq_wickBridgeAverage (H _) hab hpos (ρ n) hΓ hLaw
  rw [he, inversePowerMoment_smul_le z hpos q]
  apply mul_le_mul' le_rfl
  have hf : StronglyMeasurable f := stronglyMeasurable_mollifiedPathNoiseTest (ρ n) hab hΓ
  let K := √((b.2-a.2)*∫ x, (ρ n).pdf x ^ 2)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hF : ∀ᵐ d ∂P, ‖f d‖ ≤ K := ae_of_all _ fun d ↦ by
    change ‖mollifiedPathNoiseTest (ρ n) hab
      (hΓ.comp (measurable_const.prodMk measurable_id) : Measurable (Γ d))‖ ≤
      √((b.2-a.2)*∫ x, (ρ n).pdf x ^ 2)
    rw [← norm_sq_mollifiedPathNoiseTest (ρ n) hab
      (hΓ.comp (measurable_const.prodMk measurable_id) : Measurable (Γ d)), Real.sqrt_sq (norm_nonneg _)]
  apply inversePowerMoment_integral_whiteNoiseWickExpL2_le hf hK hF (sq_nonneg _) (sq_nonneg _) _ _ q
  · apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have hM := norm_integral_scaled_whiteNoiseWickExpL2_bridge_le (H _) hab hpos (ρ n) hΓ hLaw 1
    rw [abs_one] at hM
    simp only [one_smul, one_pow, one_mul] at hM
    exact hM.trans ((mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hpos.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]))
  · apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have hM := norm_integral_scaled_whiteNoiseWickExpL2_bridge_le (H _) hab hpos (ρ n) hΓ hLaw √(2:ℝ)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hM
    exact hM.trans ((mul_le_mul_of_nonneg_left h₄ (inv_nonneg.mpr hpos.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]))

/-- Strict positivity at deterministic endpoints of the stochastic heat
kernel whenever the deterministic heat kernel is positive. -/
theorem ae_pos_sheChaosKernel_of_pos_heatKernel {p : ℝ → ℝ → ℝ → ℝ} {a b : SpaceTime}
    (H : ∀ T, GaussianKernelBound p T) (hp : HasHeatSemigroup p)
    (hInt : ∀ s t x y, 0 < s → 0 < t → Integrable (fun w ↦ p s x w * p t w y))
    (hab : a.2 < b.2) (hpos : 0 < p (b.2-a.2) a.1 b.1) :
    ∀ᵐ ω ∂whiteNoiseLaw, 0 < sheChaosKernel (H (b.2-a.2)) hab ω := by
  let z := p (b.2-a.2) a.1 b.1
  let A := z⁻¹ * ∑' n, ‖sheChaosTerm (H (b.2-a.2)) hab n‖
  let B := z⁻¹ * ∑' n, (√(2:ℝ))^n * ‖sheChaosTerm (H (b.2-a.2)) hab n‖
  have hA : 0 ≤ A := mul_nonneg (inv_nonneg.mpr hpos.le) (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hB : 0 ≤ B := mul_nonneg (inv_nonneg.mpr hpos.le)
    (tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (norm_nonneg _))
  have he (x : ℝ) : x = z * (z⁻¹*x) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  have h := inversePowerMoment_sheChaosKernel_le H hp hInt hab hpos hA hB (he _).le (he _).le 1
  apply ae_pos_of_inversePowerMoment_ne_top (q := 1) zero_lt_one
    (Lp.stronglyMeasurable _).measurable.aemeasurable
  refine ne_top_of_le_ne_top ?_ (by exact_mod_cast h)
  apply ENNReal.mul_ne_top
  · exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
  · exact ENNReal.ofReal_ne_top

end HalfSpaceKPZ
