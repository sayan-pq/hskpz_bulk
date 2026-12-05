module

public import HalfSpaceKPZ.Polymer.LandscapeSHEComposition
public import HalfSpaceKPZ.Probability.SHEBridgePositivity
import Mathlib.Analysis.Convex.Integral
public import HalfSpaceKPZ.Probability.OrderedChaosMoment
public import HalfSpaceKPZ.Probability.SHEContinuousPositivity

/-! # Short-time moments relative to the deterministic heat kernel -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem chaosEnvelope_le_timeFraction {d D : ℝ} (hd : 0 < d) (hdD : d ≤ D)
    {n : ℕ} (hn : 0 < n) :
    chaosEnvelope 1 d n ≤ chaosEnvelope 1 D n*(d/D)^(1/4:ℝ) := by
  have hD := hd.trans_le hdD
  have hratio : 0 < d/D := div_pos hd hD
  have hratio₁ : d/D ≤ 1 := (div_le_iff₀ hD).mpr (by simpa only [one_mul] using hdD)
  have hExp : (1/4:ℝ) ≤ (n:ℝ)/4 := by
    have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have hdq : d = D*(d/D) := by field_simp
  rw [chaosEnvelope_eq_mul_rpow 1 hd,chaosEnvelope_eq_mul_rpow 1 hD,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (chaosEnvelope_nonneg _ _ _)
  conv_lhs => rw [hdq,Real.mul_rpow hD.le hratio.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hratio hratio₁ hExp) (Real.rpow_nonneg hD.le _)

/-- In every even Lp space, the relative fluctuation of the full-space SHE
about the heat kernel is of order the one-quarter power of the duration,
uniformly over both spatial endpoints and over the initial time. -/
theorem exists_lp_fullSHERelativeFluctuation_le
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    {D : ℝ} (hD : 0 < D) (m : ℕ) (hm : m ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : SHEEndpointDomain univ, e.val.2.2-e.val.1.2 ≤ D →
      ∃ X : Lp ℝ ((2*m : ℕ) : ℝ≥0∞) whiteNoiseLaw,
        ⇑X =ᵐ[whiteNoiseLaw] (fun ω => Z.kernel e ω /
          fullChainKernel (e.val.2.2-e.val.1.2) e.val.1.1 e.val.2.1-1) ∧
        ‖X‖ ≤ C*((e.val.2.2-e.val.1.2)/D)^(1/4:ℝ) := by
  obtain ⟨U,hU,hLp⟩ := exists_lp_tsum_orderedWienerIntegral_le m hm
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  let : Fact (1 ≤ ((2*m : ℕ) : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ 2*m)⟩
  let A (n : ℕ) := U^n*chaosEnvelope 1 D n
  have hA : Summable A := summable_pow_mul_chaosEnvelope hD 1 hU₀
  have hA₀ (n : ℕ) : 0 ≤ A n := mul_nonneg (pow_nonneg hU₀ _) (chaosEnvelope_nonneg _ _ _)
  refine ⟨∑' n, A n,tsum_nonneg hA₀,?_⟩
  intro e he
  let d := e.val.2.2-e.val.1.2
  let hab := e.property.2.2
  let p := fullChainKernel d e.val.1.1 e.val.2.1
  let a := (d/D)^(1/4:ℝ)
  have hd : 0 < d := sub_pos.mpr hab
  have hp : 0 < p := heatKernel_pos (Real.toNNReal_pos.mpr hd).ne' _
  have ha : 0 ≤ a := Real.rpow_nonneg (div_nonneg hd.le hD.le) _
  let g (n : ℕ) : OrderedWienerTests n :=
    if n = 0 then 0 else kernelChainTest (fullSHEKernelBound d) hab n
  have hWeighted (n : ℕ) : U^n*‖g n‖ ≤ p*a*A n := by
    by_cases hn : n = 0
    · simpa [g,hn] using mul_nonneg (mul_nonneg hp.le ha) (hA₀ 0)
    · have hNorm := norm_sheChaosTerm_le (fullSHEKernelBound d) hab n
      rw [sheChaosTerm,(orderedWienerIntegral n).norm_map] at hNorm
      calc
        U^n*‖g n‖ = U^n*‖kernelChainTest (fullSHEKernelBound d) hab n‖ := by simp [g,hn]
        _ ≤ U^n*(chaosEnvelope 1 d n*p) := mul_le_mul_of_nonneg_left hNorm (pow_nonneg hU₀ _)
        _ ≤ U^n*((chaosEnvelope 1 D n*a)*p) := by
          gcongr
          exact chaosEnvelope_le_timeFraction hd he (Nat.pos_of_ne_zero hn)
        _ = p*a*A n := by unfold A; ring
  obtain ⟨X,hX,hXN⟩ := hLp g (fun n => p*a*A n) (hA.mul_left _) hWeighted
  let K := sheChaosKernel (fullSHEKernelBound d) hab
  have hs (n : ℕ) : orderedWienerIntegral (n+1) (g (n+1)) =
      sheChaosTerm (fullSHEKernelBound d) hab (n+1) := by simp [g,sheChaosTerm]
  have hS : Summable (fun n => orderedWienerIntegral n (g n)) := by
    apply (summable_nat_add_iff 1).mp
    exact (summable_sheChaosTerm_succ (fullSHEKernelBound d) hab).congr (fun n => (hs n).symm)
  have hSeries : (∑' n, orderedWienerIntegral n (g n)) = K-whiteNoiseConst p := by
    rw [hS.tsum_eq_zero_add]
    simp only [show g 0 = 0 by simp [g],map_zero,zero_add]
    simp_rw [hs]
    unfold K
    rw [sheChaosKernel_eq_tsum,(summable_norm_sheChaosTerm (fullSHEKernelBound d) hab).of_norm.tsum_eq_zero_add,
      sheChaosTerm_zero,add_sub_cancel_left]
  refine ⟨p⁻¹ • X,?_,?_⟩
  · filter_upwards [Lp.coeFn_smul p⁻¹ X,hX,Lp.coeFn_sub K (whiteNoiseConst p),
      coeFn_whiteNoiseConst p,Z.ae_eq e] with ω hsm hx hsub hpω hZ
    rw [hsm]
    change p⁻¹ * X ω = Z.kernel e ω/p-1
    change K ω = Z.kernel e ω at hZ
    change (K-whiteNoiseConst p) ω = K ω-whiteNoiseConst p ω at hsub
    rw [hx,hSeries,hsub,hpω,hZ]
    field_simp
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    refine (mul_le_mul_of_nonneg_left hXN (inv_nonneg.mpr hp.le)).trans_eq ?_
    rw [tsum_mul_left,← mul_assoc,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
    exact mul_comm _ _


/-- Inverse moments of the full-space SHE divided by its heat-kernel mean
are uniform for all durations up to a fixed positive bound. -/
theorem exists_uniform_inversePowerMoment_fullSHERelative
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {D : ℝ} (hD : 0 < D) (q : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ e : SHEEndpointDomain univ, e.val.2.2-e.val.1.2 ≤ D →
      inversePowerMoment whiteNoiseLaw (q:ℝ) (fun ω => Z.kernel e ω /
        fullChainKernel (e.val.2.2-e.val.1.2) e.val.1.1 e.val.2.1) ≤ C := by
  let A (u : ℝ) := ∑' n : ℕ, u^n*chaosEnvelope 1 D n
  let B := √(2:ℝ)
  let C := wickInverseMomentBound ((A 1)^2+1) ((A B)^2+1) q
  have hA₀ {u : ℝ} (hu : 0 ≤ u) : 0 ≤ A u :=
    tsum_nonneg fun n => mul_nonneg (pow_nonneg hu _) (chaosEnvelope_nonneg _ _ _)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨C,ENNReal.ofReal_ne_top,?_⟩
  intro e he
  let d := e.val.2.2-e.val.1.2
  let p := fullChainKernel d e.val.1.1 e.val.2.1
  let hab := e.property.2.2
  have hd : 0 < d := sub_pos.mpr hab
  have hp : 0 < p := heatKernel_pos (Real.toNNReal_pos.mpr hd).ne' _
  have hNorm (n : ℕ) : ‖sheChaosTerm (fullSHEKernelBound d) hab n‖ ≤ chaosEnvelope 1 D n * p := by
    refine (norm_sheChaosTerm_le (fullSHEKernelBound d) hab n).trans ?_
    change chaosEnvelope 1 d n*p ≤ _
    rw [chaosEnvelope_eq_mul_rpow 1 hd,chaosEnvelope_eq_mul_rpow 1 hD]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hd.le he (by positivity)) (chaosEnvelope_nonneg _ _ _)) hp.le
  have hDom (u : ℝ) (hu : 0 ≤ u) :
      (∑' n, u^n*‖sheChaosTerm (fullSHEKernelBound d) hab n‖) ≤ p*A u := by
    unfold A
    rw [← tsum_mul_left]
    apply (summable_pow_mul_norm_sheChaosTerm (fullSHEKernelBound d) hab hu).tsum_le_tsum
    · intro n
      refine (mul_le_mul_of_nonneg_left (hNorm n) (pow_nonneg hu _)).trans_eq ?_
      ring
    · exact (summable_pow_mul_chaosEnvelope hD 1 hu).mul_left p
  have hInt (s t x y : ℝ) (hs : 0 < s) (ht : 0 < t) :
      Integrable (fun z => fullChainKernel s x z*fullChainKernel t z y) :=
    (integral_heatChain_two_factors fullSHEKernelBound hasHeatSemigroup_fullChainKernel s t x y hs ht).1
  have hM := inversePowerMoment_sheChaosKernel_le fullSHEKernelBound hasHeatSemigroup_fullChainKernel hInt
    hab hp (hA₀ zero_le_one) (hA₀ hB) (by simpa only [one_pow,one_mul] using hDom 1 zero_le_one)
    (hDom B hB) q
  let V := ENNReal.ofReal p
  have hV : V ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hVtop : V ≠ ∞ := ENNReal.ofReal_ne_top
  have hScale : inversePowerMoment whiteNoiseLaw (q:ℝ) (fun ω => Z.kernel e ω/p) =
      V^q * inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑(sheChaosKernel (fullSHEKernelBound d) hab)) := by
    simp only [inversePowerMoment,ENNReal.rpow_natCast]
    have hn : Measurable (fun ω => (ENNReal.ofReal
        (sheChaosKernel (fullSHEKernelBound d) hab ω))⁻¹ ^ q) :=
      ((Lp.stronglyMeasurable _).measurable.ennreal_ofReal.inv.pow_const _)
    rw [← lintegral_const_mul _ hn]
    apply lintegral_congr_ae
    filter_upwards [Z.ae_eq e] with ω hω
    rw [hω,ENNReal.ofReal_div_of_pos hp,ENNReal.inv_div (Or.inl hVtop) (Or.inl hV),
      div_eq_mul_inv,mul_pow]
  change inversePowerMoment whiteNoiseLaw (q:ℝ) (fun ω => Z.kernel e ω/p) ≤ C
  rw [hScale]
  refine (mul_le_mul' (le_refl (V^q)) hM).trans_eq ?_
  change V^q*(V⁻¹^q*C) = C
  rw [← mul_assoc,← mul_pow,ENNReal.mul_inv_cancel hV hVtop,one_pow,one_mul]

end HalfSpaceKPZ.Polymer
