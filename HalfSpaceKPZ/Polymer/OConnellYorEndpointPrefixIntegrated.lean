module

public import HalfSpaceKPZ.Polymer.OConnellYorEndpointPrefixL2
public import HalfSpaceKPZ.Polymer.OConnellYorOccupationInteriorL2
import HalfSpaceKPZ.Polymer.OConnellYorPinnedExponentialOverlap

/-! # Integrated early-time endpoint increment estimate -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Uniformly on compact pin windows, a terminal endpoint change has a
quantitative squared spacetime coefficient bound before the terminal strip.
Its order dependence is the exact square-root gap moment. -/
theorem exists_eventually_integral_prefix_sq_oyDiffusivePinnedOccupation_sub_le
    {m : ℕ} (hm : 0 < m) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {k l L ℓ : ℕ}, L ≤ ℓ →
        |oyConsecutivePinCenter N t k| ≤ R → |oyConsecutivePinCenter N t l| ≤ R →
        ∀ (a b b' : ↥(oyBoundedConfigurations m L)),
          a.val = oyConsecutiveParticleConfiguration m 0 →
          b.val = oyConsecutiveParticleConfiguration m k →
          b'.val = oyConsecutiveParticleConfiguration m l →
          ∀ r : ℕ,
            (∫ q in oyOccupationPrefixTimeSet r t δ,
              (∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z - oyDiffusivePinnedOccupation N t q a b' ℓ z)^2)) ≤
            ((C/δ^(oyConsecutiveExitExponent m+1))*(|(k:ℝ)-(l:ℝ)|/√(N:ℝ)))^2 *
              D^(r+1)*√t*(∫ q in oyJumpSimplex (r+1) 0 t, oyInverseSqrtGapProduct 0 t q) := by
  obtain ⟨C,D,hC,hD,hPrefix⟩ := exists_eventually_integral_sq_oyDiffusivePinnedOccupation_sub_le_dyson hm ht hR
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hPrefix] with N hN
  intro δ hδ hδ₁ k l L ℓ hℓ hk hl a b b' ha hb hb' r
  let Z := Fin (r+1) → ℝ
  let S := oyOccupationPrefixTimeSet r t δ
  let U := oyJumpSimplex (r+1) 0 t
  let A := (C/δ^(oyConsecutiveExitExponent m+1))*(|(k:ℝ)-(l:ℝ)|/√(N:ℝ))
  let K := A^2*D^(r+1)*√t
  let G (b : ↥(oyBoundedConfigurations m L)) (p : Z × Z) := oyDiffusivePinnedOccupation N t p.2 a b ℓ p.1
  let J (q : Z) := ∫ z,(G b (z,q)-G b' (z,q))^2
  let W (q : Z) := K*oyInverseSqrtGapProduct 0 t q
  have hK : 0 ≤ K := by unfold K; positivity
  have hSm : MeasurableSet S := measurableSet_oyOccupationPrefixTimeSet r t δ
  have hSU : S ⊆ U := inter_subset_left
  have hG (b : ↥(oyBoundedConfigurations m L)) : Measurable (G b) := by
    unfold G oyDiffusivePinnedOccupation
    apply measurable_const.mul
    apply measurable_oyPoissonBridgeStripOccupation_comp _ _ _ _ measurable_snd
    exact Measurable.of_eval (fun j ↦ (measurable_oyDiffusivePoint N).fst.comp
      (((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have hmJ : Measurable J := (((hG b).sub (hG b')).pow_const 2).stronglyMeasurable.integral_prod_left'.measurable
  have hW : IntegrableOn W U := ((integral_oyInverseSqrtGapProduct (r+1) ht).1.const_mul K)
  have hPoint (q : Z) (hq : q ∈ S) : J q ≤ W q := by
    have hq' := hq.1
    have h := (hN hδ hδ₁ hℓ hk hl a b b' ha hb hb' q hq'.1 (hq'.2 0).1 hq.2).2
    refine h.trans ?_
    change A^2*((D/√(q 0))*∏ j : Fin r,D/√(q j.succ-q j.castSucc)) ≤ _
    have hGap : (D/√(q 0))*(∏ j : Fin r,D/√(q j.succ-q j.castSucc)) =
        D^(r+1)*oyInitialInverseSqrtGapProduct 0 q := by
      rw [oyInitialInverseSqrtGapProduct_eq_inv_sqrt hq'.1 (hq'.2 0).1]
      simp only [div_eq_mul_inv,prod_mul_distrib,Fin.prod_const,pow_succ]
      ring
    rw [hGap,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (oyInitialInverseSqrtGapProduct_le ht hq') (by positivity)).trans_eq
      (by simp only [W,K,sub_zero]; ring)
  have hJi : IntegrableOn J S := (hW.mono_set hSU).mono_nonneg hmJ.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((ae_restrict_iff' hSm).mpr (ae_of_all _ hPoint))
  change (∫ q in S,J q) ≤ K*(∫ q in U,oyInverseSqrtGapProduct 0 t q)
  rw [← integral_const_mul]
  refine (integral_mono_ae hJi (hW.mono_set hSU) ((ae_restrict_iff' hSm).mpr (ae_of_all _ hPoint))).trans ?_
  exact setIntegral_mono_set hW (ae_of_all _ fun q ↦ mul_nonneg hK
    (prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)) (ae_of_all _ hSU)

end HalfSpaceKPZ.Polymer
