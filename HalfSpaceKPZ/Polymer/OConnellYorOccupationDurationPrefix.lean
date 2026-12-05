module

public import HalfSpaceKPZ.Polymer.OConnellYorEndpointPrefixL2
public import HalfSpaceKPZ.Polymer.OConnellYorExitDurationIncrement
import HalfSpaceKPZ.Polymer.OrderedOccupationEnvelope
import HalfSpaceKPZ.Polymer.OConnellYorPinnedExponentialOverlap

/-! # Early spatial square bound for moving-duration bridge coefficients -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem scaledDysonCollisionGaps {N : ℕ} (hN : 0 < N) (D : ℝ)
    {r : ℕ} (q : Fin (r+1) → ℝ) :
    (√(N:ℝ))^(r+1) * ((D/√((N:ℝ)*q 0)) *
      ∏ j : Fin r, D/√((N:ℝ)*(q j.succ-q j.castSucc))) =
        (D/√(q 0)) * ∏ j : Fin r, D/√(q j.succ-q j.castSucc) := by
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hRoot := (sqrt_pos.mpr hN').ne'
  have hG (d : ℝ) : D/√((N:ℝ)*d) = (D/√d)*(√(N:ℝ))⁻¹ := by
    rw [sqrt_mul hN'.le,div_eq_mul_inv,mul_inv]
    ring
  simp_rw [hG]
  rw [prod_mul_distrib,Fin.prod_const,inv_pow,pow_succ (√(N:ℝ))]
  field_simp [hRoot, pow_ne_zero _ hRoot]

/-- A common Dyson envelope for the signed configuration masses controls
the spatial squared sum, even when the two bridge durations differ. -/
theorem exists_oyDiffusivePinnedOccupation_sub_sq_le_of_dyson_domination
    {m : ℕ} (hm : 0 < m) :
    ∃ D : ℝ, 0 < D ∧ ∀ {N r L ℓ : ℕ}, 0 < N → L ≤ ℓ →
      ∀ (s s' : ℝ) (a b b' : ↥(oyBoundedConfigurations m L))
        (q : Fin (r+1) → ℝ), StrictMono q → 0 < q 0 →
      ∀ A : ℝ, 0 ≤ A →
        (∀ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
          |oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q s a.val b.val (fun j ↦ (c j).val)-
            oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q s' a.val b'.val (fun j ↦ (c j).val)| ≤
            A*oyPoissonDysonCylinderMass (N:ℝ≥0) q a.val (fun j ↦ (c j).val)) →
        Integrable (fun z ↦ (oyDiffusivePinnedOccupation N s q a b ℓ z-
          oyDiffusivePinnedOccupation N s' q a b' ℓ z)^2) ∧
        (∫ z, (oyDiffusivePinnedOccupation N s q a b ℓ z-
          oyDiffusivePinnedOccupation N s' q a b' ℓ z)^2) ≤
          A^2*((D/√(q 0))*∏ j : Fin r, D/√(q j.succ-q j.castSucc)) := by
  obtain ⟨E,hE,hSite⟩ := exists_sum_attach_oyPoissonDysonTransition_occupation_le hm
  let D : ℝ := (m:ℝ)*((m:ℝ)*E)
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr hm) (mul_pos (Nat.cast_pos.mpr hm) hE)
  refine ⟨D,hD,?_⟩
  intro N r L ℓ hN hℓ s s' a b b' q hq h₀ A hA hDom
  let S := Fin (r+1) → ↥(oyBoundedConfigurations m L)
  let P (c : S) :=
    oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q s a.val b.val (fun j ↦ (c j).val)-
    oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q s' a.val b'.val (fun j ↦ (c j).val)
  let Q (c : S) := oyPoissonDysonCylinderMass (N:ℝ≥0) q a.val (fun j ↦ (c j).val)
  let W (c d : S) := ∏ j, oyParticleCollisionMultiplicity (c j).val (d j).val
  let B (d : ℝ) := if 0 < d then (m:ℝ)*E/√((N:ℝ)*d) else (m:ℝ)
  have hB (d : ℝ) : 0 ≤ B d := by unfold B; split <;> positivity
  have hRate : 0 < (N:ℝ≥0) := Nat.cast_pos.mpr hN
  have hMass (d : ℝ) (hd : 0 ≤ d) (c : ↥(oyBoundedConfigurations m L)) :
      (∑ z : ↥(oyBoundedConfigurations m L), oyPoissonDysonTransition (N:ℝ≥0) d c.val z.val) ≤ 1 := by
    simpa only [← Finset.sum_attach (oyBoundedConfigurations m L),Finset.attach_eq_univ] using
      sum_oyPoissonDysonTransition_le_one hm (N:ℝ≥0) hd c.val (oyBoundedConfigurations m L)
  have hSite' (d : ℝ) (hd : 0 ≤ d) (c : ↥(oyBoundedConfigurations m L)) (i : ℕ) :
      (∑ z : ↥(oyBoundedConfigurations m L), oyPoissonDysonTransition (N:ℝ≥0) d c.val z.val *
          (∑ j : Fin m, if i = z.val.level j then 1 else 0)) ≤ B d := by
    simpa only [B,NNReal.coe_natCast] using hSite (N:ℝ≥0) hRate hd c i
  have hQ (c : S) : 0 ≤ Q c := by
    unfold Q oyPoissonDysonCylinderMass
    exact mul_nonneg (oyPoissonDysonTransition_nonneg _ h₀.le _ _)
      (prod_nonneg fun j _ ↦ oyPoissonDysonTransition_nonneg _ (sub_nonneg.mpr (hq.monotone j.castSucc_le_succ)) _ _)
  have hP (c : S) : |P c| ≤ A*Q c := hDom c
  have hRead (z : Fin (r+1) → ℝ) : oyDiffusivePinnedOccupation N s q a b ℓ z-
      oyDiffusivePinnedOccupation N s' q a b' ℓ z = oyDiffusiveWeightedOccupation N ℓ q P z := by
    simp only [P,oyDiffusivePinnedOccupation,oyPoissonBridgeStripOccupation,
      oyDiffusiveWeightedOccupation,← mul_sub,Finset.sum_sub_distrib, sub_mul]
  have hSq := integral_sq_oyDiffusiveWeightedOccupation_eq hN ℓ hℓ q P
  simp_rw [hRead]
  refine ⟨hSq.1,?_⟩
  rw [hSq.2]
  have hPair : (∑ c : S, ∑ d : S, P c*P d*W c d) ≤ A^2*∑ c : S, ∑ d : S, Q c*Q d*W c d := by
    simp only [mul_sum]
    apply sum_le_sum
    intro c _
    apply sum_le_sum
    intro d _
    have hW : 0 ≤ W c d := prod_nonneg fun j _ ↦ oyParticleCollisionMultiplicity_nonneg _ _
    calc
      _ ≤ |P c*P d| * W c d := mul_le_mul_of_nonneg_right (le_abs_self _) hW
      _ ≤ ((A*Q c)*(A*Q d))*W c d := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hP c) (hP d) (abs_nonneg _) (mul_nonneg hA (hQ c))) hW
      _ = _ := by ring
  change (√(N:ℝ))^(r+1)*(∑ c : S, ∑ d : S, P c*P d*W c d) ≤ _
  have hUnpinned := sum_oyPoissonDysonCylinder_collisionProduct_le (N:ℝ≥0) q hq.monotone h₀.le a B hB hMass hSite'
  have hBScale (d : ℝ) (hd : 0 < d) : (m:ℝ)*B d = D/√((N:ℝ)*d) := by
    unfold B D
    rw [ite_eq_left hd]
    ring
  have hGap (j : Fin r) := hBScale _ (sub_pos.mpr (hq j.castSucc_lt_succ))
  rw [hBScale _ h₀] at hUnpinned
  simp only [hGap] at hUnpinned
  calc
    _ ≤ (√(N:ℝ))^(r+1)*(A^2*∑ c : S, ∑ d : S, Q c*Q d*W c d) :=
      mul_le_mul_of_nonneg_left hPair (by positivity)
    _ ≤ (√(N:ℝ))^(r+1)*(A^2*((D/√((N:ℝ)*q 0))*
        ∏ j : Fin r, D/√((N:ℝ)*(q j.succ-q j.castSucc)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUnpinned (sq_nonneg A)) (by positivity)
    _ = _ := by
      rw [mul_left_comm,← mul_assoc ((√(N:ℝ))^(r+1)),mul_assoc ((√(N:ℝ))^(r+1))]
      rw [scaledDysonCollisionGaps hN D q]



/-- The squared occupation difference on the common prefix, integrated in the
same time coordinates up to a reference upper horizon. -/
theorem exists_eventually_integral_prefix_sq_oyDiffusivePinnedOccupation_duration_sub_le
    {m : ℕ} (hm : 0 < m) {t R B : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {k L ℓ : ℕ}, L ≤ ℓ →
        |oyConsecutivePinCenter N t k| ≤ R →
        ∀ (a b : ↥(oyBoundedConfigurations m L)), a.val = oyConsecutiveParticleConfiguration m 0 →
          b.val = oyConsecutiveParticleConfiguration m k →
        ∀ x y : ℝ, |x| ≤ B → |y| ≤ B →
          let s := t+x/√(N:ℝ)
          let s' := t+y/√(N:ℝ)
          t/2 ≤ s → t/2 ≤ s' → ∀ r : ℕ,
            (∫ q in oyJumpSimplex (r+1) 0 (2*t) ∩ {q | q (Fin.last r) ≤ min s s'-δ},
              ∫ z,(oyDiffusivePinnedOccupation N s q a b ℓ z -
                oyDiffusivePinnedOccupation N s' q a b ℓ z)^2) ≤
            ((C/δ^(oyConsecutiveExitExponent m+1)) * |x-y|)^2 *
              D^(r+1)*√(2*t)*(∫ q in oyJumpSimplex (r+1) 0 (2*t), oyInverseSqrtGapProduct 0 (2*t) q) := by
  obtain ⟨C,hC,hCyl⟩ := exists_eventually_oyPoissonBridgeCylinderMass_duration_sub_le_dyson
    (m := m) ht hR hB
  obtain ⟨D,hD,hPoint⟩ := exists_oyDiffusivePinnedOccupation_sub_sq_le_of_dyson_domination hm
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hCyl,eventually_gt_atTop (0:ℕ)] with N hCylN hN
  intro δ hδ hδ₁ k L ℓ hℓ hk a b ha hb x y hx hy s s' hs hs' r
  let Z := Fin (r+1) → ℝ
  let U := oyJumpSimplex (r+1) 0 (2*t)
  let S := U ∩ {q | q (Fin.last r) ≤ min s s'-δ}
  let A := (C/δ^(oyConsecutiveExitExponent m+1)) * |x-y|
  let K := A^2*D^(r+1)*√(2*t)
  let G (v : ℝ) (p : Z × Z) := oyDiffusivePinnedOccupation N v p.2 a b ℓ p.1
  let J (q : Z) := ∫ z,(G s (z,q)-G s' (z,q))^2
  let W (q : Z) := K*oyInverseSqrtGapProduct 0 (2*t) q
  have hK : 0 ≤ K := by unfold K; positivity
  have hU : MeasurableSet U := (isOpen_oyJumpSimplex _ _ _).measurableSet
  have hSm : MeasurableSet S := hU.inter (measurableSet_le (measurable_pi_apply _) measurable_const)
  have hSU : S ⊆ U := fun _ h ↦ h.1
  have hG (v : ℝ) : Measurable (G v) := by
    unfold G oyDiffusivePinnedOccupation
    apply measurable_const.mul
    apply measurable_oyPoissonBridgeStripOccupation_comp _ _ _ _ measurable_snd
    exact Measurable.of_eval (fun j ↦ (measurable_oyDiffusivePoint N).fst.comp
      (((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have hmJ : Measurable J := (((hG s).sub (hG s')).pow_const 2).stronglyMeasurable.integral_prod_left'.measurable
  have h2t : 0 < 2*t := by positivity
  have hW : IntegrableOn W U := ((integral_oyInverseSqrtGapProduct (r+1) h2t).1.const_mul K)
  have hJ (q : Z) (hq : q ∈ S) : J q ≤ W q := by
    have hq' := hq.1
    have hDom (c : Fin (r+1) → ↥(oyBoundedConfigurations m L)) :
        |oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q s a.val b.val (fun j ↦ (c j).val)-
          oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q s' a.val b.val (fun j ↦ (c j).val)| ≤
          A*oyPoissonDysonCylinderMass (N:ℝ≥0) q a.val (fun j ↦ (c j).val) := by
      simpa only [A,ha,hb] using hCylN hδ hδ₁ k x y hk hx hy hs hs' q
        (fun j ↦ (c j).val) hq'.1.monotone (hq'.2 0).1.le hq.2
    have h := (hPoint hN hℓ s s' a b b q hq'.1 (hq'.2 0).1 A (by unfold A; positivity) hDom).2
    refine h.trans ?_
    have hGap : (D/√(q 0))*(∏ j : Fin r,D/√(q j.succ-q j.castSucc)) =
        D^(r+1)*oyInitialInverseSqrtGapProduct 0 q := by
      rw [oyInitialInverseSqrtGapProduct_eq_inv_sqrt hq'.1 (hq'.2 0).1]
      simp only [div_eq_mul_inv,prod_mul_distrib,Fin.prod_const,pow_succ]
      ring
    rw [hGap,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (oyInitialInverseSqrtGapProduct_le h2t hq') (by positivity)).trans_eq
      (by simp only [W,K,sub_zero]; ring)
  have hJi : IntegrableOn J S := (hW.mono_set hSU).mono_nonneg hmJ.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((ae_restrict_iff' hSm).mpr (ae_of_all _ hJ))
  change (∫ q in S,J q) ≤ K*(∫ q in U,oyInverseSqrtGapProduct 0 (2*t) q)
  rw [← integral_const_mul]
  refine (integral_mono_ae hJi (hW.mono_set hSU) ((ae_restrict_iff' hSm).mpr (ae_of_all _ hJ))).trans ?_
  exact setIntegral_mono_set hW (ae_of_all _ fun q ↦ mul_nonneg hK
    (prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)) (ae_of_all _ hSU)

end HalfSpaceKPZ.Polymer
