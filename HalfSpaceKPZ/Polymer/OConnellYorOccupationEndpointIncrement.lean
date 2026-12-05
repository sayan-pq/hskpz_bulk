module

public import HalfSpaceKPZ.Polymer.OConnellYorEndpointPrefixIntegrated
public import HalfSpaceKPZ.Polymer.OConnellYorOccupationCompactUpperStrip
public import HalfSpaceKPZ.Polymer.OConnellYorWeightedOccupationSquare

/-! # Whole-time endpoint increments of the multipath occupation coefficients -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem geometric_initialGap_bound {t D ρ : ℝ} (ht : 0 < t) (hD : 0 < D) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ,
      D^(r+1)*√t*(∫ q in oyJumpSimplex (r+1) 0 t,oyInverseSqrtGapProduct 0 t q) ≤ C*ρ^r := by
  let gap (n : ℕ) := timeGapIntegral (1/2) (List.replicate n (1/2)) t
  let H (n : ℕ) := (D/ρ)^n*gap n
  have hH : Summable H := summable_pow_mul_timeGapIntegral_half _ (by positivity) ht
  have hI (n : ℕ) : (∫ q in oyJumpSimplex n 0 t,oyInverseSqrtGapProduct 0 t q) = gap n := by
    rw [(integral_oyInverseSqrtGapProduct n ht).2]
    simp only [gap,sub_zero,timeGapIntegral_half_eq _ ht]
  have hH₀ (n : ℕ) : 0 ≤ H n := by
    unfold H
    rw [← hI]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦
      prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  let C := (1+∑' n,H n)*ρ*√t
  have hSum : 0 ≤ ∑' n,H n := tsum_nonneg hH₀
  have hC : 0 < C := by unfold C; exact mul_pos (mul_pos (by linarith) hρ) (sqrt_pos.mpr ht)
  refine ⟨C,hC,?_⟩
  intro r
  rw [hI]
  have hS : H (r+1) ≤ 1+∑' n,H n :=
    (hH.le_tsum _ (fun n _ ↦ hH₀ n)).trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ = H (r+1)*(ρ*√t*ρ^r) := by
      unfold H
      rw [div_pow,pow_succ ρ (r)]
      field_simp [hρ.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq (by unfold C; ring)

theorem integrableOn_pinnedOccupation_spatialSquare {m r L ℓ N : ℕ}
    (hN : 0 < N) (hℓ : L ≤ ℓ) {t : ℝ} (ht : 0 < t)
    (a b : ↥(oyBoundedConfigurations m L)) (hab : ∀ i, a.val.level i ≤ b.val.level i) :
    IntegrableOn (fun q ↦ ∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2)
      (oyJumpSimplex (r+1) 0 t) := by
  let Z := Fin (r+1) → ℝ
  let μ := oyHistoryClockLaw a.val b.val 0 t
  let S := oyJumpSimplex (r+1) 0 t
  let W := (√(N:ℝ)*(m:ℝ)^2)^(r+1)
  let F (p : Z × Z) := oyDiffusivePinnedOccupation N t p.2 a b ℓ p.1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw _ _ ht hab
  have mF : Measurable F := by
    unfold F oyDiffusivePinnedOccupation
    apply measurable_const.mul
    apply measurable_oyPoissonBridgeStripOccupation_comp _ _ _ _ measurable_snd
    exact Measurable.of_eval (fun j ↦ (measurable_oyDiffusivePoint N).fst.comp
      (((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)))
  let := isFiniteMeasure_oyJumpSimplex_restrict (r+1) 0 t
  apply Integrable.of_bound ((mF.pow_const 2).stronglyMeasurable.integral_prod_left').aestronglyMeasurable W
  apply (ae_restrict_iff' (isOpen_oyJumpSimplex _ _ _).measurableSet).mpr
  apply ae_of_all
  intro q hq
  change ‖(∫ z, (oyDiffusivePinnedOccupation N t q a b ℓ z)^2)‖ ≤ W
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    integral_sq_oyDiffusivePinnedOccupation_eq_clockShared hN hℓ ht q hq.1.monotone
      (hq.2 0).1.le (hq.2 _).2.le a b hab]
  change (∫ p, ∏ j : Fin (r+1), √(N:ℝ)*oyHistoryClockSharedOccupation (p,q j) ∂μ.prod μ) ≤ W
  have hP (p : OYHistoryClock a.val b.val × OYHistoryClock a.val b.val) (j : Fin (r+1)) :
      0 ≤ √(N:ℝ)*oyHistoryClockSharedOccupation (p,q j) ∧
      √(N:ℝ)*oyHistoryClockSharedOccupation (p,q j) ≤ √(N:ℝ)*(m:ℝ)^2 := by
    have h := oyHistoryClockSharedOccupation_nonneg_le (p,q j)
    exact ⟨mul_nonneg (sqrt_nonneg _) h.1,mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg _)⟩
  have h := integral_mono_of_nonneg (μ := μ.prod μ)
    (ae_of_all _ fun p ↦ prod_nonneg fun j _ ↦ (hP p j).1)
    (integrable_const W) (ae_of_all _ fun p ↦ by
      unfold W
      rw [← Fin.prod_const]
      exact prod_le_prod₀ (fun j _ ↦ (hP p j).1) (fun j _ ↦ (hP p j).2))
  simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul] using h

private theorem integral_occupation_sub_sq_on_upperStrip_le {m r L ℓ N : ℕ}
    (hN : 0 < N) (hℓ : L ≤ ℓ) {t δ : ℝ} (ht : 0 < t)
    (a b b' : ↥(oyBoundedConfigurations m L)) (hab : ∀ i, a.val.level i ≤ b.val.level i)
    (hab' : ∀ i, a.val.level i ≤ b'.val.level i) :
    let U := oyJumpSimplex (r+1) 0 t
    let J := U ∩ {q | t-δ < q (Fin.last r)}
    let G (b : ↥(oyBoundedConfigurations m L)) (z q : Fin (r+1) → ℝ) := oyDiffusivePinnedOccupation N t q a b ℓ z
    IntegrableOn (fun q ↦ ∫ z, (G b z q-G b' z q)^2) U ∧
      (∫ q in J, ∫ z, (G b z q-G b' z q)^2) ≤
        2*(∫ q in J, ∫ z, (G b z q)^2)+2*(∫ q in J, ∫ z, (G b' z q)^2) := by
  intro U J G
  let e (q : Fin (r+1) → ℝ) := ∫ z,(G b z q-G b' z q)^2
  let f (q : Fin (r+1) → ℝ) := ∫ z,(G b z q)^2
  let g (q : Fin (r+1) → ℝ) := ∫ z,(G b' z q)^2
  have hFi : IntegrableOn f U := integrableOn_pinnedOccupation_spatialSquare hN hℓ ht a b hab
  have hGi : IntegrableOn g U := integrableOn_pinnedOccupation_spatialSquare hN hℓ ht a b' hab'
  have hUpper (q : Fin (r+1) → ℝ) : e q ≤ 2*f q+2*g q := by
    let T := Fin (r+1) → ↥(oyBoundedConfigurations m L)
    let P (d : T) := oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t a.val b.val (fun i ↦ (d i).val)
    let Q (d : T) := oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t a.val b'.val (fun i ↦ (d i).val)
    have hP : Integrable (fun z ↦ (G b z q)^2) := (integral_sq_oyDiffusiveWeightedOccupation_eq hN ℓ hℓ q P).1
    have hQ : Integrable (fun z ↦ (G b' z q)^2) := (integral_sq_oyDiffusiveWeightedOccupation_eq hN ℓ hℓ q Q).1
    have h := integral_mono_of_nonneg (ae_of_all _ fun z ↦ sq_nonneg (G b z q-G b' z q))
      ((hP.const_mul 2).add (hQ.const_mul 2)) (ae_of_all _ fun z ↦ by
        change (G b z q-G b' z q)^2 ≤ 2*(G b z q)^2+2*(G b' z q)^2
        nlinarith only [sq_nonneg (G b z q+G b' z q)])
    simp only [Pi.add_apply] at h
    exact h.trans_eq (by rw [integral_add (hP.const_mul 2) (hQ.const_mul 2),integral_const_mul,integral_const_mul])
  have mG (b : ↥(oyBoundedConfigurations m L)) : Measurable (fun p : (Fin (r+1) → ℝ) × (Fin (r+1) → ℝ) ↦ G b p.1 p.2) := by
    unfold G oyDiffusivePinnedOccupation
    apply measurable_const.mul
    apply measurable_oyPoissonBridgeStripOccupation_comp _ _ _ _ measurable_snd
    exact Measurable.of_eval (fun j ↦ (measurable_oyDiffusivePoint N).fst.comp
      (((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have me : Measurable e := (((mG b).sub (mG b')).pow_const 2).stronglyMeasurable.integral_prod_left'.measurable
  have he : IntegrableOn e U := ((hFi.const_mul 2).add (hGi.const_mul 2)).mono_nonneg
    me.aestronglyMeasurable (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (ae_of_all _ hUpper)
  refine ⟨he,?_⟩
  have hSub : J ⊆ U := inter_subset_left
  have hFJ := hFi.mono_set hSub
  have hGJ := hGi.mono_set hSub
  have hInt := integral_mono (he.mono_set hSub) ((hFJ.const_mul 2).add (hGJ.const_mul 2)) hUpper
  have hEq := integral_add (hFJ.const_mul 2) (hGJ.const_mul 2)
  exact hInt.trans_eq (by simpa only [integral_const_mul,Pi.add_apply] using hEq)

theorem exists_occupation_increment_cutoff {p : ℕ} (hp : 0 < p)
    {d₀ e : ℝ} (hd₀ : 0 < d₀) (he : 0 < e) (he₁ : e ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d₀ ∧
      (∀ C : ℝ, 0 ≤ C → ((C/δ^p)*e)^2 ≤ (C/d₀^p)^2*e^(1/(8*(p:ℝ)))) ∧
      δ^(1/4:ℝ) = d₀^(1/4:ℝ)*e^(1/(8*(p:ℝ))) := by
  let γ : ℝ := 1/(2*(p:ℝ))
  let δ := d₀*e^γ
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have hγ : 0 < γ := by unfold γ; positivity
  have hδ : 0 < δ := mul_pos hd₀ (rpow_pos_of_pos he _)
  have hβ : 1/(8*(p:ℝ)) ≤ 1 := by
    have hP : (1:ℝ) ≤ (p:ℝ) := Nat.one_le_cast.mpr hp
    rw [div_le_one (by positivity)]
    linarith
  refine ⟨δ,hδ,mul_le_of_le_one_right hd₀.le (rpow_le_one he.le he₁ hγ.le),?_,?_⟩
  · intro C hC
    have hR : (e^γ)^p = √e := by
      rw [← Real.rpow_natCast,← Real.rpow_mul he.le,Real.sqrt_eq_rpow]
      congr 1
      unfold γ
      field_simp [hp'.ne']
    have hSq : ((C/δ^p)*e)^2 = (C/d₀^p)^2*e := by
      unfold δ
      rw [show (d₀*e^γ)^p = d₀^p*(e^γ)^p from mul_pow _ _ _,hR,
        mul_pow,div_pow,mul_pow,Real.sq_sqrt he.le]
      field_simp [he.ne', pow_ne_zero _ hd₀.ne']
    rw [hSq]
    have hE : e ≤ e^(1/(8*(p:ℝ))) := (rpow_one e).symm.le.trans (rpow_le_rpow_of_exponent_ge he he₁ hβ)
    exact mul_le_mul_of_nonneg_left hE (sq_nonneg _)
  · unfold δ
    rw [Real.mul_rpow hd₀.le (rpow_nonneg he.le _),← Real.rpow_mul he.le]
    congr 2
    unfold γ
    field_simp [hp'.ne']
    norm_num

/-- The exponent given by joining the prefix Lipschitz estimate and the
upper-strip estimate at particle rank `m`. -/
@[expose] def oyConsecutiveEndpointMomentExponent (m : ℕ) : ℝ :=
  1/(8*((oyConsecutiveExitExponent m+1:ℕ):ℝ))

theorem oyConsecutiveEndpointMomentExponent_pos (m : ℕ) :
    0 < oyConsecutiveEndpointMomentExponent m := by unfold oyConsecutiveEndpointMomentExponent; positivity

/-- Whole-time spacetime squared increments of consecutive-pinned multipath
occupation coefficients, with any prescribed geometric rate in chaos order. -/
theorem exists_eventually_integral_sq_oyDiffusivePinnedOccupation_sub_le_geometric
    {m : ℕ} (hm : 0 < m) {t R ρ : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {k l L ℓ : ℕ}, L ≤ ℓ →
      |oyConsecutivePinCenter N t k| ≤ R → |oyConsecutivePinCenter N t l| ≤ R →
      |(k:ℝ)-(l:ℝ)|/√(N:ℝ) ≤ 1 → ∀ (a b b' : ↥(oyBoundedConfigurations m L)),
        a.val = oyConsecutiveParticleConfiguration m 0 →
        b.val = oyConsecutiveParticleConfiguration m k → b'.val = oyConsecutiveParticleConfiguration m l →
        ∀ r : ℕ,
          (∫ q in oyJumpSimplex (r+1) 0 t,
            (∫ z,(oyDiffusivePinnedOccupation N t q a b ℓ z-oyDiffusivePinnedOccupation N t q a b' ℓ z)^2)) ≤
            C*ρ^r*(|(k:ℝ)-(l:ℝ)|/√(N:ℝ))^(oyConsecutiveEndpointMomentExponent m) := by
  obtain ⟨C,D,hC,hD,hEarly⟩ := exists_eventually_integral_prefix_sq_oyDiffusivePinnedOccupation_sub_le hm ht hR
  obtain ⟨A,hA,hGap⟩ := geometric_initialGap_bound ht hD hρ
  obtain ⟨B,hB,hLate⟩ := exists_eventually_integral_sq_oyDiffusivePinnedOccupation_upperStrip_le_geometric
    (m := m) (R := R) hm ht (g := ρ⁻¹) (inv_pos.mpr hρ)
  let d₀ := min 1 (t/2)
  let p := oyConsecutiveExitExponent m+1
  have hp : 0 < p := Nat.succ_pos _
  have hd₀ : 0 < d₀ := lt_min zero_lt_one (half_pos ht)
  let L₀ := (C/d₀^p)^2*A+4*B*d₀^(1/4:ℝ)
  have hL₀ : 0 < L₀ := by unfold L₀; positivity
  refine ⟨L₀,hL₀,?_⟩
  filter_upwards [hEarly,hLate,eventually_gt_atTop (0:ℕ)] with N hEarlyN hLateN hN
  intro k l L ℓ hℓ hk hl he₁ a b b' ha hb hb' r
  let e := |(k:ℝ)-(l:ℝ)|/√(N:ℝ)
  let β := oyConsecutiveEndpointMomentExponent m
  have he₀ : 0 ≤ e := by unfold e; positivity
  by_cases heq : e = 0
  · have hkl : k = l := by
      apply Nat.cast_injective (R := ℝ)
      apply sub_eq_zero.mp
      apply abs_eq_zero.mp
      exact (div_eq_zero_iff.mp heq).resolve_right (sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
    have hEq : oyConsecutiveParticleConfiguration m l = oyConsecutiveParticleConfiguration m k := by rw [hkl]
    have hB : b' = b := Subtype.ext (hb'.trans (hEq.trans hb.symm))
    rw [hB]
    simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]
    positivity
  have he : 0 < e := lt_of_le_of_ne he₀ (Ne.symm heq)
  obtain ⟨δ,hδ,hδ₀,hFirst,hLast⟩ := exists_occupation_increment_cutoff hp hd₀ he he₁
  have hδ₁ : δ ≤ 1 := hδ₀.trans (min_le_left _ _)
  have hδt : δ ≤ t/2 := hδ₀.trans (min_le_right _ _)
  let U := oyJumpSimplex (r+1) 0 t
  let S := oyOccupationPrefixTimeSet r t δ
  let J := U ∩ {q | t-δ < q (Fin.last r)}
  let F (b : ↥(oyBoundedConfigurations m L)) (z q : Fin (r+1) → ℝ) := oyDiffusivePinnedOccupation N t q a b ℓ z
  let H (q : Fin (r+1) → ℝ) := ∫ z,(F b z q-F b' z q)^2
  have hab (i : Fin m) : a.val.level i ≤ b.val.level i := by simp [ha,hb,oyConsecutiveParticleConfiguration]
  have hab' (i : Fin m) : a.val.level i ≤ b'.val.level i := by simp [ha,hb',oyConsecutiveParticleConfiguration]
  obtain ⟨hH,hJ⟩ := integral_occupation_sub_sq_on_upperStrip_le (r := r) (δ := δ) hN hℓ ht a b b' hab hab'
  have hEarly' : (∫ q in S,H q) ≤ ((C/d₀^p)^2*A)*ρ^r*e^β := by
    have h := hEarlyN hδ hδ₁ hℓ hk hl a b b' ha hb hb' r
    change (∫ q in S,H q) ≤ ((C/δ^p)*e)^2*D^(r+1)*√t*(∫ q in U,oyInverseSqrtGapProduct 0 t q) at h
    let M := D^(r+1)*√t*(∫ q in U,oyInverseSqrtGapProduct 0 t q)
    have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ ↦
      prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    have hFirst' : ((C/δ^p)*e)^2 ≤ (C/d₀^p)^2*e^β := hFirst C hC.le
    calc
      _ ≤ ((C/δ^p)*e)^2*M := h.trans_eq (by unfold M; ring)
      _ ≤ ((C/d₀^p)^2*e^β)*(A*ρ^r) := mul_le_mul hFirst' (hGap r) hM (by positivity)
      _ = _ := by ring
  have hLate' : (∫ q in J,H q) ≤ (4*B*d₀^(1/4:ℝ))*ρ^r*e^β := by
    have h := hLateN hℓ hk a b ha hb hδ hδt r
    have h' := hLateN hℓ hl a b' ha hb' hδ hδt r
    have heq : B*(ρ⁻¹)⁻¹^r*δ^(1/4:ℝ) = B*ρ^r*(d₀^(1/4:ℝ)*e^β) := by
      rw [inv_inv,hLast]
      rfl
    rw [heq] at h h'
    exact hJ.trans ((add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (2:ℝ)))
      (mul_le_mul_of_nonneg_left h' (by norm_num : 0 ≤ (2:ℝ)))).trans_eq (by ring))
  have hSU : S ⊆ U := inter_subset_left
  have hJU : J ⊆ U := inter_subset_left
  have hDis : Disjoint S J := Set.disjoint_left.mpr fun q hS hJ ↦
    (show q (Fin.last r) ≤ t-δ from hS.2).not_gt (show t-δ < q (Fin.last r) from hJ.2)
  have hJm : MeasurableSet J := (isOpen_oyJumpSimplex _ _ _).measurableSet.inter
    (measurableSet_lt measurable_const (measurable_pi_apply _))
  have hSplit : S ∪ J = U := by
    refine subset_antisymm (union_subset hSU hJU) ?_
    intro q hq
    rcases le_or_gt (q (Fin.last r)) (t-δ) with h | h
    · exact Or.inl ⟨hq,h⟩
    · exact Or.inr ⟨hq,h⟩
  change (∫ q in U,H q) ≤ L₀*ρ^r*e^β
  rw [← hSplit,setIntegral_union hDis hJm (hH.mono_set hSU) (hH.mono_set hJU)]
  exact (add_le_add hEarly' hLate').trans_eq (by unfold L₀; ring)

end HalfSpaceKPZ.Polymer
