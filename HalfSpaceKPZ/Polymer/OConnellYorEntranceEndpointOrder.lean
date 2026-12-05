module

public import HalfSpaceKPZ.Polymer.OConnellYorEntranceBounds

/-! # Stochastic order of the quenched entrance clock under endpoint moves -/

noncomputable section
public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- Moving both endpoints forward stochastically increases the entrance
clock on any fixed rank. This holds for each fixed environment at any
finite temperature and arbitrary finite width. -/
theorem oyLineEntranceMass_Iic_le_of_endpoints {s s' t t' : ℝ}
    (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) (hst : s < t) (hst' : s' < t')
    (hs : s ≤ s') (ht : t ≤ t') (r : ℝ) :
    oyLineEntranceMass β f base k l s' t' (Iic r) ≤ oyLineEntranceMass β f base k l s t (Iic r) := by
  let A (s u : ℝ) := oyPartition β f (base+k+1) l s u
  let B (u t : ℝ) := oyPartition β f base k u t
  let L (s t u : ℝ) := A s u * B u t
  let W (s t : ℝ) := (Ioo s t).indicator (L s t)
  have hC (s t : ℝ) : Continuous (L s t) :=
    ((continuous_oyPartition (base+k+1) l).comp (f := fun u : ℝ ↦ (β,f,(s,u))) (by fun_prop)).mul
      ((continuous_oyPartition base k).comp (f := fun u : ℝ ↦ (β,f,(u,t))) (by fun_prop))
  have hI (s t : ℝ) : Integrable (W s t) :=
    (((hC s t).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).integrable_indicator
      measurableSet_Ioo
  have hW (s t u : ℝ) : 0 ≤ W s t u := indicator_nonneg (fun _ _ ↦
    mul_nonneg (oyPartition_nonneg ..) (oyPartition_nonneg ..)) _
  have hTP (u v : ℝ) (huv : u ≤ v) : W s' t' u * W s t v ≤ W s t u * W s' t' v := by
    by_cases h₂ : u ∈ Ioo s' t'
    · by_cases h₁ : v ∈ Ioo s t
      · have hu : u ∈ Ioo s t := ⟨hs.trans_lt h₂.1,huv.trans_lt h₁.2⟩
        have hv : v ∈ Ioo s' t' := ⟨h₂.1.trans_le huv,h₁.2.trans_le ht⟩
        have hA : A s' u*A s v ≤ A s u*A s' v := by
          rw [mul_comm (A s' u)]
          exact oyPartition_endpoint_det_nonneg β f (base+k+1) l hs h₂.1.le huv
        have hB : B u t'*B v t ≤ B u t*B v t' :=
          oyPartition_endpoint_det_nonneg β f base k huv h₁.2.le ht
        dsimp only [W]
        rw [indicator_of_mem h₂,indicator_of_mem h₁,indicator_of_mem hu,indicator_of_mem hv]
        simp only [L,mul_mul_mul_comm (A _ _) (B _ _) (A _ _) (B _ _)]
        exact mul_le_mul hA hB (mul_nonneg (oyPartition_nonneg ..) (oyPartition_nonneg ..))
          (mul_nonneg (oyPartition_nonneg ..) (oyPartition_nonneg ..))
      · have hz : W s t v = 0 := indicator_of_notMem h₁ _
        rw [hz,mul_zero]
        exact mul_nonneg (hW ..) (hW ..)
    · have hz : W s' t' u = 0 := indicator_of_notMem h₂ _
      rw [hz,zero_mul]
      exact mul_nonneg (hW ..) (hW ..)
  let E (s t : ℝ) := ∫ u in Iic r,W s t u
  let T (s t : ℝ) := ∫ u in Ioi r,W s t u
  have hPair : E s' t'*T s t ≤ E s t*T s' t' := by
    unfold E
    rw [←integral_mul_const,←integral_mul_const]
    apply setIntegral_mono_on ((hI _ _).integrableOn.mul_const _) ((hI _ _).integrableOn.mul_const _) measurableSet_Iic
    intro u hu
    unfold T
    rw [←integral_const_mul,←integral_const_mul]
    exact setIntegral_mono_on ((hI _ _).integrableOn.const_mul _) ((hI _ _).integrableOn.const_mul _) measurableSet_Ioi
      (fun v hv ↦ hTP u v (hu.trans hv.le))
  let Z (s t : ℝ) := oyPartition β f base (k+1+l) s t
  have hE (s t : ℝ) : E s t/Z s t = oyLineEntranceMass β f base k l s t (Iic r) := by
    unfold E W oyLineEntranceMass Z L
    rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
  have hT (s t : ℝ) : T s t/Z s t = oyLineEntranceMass β f base k l s t (Ioi r) := by
    unfold T W oyLineEntranceMass Z L
    rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
  have hZ : 0 ≤ Z s t*Z s' t' := mul_nonneg (oyPartition_pos β f base _ hst).le (oyPartition_pos β f base _ hst').le
  have hNorm : (E s' t'/Z s' t')*(T s t/Z s t) ≤ (E s t/Z s t)*(T s' t'/Z s' t') := by
    rw [div_mul_div_comm,div_mul_div_comm,mul_comm (Z s' t')]
    exact div_le_div_of_nonneg_right hPair hZ
  rw [hE,hE,hT,hT] at hNorm
  have hFull := oyLineEntranceMass_add_compl β f base k l hst (Iic r) measurableSet_Iic
  have hFull' := oyLineEntranceMass_add_compl β f base k l hst' (Iic r) measurableSet_Iic
  rw [compl_Iic] at hFull hFull'
  rw [show oyLineEntranceMass β f base k l s t (Ioi r) = 1-oyLineEntranceMass β f base k l s t (Iic r) by
    linarith only [hFull],
    show oyLineEntranceMass β f base k l s' t' (Ioi r) = 1-oyLineEntranceMass β f base k l s' t' (Iic r) by
    linarith only [hFull']] at hNorm
  nlinarith only [hNorm]

/-- The complementary late entrance probability increases as either
physical endpoint moves forward. -/
theorem oyLineEntranceMass_Ioi_le_of_endpoints {s s' t t' : ℝ}
    (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) (hst : s < t) (hst' : s' < t')
    (hs : s ≤ s') (ht : t ≤ t') (r : ℝ) :
    oyLineEntranceMass β f base k l s t (Ioi r) ≤ oyLineEntranceMass β f base k l s' t' (Ioi r) := by
  have h := oyLineEntranceMass_Iic_le_of_endpoints β f base k l hst hst' hs ht r
  have h₁ := oyLineEntranceMass_add_compl β f base k l hst (Iic r) measurableSet_Iic
  have h₂ := oyLineEntranceMass_add_compl β f base k l hst' (Iic r) measurableSet_Iic
  rw [compl_Iic] at h₁ h₂
  linarith only [h,h₁,h₂]

/-- The exit clock has zero mass at the cut endpoint by the Lebesgue
density of the exact line-cut decomposition. -/
theorem oyLineEntranceMass_Ici_eq_Ioi (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    (s t r : ℝ) : oyLineEntranceMass β f base k l s t (Ici r) =
      oyLineEntranceMass β f base k l s t (Ioi r) := by
  have h : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ r := by
    rw [ae_iff]
    simpa only [not_ne_iff,show {u : ℝ | u = r} = {r} from rfl] using
      (measure_singleton r : (volume : Measure ℝ) {r} = 0)
  have hSet : Ioo s t ∩ Ici r =ᵐ[(volume : Measure ℝ)] Ioo s t ∩ Ioi r := by
    filter_upwards [h] with u hu
    simp only [mem_inter_iff,mem_Ici,mem_Ioi]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ h.lt_of_ne hu.symm,le_of_lt⟩
  unfold oyLineEntranceMass
  rw [Measure.restrict_congr_set hSet]

/-- The lower bound for the favorable late half-ray propagates forward
from the earliest endpoints on any chosen ordered family. -/
theorem oyLineEntranceMass_Ici_le_of_endpoints {s s' t t' : ℝ}
    (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) (hst : s < t) (hst' : s' < t')
    (hs : s ≤ s') (ht : t ≤ t') (r : ℝ) :
    oyLineEntranceMass β f base k l s t (Ici r) ≤ oyLineEntranceMass β f base k l s' t' (Ici r) := by
  rw [oyLineEntranceMass_Ici_eq_Ioi,oyLineEntranceMass_Ici_eq_Ioi]
  exact oyLineEntranceMass_Ioi_le_of_endpoints β f base k l hst hst' hs ht r

end HalfSpaceKPZ.Polymer
