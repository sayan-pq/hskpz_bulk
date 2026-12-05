module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryClockReadout
public import HalfSpaceKPZ.Polymer.OConnellYorHistoryOverlap
import HalfSpaceKPZ.Polymer.OConnellYorOccupationGeometry

/-! # Shared configuration time is the white-noise replica overlap -/

noncomputable section

public section

open Finset MeasureTheory Set Real
open scoped Classical ENNReal InnerProductSpace

namespace HalfSpaceKPZ.Polymer

variable {m : ℕ} {a b : OYParticleConfiguration m}

/-- For two legal clock arrays, the integral of the number of common
occupied sites is the exact sum of common-strip holding times. -/
theorem integral_oyHistoryClockSharedOccupation_eq_overlap (L : ℕ) (hL : ∀ i, b.level i ≤ L)
    {s t : ℝ} (hst : s < t) (x y : OYHistoryClock a b)
    (hx : x.2 ∈ oyJumpSimplex x.1.length s t) (hy : y.2 ∈ oyJumpSimplex y.1.length s t) :
    (∫ v in Ioo s t, oyHistoryClockSharedOccupation ((x,y),v)) =
      oyHistoryOverlap (oyJumpHistoryStrips a b L x.1) (oyJumpHistoryStrips a b L y.1)
        (oyPathTimes s t x.2) (oyPathTimes s t y.2) := by
  obtain ⟨p,u⟩ := x
  obtain ⟨q,w⟩ := y
  let P := Fin (p.length+1) × Fin m
  let Q := Fin (q.length+1) × Fin m
  let τ := oyPathTimes s t u
  let σ := oyPathTimes s t w
  let ℓ := oyJumpHistoryStrips a b L p
  let k := oyJumpHistoryStrips a b L q
  let J (i : P) := Ioo (τ i.1.castSucc) (τ i.1.succ)
  let K (j : Q) := Ioo (σ j.1.castSucc) (σ j.1.succ)
  let S (i : P) (j : Q) := if ℓ i.1 i.2 = k j.1 j.2 then J i ∩ K j else ∅
  let f (i : P) (j : Q) := (S i j).indicator (fun _ ↦ (1:ℝ))
  let ν : Measure ℝ := volume.restrict (Ioo s t)
  have hτ := oyPathTimes_mem_lineEnsembleJumpTimes hst hx
  have hσ := oyPathTimes_mem_lineEnsembleJumpTimes hst hy
  have hJ (i : P) : J i ⊆ Ioo s t := fun v hv ↦ ⟨
    (hτ.2.1 ▸ hτ.1 (Fin.zero_le i.1.castSucc)).trans_lt hv.1,
    hv.2.trans_le (hτ.2.2 ▸ hτ.1 (Fin.le_last i.1.succ))⟩
  have hS (i : P) (j : Q) : MeasurableSet (S i j) := by
    unfold S
    split
    · exact measurableSet_Ioo.inter measurableSet_Ioo
    · exact MeasurableSet.empty
  have hSub (i : P) (j : Q) : S i j ⊆ Ioo s t := by
    unfold S
    split
    · exact Set.inter_subset_left.trans (hJ i)
    · exact Set.empty_subset _
  have : IsFiniteMeasure ν := by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hf (i : P) (j : Q) : Integrable (f i j) ν := (integrable_const _).indicator (hS i j)
  have hRead : ∀ᵐ v ∂ν,
      oyHistoryClockSharedOccupation (((⟨p,u⟩ : OYHistoryClock a b),⟨q,w⟩),v) = ∑ i : P, ∑ j : Q,f i j v := by
    have hNoP : ∀ᵐ v ∂ν, ∀ i, τ i ≠ v := ae_all_iff.mpr fun i ↦
      (ν.ae_ne (τ i)).mono fun _ hv ↦ hv.symm
    have hNoQ : ∀ᵐ v ∂ν, ∀ j, σ j ≠ v := ae_all_iff.mpr fun j ↦
      (ν.ae_ne (σ j)).mono fun _ hv ↦ hv.symm
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo,hNoP,hNoQ] with v hv hp hq
    obtain ⟨i,hi⟩ := exists_oyHoldingInterval hv hp
    obtain ⟨j,hj⟩ := exists_oyHoldingInterval hv hq
    have hIp (l : Fin (p.length+1)) : v ∈ Ioo (τ l.castSucc) (τ l.succ) → l = i :=
      fun hl ↦ Fin.ext ((oyLeftJumpCount_of_line hst hx hl).1.symm.trans (oyLeftJumpCount_of_line hst hx hi).1)
    have hIq (l : Fin (q.length+1)) : v ∈ Ioo (σ l.castSucc) (σ l.succ) → l = j :=
      fun hl ↦ Fin.ext ((oyLeftJumpCount_of_line hst hy hl).1.symm.trans (oyLeftJumpCount_of_line hst hy hj).1)
    have hC₁ : p.configurationAt u v = p.states i :=
      congrArg p.states (Fin.ext (oyLeftJumpCount_of_line hst hx hi).1)
    have hC₂ : q.configurationAt w v = q.states j :=
      congrArg q.states (Fin.ext (oyLeftJumpCount_of_line hst hy hj).1)
    change oyParticleCollisionMultiplicity (p.configurationAt u v) (q.configurationAt w v) = _
    rw [hC₁,hC₂,oyParticleCollisionMultiplicity]
    change _ = ∑ i : Fin (p.length+1) × Fin m, ∑ j : Fin (q.length+1) × Fin m, f i j v
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · apply sum_congr rfl
      intro h _
      rw [Finset.sum_eq_single j]
      · apply sum_congr rfl
        intro l _
        have he : ℓ i h = k j l ↔ (p.states i).level h = (q.states j).level l := by
          have h₁ := (p.states_level_le i h).trans (hL h)
          have h₂ := (q.states_level_le j l).trans (hL l)
          change L-(p.states i).level h = L-(q.states j).level l ↔ _
          omega
        by_cases hh : ℓ i h = k j l
        · rw [ite_eq_left (he.mp hh)]
          exact (indicator_of_mem (show v ∈ S (i,h) (j,l) by simp only [S,ite_eq_left hh]; exact ⟨hi,hj⟩)
            (fun _ ↦ (1:ℝ))).symm
        · rw [ite_eq_right (he.not.mp hh)]
          exact (indicator_of_notMem (show v ∉ S (i,h) (j,l) by simp [S,hh]) (fun _ ↦ (1:ℝ))).symm
      · intro l _ hl
        apply sum_eq_zero
        intro h' _
        apply indicator_of_notMem
        intro hh
        by_cases hEq : ℓ i h = k l h'
        · exact hl (hIq l (show v ∈ J (i,h) ∩ K (l,h') by simpa only [S,ite_eq_left hEq] using hh).2)
        · simp only [S,ite_eq_right hEq,Set.mem_empty_iff_false] at hh
      · simp
    · intro l _ hl
      apply sum_eq_zero
      intro i' _
      apply sum_eq_zero
      intro j' _
      apply sum_eq_zero
      intro h' _
      apply indicator_of_notMem
      intro hh
      by_cases hEq : ℓ l i' = k j' h'
      · exact hl (hIp l (show v ∈ J (l,i') ∩ K (j',h') by simpa only [S,ite_eq_left hEq] using hh).1)
      · simp only [S,ite_eq_right hEq,Set.mem_empty_iff_false] at hh
    · simp
  rw [integral_congr_ae hRead,integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf i j)]
  change (∑ i : P, ∫ v, ∑ j : Q,f i j v ∂ν) = oyHistoryOverlap ℓ k τ σ
  unfold oyHistoryOverlap
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ ↦ hf i j)]
  apply sum_congr rfl
  intro j _
  rw [show (∫ v, f i j v ∂ν) = (volume : Measure ℝ).real (S i j) by
    rw [integral_indicator (hS i j),integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
    rw [measureReal_restrict_apply (hS i j),inter_eq_left.mpr (hSub i j)]]
  by_cases h : ℓ i.1 i.2 = k j.1 j.2
  · simp only [S,ite_eq_left h,J,K,Set.Ioo_inter_Ioo,measureReal_def,Real.volume_Ioo,
      ENNReal.toReal_ofReal',max_comm]
  · simp [S,h]

end HalfSpaceKPZ.Polymer
