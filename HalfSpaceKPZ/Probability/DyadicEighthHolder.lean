module

public import HalfSpaceKPZ.Probability.DyadicHolderChaining
public import HalfSpaceKPZ.Probability.LpIncrementTails

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Hölder bounds for continuous processes with eighth-moment increments -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

@[expose] def dyadicEighthRatio : ℝ := 25/32

@[expose] def dyadicEighthTailRatio : ℝ := 2*(1/2:ℝ)^4/dyadicEighthRatio^8

theorem dyadicEighthRatio_pos : 0 < dyadicEighthRatio := by norm_num [dyadicEighthRatio]

theorem dyadicEighthRatio_lt_one : dyadicEighthRatio < 1 := by norm_num [dyadicEighthRatio]

theorem dyadicEighthRatio_le_rpow : dyadicEighthRatio ≤ (1/2:ℝ)^(17/48:ℝ) := by
  apply (pow_le_pow_iff_left₀ dyadicEighthRatio_pos.le
    (Real.rpow_nonneg (by norm_num) _) (by decide : (48:ℕ) ≠ 0)).mp
  have he : ((1/2:ℝ)^(17/48:ℝ))^48 = (1/2:ℝ)^17 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [show (17:ℝ) = (17:ℕ) by norm_num,Real.rpow_natCast]
  rw [he]
  norm_num [dyadicEighthRatio]

@[expose] def dyadicEighthBadEdges {Ω : Type*} (X : ℝ → Ω → ℝ) (A : ℝ) (n : ℕ) : Set Ω :=
  ⋃ k : Fin (2^n), {ω | A*dyadicEighthRatio^n <
    dist (X (dyadicGridPoint n ((k:ℕ)+1 : ℤ)) ω) (X (dyadicGridPoint n (k:ℕ)) ω)}

theorem measure_dyadicEighthBadEdges {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} {C : ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      Integrable (fun ω ↦ (X s ω-X t ω)^8) P ∧
      (∫ ω, (X s ω-X t ω)^8 ∂P) ≤ C*dist s t^4) {A : ℝ} (hA : 0 < A) (n : ℕ) :
    P (dyadicEighthBadEdges X A n) ≤ ENNReal.ofReal ((C/A^8)*dyadicEighthTailRatio^n) := by
  let E (k : Fin (2^n)) := {ω | A*dyadicEighthRatio^n <
    dist (X (dyadicGridPoint n ((k:ℕ)+1 : ℤ)) ω) (X (dyadicGridPoint n (k:ℕ)) ω)}
  let M := C*((1/2:ℝ)^n)^4/(A*dyadicEighthRatio^n)^8
  have hE (k : Fin (2^n)) : P (E k) ≤ ENNReal.ofReal M := by
    let s := dyadicGridPoint n ((k:ℕ)+1 : ℤ)
    let t := dyadicGridPoint n (k:ℕ)
    have hk : ((k:ℕ):ℤ) < ((2^n:ℕ):ℤ) := by exact_mod_cast k.isLt
    have hk₀ : 0 ≤ (((k:ℕ):ℤ)) := by positivity
    obtain ⟨hI,hB⟩ := h s (dyadicGridPoint_mem_unitInterval n (by omega) (by omega))
      t (dyadicGridPoint_mem_unitInterval n hk₀ hk.le)
    have hMarkov := measure_lt_dist_le_of_integrable_evenPow (μ := P) 4 hI
      (mul_pos hA (pow_pos dyadicEighthRatio_pos n))
    change P (E k) ≤ ENNReal.ofReal M
    refine hMarkov.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show dist s t = (1/2:ℝ)^n from dist_dyadicGridPoint_succ n (k:ℕ)] at hB
    exact div_le_div_of_nonneg_right hB (pow_nonneg (mul_nonneg hA.le
      (pow_nonneg dyadicEighthRatio_pos.le _)) _)
  calc
    _ ≤ ∑' k, P (E k) := measure_iUnion_le E
    _ ≤ ∑' _ : Fin (2^n), ENNReal.ofReal M := tsum_le_tsum hE
    _ = _ := by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      unfold M dyadicEighthTailRatio
      have hSwap (b : ℝ) (m : ℕ) : (b^m)^n = (b^n)^m := by
        rw [← pow_mul,Nat.mul_comm m n,pow_mul]
      rw [div_pow (2*(1/2:ℝ)^4) (dyadicEighthRatio^8),mul_pow (2:ℝ) ((1/2:ℝ)^4),
        mul_pow A (dyadicEighthRatio^n),
        hSwap (1/2) 4,hSwap dyadicEighthRatio 8]
      ring

private theorem ae_dyadicEighthEdges {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      Integrable (fun ω ↦ (X s ω-X t ω)^8) P ∧
      (∫ ω, (X s ω-X t ω)^8 ∂P) ≤ C*dist s t^4) :
    ∀ᵐ ω ∂P, ∃ A ≥ (0:ℝ), ∀ (n : ℕ) (k : ℤ), 0 ≤ k → k < ((2^n:ℕ):ℤ) →
      dist (X (dyadicGridPoint n (k+1)) ω) (X (dyadicGridPoint n k) ω) ≤ A*dyadicEighthRatio^n := by
  have hR₀ : 0 ≤ dyadicEighthTailRatio := by norm_num [dyadicEighthTailRatio,dyadicEighthRatio]
  have hR₁ : dyadicEighthTailRatio < 1 := by norm_num [dyadicEighthTailRatio,dyadicEighthRatio]
  have hAe : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ dyadicEighthBadEdges X 1 n := by
    apply ae_eventually_notMem
    have hBad (n : ℕ) := measure_dyadicEighthBadEdges h (by norm_num : (0:ℝ) < 1) n
    simp only [one_pow,div_one] at hBad
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hBad)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hC (pow_nonneg hR₀ n))
      ((summable_geometric_of_lt_one hR₀ hR₁).mul_left C)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hAe] with ω hω
  obtain ⟨N,hN⟩ := eventually_atTop.mp hω
  let D (n : ℕ) (k : Fin (2^n)) :=
    dist (X (dyadicGridPoint n ((k:ℕ)+1 : ℤ)) ω) (X (dyadicGridPoint n (k:ℕ)) ω) /
      dyadicEighthRatio^n
  have hD (n : ℕ) (k : Fin (2^n)) : 0 ≤ D n k :=
    div_nonneg dist_nonneg (pow_nonneg dyadicEighthRatio_pos.le _)
  let A := 1+∑ n ∈ Finset.range N, ∑ k : Fin (2^n), D n k
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ hD _ _)
  refine ⟨A,zero_le_one.trans hA,fun n k hk₀ hk₁ ↦ ?_⟩
  have hk : ((k.toNat:ℕ):ℤ) = k := Int.toNat_of_nonneg hk₀
  have hk' : k.toNat < 2^n := by exact_mod_cast (hk ▸ hk₁)
  let i : Fin (2^n) := ⟨k.toNat,hk'⟩
  by_cases hn : N ≤ n
  · have hSmall : dist (X (dyadicGridPoint n (k+1)) ω) (X (dyadicGridPoint n k) ω) ≤ dyadicEighthRatio^n := by
      apply le_of_not_gt
      intro hBad
      apply hN n hn
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      change 1*dyadicEighthRatio^n < dist (X (dyadicGridPoint n (((k.toNat:ℕ):ℤ)+1)) ω)
        (X (dyadicGridPoint n (((k.toNat:ℕ):ℤ))) ω)
      rwa [one_mul,hk]
    exact hSmall.trans (le_mul_of_one_le_left (pow_nonneg dyadicEighthRatio_pos.le _) hA)
  · have hSum : D n i ≤ A := by
      have h₁ := Finset.single_le_sum (f := D n) (fun k _ ↦ hD n k) (Finset.mem_univ i)
      have h₂ := Finset.single_le_sum (f := fun j ↦ ∑ l : Fin (2^j), D j l)
        (fun j _ ↦ Finset.sum_nonneg fun l _ ↦ hD j l) (Finset.mem_range.mpr (lt_of_not_ge hn))
      exact h₁.trans (h₂.trans (le_add_of_nonneg_left zero_le_one))
    apply (div_le_iff₀ (pow_pos dyadicEighthRatio_pos n)).mp
    change dist (X (dyadicGridPoint n (((k.toNat:ℕ):ℤ)+1)) ω)
      (X (dyadicGridPoint n (((k.toNat:ℕ):ℤ))) ω) / dyadicEighthRatio^n ≤ A at hSum
    rwa [hk] at hSum

/-- Continuous paths with an eighth increment moment of order four in
time are almost surely Hölder with exponent `17/48` on any unit interval. -/
theorem ae_holderOn_unitInterval_of_eighthMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hCont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (a : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc a (a+1), ∀ t ∈ Icc a (a+1),
      Integrable (fun ω ↦ (X s ω-X t ω)^8) P ∧
      (∫ ω, (X s ω-X t ω)^8 ∂P) ≤ C*dist s t^4) :
    ∀ᵐ ω ∂P, ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc a (a+1), ∀ t ∈ Icc a (a+1),
      |X s ω-X t ω| ≤ K*|s-t|^(17/48:ℝ) := by
  let Y (s : ℝ) (ω : Ω) := X (a+s) ω
  have hY : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      Integrable (fun ω ↦ (Y s ω-Y t ω)^8) P ∧
      (∫ ω, (Y s ω-Y t ω)^8 ∂P) ≤ C*dist s t^4 := by
    intro s hs t ht
    have he : dist (a+s) (a+t) = dist s t := by
      simp only [Real.dist_eq,add_sub_add_left_eq_sub]
    simpa only [Y,he] using h (a+s) ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
      (a+t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  filter_upwards [ae_dyadicEighthEdges hC hY,hCont] with ω hEdge hω
  obtain ⟨A,hA,hBound⟩ := hEdge
  have hYC : Continuous (fun t ↦ Y t ω) := hω.comp (continuous_const.add continuous_id)
  obtain ⟨K,hK,hHolder⟩ := dyadic_holder_of_continuous (fun t ↦ Y t ω) hYC hA
    (by norm_num : (0:ℝ) < 17/48) dyadicEighthRatio_pos dyadicEighthRatio_lt_one
    dyadicEighthRatio_le_rpow hBound
  refine ⟨K,hK,fun s hs t ht ↦ ?_⟩
  have hS : s-a ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hT : t-a ∈ Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have h' := hHolder (s-a) hS (t-a) hT
  simpa only [Y,Real.dist_eq,show a+(s-a)=s by ring,show a+(t-a)=t by ring,
    show s-a-(t-a)=s-t by ring] using h'

end HalfSpaceKPZ
