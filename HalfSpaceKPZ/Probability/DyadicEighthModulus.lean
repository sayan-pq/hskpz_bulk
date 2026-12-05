module

public import HalfSpaceKPZ.Probability.DyadicEighthHolder

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Uniform probabilistic moduli for continuous paths -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- Uniform eighth-moment bounds on the continuous paths give a common
probability bound on their modulus of continuity on the unit interval. -/
theorem uniform_modulus_unitInterval_of_eighthMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (X : ℕ → ℝ → Ω → ℝ)
    (hCont : ∀ n, ∀ᵐ ω ∂P n, Continuous (fun t ↦ X n t ω))
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      Integrable (fun ω ↦ (X n s ω-X n t ω)^8) (P n) ∧
      (∫ ω, (X n s ω-X n t ω)^8 ∂P n) ≤ C*dist s t^4)
    (η : ℝ) (hη : 0 < η) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n,
      P n {ω | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
        dist s t < δ ∧ η < |X n s ω-X n t ω|} ≤ ε := by
  have hR₀ : 0 ≤ dyadicEighthTailRatio := by norm_num [dyadicEighthTailRatio,dyadicEighthRatio]
  have hR₁ : dyadicEighthTailRatio < 1 := by norm_num [dyadicEighthTailRatio,dyadicEighthRatio]
  obtain ⟨A,hA,hAε⟩ : ∃ A : ℝ, 0 < A ∧
      ENNReal.ofReal ((C/A^8)/(1-dyadicEighthTailRatio)) ≤ ε := by
    have hT : Tendsto (fun A : ℝ ↦ ENNReal.ofReal ((C/A^8)/(1-dyadicEighthTailRatio))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Pi.div_apply, zero_div, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((tendsto_pow_atTop (by decide : 8 ≠ 0)).const_div_atTop C).div_const (1-dyadicEighthTailRatio))
    obtain ⟨A,hB,hA⟩ := ((hT.eventually_lt_const hε).and (eventually_gt_atTop (0:ℝ))).exists
    exact ⟨A,hA,hB.le⟩
  let α : ℝ := 17/48
  have hα : 0 < α := by norm_num [α]
  let K := (A+2*(A*dyadicEighthRatio)/(1-dyadicEighthRatio))*(2:ℝ)^α
  have hK : 0 ≤ K := by
    have h₀ := dyadicEighthRatio_pos
    have h₁ := sub_pos.mpr dyadicEighthRatio_lt_one
    unfold K
    positivity
  have hTK : Tendsto (fun δ : ℝ ↦ K*δ^α) (𝓝[>] 0) (𝓝 0) := by
    have hT := ((Real.continuous_rpow_const hα.le).continuousAt (x := (0:ℝ))).tendsto.const_mul K
    have hT' := hT.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    simpa only [Real.zero_rpow hα.ne',mul_zero] using hT'
  have hPos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδK⟩ := (hPos.and (hTK.eventually_lt_const hη)).exists
  refine ⟨δ,hδ,fun n ↦ ?_⟩
  have hBad : P n {ω | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      dist s t < δ ∧ η < |X n s ω-X n t ω|} ≤ P n (⋃ j, dyadicEighthBadEdges (X n) A j) := by
    apply measure_mono_ae
    filter_upwards [hCont n] with ω hω hBad
    obtain ⟨s,hs,t,ht,hDist,hδbad⟩ := hBad
    by_contra hGood
    have hEdge (j : ℕ) (k : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k < ((2^j:ℕ):ℤ)) :
        dist (X n (dyadicGridPoint j (k+1)) ω) (X n (dyadicGridPoint j k) ω) ≤
          A*dyadicEighthRatio^j := by
      have hk : ((k.toNat:ℕ):ℤ) = k := Int.toNat_of_nonneg hk₀
      have hk' : k.toNat < 2^j := by exact_mod_cast (hk ▸ hk₁)
      apply le_of_not_gt
      intro hE
      apply hGood
      refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨k.toNat,hk'⟩,?_⟩⟩
      change A*dyadicEighthRatio^j < dist (X n (dyadicGridPoint j (((k.toNat:ℕ):ℤ)+1)) ω)
        (X n (dyadicGridPoint j (((k.toNat:ℕ):ℤ))) ω)
      rwa [hk]
    have hBound := dyadic_holder_bound_of_continuous (fun t ↦ X n t ω) hω hA.le hα
      dyadicEighthRatio_pos dyadicEighthRatio_lt_one dyadicEighthRatio_le_rpow hEdge s hs t ht
    have hBound' : |X n s ω-X n t ω| ≤ K*dist s t^α := hBound
    exact (not_lt_of_ge (hBound'.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hDist.le hα.le) hK).trans hδK.le))) hδbad
  have hSum := (measure_iUnion_le (μ := P n) (dyadicEighthBadEdges (X n) A)).trans
    (tsum_le_tsum (measure_dyadicEighthBadEdges (h n) hA))
  refine hBad.trans (hSum.trans ?_)
  have hCoef : 0 ≤ C/A^8 := div_nonneg hC (pow_nonneg hA.le _)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg hCoef (pow_nonneg hR₀ j))
    ((summable_geometric_of_lt_one hR₀ hR₁).mul_left _),tsum_mul_left,
    tsum_geometric_of_lt_one hR₀ hR₁,← div_eq_mul_inv]
  exact hAε

end HalfSpaceKPZ
