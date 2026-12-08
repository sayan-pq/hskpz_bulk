import AggarwalHuang.BridgeQuantileLogBand
import AggarwalHuang.BridgeQuantileCoupling
import AggarwalHuang.NoWallBridgeMarginal
import AggarwalHuang.FreeBridgeEnvelope
import AggarwalHuang.TallRectangleDensityRegularity

/-!
# Quantile bands for the actual free bridge path law

The native bridge marginal has increasing coordinates. Reversing them
recovers the path labels, and positive spatial scaling matches the
finite-profile event used by the boundary-removal couplings.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- A finite classical location at an admissible natural rank is the
corresponding real mid-rank quantile. -/
theorem finiteClassicalLocation_natCast_succ (μ : Measure ℝ) {n j : ℕ} (hj : j < n) :
    finiteClassicalLocation μ n ((j:ℤ)+1)=
      (upperTailQuantile (fun z => μ.real (Ici z))
        (μ.real univ*(2*((j:ℝ)+1)-1)/(2*(n:ℝ))) : EReal) := by
  have h₁ : ¬ (j:ℤ)+1 < 1 := by omega
  have h₂ : ¬ (n:ℤ) < (j:ℤ)+1 := by omega
  simp only [finiteClassicalLocation,if_neg h₁,if_neg h₂,Int.cast_add,Int.cast_natCast,Int.cast_one]

/-- The extended-real endpoint conventions make the finite-profile event
exactly equivalent to real brackets guarded by their rank ranges. -/
theorem finiteBridgeQuantileEvent_iff_real_brackets
    {m : ℕ} (τ : UnitTime) (s : ℝ) (μ : Measure ℝ) (Γ : ℕ → ℝ) (d : ℕ → ℕ)
    (hΓ : ∀ j < m+1,finiteClassicalLocation μ (m+1) ((j:ℤ)+1)=(Γ j:EReal))
    (p : Block m) :
    p ∈ finiteBridgeQuantileEvent m (m+1) τ s (finiteClassicalLocation μ (m+1)) d 0 ↔
      ∀ i : Fin (m+1),
        (d i.val ≤ i.val → s*p i τ ≤ Γ (i.val-d i.val)) ∧
        (i.val+d i.val < m+1 → Γ (i.val+d i.val) ≤ s*p i τ) := by
  have hLower (i : Fin (m+1)) :
      finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1+(d i.val:ℤ)) ≤ ((s*p i τ:ℝ):EReal) ↔
        (i.val+d i.val < m+1 → Γ (i.val+d i.val) ≤ s*p i τ) := by
    by_cases hRank : i.val+d i.val < m+1
    · have hIndex : (i.val:ℤ)+1+(d i.val:ℤ)=((i.val+d i.val:ℕ):ℤ)+1 := by omega
      rw [hIndex,hΓ _ hRank,EReal.coe_le_coe_iff]
      simp only [hRank,true_implies]
    · have h₁ : ¬ (i.val:ℤ)+1+(d i.val:ℤ) < 1 := by omega
      have h₂ : ((m+1:ℕ):ℤ) < (i.val:ℤ)+1+(d i.val:ℤ) := by omega
      simp only [finiteClassicalLocation,if_neg h₁,if_pos h₂,bot_le,hRank,false_implies]
  have hUpper (i : Fin (m+1)) :
      ((s*p i τ:ℝ):EReal) ≤ finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1-(d i.val:ℤ)) ↔
        (d i.val ≤ i.val → s*p i τ ≤ Γ (i.val-d i.val)) := by
    by_cases hRank : d i.val ≤ i.val
    · have hIndex : (i.val:ℤ)+1-(d i.val:ℤ)=((i.val-d i.val:ℕ):ℤ)+1 := by omega
      rw [hIndex,hΓ _ (by omega),EReal.coe_le_coe_iff]
      simp only [hRank,true_implies]
    · have h₁ : (i.val:ℤ)+1-(d i.val:ℤ) < 1 := by omega
      simp only [finiteClassicalLocation,if_pos h₁,le_top,hRank,false_implies]
  change (p ∈ finiteBridgeLowerQuantileEvent _ _ _ _ _ _ _ ∧
    p ∈ finiteBridgeUpperQuantileEvent _ _ _ _ _ _ _) ↔ _
  simp only [finiteBridgeLowerQuantileEvent,finiteBridgeUpperQuantileEvent,
    mem_setOf_eq,EReal.coe_zero,sub_zero,add_zero]
  constructor
  · intro hp i
    exact ⟨(hUpper i).mp (hp.2 i i.isLt),(hLower i).mp (hp.1 i i.isLt)⟩
  · intro hp
    exact ⟨fun i _ => (hLower i).mpr (hp i).2,fun i _ => (hUpper i).mpr (hp i).1⟩

/-- The native simultaneous rank bound transfers to the actual free
bridge path measure at each interior time, with arbitrary positive
spatial scaling and arbitrary strictly decreasing endpoints. -/
theorem exists_freeBridgeRealQuantileLogBand_cutoff {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^D →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ s : ℝ,0 < s → ∀ Γ : ℕ → ℝ,
      (∀ j < m+1,|(heatPairCountCompression (τ:ℝ) (1-(τ:ℝ))
        (x ∘ Fin.rev) (y ∘ Fin.rev) (Γ j/s)).trace-((j:ℝ)+1/2)| ≤
          3*Real.log ((m+1:ℕ):ℝ)^6) →
      let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
      (freeOrderedBridgeMeasure x y).real
        {p | ¬ ∀ i : Fin (m+1),
          (d i.val ≤ i.val → s*p i τ ≤ Γ (i.val-d i.val)) ∧
          (i.val+d i.val < m+1 → Γ (i.val+d i.val) ≤ s*p i τ)} ≤
        Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2) := by
  obtain ⟨K,hK,hBand⟩ := exists_bridgeQuantileLogBand_cutoff hD hC
  refine ⟨K,hK,?_⟩
  intro k hk m hkm hm x y hx hy τ hτ hτ' s hs Γ hMean d
  have hx' : StrictMono (x ∘ Fin.rev) := fun _ _ h => hx (Fin.rev_lt_rev.mpr h)
  have hy' : StrictMono (y ∘ Fin.rev) := fun _ _ h => hy (Fin.rev_lt_rev.mpr h)
  let μ := freeOrderedBridgeMeasure x y
  let ν := dysonBridgeMarginalMeasure (τ:ℝ) (1-(τ:ℝ))
    (blockReversedEndpoint x hx) (blockReversedEndpoint y hy)
  have hMap : μ.map (bridgeIncreasingSnapshot τ)=ν := by
    dsimp only [μ,ν]
    rw [freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hx hy]
    exact freeBrownianBlockLaw_map_increasingSnapshot hx hy hτ hτ'
  have hNative := hBand k hk (m+1) hkm hm hτ (sub_pos.mpr hτ') hx' hy'
    (fun j => Γ j/s) hMean
  let A : Set (Fin (m+1) → ℝ) := {z | ∀ i : Fin (m+1),
    (d i.val ≤ i.val → z i.rev ≤ Γ (i.val-d i.val)/s) ∧
    (i.val+d i.val < m+1 → Γ (i.val+d i.val)/s ≤ z i.rev)}
  have hA : IsClosed A := by
    dsimp only [A]
    simp only [setOf_forall,setOf_and]
    exact isClosed_iInter fun i =>
      (isClosed_iInter fun _ => isClosed_le (continuous_apply i.rev) continuous_const).inter
        (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply i.rev))
  change ν.real Aᶜ ≤ _ at hNative
  rw [← hMap,map_measureReal_apply (continuous_bridgeIncreasingSnapshot τ).measurable
    hA.measurableSet.compl] at hNative
  simpa only [A,preimage_setOf_eq,preimage_compl,compl_setOf,bridgeIncreasingSnapshot,Fin.rev_rev,
    le_div_iff₀ hs,div_le_iff₀ hs,mul_comm] using hNative

/-- A deterministic finite profile with the actual count-mean comparison
gives the finite-profile event used by the two boundary couplings. -/
theorem exists_freeBridgeQuantileLogBand_cutoff {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^D →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ s : ℝ,0 < s → ∀ μ : Measure ℝ,
      let Γ (j : ℕ) := upperTailQuantile (fun z => μ.real (Ici z))
        (μ.real univ*(2*((j:ℝ)+1)-1)/(2*((m+1:ℕ):ℝ)))
      (∀ j < m+1,|(heatPairCountCompression (τ:ℝ) (1-(τ:ℝ))
        (x ∘ Fin.rev) (y ∘ Fin.rev) (Γ j/s)).trace-((j:ℝ)+1/2)| ≤
          3*Real.log ((m+1:ℕ):ℝ)^6) →
      let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
      freeOrderedBridgeMeasure x y
        (finiteBridgeQuantileEvent m (m+1) τ s (finiteClassicalLocation μ (m+1)) d 0)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2)) := by
  obtain ⟨K,hK,hBand⟩ := exists_freeBridgeRealQuantileLogBand_cutoff hD hC
  refine ⟨K,hK,?_⟩
  intro k hk m hkm hm x y hx hy τ hτ hτ' s hs μ Γ hMean d
  have h := hBand k hk m hkm hm hx hy τ hτ hτ' s hs Γ hMean
  have hΓ (j : ℕ) (hj : j < m+1) :
      finiteClassicalLocation μ (m+1) ((j:ℤ)+1)=(Γ j:EReal) :=
    finiteClassicalLocation_natCast_succ μ hj
  have hSet : (finiteBridgeQuantileEvent m (m+1) τ s (finiteClassicalLocation μ (m+1)) d 0)ᶜ=
      {p | ¬ ∀ i : Fin (m+1),
        (d i.val ≤ i.val → s*p i τ ≤ Γ (i.val-d i.val)) ∧
        (i.val+d i.val < m+1 → Γ (i.val+d i.val) ≤ s*p i τ)} := by
    ext p
    exact not_congr (finiteBridgeQuantileEvent_iff_real_brackets τ s μ Γ d hΓ p)
  haveI : IsProbabilityMeasure (freeOrderedBridgeMeasure x y) :=
    freeOrderedBridgeMeasure_isProbability hx hy
  rw [hSet]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top (freeOrderedBridgeMeasure x y) _)] at h'
  exact h'

end
end AggarwalHuang
