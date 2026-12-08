import AggarwalHuang.FreeBridgeCoarseLowerNormalization

/-!
# The actual coarse-position event with the paper's literal constants

For `B ≥ 5`, the lower coefficient `B + 5` is at most `2 B`.
Consequently both checked coarse bridge estimates use the original
parameter `B` and exactly `M = B + 9 B³ π² / 64 + 1`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem freeBridgePaperCoarsePositionConstant_ge {B : ℝ} (hB : 5 ≤ B) :
    1+2*B ≤ freeBridgeNormalizedCoarseUpperConstant B := by
  have hBP : 0 < B := by linarith only [hB]
  have hBSq : 1 ≤ B^2 := by nlinarith only [hB]
  have hBCube : B ≤ B^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hBSq hBP.le]
  have hPiSq : 9 ≤ Real.pi^2 := by nlinarith only [Real.pi_gt_three]
  have hProduct := mul_le_mul_of_nonneg_left hPiSq (by positivity : 0 ≤ 9*B^3)
  unfold freeBridgeNormalizedCoarseUpperConstant
  nlinarith only [hProduct,hBCube,hBP]

theorem normalized_coarse_two_bands_subset_paper_position {B : ℝ} (hB : 5 ≤ B) (k m : ℕ) :
    freeBridgeNormalizedCoarseLowerBand B k m ∩ freeBridgeNormalizedCoarseUpperBand B k (m+1) ⊆
      freeBridgeNormalizedCoarsePositionBand B (freeBridgeNormalizedCoarseUpperConstant B) k m := by
  intro Z hZ i t
  let R := (((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _)) _
  have hM := freeBridgePaperCoarsePositionConstant_ge hB
  have hMLower : B+1 ≤ freeBridgeNormalizedCoarseUpperConstant B := by linarith only [hM,hB]
  have hCoeff : B+5 ≤ 2*B := by linarith only [hB]
  have hLower := hZ.1 i t
  have hUpper := hZ.2 i t
  change -B-1-(B+5)*R ≤ _ at hLower
  change _ ≤ freeBridgeNormalizedCoarseUpperConstant B-R/B at hUpper
  change -freeBridgeNormalizedCoarseUpperConstant B-2*B*R ≤ _ ∧
    _ ≤ freeBridgeNormalizedCoarseUpperConstant B-B⁻¹*R
  constructor
  · nlinarith only [hLower,hMLower,mul_le_mul_of_nonneg_right hCoeff hR]
  · simpa only [show R/B=B⁻¹*R by ring] using hUpper

/-- The full actual normalized free-bridge path satisfies the coarse
positions of Lemma 11.4 with precisely the paper's `B` and `M`. -/
theorem exists_freeBridgePaperCoarsePosition_cutoff {B D : ℝ} (hB : 5 ≤ B) (hD : 0 < D) :
    ∃ K : ℕ,4 ≤ K ∧ ∃ C c : ℝ,0 < C ∧ 0 < c ∧
      ∀ (k : ℕ),K ≤ k → ∀ (m : ℕ),k ≤ m+2 → ((m+2:ℕ):ℝ) ≤ (k:ℝ)^D →
        ∀ {x y : Fin (m+2) → ℝ},StrictAnti x → StrictAnti y →
          (∀ i,(k:ℝ)^(-(1/2:ℝ))*x i ∈ Icc
              (-B-B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) (B-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B) ∧
            (k:ℝ)^(-(1/2:ℝ))*y i ∈ Icc
              (-B-B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) (B-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B)) →
          freeOrderedBridgeMeasure x y
            (freeBridgeNormalizedCoarsePositionBand B (freeBridgeNormalizedCoarseUpperConstant B) k m)ᶜ ≤
              ENNReal.ofReal (C*Real.exp (-c*(Real.log ((m+2:ℕ):ℝ))^2)) := by
  have hBP : 0 < B := by linarith only [hB]
  obtain ⟨K₁,hK₁,C₁,c₁,hC₁,hc₁,hLower⟩ := exists_freeBridgeNormalizedCoarseLower_cutoff hBP.le hD
  obtain ⟨K₂,hK₂,C₂,c₂,hC₂,hc₂,hUpper⟩ := exists_freeBridgeNormalizedCoarseUpper_cutoff hBP hD
  let K := max K₁ K₂
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨K,hK₁.trans (le_max_left _ _),C₁+C₂,c,by positivity,hc,?_⟩
  intro k hk m hkm hPoly x y hx hy hEndpoints
  let P := freeOrderedBridgeMeasure x y
  have hL := hLower k ((le_max_left _ _).trans hk) m hkm hPoly hx hy
    (fun i => ⟨(hEndpoints i).1.1,(hEndpoints i).2.1⟩)
  have hU := hUpper k ((le_max_right _ _).trans hk) (m+1) (by omega)
    (by simpa only [Nat.add_assoc] using hPoly) hx hy
    (fun i => ⟨(hEndpoints i).1.2,(hEndpoints i).2.2⟩)
  have hSub : (freeBridgeNormalizedCoarsePositionBand B (freeBridgeNormalizedCoarseUpperConstant B) k m)ᶜ ⊆
      (freeBridgeNormalizedCoarseLowerBand B k m)ᶜ ∪ (freeBridgeNormalizedCoarseUpperBand B k (m+1))ᶜ := by
    intro Z hBad
    by_cases hLowerGood : Z ∈ freeBridgeNormalizedCoarseLowerBand B k m
    · by_cases hUpperGood : Z ∈ freeBridgeNormalizedCoarseUpperBand B k (m+1)
      · exact False.elim (hBad (normalized_coarse_two_bands_subset_paper_position hB k m ⟨hLowerGood,hUpperGood⟩))
      · exact Or.inr hUpperGood
    · exact Or.inl hLowerGood
  have hLExp : C₁*Real.exp (-c₁*(Real.log ((m+2:ℕ):ℝ))^2) ≤
      C₁*Real.exp (-c*(Real.log ((m+2:ℕ):ℝ))^2) := by
    apply mul_le_mul_of_nonneg_left _ hC₁.le
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left c₁ c₂)
      (sq_nonneg (Real.log ((m+2:ℕ):ℝ)))]
  have hUExp : C₂*Real.exp (-c₂*(Real.log ((m+2:ℕ):ℝ))^2) ≤
      C₂*Real.exp (-c*(Real.log ((m+2:ℕ):ℝ))^2) := by
    apply mul_le_mul_of_nonneg_left _ hC₂.le
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_right c₁ c₂)
      (sq_nonneg (Real.log ((m+2:ℕ):ℝ)))]
  have hU' : P (freeBridgeNormalizedCoarseUpperBand B k (m+1))ᶜ ≤
      ENNReal.ofReal (C₂*Real.exp (-c₂*(Real.log ((m+2:ℕ):ℝ))^2)) := by
    simpa only [P,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc,
      show (1:ℝ)+1=2 by norm_num] using hU
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans
    ((add_le_add (hL.trans (ENNReal.ofReal_le_ofReal hLExp))
      (hU'.trans (ENNReal.ofReal_le_ofReal hUExp))).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end
end AggarwalHuang
