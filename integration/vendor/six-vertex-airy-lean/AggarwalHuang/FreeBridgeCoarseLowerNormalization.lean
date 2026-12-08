import AggarwalHuang.FreeBridgeCoarseUpperNormalization
import AggarwalHuang.AiryCoarseLowerReference
import AggarwalHuang.FreeBridgeCoarseLower

/-!
# The lower coarse positions in the normalization of Lemma 11.4

The lower Airy parabola is nonnegative on the bridge interval.  Dropping
it and rescaling heights by `k^(-1/2)` gives the lower rank profile with
coefficient `B+5`.  Together with the upper profile, this has precisely
the coarse-position form used in the random-source profile construction.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

set_option maxHeartbeats 1000000

def freeBridgeNormalizedCoarseLowerBand (B : ℝ) (k m : ℕ) : Set (Block (m+1)) :=
  {Z | ∀ (i : Fin (m+2)) (t : UnitTime),
    -B-1-(B+5)*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ (k:ℝ)^(-(1/2:ℝ))*Z i t}

theorem isClosed_freeBridgeNormalizedCoarseLowerBand (B : ℝ) (k m : ℕ) :
    IsClosed (freeBridgeNormalizedCoarseLowerBand B k m) := by
  have hEq : freeBridgeNormalizedCoarseLowerBand B k m=
      ⋂ (i : Fin (m+2)) (t : UnitTime), {Z : Block (m+1) |
        -B-1-(B+5)*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ (k:ℝ)^(-(1/2:ℝ))*Z i t} := by
    ext Z
    simp only [freeBridgeNormalizedCoarseLowerBand,mem_setOf_eq,mem_iInter]
  rw [hEq]
  exact isClosed_iInter fun i => isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)

theorem normalized_coarse_lower_endpoint_physical {k B x : ℝ} (hk : 0 < k)
    (J : ℝ) (hJ : 0 ≤ J)
    (h : -B-B*(J/k)^(2/3:ℝ) ≤ k^(-(1/2:ℝ))*x) :
    -B*J^(2/3:ℝ)-B*k^(2/3:ℝ) ≤ Real.sqrt (k^(1/3:ℝ))*x := by
  have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hk.le (2/3:ℝ))
  rw [coarse_bridge_height_identity hk] at h'
  have hEq : k^(2/3:ℝ)*(-B-B*(J/k)^(2/3:ℝ))=
      -B*J^(2/3:ℝ)-B*k^(2/3:ℝ) := by
    rw [mul_sub,show k^(2/3:ℝ)*(B*(J/k)^(2/3:ℝ))=
      B*(k^(2/3:ℝ)*(J/k)^(2/3:ℝ)) by ring,coarse_bridge_ratio_depth hk hJ]
    ring
  rwa [hEq] at h'

theorem coarseLowerReferenceProfile_ge_flat {A B T M : ℝ} (hB : 0 ≤ B)
    (n j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    -M-2*(Real.log n)^2-coarseLowerAiryConstant A B*((j:ℝ)+1)^(2/3:ℝ) ≤
      coarseLowerReferenceProfile A B T M n j t := by
  have hCoeff : 0 ≤ 9*Real.pi^2/(16*(coarseLowerAiryConstant A B)^3) := by
    have h := coarseLowerAiryConstant_pos (A:=A) hB
    positivity
  have hCurv := mul_nonneg (mul_nonneg hCoeff ht.1) (sub_nonneg.mpr ht.2)
  unfold coarseLowerReferenceProfile
  linarith only [hCurv]

theorem freeBridgeCoarseLowerProfile_to_normalized {B : ℝ} (hB : 0 ≤ B) {k m : ℕ}
    (hk : 0 < (k:ℝ))
    (hBudget : 2*(Real.log ((m+2:ℕ):ℝ))^2 ≤ (k:ℝ)^(2/3:ℝ))
    {Z : Block (m+1)}
    (hZ : ∀ (i : Fin (m+2)) (t : UnitTime),
      coarseLowerReferenceProfile 1 B ((k:ℝ)^(1/3:ℝ)) (B*(k:ℝ)^(2/3:ℝ))
        (m+2) i.val (physicalTime 0 ((k:ℝ)^(1/3:ℝ)) t) ≤
          Real.sqrt ((k:ℝ)^(1/3:ℝ))*Z i t) :
    Z ∈ freeBridgeNormalizedCoarseLowerBand B k m := by
  intro i t
  have hK : 0 < (k:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos hk _
  apply (mul_le_mul_iff_right₀ hK).mp
  rw [coarse_bridge_height_identity hk]
  have hTime : physicalTime 0 ((k:ℝ)^(1/3:ℝ)) t ∈ Icc 0 ((k:ℝ)^(1/3:ℝ)) := by
    simp only [physicalTime_apply,sub_zero,zero_add]
    exact ⟨mul_nonneg (Real.rpow_nonneg hk.le _) t.property.1,
      (mul_le_mul_of_nonneg_left t.property.2 (Real.rpow_nonneg hk.le _)).trans_eq (mul_one _)⟩
  have hFlat := coarseLowerReferenceProfile_ge_flat (A:=1) (M:=B*(k:ℝ)^(2/3:ℝ)) hB (m+2) i.val _ hTime
  have hConst : coarseLowerAiryConstant 1 B=B+5 := by unfold coarseLowerAiryConstant; ring
  rw [hConst] at hFlat
  have hTarget : (k:ℝ)^(2/3:ℝ)*(-B-1-(B+5)*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ))=
      -B*(k:ℝ)^(2/3:ℝ)-(k:ℝ)^(2/3:ℝ)-(B+5)*((i.val:ℝ)+1)^(2/3:ℝ) := by
    rw [mul_sub,show (k:ℝ)^(2/3:ℝ)*((B+5)*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ))=
      (B+5)*((k:ℝ)^(2/3:ℝ)*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) by ring,
      coarse_bridge_ratio_depth hk (by positivity)]
    ring
  rw [hTarget]
  have hPhysical := hZ i t
  linarith only [hFlat,hPhysical,hBudget]

def freeBridgeCoarsePositionConstant (B : ℝ) : ℝ :=
  max (1+2*(B+5)) (freeBridgeNormalizedCoarseUpperConstant B)

def freeBridgeNormalizedCoarsePositionBand (B M : ℝ) (k m : ℕ) : Set (Block (m+1)) :=
  {Z | ∀ (i : Fin (m+2)) (t : UnitTime),
    -M-2*B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ (k:ℝ)^(-(1/2:ℝ))*Z i t ∧
      (k:ℝ)^(-(1/2:ℝ))*Z i t ≤ M-B⁻¹*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)}

theorem freeBridgeCoarsePositionConstant_ge (B : ℝ) :
    1+2*(B+5) ≤ freeBridgeCoarsePositionConstant B := le_max_left _ _

theorem normalized_coarse_two_bands_subset_position {B : ℝ} (hB : 0 < B) (k m : ℕ) :
    freeBridgeNormalizedCoarseLowerBand B k m ∩ freeBridgeNormalizedCoarseUpperBand B k (m+1) ⊆
      freeBridgeNormalizedCoarsePositionBand (B+5) (freeBridgeCoarsePositionConstant B) k m := by
  intro Z hZ i t
  let R := (((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _)) _
  have hMUpper : freeBridgeNormalizedCoarseUpperConstant B ≤ freeBridgeCoarsePositionConstant B :=
    le_max_right _ _
  have hMLower : B+1 ≤ freeBridgeCoarsePositionConstant B := by
    have hC : B+1 ≤ freeBridgeNormalizedCoarseUpperConstant B := by
      unfold freeBridgeNormalizedCoarseUpperConstant
      have hArch : 0 ≤ 9*B^3*Real.pi^2/64 := by positivity
      linarith only [hArch]
    exact hC.trans hMUpper
  have hInv : (B+5)⁻¹ ≤ B⁻¹ := (inv_le_inv₀ (by positivity : 0<B+5) hB).mpr (by linarith)
  have hLower := hZ.1 i t
  have hUpper := hZ.2 i t
  change -freeBridgeCoarsePositionConstant B-2*(B+5)*R ≤ _ ∧
    _ ≤ freeBridgeCoarsePositionConstant B-(B+5)⁻¹*R
  change -B-1-(B+5)*R ≤ _ at hLower
  change _ ≤ freeBridgeNormalizedCoarseUpperConstant B-R/B at hUpper
  rw [show R/B=B⁻¹*R by ring] at hUpper
  constructor
  · nlinarith only [hLower,hMLower,mul_nonneg (by positivity : 0≤B+5) hR]
  · nlinarith only [hUpper,hMUpper,mul_le_mul_of_nonneg_right hInv hR]

theorem isClosed_freeBridgeNormalizedCoarsePositionBand (B M : ℝ) (k m : ℕ) :
    IsClosed (freeBridgeNormalizedCoarsePositionBand B M k m) := by
  have hEq : freeBridgeNormalizedCoarsePositionBand B M k m=
      ⋂ (i : Fin (m+2)) (t : UnitTime), {Z : Block (m+1) |
        -M-2*B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ (k:ℝ)^(-(1/2:ℝ))*Z i t ∧
          (k:ℝ)^(-(1/2:ℝ))*Z i t ≤ M-B⁻¹*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)} := by
    ext Z
    simp only [freeBridgeNormalizedCoarsePositionBand,mem_setOf_eq,mem_iInter]
  rw [hEq]
  refine isClosed_iInter fun i => isClosed_iInter fun t => ?_
  have hEval : Continuous (fun Z : Block (m+1) => (k:ℝ)^(-(1/2:ℝ))*Z i t) := by fun_prop
  exact (isClosed_le continuous_const hEval).inter (isClosed_le hEval continuous_const)

/-- The actual free bridge lower estimate in the `k^(-1/2)` height
normalization of Lemma 11.4. -/
theorem exists_freeBridgeNormalizedCoarseLower_cutoff {B D : ℝ} (hB : 0 ≤ B) (hD : 0 < D) :
    ∃ K : ℕ, 4 ≤ K ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (k : ℕ), K ≤ k → ∀ (m : ℕ), k ≤ m+2 → ((m+2:ℕ):ℝ) ≤ (k:ℝ)^D →
        ∀ {x y : Fin (m+2) → ℝ}, StrictAnti x → StrictAnti y →
          (∀ i, -B-B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ (k:ℝ)^(-(1/2:ℝ))*x i ∧
            -B-B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ (k:ℝ)^(-(1/2:ℝ))*y i) →
          freeOrderedBridgeMeasure x y (freeBridgeNormalizedCoarseLowerBand B k m)ᶜ ≤
            ENNReal.ofReal (C*Real.exp (-c*(Real.log ((m+2:ℕ):ℝ))^2)) := by
  obtain ⟨K₁,hK₁,C,c,hC,hc,hTail⟩ := exists_freeBridgeCoarseLower_cutoff (by norm_num : (0:ℝ)≤1) hB
  obtain ⟨K₂,hK₂⟩ := eventually_atTop.mp (eventually_poly_logSquare_le_two_thirds hD)
  let K := max K₁ K₂
  refine ⟨K,hK₁.trans (le_max_left _ _),C,c,hC,hc,?_⟩
  intro k hk m hkm hPoly x y hx hy hEndpoints
  have hK₁k : K₁ ≤ k := (le_max_left _ _).trans hk
  have hK₂k : K₂ ≤ k := (le_max_right _ _).trans hk
  have hkP : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hkN : (k:ℝ) ≤ ((m+2:ℕ):ℝ) := by exact_mod_cast hkm
  have hT : 0 < (k:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hkP _
  have hTn : (k:ℝ)^(1/3:ℝ) ≤ 1*((m+2:ℕ):ℝ)^(1/3:ℝ) := by
    simpa only [one_mul] using Real.rpow_le_rpow hkP.le hkN (by norm_num : (0:ℝ)≤1/3)
  have hBudget := (hK₂ k hK₂k).2 (m+2) hkm hPoly
  have hPhysical := hTail m (hK₁k.trans hkm) ((k:ℝ)^(1/3:ℝ)) hT hTn
    (B*(k:ℝ)^(2/3:ℝ)) hx hy (fun i =>
      ⟨normalized_coarse_lower_endpoint_physical hkP ((i.val:ℝ)+1) (by positivity) (hEndpoints i).1,
        normalized_coarse_lower_endpoint_physical hkP ((i.val:ℝ)+1) (by positivity) (hEndpoints i).2⟩)
  simp only [Nat.cast_add,Nat.cast_ofNat]
  refine (measure_mono ?_).trans hPhysical
  intro Z hBad hGood
  exact hBad (freeBridgeCoarseLowerProfile_to_normalized hB hkP hBudget hGood)

/-- The two actual free-bridge coarse bounds give a single measurable
position event in exactly the format used for random-source profiles. -/
theorem exists_freeBridgeNormalizedCoarsePosition_cutoff {B D : ℝ} (hB : 0 < B) (hD : 0 < D) :
    ∃ K : ℕ, 4 ≤ K ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (k : ℕ), K ≤ k → ∀ (m : ℕ), k ≤ m+2 → ((m+2:ℕ):ℝ) ≤ (k:ℝ)^D →
        ∀ {x y : Fin (m+2) → ℝ}, StrictAnti x → StrictAnti y →
          (∀ i, (k:ℝ)^(-(1/2:ℝ))*x i ∈ Icc
              (-B-B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) (B-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B) ∧
            (k:ℝ)^(-(1/2:ℝ))*y i ∈ Icc
              (-B-B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) (B-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B)) →
          freeOrderedBridgeMeasure x y
            (freeBridgeNormalizedCoarsePositionBand (B+5) (freeBridgeCoarsePositionConstant B) k m)ᶜ ≤
              ENNReal.ofReal (C*Real.exp (-c*(Real.log ((m+2:ℕ):ℝ))^2)) := by
  obtain ⟨K₁,hK₁,C₁,c₁,hC₁,hc₁,hLower⟩ := exists_freeBridgeNormalizedCoarseLower_cutoff hB.le hD
  obtain ⟨K₂,hK₂,C₂,c₂,hC₂,hc₂,hUpper⟩ := exists_freeBridgeNormalizedCoarseUpper_cutoff hB hD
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
  have hSub : (freeBridgeNormalizedCoarsePositionBand (B+5) (freeBridgeCoarsePositionConstant B) k m)ᶜ ⊆
      (freeBridgeNormalizedCoarseLowerBand B k m)ᶜ ∪ (freeBridgeNormalizedCoarseUpperBand B k (m+1))ᶜ := by
    intro Z hBad
    by_cases hLowerGood : Z ∈ freeBridgeNormalizedCoarseLowerBand B k m
    · by_cases hUpperGood : Z ∈ freeBridgeNormalizedCoarseUpperBand B k (m+1)
      · exact False.elim (hBad (normalized_coarse_two_bands_subset_position hB k m ⟨hLowerGood,hUpperGood⟩))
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
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end
end AggarwalHuang
