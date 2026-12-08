import AggarwalHuang.AiryCollisionProbability

/-!
# Independent construction of the continuous stationary Airy ensemble

The weak Hermite edge limit is ordered. Its local Hölder regularity
and cubic two-particle bound exclude path collisions.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Airy LineEnsemble
open scoped ENNReal Topology

noncomputable section

private def dyadicWindowPoint (R : ℝ) (k : ℕ) (i : Fin (2^k+1)) : ℝ :=
  (2*R)*((i.val:ℝ)/(2:ℝ)^k)-R

private theorem dyadicWindowPoint_mem {R : ℝ} (hR : 0 ≤ R) (k : ℕ) (i : Fin (2^k+1)) :
    dyadicWindowPoint R k i ∈ Icc (-R) R := by
  have hi : (i.val:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hh : (i.val:ℝ)/(2:ℝ)^k ≤ 1 := (div_le_one (by positivity)).mpr hi
  have hN : 0 ≤ (i.val:ℝ)/(2:ℝ)^k := by positivity
  unfold dyadicWindowPoint
  refine ⟨by nlinarith only [mul_nonneg hR hN],?_⟩
  have h := mul_le_mul_of_nonneg_left hh hR
  nlinarith only [h]

private theorem exists_dyadicWindowPoint_near {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc (-R) R)
    (k : ℕ) :
    ∃ i : Fin (2^k+1), |dyadicWindowPoint R k i-t| ≤ (2*R)*((2:ℝ)^k)⁻¹ := by
  let v := (t+R)/(2*R)
  have hv₀ : 0 ≤ v := div_nonneg (by linarith only [ht.1]) (by positivity)
  have hv₁ : v ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [ht.2])
  let j := ⌊v*(2:ℝ)^k⌋₊
  have hj : j ≤ 2^k := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_of_le_one_left (by positivity) hv₁
  let i : Fin (2^k+1) := ⟨j,Nat.lt_succ_iff.mpr hj⟩
  refine ⟨i,?_⟩
  have hp : 0 < (2:ℝ)^k := by positivity
  have hv (x : ℝ) : (2*R)*((x+R)/(2*R))-R = x := by field_simp; ring
  have h₁ : (j:ℝ)/(2:ℝ)^k ≤ v :=
    (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hv₀ hp.le))
  have h₂ : v - (j:ℝ)/(2:ℝ)^k ≤ ((2:ℝ)^k)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
    have h := Nat.lt_floor_add_one (v*(2:ℝ)^k)
    change v*(2:ℝ)^k < (j:ℝ)+1 at h
    linarith only [h]
  have hD : dyadicWindowPoint R k i-t = (2*R)*((j:ℝ)/(2:ℝ)^k-v) := by
    rw [← hv t]
    change (2*R)*((j:ℝ)/(2:ℝ)^k)-R-((2*R)*v-R) = _
    ring
  rw [hD,abs_mul,abs_of_nonneg (by positivity),abs_of_nonpos (sub_nonpos.mpr h₁),neg_sub]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

private def collisionGridBand (j : ℕ) (R B Q : ℝ) (k : ℕ) : Set Ensemble :=
  ⋃ i : Fin (2^k+1), {L | (L j (dyadicWindowPoint R k i), L (j+1) (dyadicWindowPoint R k i)) ∈
    spatialBand B (Q*((2:ℝ)^k)⁻¹^(4/11:ℝ))}

private theorem measure_persistent_collisionGridBand_zero {A : ProbabilityMeasure Ensemble}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hWeak : Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A))
    (j : ℕ) (R : ℝ) {B Q : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ Q) :
    (A : Measure Ensemble) (⋂ k : ℕ, collisionGridBand j R B Q k) = 0 := by
  obtain ⟨D,hD,hBand⟩ := exists_adjacentGap_cubic_band_bound_of_weakSoftEdge hφ hWeak hB
  let q := dyadicFourEleventhsRatio
  have hq := dyadicFourEleventhsRatio_pos
  have hLevel (k : ℕ) : (A : Measure Ensemble) (collisionGridBand j R B Q k) ≤
      ENNReal.ofReal ((2*D*Q^3)*q^k) := by
    let δ := Q*((2:ℝ)^k)⁻¹^(4/11:ℝ)
    have hδ : 0 ≤ δ := mul_nonneg hQ (Real.rpow_nonneg (by positivity) _)
    unfold collisionGridBand
    refine (measure_iUnion_fintype_le _ _).trans
      ((Finset.sum_le_sum fun i _ => hBand j (dyadicWindowPoint R k i) δ hδ).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    have hCount : (2:ℝ)^k+1 ≤ 2*(2:ℝ)^k := by
      linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
    refine (mul_le_mul_of_nonneg_right hCount (mul_nonneg hD (pow_nonneg hδ _))).trans_eq ?_
    have h1 : (2:ℝ)^k*(q^k)^11 = 1 := by
      rw [dyadicFourEleventhsRatio_pow_eleven,mul_inv_cancel₀ (by positivity)]
    unfold δ
    rw [fourEleventhsPowerDyadic]
    linear_combination (2*D*Q^3*q^k)*h1
  have hL : Tendsto (fun k : ℕ => ENNReal.ofReal ((2*D*Q^3)*q^k)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le dyadicFourEleventhsRatio_lt_one
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h.const_mul (2*D*Q^3))
  apply le_antisymm _ zero_le
  exact ge_of_tendsto hL (Eventually.of_forall fun k =>
    (measure_mono (μ := (A : Measure Ensemble)) (iInter_subset (collisionGridBand j R B Q) k)).trans
      (hLevel k))

private theorem ae_no_path_collision_of_weakSoftEdge {A : ProbabilityMeasure Ensemble}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hWeak : Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A)) :
    ∀ᵐ L ∂(A : Measure Ensemble), ∀ j : ℕ, ∀ t : ℝ, L j t ≠ L (j+1) t := by
  have hZero : ∀ᵐ L ∂(A : Measure Ensemble), ∀ j r B Q : ℕ,
      L ∉ ⋂ k : ℕ, collisionGridBand j ((r+1:ℕ):ℝ) B Q k := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun r => ae_all_iff.mpr fun B =>
      ae_all_iff.mpr fun Q => ?_
    exact measure_eq_zero_iff_ae_notMem.mp (measure_persistent_collisionGridBand_zero hφ hWeak j _
      (Nat.cast_nonneg B) (Nat.cast_nonneg Q))
  filter_upwards [hZero,ae_locallyHolder_weakSoftEdge hWeak] with L hL hHolder
  intro j t he
  obtain ⟨r,hr⟩ := exists_nat_gt |t|
  let R : ℝ := ((r+1:ℕ):ℝ)
  have hR : 0 < R := by unfold R; positivity
  have hr' : |t| ≤ R := hr.le.trans (by unfold R; exact_mod_cast Nat.le_succ r)
  have ht : t ∈ Icc (-R) R := abs_le.mp hr'
  obtain ⟨C₁,hC₁,h₁⟩ := hHolder j (r+1)
  obtain ⟨C₂,hC₂,h₂⟩ := hHolder (j+1) (r+1)
  obtain ⟨B₁,hB₁⟩ := (isCompact_Icc (a := -R) (b := R)).image
    (continuous_abs.comp (L j).continuous) |>.bddAbove
  obtain ⟨B₂,hB₂⟩ := (isCompact_Icc (a := -R) (b := R)).image
    (continuous_abs.comp (L (j+1)).continuous) |>.bddAbove
  obtain ⟨B,hB⟩ := exists_nat_gt (max B₁ B₂)
  obtain ⟨Q,hQ⟩ := exists_nat_gt ((C₁+C₂)*(2*R)^(4/11:ℝ))
  apply hL j r B Q
  apply mem_iInter.mpr
  intro k
  obtain ⟨i,hi⟩ := exists_dyadicWindowPoint_near hR ht k
  let u := dyadicWindowPoint R k i
  have hu : u ∈ Icc (-R) R := dyadicWindowPoint_mem hR.le k i
  have hBu₁ : |L j u| ≤ B := (hB₁ (mem_image_of_mem _ hu)).trans ((le_max_left _ _).trans hB.le)
  have hBu₂ : |L (j+1) u| ≤ B := (hB₂ (mem_image_of_mem _ hu)).trans ((le_max_right _ _).trans hB.le)
  have hStep : |L (j+1) u-L j u| ≤ (C₁+C₂)*|u-t|^(4/11:ℝ) := by
    have a₁ := h₁ t ht u hu
    have a₂ := h₂ t ht u hu
    rw [← he] at a₂
    have hD := abs_sub_le (L (j+1) u) (L j t) (L j u)
    rw [abs_sub_comm (L j t) (L j u)] at hD
    rw [add_mul]
    linarith only [a₁,a₂,hD]
  have hStep' : |L (j+1) u-L j u| ≤ (Q:ℝ)*((2:ℝ)^k)⁻¹^(4/11:ℝ) := by
    refine hStep.trans ?_
    have hD := Real.rpow_le_rpow (abs_nonneg _) hi (by norm_num : (0:ℝ) ≤ 4/11)
    refine (mul_le_mul_of_nonneg_left hD (add_nonneg hC₁ hC₂)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hQ.le (Real.rpow_nonneg (by positivity) _)
  exact mem_iUnion.mpr ⟨i,abs_le.mp hBu₁,abs_le.mp hBu₂,hStep'⟩

/-- The continuous stationary Airy line ensemble exists independently of the characterization. -/
theorem exists_stationaryAiryLaw_of_HermiteEdge :
    ∃ A : ProbabilityMeasure Ensemble, IsStationaryAiryLaw (A : Measure Ensemble) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A) := by
  obtain ⟨A,φ,hφ,hWeak⟩ := exists_softEdgeEnsembleLaw_weakSubsequence
  refine ⟨A,⟨inferInstance,?_,extendedAiryDeterminantal_of_weakSoftEdge hφ hWeak⟩,φ,hφ,hWeak⟩
  filter_upwards [ae_weaklyOrdered_weakSoftEdge hφ hWeak,
    ae_no_path_collision_of_weakSoftEdge hφ hWeak] with L ho hc
  exact fun j t => (ho j t).lt_of_ne (hc j t).symm

end

end AggarwalHuang
