import AggarwalHuang.FreeBridgeLowerTailTransfer

/-!
# Uniform comparison with fixed reference boundaries

Two-sided endpoint tail inequalities allow the ordered bridges to be
compared to a single reference ensemble simultaneously at all times.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

/-- Two-sided horizontal and vertical Lévy tolerance for the inclusive right tail. -/
def TallTailApprox (ε : ℝ) (observed reference : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, reference (z+ε)-ε ≤ observed z ∧ observed z ≤ reference (z-ε)+ε

theorem TallTailApprox.swap {ε : ℝ} {observed reference : ℝ → ℝ}
    (h : TallTailApprox ε observed reference) : TallTailApprox ε reference observed := by
  intro z
  obtain ⟨_,hUpper⟩ := h (z+ε)
  obtain ⟨hLower,_⟩ := h (z-ε)
  rw [add_sub_cancel_right] at hUpper
  rw [sub_add_cancel] at hLower
  exact ⟨sub_le_iff_le_add.mpr hUpper,by linarith only [hLower]⟩

private theorem physicalEndpoint_rank_le {n k : ℕ} {a b : Fin n → ℝ} {S η : ℝ}
    (hk : 0 < k) (hS : 0 < S) (ha : Antitone a) (hb : Antitone b)
    (h : ∀ z, tallEmpiricalTail k (fun i => a i/S) z ≤
      tallEmpiricalTail k (fun i => b i/S) (z-η)+η) :
    ∀ i : Fin n, ⌊η*(k:ℝ)⌋₊ ≤ i.val →
      a i ≤ b (shiftedBridgeRank ⌊η*(k:ℝ)⌋₊ i)+S*η := by
  intro i hi
  have he := tallEmpiricalRank_le_of_tail hk (x := fun i => a i/S) (y := fun i => b i/S)
    (fun _ _ hij => div_le_div_of_nonneg_right (ha hij) hS.le)
    (fun _ _ hij => div_le_div_of_nonneg_right (hb hij) hS.le) h i hi
  apply (div_le_iff₀ hS).mp at he
  rw [add_mul,div_mul_cancel₀ _ hS.ne',mul_comm η S] at he
  exact he

private theorem physicalEndpoint_rank_ge {n k : ℕ} {a b : Fin n → ℝ} {S η : ℝ}
    (hk : 0 < k) (hS : 0 < S) (ha : Antitone a) (hb : Antitone b)
    (h : TallTailApprox η (tallEmpiricalTail k (fun i => a i/S))
      (tallEmpiricalTail k (fun i => b i/S))) :
    ∀ i : Fin n, ∀ hi : i.val+⌊η*(k:ℝ)⌋₊ < n,
      b ⟨i.val+⌊η*(k:ℝ)⌋₊,hi⟩ ≤ a i+S*η := by
  let d := ⌊η*(k:ℝ)⌋₊
  intro i hi
  let j : Fin n := ⟨i.val+d,hi⟩
  have hRank := physicalEndpoint_rank_le hk hS hb ha (fun z => (h.swap z).2) j (by dsimp [j]; omega)
  change b j ≤ a (shiftedBridgeRank d j)+S*η at hRank
  have hEq : shiftedBridgeRank d j = i := by
    apply Fin.ext
    simp [shiftedBridgeRank,j]
  rw [hEq] at hRank
  exact hRank

theorem freeBridgeOrdered_eq_freeBlockOrdered (m : ℕ) :
    freeBridgeOrdered (m+1) = freeBlockOrdered m := by
  ext p
  rw [mem_freeBridgeOrdered]
  change _ ↔ reverseBlock p ∈ strictlyOrderedBridges (m+1)
  unfold strictlyOrderedBridges
  constructor
  · intro hp t i j hij
    exact hp t j.rev i.rev (Fin.rev_lt_rev.mpr hij)
  · intro hp t i j hij
    have hv := hp t (Fin.rev_lt_rev.mpr hij)
    simpa only [reverseBlock,Fin.rev_rev] using hv

theorem freeBridgeOrdered_mass_pos {n : ℕ} {a b : Fin n → ℝ}
    (ha : StrictAnti a) (hb : StrictAnti b) :
    0 < independentUnitBridges a b (freeBridgeOrdered n) := by
  cases n with
  | zero =>
    have hE : freeBridgeOrdered 0 = univ := by
      ext p
      simp [mem_freeBridgeOrdered]
    rw [hE,measure_univ]
    exact zero_lt_one
  | succ n =>
    rw [freeBridgeOrdered_eq_freeBlockOrdered]
    exact independentUnitBridges_freeBlockOrdered_pos ha hb

/-- The normalized law of free nonintersecting bridges in descending rank. -/
def freeOrderedBridgeMeasure {n : ℕ} (a b : Fin n → ℝ) : Measure (BridgeFamily n) :=
  let μ := (independentUnitBridges a b).restrict (freeBridgeOrdered n)
  (μ univ)⁻¹ • μ

theorem freeOrderedBridgeMeasure_real_apply {n : ℕ} (a b : Fin n → ℝ) (G : Set (BridgeFamily n)) :
    (freeOrderedBridgeMeasure a b).real G =
      ((independentUnitBridges a b).restrict (freeBridgeOrdered n)).real G /
      ((independentUnitBridges a b).restrict (freeBridgeOrdered n)).real univ := by
  simp only [freeOrderedBridgeMeasure,measureReal_def,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  exact mul_comm ..

theorem freeOrderedBridgeMeasure_real_compl_ordered {n : ℕ}
    (a b : Fin n → ℝ) {G : Set (BridgeFamily n)} (hG : MeasurableSet G) :
    (freeOrderedBridgeMeasure a b).real (G ∩ freeBridgeOrdered n)ᶜ =
      (freeOrderedBridgeMeasure a b).real Gᶜ := by
  rw [freeOrderedBridgeMeasure_real_apply,freeOrderedBridgeMeasure_real_apply]
  congr 1
  rw [measureReal_restrict_apply (hG.inter (measurableSet_freeBridgeOrdered n)).compl,
    measureReal_restrict_apply hG.compl]
  congr 1
  ext p
  by_cases hp : p ∈ freeBridgeOrdered n <;> simp [hp]

/-- A reference estimate on a single measurable event transfers to both empirical
tail bounds, simultaneously at every time. -/
theorem freeBridge_uniform_tail_transfer
    {n k : ℕ} {a b a' b' : Fin n → ℝ} {S η β θ : ℝ}
    (hk : 0 < k) (hS : 0 < S) (hη : 0 ≤ η) (hβ : 0 ≤ β) (hSlack : η+β < θ)
    (ha : StrictAnti a) (hb : StrictAnti b) (ha' : StrictAnti a') (hb' : StrictAnti b')
    (hA : TallTailApprox η (tallEmpiricalTail k (fun i => a i/S))
      (tallEmpiricalTail k (fun i => a' i/S)))
    (hB : TallTailApprox η (tallEmpiricalTail k (fun i => b i/S))
      (tallEmpiricalTail k (fun i => b' i/S)))
    {tail : UnitTime → ℝ → ℝ} (hTailOrd : ∀ t, Antitone (tail t))
    (hTailMass : ∀ t z, tail t z ∈ Icc 0 ((n:ℝ)/k))
    {E : Set (BridgeFamily n)} (hE : MeasurableSet E)
    (hGood : ∀ p ∈ E, p ∈ freeBridgeOrdered n ∧
      ∀ t, TallTailApprox β (tallEmpiricalTail k (fun i => p i t/S)) (tail t)) :
    ∃ G : Set (BridgeFamily n), MeasurableSet G ∧
      (freeOrderedBridgeMeasure a b).real Gᶜ ≤ 2*(freeOrderedBridgeMeasure a' b').real Eᶜ ∧
      ∀ p ∈ G, p ∈ freeBridgeOrdered n ∧
        ∀ t, TallTailApprox θ (tallEmpiricalTail k (fun i => p i t/S)) (tail t) := by
  obtain ⟨G₁,hG₁,hPr₁,hUpper⟩ := freeBridge_uniform_upperTail_transfer hk hS hη hβ hSlack
    (physicalEndpoint_rank_le hk hS ha.antitone ha'.antitone (fun z => (hA z).2))
    (physicalEndpoint_rank_le hk hS hb.antitone hb'.antitone (fun z => (hB z).2))
    hTailOrd (fun t z => (hTailMass t z).1) (fun p hp =>
      ⟨(hGood p hp).1,fun t z => ((hGood p hp).2 t z).2⟩)
  obtain ⟨G₂,hG₂,hPr₂,hLower⟩ := freeBridge_uniform_lowerTail_transfer hk hS hη hβ hSlack
    (physicalEndpoint_rank_ge hk hS ha.antitone ha'.antitone hA)
    (physicalEndpoint_rank_ge hk hS hb.antitone hb'.antitone hB)
    hTailOrd (fun t z => (hTailMass t z).2) hE (fun p hp =>
      ⟨(hGood p hp).1,fun t z => ((hGood p hp).2 t z).1⟩)
  let μ := (independentUnitBridges a b).restrict (freeBridgeOrdered n)
  let ν := (independentUnitBridges a' b').restrict (freeBridgeOrdered n)
  have hM : 0 < μ.real univ := by
    rw [measureReal_restrict_apply_univ]
    exact ENNReal.toReal_pos (freeBridgeOrdered_mass_pos ha hb).ne' (measure_ne_top _ _)
  have hN : 0 < ν.real univ := by
    rw [measureReal_restrict_apply_univ]
    exact ENNReal.toReal_pos (freeBridgeOrdered_mass_pos ha' hb').ne' (measure_ne_top _ _)
  refine ⟨(G₁ ∩ G₂) ∩ freeBridgeOrdered n,(hG₁.inter hG₂).inter (measurableSet_freeBridgeOrdered n),?_,?_⟩
  · rw [freeOrderedBridgeMeasure_real_compl_ordered a b (hG₁.inter hG₂),
      freeOrderedBridgeMeasure_real_apply,freeOrderedBridgeMeasure_real_apply,
      compl_inter]
    change μ.real (G₁ᶜ ∪ G₂ᶜ)/μ.real univ ≤ 2*(ν.real Eᶜ/ν.real univ)
    have hC₁ : μ.real G₁ᶜ/μ.real univ ≤ ν.real Eᶜ/ν.real univ := by
      apply (div_le_div_iff₀ hM hN).mpr
      simpa only [mul_comm (ν.real Eᶜ)] using hPr₁
    have hC₂ : μ.real G₂ᶜ/μ.real univ ≤ ν.real Eᶜ/ν.real univ := by
      apply (div_le_div_iff₀ hM hN).mpr
      simpa only [mul_comm (ν.real Eᶜ)] using hPr₂
    apply (div_le_div_of_nonneg_right (measureReal_union_le _ _) hM.le).trans
    rw [add_div]
    linarith only [hC₁,hC₂]
  · rintro p ⟨⟨hp₁,hp₂⟩,hpOrd⟩
    exact ⟨hpOrd,fun t z => ⟨hLower p ⟨hp₂,hpOrd⟩ t z,hUpper p ⟨hp₁,hpOrd⟩ t z⟩⟩

end

end AggarwalHuang
