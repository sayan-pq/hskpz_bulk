import AggarwalHuang.FreeBridgeReflection

/-!
# Uniform lower tail transfer in Proposition 16.3

Reflecting the bridges reduces the lower tail comparison to the upper
tail comparison. Positive slack handles the atoms of inclusive tails.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

/-- The physical lower endpoint rank inequality after reflecting both families. -/
theorem reflect_endpoint_ge {n d : ℕ} {a b : Fin n → ℝ} {ε : ℝ}
    (h : ∀ i : Fin n, ∀ hi : i.val+d < n, b ⟨i.val+d,hi⟩ ≤ a i+ε) :
    ∀ i : Fin n, d ≤ i.val → -a i.rev ≤ -b (shiftedBridgeRank d i).rev+ε := by
  intro i hi
  have he : (shiftedBridgeRank d i).rev.val = i.rev.val+d := by
    simp only [shiftedBridgeRank, Fin.val_rev]
    omega
  have hN : i.rev.val+d < n := he ▸ (shiftedBridgeRank d i).rev.isLt
  have hF : (⟨i.rev.val+d,hN⟩ : Fin n) = (shiftedBridgeRank d i).rev := Fin.ext he.symm
  have hh := h i.rev hN
  rw [hF] at hh
  linarith only [hh]

/-- The lower half of the uniform comparison in Proposition 16.3. -/
theorem freeBridge_uniform_lowerTail_transfer
    {n k : ℕ} {a b a' b' : Fin n → ℝ} {S η β θ : ℝ}
    (hk : 0 < k) (hS : 0 < S) (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (hSlack : η+β < θ)
    (ha : ∀ i : Fin n, ∀ hi : i.val+⌊η*(k:ℝ)⌋₊ < n,
      a' ⟨i.val+⌊η*(k:ℝ)⌋₊,hi⟩ ≤ a i+S*η)
    (hb : ∀ i : Fin n, ∀ hi : i.val+⌊η*(k:ℝ)⌋₊ < n,
      b' ⟨i.val+⌊η*(k:ℝ)⌋₊,hi⟩ ≤ b i+S*η)
    {tail : UnitTime → ℝ → ℝ}
    (hTailOrd : ∀ t, Antitone (tail t)) (hTailMass : ∀ t z, tail t z ≤ (n:ℝ)/k)
    {E : Set (BridgeFamily n)} (hE : MeasurableSet E)
    (hGood : ∀ p ∈ E, p ∈ freeBridgeOrdered n ∧ ∀ t z,
      tail t (z+β)-β ≤ tallEmpiricalTail k (fun i => p i t/S) z) :
    let μ := (independentUnitBridges a b).restrict (freeBridgeOrdered n)
    let ν := (independentUnitBridges a' b').restrict (freeBridgeOrdered n)
    ∃ G : Set (BridgeFamily n), MeasurableSet G ∧
      μ.real Gᶜ*ν.real univ ≤ μ.real univ*ν.real Eᶜ ∧
      ∀ p ∈ G ∩ freeBridgeOrdered n, ∀ t z,
        tail t (z+θ)-θ ≤ tallEmpiricalTail k (fun i => p i t/S) z := by
  let θ' := (θ+(η+β))/2
  let δ := θ-θ'
  have hSlack' : η+β < θ' := by dsimp [θ']; linarith only [hSlack]
  have hδ : 0 < δ := by dsimp [δ,θ']; linarith only [hSlack]
  let R := reflectBridgeGroup (n := n)
  have hR := (continuous_reflectBridgeGroup n).measurable
  let E' := R ⁻¹' E
  let tail' (t : UnitTime) (z : ℝ) := (n:ℝ)/k-tail t (-z+δ)
  have hTailOrd' (t : UnitTime) : Antitone (tail' t) := by
    intro z w hzw
    dsimp only [tail']
    exact sub_le_sub_left (hTailOrd t (by linarith only [hzw])) _
  have hTailPos' (t : UnitTime) (z : ℝ) : 0 ≤ tail' t z :=
    sub_nonneg.mpr (hTailMass t _)
  have hGood' : ∀ p ∈ E', p ∈ freeBridgeOrdered n ∧ ∀ t z,
      tallEmpiricalTail k (fun i => p i t/S) z ≤ tail' t (z-β)+β := by
    intro p hp
    obtain ⟨hOrd,hTail⟩ := hGood (R p) hp
    refine ⟨by simpa only [R,reflectBridgeGroup_involutive] using
      reflectBridgeGroup_mem_ordered hOrd, ?_⟩
    intro t z
    let x (i : Fin n) := R p i t/S
    have hRe : (fun i => -x i.rev) = fun i => p i t/S := by
      funext i
      simp [x,R,neg_div]
    have hM := tallEmpiricalTail_add_reflected_le_mass (k := k) x
      (show -z < -z+δ from lt_add_of_pos_right _ hδ)
    rw [hRe,neg_neg] at hM
    have hT := hTail t (-z+δ)
    change tail t ((-z+δ)+β)-β ≤ tallEmpiricalTail k x (-z+δ) at hT
    dsimp only [tail']
    rw [show -(z-β)+δ = (-z+δ)+β by ring]
    linarith only [hM,hT]
  obtain ⟨G',hG',hProb,hBound⟩ := freeBridge_uniform_upperTail_transfer
    (a := fun i => -a i.rev) (b := fun i => -b i.rev)
    (a' := fun i => -a' i.rev) (b' := fun i => -b' i.rev)
    hk hS hη hβ hSlack' (reflect_endpoint_ge ha) (reflect_endpoint_ge hb)
    hTailOrd' hTailPos' hGood'
  let μ := (independentUnitBridges a b).restrict (freeBridgeOrdered n)
  let ν := (independentUnitBridges a' b').restrict (freeBridgeOrdered n)
  have hMap (u v : Fin n → ℝ) (A : Set (BridgeFamily n)) (hA : MeasurableSet A) :
      ((independentUnitBridges (fun i => -u i.rev) (fun i => -v i.rev)).restrict
        (freeBridgeOrdered n)).real A =
      ((independentUnitBridges u v).restrict (freeBridgeOrdered n)).real (R ⁻¹' A) := by
    rw [← freeBridgeOrdered_measure_reflect,measureReal_def,Measure.map_apply hR hA]
    rfl
  refine ⟨R ⁻¹' G',hR hG',?_,?_⟩
  · rw [hMap a b _ hG'.compl,hMap a' b' _ MeasurableSet.univ,hMap a b _ MeasurableSet.univ,
      hMap a' b' _ (hR hE).compl,preimage_univ] at hProb
    have he : R ⁻¹' E'ᶜ = Eᶜ := by
      ext p
      simp [E', R]
    rw [he] at hProb
    exact hProb
  · rintro p ⟨hp,hOrd⟩ t z
    let x (i : Fin n) := p i t/S
    have hRe : (fun i => -x i.rev) = fun i => R p i t/S := by
      funext i
      simp [x,R,neg_div]
    have hM := mass_le_tallEmpiricalTail_add_reflected (k := k) x z
    rw [hRe] at hM
    have hB := hBound (R p) ⟨hp,reflectBridgeGroup_mem_ordered hOrd⟩ t (-z)
    dsimp only [tail'] at hB
    rw [show -(-z-θ')+δ = z+θ by dsimp only [δ]; ring] at hB
    change tail t (z+θ)-θ ≤ tallEmpiricalTail k x z
    linarith only [hM,hB,hδ]

end

end AggarwalHuang
