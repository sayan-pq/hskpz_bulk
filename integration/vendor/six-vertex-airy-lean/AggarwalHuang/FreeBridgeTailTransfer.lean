import AggarwalHuang.FreeBridgeRankEvents
import AggarwalHuang.TallRectangleRankTailShift

/-!
# Uniform upper tail transfer in Proposition 16.3

A violation of the upper Lévy bound forces a height violation at a
rank where the integer shift is valid. Strict height violations form
an open event, so the rank comparison transports the entire event's
probability from the reference bridges.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

theorem freeBridgeOrdered_translate_preimage (n : ℕ) (v : ℝ) :
    translateBridgeGroup (n := n) v ⁻¹' freeBridgeOrdered n = freeBridgeOrdered n := by
  ext p
  simp only [mem_preimage,mem_freeBridgeOrdered,translateBridgeGroup_apply,add_lt_add_iff_right]

theorem freeBridgeOrdered_measure_translate {n : ℕ} (a b : Fin n → ℝ) (v : ℝ) :
    ((independentUnitBridges a b).restrict (freeBridgeOrdered n)).map (translateBridgeGroup v) =
      (independentUnitBridges (fun i => a i+v) (fun i => b i+v)).restrict (freeBridgeOrdered n) := by
  have h := Measure.restrict_map (μ := independentUnitBridges a b)
    (continuous_translateBridgeGroup (n := n) v).measurable (measurableSet_freeBridgeOrdered n)
  rw [independentUnitBridges_translate_group,freeBridgeOrdered_translate_preimage] at h
  exact h.symm

private theorem exists_rank_of_positive_tallEmpiricalTail
    {n k : ℕ} {x : Fin n → ℝ} (hk : 0 < k) (hX : Antitone x)
    {z : ℝ} (hPos : 0 < tallEmpiricalTail k x z) :
    ∃ i : Fin n, z ≤ x i ∧ tallEmpiricalTail k x z = ((i.val:ℝ)+1)/k := by
  classical
  let m := (Finset.univ.filter fun i : Fin n => z ≤ x i).card
  have hmN : m ≤ n := by
    have h := Finset.card_le_card (Finset.filter_subset (fun i : Fin n => z ≤ x i) Finset.univ)
    simpa [m] using h
  have hT : tallEmpiricalTail k x z = (m:ℝ)/k := rfl
  have hm : 0 < m := by
    by_contra! h
    rw [hT,show m=0 by omega] at hPos
    norm_num at hPos
  let i : Fin n := ⟨m-1,by omega⟩
  have hi : i.val+1 = m := Nat.sub_add_cancel hm
  refine ⟨i,?_,?_⟩
  · by_contra! h
    have hh := tallEmpiricalTail_upper (k := k) hX i h
    rw [hT] at hh
    have hK : 0 < (k:ℝ) := by exact_mod_cast hk
    have hM : m ≤ i.val := by exact_mod_cast ((div_le_div_iff_of_pos_right hK).mp hh)
    omega
  · have hEq : (i.val:ℝ)+1 = (m:ℝ) := by exact_mod_cast hi
    rw [hT,hEq]

/-- The upper half of the uniform comparison in Proposition 16.3.
The reference tail is deterministic, and its one-sided approximation
may be given on any measurable event of ordered reference paths. -/
theorem freeBridge_uniform_upperTail_transfer
    {n k : ℕ} {a b a' b' : Fin n → ℝ} {S η β θ : ℝ}
    (hk : 0 < k) (hS : 0 < S) (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (hSlack : η+β < θ)
    (ha : ∀ i : Fin n, ⌊η*(k:ℝ)⌋₊ ≤ i.val →
      a i ≤ a' (shiftedBridgeRank ⌊η*(k:ℝ)⌋₊ i)+S*η)
    (hb : ∀ i : Fin n, ⌊η*(k:ℝ)⌋₊ ≤ i.val →
      b i ≤ b' (shiftedBridgeRank ⌊η*(k:ℝ)⌋₊ i)+S*η)
    {tail : UnitTime → ℝ → ℝ}
    (hTailOrd : ∀ t, Antitone (tail t)) (hTailPos : ∀ t z, 0 ≤ tail t z)
    {E : Set (BridgeFamily n)}
    (hGood : ∀ p ∈ E, p ∈ freeBridgeOrdered n ∧ ∀ t z,
      tallEmpiricalTail k (fun i => p i t/S) z ≤ tail t (z-β)+β) :
    let μ := (independentUnitBridges a b).restrict (freeBridgeOrdered n)
    let ν := (independentUnitBridges a' b').restrict (freeBridgeOrdered n)
    ∃ G : Set (BridgeFamily n), MeasurableSet G ∧
      μ.real Gᶜ*ν.real univ ≤ μ.real univ*ν.real Eᶜ ∧
      ∀ p ∈ G ∩ freeBridgeOrdered n, ∀ t z,
        tallEmpiricalTail k (fun i => p i t/S) z ≤ tail t (z-θ)+θ := by
  let d := ⌊η*(k:ℝ)⌋₊
  let γ := (θ-(η+β))/2
  have hγ : 0 < γ := by dsimp [γ]; linarith only [hSlack]
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd : (d:ℝ)/k ≤ η := (div_le_iff₀ hk').mpr
    (Nat.floor_le (mul_nonneg hη hk'.le))
  let V := {s : UnitTime × ℝ × Fin n | d ≤ s.2.2.val ∧
    tail s.1 (s.2.1-θ)+θ < ((s.2.2.val:ℝ)+1)/k}
  let site (s : V) := (s.val.2.2,s.val.1)
  let site' (s : V) := (shiftedBridgeRank d s.val.2.2,s.val.1)
  let upper (s : V) := S*(s.val.2.1-γ)
  let H := bridgeHeightExceedance site upper
  let H' := bridgeHeightExceedance site' upper
  let μ := (independentUnitBridges a b).restrict (freeBridgeOrdered n)
  let ν := (independentUnitBridges a' b').restrict (freeBridgeOrdered n)
  let ν' := (independentUnitBridges (fun i => a' i+S*η) (fun i => b' i+S*η)).restrict (freeBridgeOrdered n)
  have hCmp : μ.real H*ν'.real univ ≤ μ.real univ*ν'.real H' :=
    freeBridgeOrdered_heightExceedance_compare ha hb site (fun s => s.2.1) upper
  have hT := freeBridgeOrdered_measure_translate a' b' (S*η)
  have hU : ν'.real univ = ν.real univ := by
    rw [← show ν.map (translateBridgeGroup (S*η)) = ν' from hT,measureReal_def,
      Measure.map_apply (continuous_translateBridgeGroup _).measurable MeasurableSet.univ,preimage_univ]
    rfl
  have hH' : ν'.real H' ≤ ν.real Eᶜ := by
    have hm := (continuous_translateBridgeGroup (n := n) (S*η)).measurable
    rw [← show ν.map (translateBridgeGroup (S*η)) = ν' from hT,
      measureReal_def,Measure.map_apply hm (isOpen_bridgeHeightExceedance _ _).measurableSet]
    apply measureReal_mono _ (measure_ne_top _ _)
    intro p hp hPE
    obtain ⟨s,hs⟩ := mem_iUnion.mp hp
    let i := s.val.2.2
    let j := shiftedBridgeRank d i
    let t := s.val.1
    let z := s.val.2.1
    have hs' : S*(z-γ) < translateBridgeGroup (S*η) p j t := hs
    rw [translateBridgeGroup_apply] at hs'
    have hPos : z-γ-η ≤ p j t/S := by
      apply (le_div_iff₀ hS).mpr
      nlinarith only [hs']
    obtain ⟨hpOrd,hP⟩ := hGood p hPE
    have hPY : Antitone (fun i : Fin n => p i t/S) := by
      intro i j hij
      rcases hij.eq_or_lt with he | hlt
      · simp [he]
      · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hpOrd t i j hlt).le) hS.le
    have hY := (tallEmpiricalTail_lower (k := k) hPY j hPos).trans (hP t (z-γ-η))
    have hδ : z-θ ≤ z-γ-η-β := by dsimp [γ]; linarith only [hSlack]
    have hOrd := hTailOrd t hδ
    have hi : (j.val:ℝ)+(d:ℝ) = (i.val:ℝ) := by
      unfold j shiftedBridgeRank
      dsimp only
      rw [Nat.cast_sub (show d ≤ i.val from s.2.1),sub_add_cancel]
    have hI : ((i.val:ℝ)+1)/k = ((j.val:ℝ)+1)/k+(d:ℝ)/k := by
      rw [← add_div]
      congr 1
      linarith only [hi]
    have hh : tail t (z-θ)+θ < ((i.val:ℝ)+1)/k := s.2.2
    rw [hI] at hh
    linarith only [hY,hOrd,hd,hh,hSlack]
  refine ⟨Hᶜ,(isOpen_bridgeHeightExceedance _ _).measurableSet.compl,?_,?_⟩
  · rw [compl_compl,← hU]
    exact hCmp.trans (mul_le_mul_of_nonneg_left hH' ENNReal.toReal_nonneg)
  rintro p ⟨hp,hOrd⟩ t z
  let x (i : Fin n) := p i t/S
  have hx : Antitone x := by
    intro i j hij
    rcases hij.eq_or_lt with he | hlt
    · simp [he]
    · exact div_le_div_of_nonneg_right ((mem_freeBridgeOrdered.mp hOrd t i j hlt).le) hS.le
  by_contra! h
  have hNeed : 0 ≤ tail t (z-θ)+θ := by linarith only [hTailPos t (z-θ),hSlack,hη,hβ]
  obtain ⟨i,hi,hI⟩ := exists_rank_of_positive_tallEmpiricalTail hk hx (hNeed.trans_lt h)
  rw [hI] at h
  have hid : d ≤ i.val := by
    by_contra! hi
    have hh : ((i.val:ℝ)+1)/k ≤ (d:ℝ)/k := by
      apply div_le_div_of_nonneg_right _ hk'.le
      exact_mod_cast (show i.val+1 ≤ d from hi)
    linarith only [hh,h,hd,hTailPos t (z-θ),hSlack,hβ]
  let s : V := ⟨(t,z,i),hid,h⟩
  have hp' : p ∈ H := by
    apply mem_iUnion.mpr
    refine ⟨s,?_⟩
    have hh : z*S ≤ p i t := (le_div_iff₀ hS).mp hi
    change S*(z-γ) < p i t
    nlinarith only [hh,mul_pos hS hγ]
  exact hp hp'

end

end AggarwalHuang
