import AggarwalHuang.FreeBridgeRankComparison
import AggarwalHuang.TallRectangleEmpirical

/-!
# Deterministic rank and tail comparisons for Proposition 16.3

The empirical atom weight `1/k` makes a vertical tail tolerance
`η` equivalent to discarding at most `floor (η k)` ranks. The
horizontal tolerance shifts the heights by the same amount.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

/-- The upper Lévy comparison of the endpoints gives the rank
inequality used to compare the two Brownian bridge ensembles. -/
theorem tallEmpiricalRank_le_of_tail {N k : ℕ} {x y : Fin N → ℝ} {η : ℝ}
    (hk : 0 < k) (hX : Antitone x) (hY : Antitone y)
    (hTail : ∀ z : ℝ, tallEmpiricalTail k x z ≤ tallEmpiricalTail k y (z-η)+η) :
    let d := ⌊η*(k:ℝ)⌋₊
    ∀ i : Fin N, d ≤ i.val → x i ≤ y (shiftedBridgeRank d i)+η := by
  dsimp only
  let d := ⌊η*(k:ℝ)⌋₊
  intro i hi
  let j := shiftedBridgeRank d i
  by_contra! h
  have hLo := tallEmpiricalTail_lower (k := k) hX i le_rfl
  have hHi := tallEmpiricalTail_upper (k := k) hY j (show y j < x i-η by linarith only [h])
  have hh := hTail (x i)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hIndex : (j.val:ℝ)+(d:ℝ) = (i.val:ℝ) := by
    unfold j shiftedBridgeRank
    dsimp only
    rw [Nat.cast_sub hi,sub_add_cancel]
  have hE : ((d:ℝ)+1)/(k:ℝ) =
      (((i.val:ℝ)+1)/(k:ℝ)) - ((j.val:ℝ)/(k:ℝ)) := by
    rw [← sub_div]
    congr 1
    linarith only [hIndex]
  have hRank : ((d:ℝ)+1)/(k:ℝ) ≤ η := by
    rw [hE]
    linarith only [hLo,hHi,hh]
  have hFloor : η*(k:ℝ) < (d:ℝ)+1 := Nat.lt_floor_add_one _
  exact hFloor.not_ge ((div_le_iff₀ hk').mp hRank)

/-- The shifted pointwise comparison of two descending snapshots
implies the comparison of their empirical tails. -/
theorem tallEmpiricalTail_le_of_rank {N k d : ℕ} {x y : Fin N → ℝ} {η : ℝ}
    (hk : 0 < k) (hX : Antitone x) (hY : Antitone y)
    (hRank : ∀ i : Fin N, d ≤ i.val → x i ≤ y (shiftedBridgeRank d i)+η) :
    ∀ z : ℝ, tallEmpiricalTail k x z ≤ tallEmpiricalTail k y (z-η)+(d:ℝ)/k := by
  classical
  intro z
  let m := (Finset.univ.filter fun i : Fin N => z ≤ x i).card
  have hmN : m ≤ N := by
    have h := Finset.card_le_card (Finset.filter_subset (fun i : Fin N => z ≤ x i) Finset.univ)
    simpa [m] using h
  have hTx : tallEmpiricalTail k x z = (m:ℝ)/k := rfl
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  by_cases hm : m ≤ d
  · have hTy : 0 ≤ tallEmpiricalTail k y (z-η) := by unfold tallEmpiricalTail; positivity
    rw [hTx]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hm) hk'.le).trans
      (le_add_of_nonneg_left hTy)
  let i : Fin N := ⟨m-1,by omega⟩
  let j := shiftedBridgeRank d i
  have hiM : i.val+1 = m := Nat.sub_add_cancel (by omega)
  have hiD : d ≤ i.val := by omega
  have hZ : z ≤ x i := by
    by_contra! h
    have he := tallEmpiricalTail_upper (k := k) hX i h
    rw [hTx] at he
    have hh := (div_le_div_iff_of_pos_right hk').mp he
    have hN : m ≤ i.val := by exact_mod_cast hh
    omega
  have hYz : z-η ≤ y j := by
    have hh := hRank i hiD
    change x i ≤ y j+η at hh
    linarith only [hZ,hh]
  have hTy := tallEmpiricalTail_lower (k := k) hY j hYz
  have hI : (j.val:ℝ)+(d:ℝ) = (i.val:ℝ) := by
    unfold j shiftedBridgeRank
    dsimp only
    rw [Nat.cast_sub hiD,sub_add_cancel]
  have hSum : ((j.val:ℝ)+1)/(k:ℝ) + (d:ℝ)/(k:ℝ) = (m:ℝ)/k := by
    rw [← add_div]
    congr 1
    have hh : (i.val:ℝ)+1 = (m:ℝ) := by exact_mod_cast hiM
    linarith only [hI,hh]
  rw [hTx,← hSum]
  exact add_le_add_left hTy _

end

end AggarwalHuang
