import AggarwalHuang.GUECountConcentration
import Mathlib.Order.Interval.Finset.Fin

/-!
# Ordered GUE eigenvalues from Hermite count bounds
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem gueCountAbove_eq_card_filter {ι : Type*} [Fintype ι] (s : ℝ) (x : ι → ℝ) :
    gueCountAbove s x = (Finset.univ.filter fun j => s < x j).card := by
  classical
  rw [Finset.card_filter]
  rfl

theorem rank_succ_le_gueCountAbove {n : ℕ} {x : Fin n → ℝ} (hx : Antitone x)
    {s : ℝ} {i : Fin n} (hi : s < x i) : i.val+1 ≤ gueCountAbove s x := by
  classical
  rw [gueCountAbove_eq_card_filter, ← Fin.card_Iic]
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.trans_le (hx (Finset.mem_Iic.mp hj))⟩

theorem gueCountAbove_le_rank {n : ℕ} {x : Fin n → ℝ} (hx : Antitone x)
    {s : ℝ} {i : Fin n} (hi : x i ≤ s) : gueCountAbove s x ≤ i.val := by
  classical
  rw [gueCountAbove_eq_card_filter, ← Fin.card_Iio]
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_Iio.mpr (lt_of_not_ge fun h => (not_lt_of_ge ((hx h).trans hi))
    (Finset.mem_filter.mp hj).2)

/-- Two half-line count estimates give a two-sided bound on a decreasingly ordered GUE eigenvalue. -/
theorem standardGUE_rank_tail_of_count {n : ℕ} (i : Fin (Fintype.card (Fin n)))
    (γ ε rPlus rMinus : ℝ)
    (hPlus : (gueCountGram n (γ+ε)).trace+rPlus ≤ (i.val:ℝ)+1)
    (hMinus : (i.val:ℝ)+rMinus ≤ (gueCountGram n (γ-ε)).trace) :
    standardGaussianCoordinates (HermitianCoordinate n)
      {z | ε < |sortedEigenvalues (hermitianOfCoordinates z) i-γ|} ≤
      ENNReal.ofReal (Real.exp (gueCountVarianceProxy n (γ+ε)-rPlus)) +
        ENNReal.ofReal (Real.exp (gueCountVarianceProxy n (γ-ε)-rMinus)) := by
  let X (z : HermitianCoordinate n → ℝ) := sortedEigenvalues (hermitianOfCoordinates z)
  let EPlus : Set (HermitianCoordinate n → ℝ) := {z |
    rPlus ≤ (gueCountAbove (γ+ε) (X z):ℝ)-(gueCountGram n (γ+ε)).trace}
  let EMinus : Set (HermitianCoordinate n → ℝ) := {z |
    (gueCountAbove (γ-ε) (X z):ℝ)-(gueCountGram n (γ-ε)).trace ≤ -rMinus}
  have hSub : {z | ε < |X z i-γ|} ⊆ EPlus ∪ EMinus := by
    intro z hz
    change ε < |X z i-γ| at hz
    rw [lt_abs] at hz
    rcases hz with hz | hz
    · left
      change rPlus ≤ (gueCountAbove (γ+ε) (X z):ℝ)-(gueCountGram n (γ+ε)).trace
      have hN := rank_succ_le_gueCountAbove (sortedEigenvalues_antitone (hermitianOfCoordinates z))
        (show γ+ε < X z i by linarith)
      have hR : (i.val:ℝ)+1 ≤ (gueCountAbove (γ+ε) (X z):ℝ) := by exact_mod_cast hN
      linarith
    · right
      change (gueCountAbove (γ-ε) (X z):ℝ)-(gueCountGram n (γ-ε)).trace ≤ -rMinus
      have hN := gueCountAbove_le_rank (sortedEigenvalues_antitone (hermitianOfCoordinates z))
        (show X z i ≤ γ-ε by linarith)
      have hR : (gueCountAbove (γ-ε) (X z):ℝ) ≤ (i.val:ℝ) := by exact_mod_cast hN
      linarith
  refine (measure_mono hSub).trans ((measure_union_le EPlus EMinus).trans (add_le_add ?_ ?_))
  · exact standardGUE_countAbove_upper_deviation n (γ+ε) rPlus
  · exact standardGUE_countAbove_lower_deviation n (γ-ε) rMinus

end
end AggarwalHuang
