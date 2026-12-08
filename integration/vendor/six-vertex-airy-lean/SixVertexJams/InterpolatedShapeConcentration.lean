import SixVertexJams.ArcticShapeConcentration
import SixVertexJams.TopLineInterpolation

namespace SixVertexJams.WindowLowerTail

open Set Spectral Filter
open scoped Topology

noncomputable section

/-- A macroscopic shape error at a point of the interpolated top curve. -/
def interpolatedShapeDeviation (P : Parameters) {n : ℕ} (I : Set ℝ) (ε : ℝ)
    (σ : Configuration (n + 1)) : Prop :=
  ∃ y ∈ I, ε < |outerInterpolation σ ((n + 1 : ℝ) * y) / (n + 1 : ℝ) - arcticGraph P y|

/-- A uniform interpolation error on the interior interval requires an error
at an integer row in the larger interval. -/
theorem interpolatedShapeDeviation_implies_integer (P : Parameters) {n : ℕ}
    {a b δ ε L : ℝ} (hI : Icc a b ⊆ arcticHeightRange P) (hδ : 0 ≤ δ)
    (hStep : 1 / (n + 1 : ℝ) ≤ δ) (hL : 0 ≤ L)
    (hV : ∀ y ∈ Icc a b, |deriv (arcticGraph P) y| ≤ L)
    (ha : 0 < a) (hb : b < 1) (hSmall : L / (n + 1 : ℝ) ≤ ε / 2)
    (σ : Configuration (n + 1)) :
    interpolatedShapeDeviation P (Icc (a + δ) (b - δ)) ε σ →
      integerShapeDeviation P (Icc a b) (ε / 2) σ := by
  rintro ⟨y, hy, hBad⟩
  by_contra! hNo
  let N : ℝ := n + 1
  let r := N * y
  let s := ⌊r⌋₊
  have hN : 0 < N := by positivity
  have hy0 : 0 ≤ y := by linarith only [ha, hy.1, hδ]
  have hr : 0 ≤ r := mul_nonneg hN.le hy0
  have hyI : y ∈ Icc a b := ⟨by linarith only [hy.1, hδ], by linarith only [hy.2, hδ]⟩
  obtain ⟨⟨hs, ht⟩, hsY, htY⟩ := bracketRowsAtHeight ha hb hδ hy hStep
  let j₀ : Fin (n + 1) := ⟨s - 1, by change s + 1 ≤ n + 1 at ht; omega⟩
  let j₁ : Fin (n + 1) := ⟨s, ht⟩
  have hj₀ : j₀.val + 1 = s := Nat.sub_add_cancel hs
  have hNo' (j : Fin (n + 1)) (hj : ((j.val + 1 : ℕ) : ℝ) / N ∈ Icc a b) :
      |(outerPosition σ (j.val + 1) : ℝ) - N * arcticGraph P (((j.val + 1 : ℕ) : ℝ) / N)| ≤
        (ε / 2) * N := by
    have hEq : (outerPosition σ (j.val + 1) : ℝ) / N -
        arcticGraph P (((j.val + 1 : ℕ) : ℝ) / N) =
        ((outerPosition σ (j.val + 1) : ℝ) - N * arcticGraph P (((j.val + 1 : ℕ) : ℝ) / N)) / N := by
      field_simp
    have h := show ¬ε / 2 < |(outerPosition σ (j.val + 1) : ℝ) / N -
        arcticGraph P (((j.val + 1 : ℕ) : ℝ) / N)| from
      fun hh => hNo ⟨j, hj, hh⟩
    rw [hEq, abs_div, abs_of_pos hN, not_lt] at h
    exact (div_le_iff₀ hN).mp h
  have hNear (k : ℕ) (hK : (k : ℝ) / N ∈ Icc a b)
      (hRound : |(k : ℝ) - r| ≤ 1) :
      |N * arcticGraph P ((k : ℝ) / N) - N * arcticGraph P y| ≤ L := by
    have hyR : y = r / N := by unfold r; field_simp
    have h := arcticGraph_abs_sub_le P hI hV hK hyI
    rw [hyR, ← sub_div, abs_div, abs_of_pos hN] at h
    rw [← mul_sub, abs_mul, abs_of_pos hN, hyR]
    calc
      _ ≤ N * (L * (|(k : ℝ) - r| / N)) := mul_le_mul_of_nonneg_left h hN.le
      _ = L * |(k : ℝ) - r| := by field_simp
      _ ≤ L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hRound hL
  have hT0 : |(s : ℝ) - r| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one r], by linarith [Nat.floor_le hr]⟩
  have hT1 : |((s + 1 : ℕ) : ℝ) - r| ≤ 1 := by
    push_cast
    exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one r], by linarith [Nat.floor_le hr]⟩
  have hAbs (k : ℕ) (h0 :
      |(outerPosition σ k : ℝ) - N * arcticGraph P ((k : ℝ) / N)| ≤ (ε / 2) * N)
      (h1 : |N * arcticGraph P ((k : ℝ) / N) - N * arcticGraph P y| ≤ L) :
      |(outerPosition σ k : ℝ) - N * arcticGraph P y| ≤ ε * N := by
    refine (abs_sub_le _ (N * arcticGraph P ((k : ℝ) / N)) _).trans ?_
    have hL' := (div_le_iff₀ hN).mp hSmall
    linarith only [h0, h1, hL']
  have hB := outerInterpolation_abs_le σ hr
    (hAbs s (by simpa only [hj₀] using hNo' j₀ (by simpa only [hj₀] using hsY))
      (hNear s hsY hT0))
    (hAbs (s + 1) (hNo' j₁ htY) (hNear (s + 1) htY hT1))
  have hEq : outerInterpolation σ r / N - arcticGraph P y =
      (outerInterpolation σ r - N * arcticGraph P y) / N := by field_simp
  change ε < |outerInterpolation σ r / N - arcticGraph P y| at hBad
  rw [hEq, abs_div, abs_of_pos hN, lt_div_iff₀ hN] at hBad
  exact (not_lt_of_ge hB) hBad

/-- Interpolated shape convergence in probability on an interior compact
interval, as in Corollary 5.8. -/
theorem interpolatedShapeDeviation_tendsto_zero (P : Parameters)
    {a b δ ε : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ arcticHeightRange P)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hRows : Tendsto (fun n : ℕ => probabilityOnConfigurations P.weights
      (integerShapeDeviation (n := n) P (Icc a b) (ε / 2))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => probabilityOnConfigurations P.weights
      (interpolatedShapeDeviation (n := n) P (Icc (a + δ) (b - δ)) ε)) atTop (𝓝 0) := by
  have ha := (hI (left_mem_Icc.mpr hab)).1
  have hb : b < 1 := by
    have h := (hI (right_mem_Icc.mpr hab)).2
    linarith only [h, (lowerEndpointAbscissa_pos_lt_one P).1]
  obtain ⟨L, hL, hV⟩ := exists_arcticGraph_lipschitz_bound P hab hI
  have hN : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRows
  · exact Filter.Eventually.of_forall (fun n => by
      classical
      rw [probabilityOnConfigurations_eq_sum]
      exact Finset.sum_nonneg fun σ _ => ite_nonneg (Configuration.probability_pos P.weights σ).le le_rfl)
  · filter_upwards [hN.eventually_ge_atTop (1 / δ), hN.eventually_ge_atTop (L / (ε / 2))] with n hδN hεN
    have hp : 0 < (n + 1 : ℝ) := by positivity
    have hStep : 1 / (n + 1 : ℝ) ≤ δ := by
      apply (div_le_iff₀ hp).mpr
      have h := (div_le_iff₀ hδ).mp hδN
      linarith only [h]
    have hSmall : L / (n + 1 : ℝ) ≤ ε / 2 := by
      apply (div_le_iff₀ hp).mpr
      have h := (div_le_iff₀ (half_pos hε)).mp hεN
      linarith only [h]
    exact probabilityOnConfigurations_mono P.weights
      (fun σ => interpolatedShapeDeviation_implies_integer P hI hδ.le hStep hL.le hV ha hb hSmall σ)

end

end SixVertexJams.WindowLowerTail
