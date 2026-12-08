import AHPortCompat
import AggarwalHuang.BridgeSecondMoment
import AggarwalHuang.FreeBridgeHeightComparison
import AggarwalHuang.FreeBridgeProfileQuantileRegularity
import AggarwalHuang.FreeBridgeProposition112Unconditional
import AggarwalHuang.FiniteClassicalLocationBracketEquivalence
import AggarwalHuang.SpatialCoarseSlopeLimit
import AggarwalHuang.SpatialProfileMonotoneCoupling
import AggarwalHuang.QuantileDerivativeBounds
import AggarwalHuang.TimeScaleGibbs

/-!
# Section 15 fixed-time spatial quantile assembly

This module proves the downstream assembly pipeline for Section 15:
1. Range-restricted coarse quantile slope from `onScaleGapEvent` (requiring
   rank brackets only on `[a/2, b + a/2]`, avoiding small-rank boundary issues
   and restricting the coupling index set to `Fin (5 * n)`).
2. Pointwise deterministic derivation of `HasSpatialQuantileApproximation`
   from random-source Proposition 11.2 brackets, coarse gaps, and Stieltjes
   quantile regularity.
3. An open-ball measurability wrapper for `HasSpatialQuantileApproximation`
   so Brownian Gibbs conditioning applies without measurable selection.
4. Conditional wall-bridge failure bound combining `BridgeSecondMoment`,
   `exists_freeBridge_below_wall`, and `SpatialProfileMonotoneCoupling`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology

noncomputable section

private theorem rpow_two_thirds_sub_le' {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hxy : x ≤ y) :
    y ^ (2 / 3 : ℝ) - x ^ (2 / 3 : ℝ) ≤ ((2 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ))) * (y - x) := by
  have hDeriv (z : ℝ) (hz : z ∈ Ici a) :
      HasDerivAt (fun w : ℝ => w ^ (2 / 3 : ℝ)) ((2 / 3 : ℝ) * z ^ (-(1 / 3 : ℝ))) z := by
    have hp : 0 < z := ha.trans_le hz
    convert Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl hp.ne') using 2
    norm_num
  have hBound (z : ℝ) (hz : z ∈ Ici a) :
      ‖deriv (fun w : ℝ => w ^ (2 / 3 : ℝ)) z‖ ≤ (2 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ)) := by
    rw [(hDeriv z hz).deriv, Real.norm_of_nonneg
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (ha.le.trans hz) _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hz (by norm_num)) (by norm_num)
  have h := (convex_Ici a).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hDeriv z hz).differentiableAt) hBound hx (hx.trans hxy)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.mpr hxy)] at h
  exact (le_abs_self _).trans h

/-- For a compactly supported finite measure `ν` with positive total mass,
`upperTailQuantile (fun s => ν.real (Ici s))` is antitone on `(0, ν.real univ)`. -/
theorem upperTailQuantile_antitoneOn_Ioo {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a b : ℝ} (hSupp : ν (Icc a b)ᶜ = 0) (hMass : 0 < ν.real univ) :
    AntitoneOn (upperTailQuantile (fun s => ν.real (Ici s))) (Ioo 0 (ν.real univ)) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hBdd₁ : BddAbove {z : ℝ | r₁ ≤ ν.real (Ici z)} :=
    bddAbove_upperTailQuantile_level (measure_ne_top ν univ) hr₁.1
  have hNe₂ : ({z : ℝ | r₂ ≤ ν.real (Ici z)}).Nonempty := by
    refine ⟨a, ?_⟩
    have hSub : Icc a b ⊆ Ici a := fun x hx => hx.1
    have hCompl : (Ici a)ᶜ ⊆ (Icc a b)ᶜ := compl_subset_compl.mpr hSub
    have hZero : ν (Ici a)ᶜ = 0 := measure_mono_null hCompl hSupp
    have hEq : ν (Ici a) = ν univ := by
      have hAdd := measure_add_measure_compl (μ := ν) (s := Ici a) measurableSet_Ici
      rw [hZero, add_zero] at hAdd
      exact hAdd
    have hReal : ν.real (Ici a) = ν.real univ := by
      simp only [Measure.real, hEq]
    show r₂ ≤ ν.real (Ici a)
    rw [hReal]
    exact hr₂.2.le
  exact csSup_le_csSup hBdd₁ hNe₂ fun z hz => hle.trans hz

/-- Range-restricted version of `abs_quantile_sub_le_of_rank_brackets`:
requires `AntitoneOn γ` and rank brackets only on `[a/2, M_cap / n]`. -/
theorem abs_quantile_sub_le_of_rank_brackets_range
    {n M_cap : ℕ} (hn : 0 < n) {a y z R w e E : ℝ}
    (ha : 0 < a) (haY : a ≤ y) (hyz : y ≤ z)
    (hR : 0 ≤ R) (hw : 0 ≤ w)
    (hMargin : w + 1 / (n : ℝ) ≤ a / 2)
    (hCap : z + w + 1 / (n : ℝ) ≤ (M_cap : ℝ) / (n : ℝ))
    {x : ℕ → ℝ} {γ : ℝ → ℝ}
    (hγ : AntitoneOn γ (Icc (a / 2) ((M_cap : ℝ) / (n : ℝ))))
    (hRank : ∀ j : ℕ, a / 2 ≤ (j : ℝ) / (n : ℝ) → j ≤ M_cap →
      γ ((j : ℝ) / (n : ℝ) + w) - e ≤ x j ∧ x j ≤ γ ((j : ℝ) / (n : ℝ) - w) + e)
    (hGap : ∀ i j : ℕ, 0 < i → i ≤ j → j ≤ M_cap → a / 2 ≤ (i : ℝ) / (n : ℝ) →
      x i - x j ≤ R * (((j : ℝ) / (n : ℝ)) ^ (2 / 3 : ℝ) - ((i : ℝ) / (n : ℝ)) ^ (2 / 3 : ℝ)) + E) :
    |γ y - γ z| ≤ R * ((2 / 3 : ℝ) * (a / 2) ^ (-(1 / 3 : ℝ))) * (z - y + 2 * w + 2 / (n : ℝ)) +
      E + 2 * e := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ (y - w) * (n : ℝ) :=
    mul_nonneg (by linarith only [ha, haY, hw, hMargin, show 0 < 1 / (n : ℝ) by positivity]) hn'.le
  let i := ⌊(y - w) * (n : ℝ)⌋₊
  let j := ⌈(z + w) * (n : ℝ)⌉₊
  let u := (i : ℝ) / (n : ℝ)
  let v := (j : ℝ) / (n : ℝ)
  have hI₀ := Nat.floor_le h0
  have hI₁ := Nat.lt_floor_add_one ((y - w) * (n : ℝ))
  have hJ₀ := Nat.le_ceil ((z + w) * (n : ℝ))
  have hJ₁ := Nat.ceil_lt_add_one (show 0 ≤ (z + w) * (n : ℝ) from
    mul_nonneg (by linarith only [ha, haY, hyz, hw]) hn'.le)
  have hu : u ≤ y - w := (div_le_iff₀ hn').mpr hI₀
  have hu' : y - w - 1 / (n : ℝ) ≤ u := by
    apply (le_div_iff₀ hn').mpr
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [hI₁]
  have hv : z + w ≤ v := (le_div_iff₀ hn').mpr hJ₀
  have hv' : v ≤ z + w + 1 / (n : ℝ) := by
    apply (div_le_iff₀ hn').mpr
    rw [add_mul, div_mul_cancel₀ _ hn'.ne']
    exact hJ₁.le
  have hu₀ : a / 2 ≤ u := by linarith only [hu', haY, hMargin]
  have huv : u ≤ v := by linarith only [hu, hv, hyz, hw]
  have hi : 0 < i :=
    Nat.cast_pos.mp ((div_pos_iff_of_pos_right hn').1 ((half_pos ha).trans_le hu₀))
  have hij : i ≤ j := Nat.cast_le.mp ((div_le_div_iff_of_pos_right hn').mp huv)
  have hvCap : v ≤ (M_cap : ℝ) / (n : ℝ) := hv'.trans hCap
  have hj : j ≤ M_cap := Nat.cast_le.mp ((div_le_div_iff_of_pos_right hn').mp hvCap)
  have hInvPos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hyMem : y ∈ Icc (a / 2) ((M_cap : ℝ) / (n : ℝ)) :=
    ⟨by linarith only [ha, haY], by linarith only [hyz, hw, hInvPos, hCap]⟩
  have hzMem : z ∈ Icc (a / 2) ((M_cap : ℝ) / (n : ℝ)) :=
    ⟨by linarith only [ha, haY, hyz], by linarith only [hw, hInvPos, hCap]⟩
  have huwMem : u + w ∈ Icc (a / 2) ((M_cap : ℝ) / (n : ℝ)) :=
    ⟨by linarith only [hu₀, hw], (by linarith only [hu] : u + w ≤ y).trans hyMem.2⟩
  have hvwMem : v - w ∈ Icc (a / 2) ((M_cap : ℝ) / (n : ℝ)) :=
    ⟨hzMem.1.trans (by linarith only [hv]), by linarith only [hvCap, hw]⟩
  have hUpper : γ y ≤ x i + e := by
    have h := hγ huwMem hyMem (show u + w ≤ y by linarith only [hu])
    linarith only [h, (hRank i hu₀ (hij.trans hj)).1]
  have hLower : x j - e ≤ γ z := by
    have h := hγ hzMem hvwMem (show z ≤ v - w by linarith only [hv])
    linarith only [h, (hRank j (hu₀.trans huv) hj).2]
  have hD : v - u ≤ z - y + 2 * w + 2 / (n : ℝ) := by
    linarith only [hv', hu', show (2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring]
  have hS := rpow_two_thirds_sub_le' (half_pos ha) hu₀ huv
  have hL := mul_le_mul_of_nonneg_left
    (hS.trans (mul_le_mul_of_nonneg_left hD (by positivity))) hR
  rw [abs_of_nonneg (sub_nonneg.mpr (hγ hyMem hzMem hyz))]
  rw [← mul_assoc] at hL
  linarith only [hGap i j hi hij hj hu₀, hUpper, hLower, hL]

private theorem eventually_rankShift_le' (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (H * Real.log ((m : ℝ) + 1)) ^ 6 / ((m : ℝ) + 1) ≤ ε := by
  let c := ε / (1 + H ^ 6)
  have hH : 0 ≤ H ^ 6 := Even.pow_nonneg (by decide : Even 6) H
  have hc : 0 < c := div_pos hε (by linarith only [hH])
  have hN : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hLog := hN.eventually ((isLittleO_log_rpow_rpow_atTop (s := 1) 6 zero_lt_one).bound hc)
  filter_upwards [hLog] with m hm
  let n := (m : ℝ) + 1
  have hn : 0 < n := by dsimp only [n]; positivity
  have hn₁ : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  change ‖Real.log n ^ (6 : ℝ)‖ ≤ c * ‖n ^ (1 : ℝ)‖ at hm
  rw [Real.rpow_one, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hn₁) _), Real.norm_of_nonneg hn.le] at hm
  change (H * Real.log n) ^ 6 / n ≤ ε
  rw [mul_pow]
  apply (div_le_iff₀ hn).mpr
  have hh : H ^ 6 * c ≤ ε := by
    dsimp only [c]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 1 + H ^ 6 by linarith only [hH])).mpr
    linarith only [hε]
  exact (mul_le_mul_of_nonneg_left hm hH).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh hn.le)

/-- Range-restricted version of `eventually_coarse_quantile_slope_of_onScaleGap`:
takes normalized heights `x : Fin (5 * n) → ℝ` with an on-scale gap bound on
`Fin (5 * n)`, and `AntitoneOn γ (Icc (1/8) 5)`, yielding coarse Lipschitz
control of `γ` on `Icc (1/4) 4`. -/
theorem eventually_coarse_quantile_slope_of_gaps_five
    {R P D₀ : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D₀) (H : ℝ) :
    ∃ W > 1, ∀ᶠ m : ℕ in atTop,
      let n := m + 1
      let w := (H * Real.log (n : ℝ)) ^ 6 / (n : ℝ)
      let e := D₀ / (n : ℝ) ^ 2
      ∀ (N : ℕ), 5 * n ≤ N → Real.log (N : ℝ) ≤ P * Real.log (n : ℝ) →
        ∀ (x : Fin (5 * n) → ℝ) (γ : ℝ → ℝ),
          AntitoneOn γ (Icc (1 / 8 : ℝ) 5) →
          (∀ (i j : Fin (5 * n)), i < j →
            x i - x j ≤ R * ((((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) -
              (((i.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ)) +
              (Real.log (N : ℝ)) ^ 25 / (n : ℝ) * ((((i.val : ℝ) + 1) / (n : ℝ)) ^ (-(1 / 3 : ℝ)))) →
          (∀ j : Fin (5 * n), 1 / 8 ≤ ((j.val : ℝ) + 1) / (n : ℝ) →
            γ (((j.val : ℝ) + 1) / (n : ℝ) + w) - e ≤ x j ∧
            x j ≤ γ (((j.val : ℝ) + 1) / (n : ℝ) - w) + e) →
          ∀ y z : ℝ, 1 / 4 ≤ y → z ≤ 4 → (Real.log (n : ℝ)) ^ 50 / (n : ℝ) ≤ z - y →
            |γ y - γ z| ≤ W * |z - y| := by
  let a : ℝ := 1 / 4
  let b : ℝ := 4
  have ha : 0 < a := by norm_num [a]
  let B := (a / 2) ^ (-(1 / 3 : ℝ))
  let A := R * ((2 / 3 : ℝ) * B)
  let W := A + 2
  let K := 2 * A * H ^ 6 + 2 * A + B * P ^ 25 + 2 * D₀
  have hB : 0 ≤ B := Real.rpow_nonneg (half_pos ha).le _
  have hA : 0 ≤ A := mul_nonneg hR (mul_nonneg (by norm_num) hB)
  refine ⟨W, by dsimp only [W]; linarith only [hA], ?_⟩
  have hN : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop (max 1 K)
  filter_upwards [hN.eventually_ge_atTop 16, hLog,
    eventually_rankShift_le' H (show 0 < a / 4 by positivity)] with m hm hLog hW
  intro n w e N hN5 hLogN x γ hγ hGapX hRank y z hy hz hSep
  have hn : 0 < n := Nat.succ_pos m
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hOne : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hLog' : max 1 K ≤ Real.log (n : ℝ) := by
    simpa only [Function.comp_apply, n, Nat.cast_add, Nat.cast_one] using hLog
  have hLog₁ : 1 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hLog'
  have hLogK : K ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hLog'
  have hm16 : (16 : ℝ) ≤ (n : ℝ) := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using hm
  have hW' : w ≤ a / 4 := by simpa only [w, n, Nat.cast_add, Nat.cast_one] using hW
  have hInv : 1 / (n : ℝ) ≤ a / 4 := by
    apply (div_le_iff₀ hn').mpr
    dsimp only [a]
    linarith only [hm16]
  have hMargin : w + 1 / (n : ℝ) ≤ a / 2 := by linarith only [hW', hInv]
  have hFiveEq : ((5 * n : ℕ) : ℝ) / (n : ℝ) = 5 := by
    push_cast; field_simp [hn'.ne']
  have hCap : z + w + 1 / (n : ℝ) ≤ ((5 * n : ℕ) : ℝ) / (n : ℝ) := by
    rw [hFiveEq]; dsimp only [a] at hMargin; linarith only [hz, hMargin]
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hSep₀ : 0 ≤ z - y := (by positivity : 0 ≤ Real.log (n : ℝ) ^ 50 / (n : ℝ)).trans hSep
  have hLogN₀ : 0 ≤ Real.log (N : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ N by omega)
  let xNat : ℕ → ℝ := fun k => if hk : 0 < k ∧ k ≤ 5 * n then x ⟨k - 1, by omega⟩ else 0
  have hRankNat : ∀ j : ℕ, a / 2 ≤ (j : ℝ) / (n : ℝ) → j ≤ 5 * n →
      γ ((j : ℝ) / (n : ℝ) + w) - e ≤ xNat j ∧ xNat j ≤ γ ((j : ℝ) / (n : ℝ) - w) + e := by
    intro j hjLo hjHi
    have hjPos : 0 < j :=
      Nat.cast_pos.mp ((div_pos_iff_of_pos_right hn').1 ((half_pos ha).trans_le hjLo))
    have hVal : xNat j = x ⟨j - 1, by omega⟩ := dif_pos ⟨hjPos, hjHi⟩
    rw [hVal]
    have hCast : (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, sub_add_cancel]
    have h := hRank ⟨j - 1, by omega⟩ (by rw [hCast]; dsimp only [a] at hjLo; linarith only [hjLo])
    simpa only [hCast] using h
  have hGapNat : ∀ i j : ℕ, 0 < i → i ≤ j → j ≤ 5 * n → a / 2 ≤ (i : ℝ) / (n : ℝ) →
      xNat i - xNat j ≤ R * (((j : ℝ) / (n : ℝ)) ^ (2 / 3 : ℝ) - ((i : ℝ) / (n : ℝ)) ^ (2 / 3 : ℝ)) +
        (Real.log (N : ℝ)) ^ 25 / (n : ℝ) * (a / 2) ^ (-(1 / 3 : ℝ)) := by
    intro i j hi hij hj hBand
    by_cases hEq : i = j
    · subst hEq
      simp only [sub_self, mul_zero, zero_add]
      exact mul_nonneg (div_nonneg (pow_nonneg hLogN₀ _) hn'.le) (Real.rpow_nonneg (half_pos ha).le _)
    · have hlt : i < j := lt_of_le_of_ne hij hEq
      dsimp only [xNat]
      rw [dif_pos ⟨hi, hij.trans hj⟩, dif_pos ⟨hi.trans_le hij, hj⟩]
      have hCastI : (((i - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, sub_add_cancel]
      have hCastJ : (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, sub_add_cancel]
      have hG := hGapX ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ (by show i - 1 < j - 1; omega)
      simp only [hCastI, hCastJ] at hG
      refine hG.trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos ha) hBand (by norm_num))
        (div_nonneg (pow_nonneg hLogN₀ _) hn'.le)) _)
  have hγ' : AntitoneOn γ (Icc (a / 2) (((5 * n : ℕ) : ℝ) / (n : ℝ))) := by
    rw [hFiveEq]
    have ha2 : a / 2 = (1 / 8 : ℝ) := by dsimp only [a]; norm_num
    rw [ha2]
    exact hγ
  have hGap := abs_quantile_sub_le_of_rank_brackets_range (M_cap := 5 * n) hn ha hy
    (sub_nonneg.mp hSep₀) hR hw hMargin hCap hγ' hRankNat hGapNat
  have hPow := pow_le_pow_left₀ hLogN₀ hLogN 25
  rw [mul_pow] at hPow
  have hRate₀ : 1 ≤ Real.log (n : ℝ) ^ 25 := one_le_pow₀ hLog₁
  have hRate₁ : Real.log (n : ℝ) ^ 6 ≤ Real.log (n : ℝ) ^ 25 :=
    pow_le_pow_right₀ hLog₁ (by decide)
  have hErr :
      A * (2 * w + 2 / (n : ℝ)) + (Real.log (N : ℝ)) ^ 25 / (n : ℝ) * B + 2 * e ≤
        K * Real.log (n : ℝ) ^ 25 / (n : ℝ) := by
    apply (le_div_iff₀ hn').mpr
    have he : (A * (2 * w + 2 / (n : ℝ)) + (Real.log (N : ℝ)) ^ 25 / (n : ℝ) * B + 2 * e) * (n : ℝ) =
        2 * A * H ^ 6 * Real.log (n : ℝ) ^ 6 + 2 * A + B * Real.log (N : ℝ) ^ 25 + (2 * D₀) / (n : ℝ) := by
      dsimp only [w, e]
      rw [mul_pow]
      field_simp [hn'.ne']
    rw [he]
    have h₁ := mul_le_mul_of_nonneg_left hRate₁ (by positivity : 0 ≤ 2 * A * H ^ 6)
    have h₂ := mul_le_mul_of_nonneg_left hRate₀ (by positivity : 0 ≤ 2 * A)
    have h₃ := mul_le_mul_of_nonneg_left hPow hB
    have h₄ : 2 * D₀ / (n : ℝ) ≤ 2 * D₀ * Real.log (n : ℝ) ^ 25 :=
      (div_le_self (by positivity) hOne).trans (le_mul_of_one_le_right (by positivity) hRate₀)
    simpa only [K, mul_one, add_mul, mul_assoc] using
      (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄)
  have hSmall : K * Real.log (n : ℝ) ^ 25 / (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 50 / (n : ℝ) := by
    apply div_le_div_of_nonneg_right _ hn'.le
    refine (mul_le_mul_of_nonneg_right hLogK (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hLog₁ (by decide)
  have hFinal := (hErr.trans hSmall).trans hSep
  rw [abs_of_nonneg hSep₀]
  change |γ y - γ z| ≤ A * (z - y + 2 * w + 2 / (n : ℝ)) + (Real.log (N : ℝ)) ^ 25 / (n : ℝ) * B + 2 * e at hGap
  dsimp only [W]
  nlinarith only [hGap, hFinal, hSep₀]

/-- Pointwise deterministic assembly: given Proposition 11.2 random-source
regularity on `ν`, coarse quantile slope, and `e / 2` closeness between the
wall row and the free row on `Fin (5 * n)`, the shifted wall block
`n .. 2n - 1` satisfies `HasSpatialQuantileApproximation C_out w (e / 2) (e / 2)`. -/
theorem hasSpatialQuantileApproximation_of_quantile_regularity
    {m : ℕ} {q_A B_loc C_quant w e : ℝ}
    (hq : 1 ≤ q_A) (hC : 0 < C_quant) (he : 0 < e)
    {γ₀ : ℝ → ℝ}
    (hSmooth : ContDiffOn ℝ ((50 : ℕ) + 1 : WithTop ℕ∞) γ₀ (Ioo (1 / 4 : ℝ) (7 / 2 : ℝ)))
    (hDeriv : ∀ j ≤ 50, ∀ y ∈ Ioo (1 / 4 : ℝ) (7 / 2 : ℝ), |iteratedDeriv (j + 1) γ₀ y| ≤ C_quant)
    {x_wall y_free : Fin (5 * (m + 1)) → ℝ}
    (hClose : ∀ i : Fin (5 * (m + 1)), |x_wall i - y_free i| ≤ e / 2)
    (hBrack : ∀ i : Fin (m + 1),
      let j : Fin (5 * (m + 1)) := ⟨(m + 1) + i.val, by omega⟩
      let γ : ℝ → ℝ := fun z => q_A * (2 * γ₀ z + B_loc)
      γ (1 + ((i.val : ℝ) + 1) / ((m : ℝ) + 1) + w) - e / 2 ≤ y_free j ∧
      y_free j ≤ γ (1 + ((i.val : ℝ) + 1) / ((m : ℝ) + 1) - w) + e / 2) :
    HasSpatialQuantileApproximation (4 * q_A * C_quant) w (e / 2) (e / 2)
      (fun i : Fin (m + 1) => x_wall ⟨(m + 1) + i.val, by omega⟩) := by
  let γ : ℝ → ℝ := fun z => q_A * (2 * γ₀ z + B_loc)
  let y_row : Fin (m + 1) → ℝ := fun i => y_free ⟨(m + 1) + i.val, by omega⟩
  have hSub3 : Ioo (1 / 3 : ℝ) 3 ⊆ Ioo (1 / 4 : ℝ) (7 / 2 : ℝ) :=
    fun z hz => ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hSmooth50 : ContDiffOn ℝ (50 : ℕ∞) γ (Ioo (1 / 3 : ℝ) 3) := by
    have hγ₀50 : ContDiffOn ℝ (50 : ℕ∞) γ₀ (Ioo (1 / 3 : ℝ) 3) :=
      (hSmooth.mono hSub3).of_le (by norm_num)
    exact contDiffOn_const.mul ((contDiffOn_const.mul hγ₀50).add contDiffOn_const)
  have hCentered0 := abs_centered_iteratedDeriv_le (n := 50) hC.le
    (show Icc (1 : ℝ) 2 ⊆ Ioo (1 / 4 : ℝ) (7 / 2 : ℝ) from
      fun z hz => ⟨by linarith only [hz.1], by linarith only [hz.2]⟩)
    (show (1 : ℝ) ∈ Icc 1 2 by norm_num) hSmooth hDeriv
  have hSubDiff : (fun r => γ r - γ 1) = (fun r => (2 * q_A) * (γ₀ r - γ₀ 1)) := by
    funext r; dsimp only [γ]; ring
  have hIterCD : ∀ k ≤ 50,
      ContDiffOn ℝ ((50 - k + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k (fun u => γ₀ u - γ₀ 1))
        (Ioo (1 / 4 : ℝ) (7 / 2 : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : ((50 - 0 + 1 : ℕ) : WithTop ℕ∞) = ((50 : ℕ) + 1 : WithTop ℕ∞) := by norm_num
      rw [h0]
      simpa only [iteratedDeriv_zero] using hSmooth.sub contDiffOn_const
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hle : (((50 - (k + 1) + 1 : ℕ) : WithTop ℕ∞) + 1) ≤ ((50 - k + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (show 50 - (k + 1) + 1 + 1 ≤ 50 - k + 1 by omega)
      exact (hprev.deriv_of_isOpen isOpen_Ioo hle).congr fun x _ => congrFun iteratedDeriv_succ x
  have hIterMul : ∀ k ≤ 50, ∀ z ∈ Ioo (1 / 4 : ℝ) (7 / 2 : ℝ),
      iteratedDeriv k (fun r => (2 * q_A) * (γ₀ r - γ₀ 1)) z =
        (2 * q_A) * iteratedDeriv k (fun r => γ₀ r - γ₀ 1) z := by
    intro k
    induction k with
    | zero => intro _ z _; simp only [iteratedDeriv_zero]
    | succ k ih =>
      intro hk z hz
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hEv : iteratedDeriv k (fun r => (2 * q_A) * (γ₀ r - γ₀ 1)) =ᶠ[𝓝 z]
          fun r => (2 * q_A) * iteratedDeriv k (fun u => γ₀ u - γ₀ 1) r :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz) fun r hr => ih (by omega) r hr
      rw [hEv.deriv_eq]
      have hCD := (hIterCD k (by omega)).contDiffAt (isOpen_Ioo.mem_nhds hz)
      have hOneLe : (1 : WithTop ℕ∞) ≤ ((50 - k + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (show 1 ≤ 50 - k + 1 by omega)
      exact deriv_const_mul _ (hCD.differentiableAt (zero_lt_one.trans_le hOneLe).ne')
  have hDerivCentered : ∀ k ≤ 50, ∀ z ∈ Icc (1 : ℝ) 2,
      |iteratedDeriv k (fun r => γ r - γ 1) z| ≤ 4 * q_A * C_quant := by
    intro k hk z hz
    have hzIn : z ∈ Ioo (1 / 4 : ℝ) (7 / 2 : ℝ) := ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    rw [hSubDiff, hIterMul k hk z hzIn, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q_A)]
    have h0 := hCentered0 k (by omega) z hz
    have hMul := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 * q_A)
    linarith only [hMul]
  have hFirst : ∀ z ∈ Icc (1 / 2 : ℝ) (5 / 2 : ℝ), |deriv γ z| ≤ 4 * q_A * C_quant := by
    intro z hz
    have hzIn : z ∈ Ioo (1 / 4 : ℝ) (7 / 2 : ℝ) := ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    have hDiff : DifferentiableAt ℝ γ₀ z :=
      (hSmooth.contDiffAt (isOpen_Ioo.mem_nhds hzIn)).differentiableAt (by norm_num)
    have hEq : deriv γ z = (2 * q_A) * deriv γ₀ z := by
      have hFun : γ = (fun r => (2 * q_A) * γ₀ r + q_A * B_loc) := by
        funext r; dsimp only [γ]; ring
      rw [hFun, deriv_add_const, deriv_const_mul _ hDiff]
    rw [hEq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q_A)]
    have h1 : |deriv γ₀ z| ≤ C_quant := by
      simpa only [zero_add, iteratedDeriv_one] using hDeriv 0 (Nat.zero_le 50) z hzIn
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * q_A)
    have hNonneg : 0 ≤ q_A * C_quant := by positivity
    linarith only [h2, hNonneg]
  refine ⟨y_row, γ, hSmooth50, hDerivCentered, hFirst, ?_, ?_, ?_⟩
  · intro i; exact hClose ⟨(m + 1) + i.val, by omega⟩
  · intro i; exact (hBrack i).1
  · intro i; exact (hBrack i).2

/-- Open-ball relaxation of `HasSpatialQuantileApproximation` on `Block N`,
ensuring measurability without measurable selection of `(y, γ)`. -/
def spatialQuantileApproxBall {m N : ℕ} (hN : 2 * (m + 1) ≤ N + 1)
    (C w e c_scale : ℝ) (τ : UnitTime) : Set (Block N) :=
  ⋃ Z₀ ∈ {Z : Block N | HasSpatialQuantileApproximation C w (e / 2) (e / 2)
      (fun i : Fin (m + 1) => c_scale * Z ⟨(m + 1) + i.val, by omega⟩ τ)},
    {Z : Block N | ∀ i : Fin (m + 1),
      |c_scale * Z ⟨(m + 1) + i.val, by omega⟩ τ -
        c_scale * Z₀ ⟨(m + 1) + i.val, by omega⟩ τ| < e / 2}

theorem isOpen_spatialQuantileApproxBall {m N : ℕ} (hN : 2 * (m + 1) ≤ N + 1)
    (C w e c_scale : ℝ) (τ : UnitTime) :
    IsOpen (spatialQuantileApproxBall hN C w e c_scale τ) := by
  refine isOpen_biUnion fun Z₀ _ => ?_
  have hEq : {Z : Block N | ∀ i : Fin (m + 1),
      |c_scale * Z ⟨(m + 1) + i.val, by omega⟩ τ -
        c_scale * Z₀ ⟨(m + 1) + i.val, by omega⟩ τ| < e / 2} =
      ⋂ i : Fin (m + 1), {Z : Block N |
        |c_scale * Z ⟨(m + 1) + i.val, by omega⟩ τ -
          c_scale * Z₀ ⟨(m + 1) + i.val, by omega⟩ τ| < e / 2} := by
    ext Z; simp only [mem_setOf_eq, mem_iInter]
  rw [hEq]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  exact ((continuous_const.mul ((continuous_eval_const τ).comp (continuous_apply _))).sub
    continuous_const).abs

theorem mem_spatialQuantileApproxBall_of_half {m N : ℕ} (hN : 2 * (m + 1) ≤ N + 1)
    {C w e c_scale : ℝ} (he : 0 < e) (τ : UnitTime) {Z : Block N}
    (hZ : HasSpatialQuantileApproximation C w (e / 2) (e / 2)
      (fun i : Fin (m + 1) => c_scale * Z ⟨(m + 1) + i.val, by omega⟩ τ)) :
    Z ∈ spatialQuantileApproxBall hN C w e c_scale τ := by
  refine mem_biUnion hZ fun i => ?_
  rw [sub_self, abs_zero]
  exact half_pos he

theorem hasSpatialQuantileApproximation_of_mem_ball {m N : ℕ} (hN : 2 * (m + 1) ≤ N + 1)
    {C w e c_scale : ℝ} (he : 0 < e) (τ : UnitTime) {Z : Block N}
    (hZ : Z ∈ spatialQuantileApproxBall hN C w e c_scale τ) :
    HasSpatialQuantileApproximation C w e e
      (fun i : Fin (m + 1) => c_scale * Z ⟨(m + 1) + i.val, by omega⟩ τ) := by
  rcases mem_iUnion₂.mp hZ with ⟨Z₀, hZ₀, hNear⟩
  rcases hZ₀ with ⟨y, γ, hSmooth, hDeriv, hFirst, hxy, hLeft, hRight⟩
  refine ⟨y, γ, hSmooth, hDeriv, hFirst, ?_, ?_, ?_⟩
  · intro i
    have h1 := (hNear i).le
    have h2 := hxy i
    have hTri := abs_sub_le
      (c_scale * Z ⟨(m + 1) + i.val, by omega⟩ τ)
      (c_scale * Z₀ ⟨(m + 1) + i.val, by omega⟩ τ)
      (y i)
    linarith only [h1, h2, hTri]
  · intro i
    have h := hLeft i
    linarith only [h, he]
  · intro i
    have h := hRight i
    linarith only [h, he]

/-- Block-level fixed-time gap event on the top `5 * (m + 1)` curves. -/
def blockFixedTimeGapEvent {m N : ℕ} (hN : 5 * (m + 1) ≤ N + 1)
    (R c_scale : ℝ) (τ : UnitTime) : Set (Block N) :=
  {Z : Block N | ∀ (i j : Fin (5 * (m + 1))), i < j →
    let n := m + 1
    let x := fun r : Fin (5 * n) => c_scale * Z ⟨r.val, by omega⟩ τ
    x i - x j ≤ R * ((((j.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ) -
      (((i.val : ℝ) + 1) / (n : ℝ)) ^ (2 / 3 : ℝ)) +
      (Real.log ((N + 1 : ℕ) : ℝ)) ^ 25 / (n : ℝ) *
        ((((i.val : ℝ) + 1) / (n : ℝ)) ^ (-(1 / 3 : ℝ)))}

theorem isClosed_blockFixedTimeGapEvent {m N : ℕ} (hN : 5 * (m + 1) ≤ N + 1)
    (R c_scale : ℝ) (τ : UnitTime) :
    IsClosed (blockFixedTimeGapEvent hN R c_scale τ) := by
  have hEq : blockFixedTimeGapEvent hN R c_scale τ =
      ⋂ (i : Fin (5 * (m + 1))), ⋂ (j : Fin (5 * (m + 1))), ⋂ (_ : i < j),
        {Z : Block N | c_scale * Z ⟨i.val, by omega⟩ τ - c_scale * Z ⟨j.val, by omega⟩ τ ≤
          R * ((((j.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) -
            (((i.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) +
          (Real.log ((N + 1 : ℕ) : ℝ)) ^ 25 / ((m + 1 : ℕ) : ℝ) *
            ((((i.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) ^ (-(1 / 3 : ℝ)))} := by
    ext Z; simp only [blockFixedTimeGapEvent, mem_setOf_eq, mem_iInter]
  rw [hEq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_le
    ((continuous_const.mul ((continuous_eval_const τ).comp (continuous_apply _))).sub
      (continuous_const.mul ((continuous_eval_const τ).comp (continuous_apply _))))
    continuous_const

/-- Coupling-based conditional failure bound: for any wall-constrained bridge `κ`
and free bridge `Q` with an approximate coupling `ν_c` on `S` and a good event
`G_fb` of `Q` such that every pair `(p_wall, p_free) ∈ G_gap × G_fb` within
`e / 2` on the top `5 * n` curves lies in `H_approx`, the failure probability of
`G_gapᶜ ∪ H_approx` under `κ` is controlled by `Q G_fbᶜ` plus the
`SpatialProfileMonotoneCoupling` expectation-transfer bound. -/
theorem wallBridge_coupling_failure_bound
    {m N : ℕ} (hN : 5 * (m + 1) ≤ N + 1)
    {x y : Fin (N + 1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (f : UnitPath)
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    {c_scale e e_approx K_wall K_free : ℝ}
    (hcPos : 0 < c_scale) (he : 0 < e) (he_approx : 0 ≤ e_approx)
    (τ : UnitTime)
    (hL2_wall : ∀ i : Fin (5 * (m + 1)),
      let κ := normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
      MemLp (fun p : Block N => p ⟨i.val, by omega⟩ τ) 2 κ ∧
      (∫ p : Block N, (p ⟨i.val, by omega⟩ τ) ^ 2 ∂κ) ≤ K_wall)
    (hL2_free : ∀ i : Fin (5 * (m + 1)),
      MemLp (fun p : Block N => p ⟨i.val, by omega⟩ τ) 2 (freeOrderedBridgeMeasure x y) ∧
      (∫ p : Block N, (p ⟨i.val, by omega⟩ τ) ^ 2 ∂freeOrderedBridgeMeasure x y) ≤ K_free)
    (ν_c : ProbabilityMeasure (Block N × Block N))
    (hνL : ν_c.toMeasure.fst = normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (hνR : ν_c.toMeasure.snd = freeOrderedBridgeMeasure x y)
    {S : Set (Block N × Block N)} (hS : MeasurableSet S)
    (hSmall : ∀ p ∈ S, ∀ i : Fin (5 * (m + 1)),
      c_scale * p.1 ⟨i.val, by omega⟩ τ - c_scale * p.2 ⟨i.val, by omega⟩ τ ≤ e_approx)
    {G_gap H_approx G_fb : Set (Block N)}
    (hH_meas : MeasurableSet H_approx) (hGgap_meas : MeasurableSet G_gap) (hGfb_meas : MeasurableSet G_fb)
    (hImply : ∀ p_wall p_free : Block N,
      p_wall ∈ G_gap → p_free ∈ G_fb →
      (∀ i : Fin (5 * (m + 1)),
        |c_scale * p_wall ⟨i.val, by omega⟩ τ - c_scale * p_free ⟨i.val, by omega⟩ τ| ≤ e / 2) →
      p_wall ∈ H_approx) :
    let κ := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
    let K_tot := 2 * c_scale ^ 2 * (K_wall + K_free)
    κ (G_gapᶜ ∪ H_approx)ᶜ ≤
      freeOrderedBridgeMeasure x y G_fbᶜ +
      ENNReal.ofReal (((5 * (m + 1) : ℕ) : ℝ) *
        ((e_approx + Real.sqrt (ν_c.toMeasure.real Sᶜ) * Real.sqrt K_tot) / (e / 2))) := by
  intro κ K_tot
  have hEmeas : MeasurableSet (unitBridgeAvoidanceEvent (n := N + 1)
      (fun t => (f t : EReal)) (fun _ => ⊤)) :=
    measurableSet_unitBridgeAvoidanceEvent
      (continuous_coe_real_ereal.comp f.continuous) continuous_const
  haveI : IsProbabilityMeasure κ := ⟨by
    dsimp only [κ, normalizedRestriction]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hP.ne' (measure_ne_top _ _)]⟩
  letI : IsProbabilityMeasure (freeOrderedBridgeMeasure x y) :=
    freeOrderedBridgeMeasure_isProbability hx hy
  obtain ⟨ρ_mon, hρL, hρR, hρOrd⟩ := exists_freeBridge_below_wall hx hy f hP
  let μ_c : Measure (Block N × Block N) := ρ_mon.toMeasure.map Prod.swap
  haveI : IsProbabilityMeasure μ_c := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  have hμL : μ_c.map Prod.fst = κ := by
    dsimp only [μ_c]
    rw [Measure.map_map measurable_fst measurable_swap]
    exact hρR
  have hμR : μ_c.map Prod.snd = freeOrderedBridgeMeasure x y := by
    dsimp only [μ_c]
    rw [Measure.map_map measurable_snd measurable_swap]
    exact hρL
  have hνL' : ν_c.toMeasure.map Prod.fst = κ := hνL
  have hνR' : ν_c.toMeasure.map Prod.snd = freeOrderedBridgeMeasure x y := hνR
  let obs (i : Fin (5 * (m + 1))) (p : Block N) : ℝ := c_scale * p ⟨i.val, by omega⟩ τ
  have hObsMeas (i : Fin (5 * (m + 1))) : Measurable (obs i) :=
    measurable_const.mul ((continuous_eval_const τ).comp (continuous_apply _)).measurable
  have hObsWallMem (i : Fin (5 * (m + 1))) : MemLp (obs i) 2 κ :=
    (hL2_wall i).1.const_mul c_scale
  have hObsFreeMem (i : Fin (5 * (m + 1))) : MemLp (obs i) 2 (freeOrderedBridgeMeasure x y) :=
    (hL2_free i).1.const_mul c_scale
  have hObsWallInt (i : Fin (5 * (m + 1))) : Integrable (obs i) (μ_c.map Prod.fst) := by
    rw [hμL]; exact (hObsWallMem i).integrable (by norm_num)
  have hObsFreeInt (i : Fin (5 * (m + 1))) : Integrable (obs i) (μ_c.map Prod.snd) := by
    rw [hμR]; exact (hObsFreeMem i).integrable (by norm_num)
  have hOrder (i : Fin (5 * (m + 1))) : ∀ᵐ p ∂μ_c, obs i p.2 ≤ obs i p.1 := by
    dsimp only [μ_c]
    rw [ae_map_iff measurable_swap.aemeasurable]
    · filter_upwards [hρOrd] with p hp
      exact mul_le_mul_of_nonneg_left (hp ⟨i.val, by omega⟩ τ) hcPos.le
    · exact measurableSet_le ((hObsMeas i).comp measurable_snd) ((hObsMeas i).comp measurable_fst)
  have hL2Diff (i : Fin (5 * (m + 1))) : MemLp (fun p : Block N × Block N => obs i p.1 - obs i p.2) 2 ν_c.toMeasure := by
    have h1 : MemLp (fun p : Block N × Block N => obs i p.1) 2 ν_c.toMeasure := by
      have h := (hObsWallMem i).comp_measurePreserving
        (show MeasurePreserving Prod.fst ν_c.toMeasure κ from ⟨measurable_fst, hνL'⟩)
      exact h
    have h2 : MemLp (fun p : Block N × Block N => obs i p.2) 2 ν_c.toMeasure := by
      have h := (hObsFreeMem i).comp_measurePreserving
        (show MeasurePreserving Prod.snd ν_c.toMeasure (freeOrderedBridgeMeasure x y) from ⟨measurable_snd, hνR'⟩)
      exact h
    exact h1.sub h2
  have hMoment (i : Fin (5 * (m + 1))) :
      (∫ p : Block N × Block N, (obs i p.1 - obs i p.2) ^ 2 ∂ν_c.toMeasure) ≤ K_tot := by
    have h1Mem : MemLp (fun p : Block N × Block N => obs i p.1) 2 ν_c.toMeasure :=
      (hObsWallMem i).comp_measurePreserving ⟨measurable_fst, hνL'⟩
    have h2Mem : MemLp (fun p : Block N × Block N => obs i p.2) 2 ν_c.toMeasure :=
      (hObsFreeMem i).comp_measurePreserving ⟨measurable_snd, hνR'⟩
    have hInt1 : Integrable (fun p : Block N × Block N => (obs i p.1) ^ 2) ν_c.toMeasure :=
      h1Mem.integrable_sq
    have hInt2 : Integrable (fun p : Block N × Block N => (obs i p.2) ^ 2) ν_c.toMeasure :=
      h2Mem.integrable_sq
    have hIntDiff : Integrable (fun p : Block N × Block N => (obs i p.1 - obs i p.2) ^ 2) ν_c.toMeasure :=
      (hL2Diff i).integrable_sq
    have hPt (p : Block N × Block N) :
        (obs i p.1 - obs i p.2) ^ 2 ≤ 2 * (obs i p.1) ^ 2 + 2 * (obs i p.2) ^ 2 := by
      nlinarith only [sq_nonneg (obs i p.1 + obs i p.2)]
    have hSumInt : Integrable (fun p : Block N × Block N => 2 * (obs i p.1) ^ 2 + 2 * (obs i p.2) ^ 2) ν_c.toMeasure :=
      (hInt1.const_mul 2).add (hInt2.const_mul 2)
    have hLe := integral_mono hIntDiff hSumInt hPt
    rw [integral_add (hInt1.const_mul 2) (hInt2.const_mul 2), integral_const_mul, integral_const_mul] at hLe
    have hEq1 : (∫ p : Block N × Block N, (obs i p.1) ^ 2 ∂ν_c.toMeasure) =
        c_scale ^ 2 * ∫ p : Block N, (p ⟨i.val, by omega⟩ τ) ^ 2 ∂κ := by
      have hMap := integral_map (μ := ν_c.toMeasure) (φ := Prod.fst) (f := fun q : Block N => (obs i q) ^ 2)
        measurable_fst.aemeasurable ((hObsMeas i).pow_const 2).aestronglyMeasurable
      rw [← hMap, hνL']
      have hPull : (fun q : Block N => (obs i q) ^ 2) = fun q => c_scale ^ 2 * (q ⟨i.val, by omega⟩ τ) ^ 2 := by
        funext q; dsimp only [obs]; ring
      rw [hPull, integral_const_mul]
    have hEq2 : (∫ p : Block N × Block N, (obs i p.2) ^ 2 ∂ν_c.toMeasure) =
        c_scale ^ 2 * ∫ p : Block N, (p ⟨i.val, by omega⟩ τ) ^ 2 ∂freeOrderedBridgeMeasure x y := by
      have hMap := integral_map (μ := ν_c.toMeasure) (φ := Prod.snd) (f := fun q : Block N => (obs i q) ^ 2)
        measurable_snd.aemeasurable ((hObsMeas i).pow_const 2).aestronglyMeasurable
      rw [← hMap, hνR']
      have hPull : (fun q : Block N => (obs i q) ^ 2) = fun q => c_scale ^ 2 * (q ⟨i.val, by omega⟩ τ) ^ 2 := by
        funext q; dsimp only [obs]; ring
      rw [hPull, integral_const_mul]
    rw [hEq1, hEq2] at hLe
    have hB1 := mul_le_mul_of_nonneg_left (hL2_wall i).2 (sq_nonneg c_scale)
    have hB2 := mul_le_mul_of_nonneg_left (hL2_free i).2 (sq_nonneg c_scale)
    dsimp only [K_tot]
    linarith only [hLe, hB1, hB2]
  have hGapReal := measureReal_large_gap_le_of_approximate_and_monotone_couplings
    (μ := μ_c) (ν := ν_c.toMeasure) (hμL.trans hνL'.symm) (hμR.trans hνR'.symm)
    hObsMeas hObsMeas hObsWallInt hObsFreeInt hOrder hS he_approx (half_pos he)
    hSmall hL2Diff hMoment
  rw [Fintype.card_fin] at hGapReal
  let BadGap : Set (Block N × Block N) := {p | ∃ i : Fin (5 * (m + 1)), e / 2 < |obs i p.1 - obs i p.2|}
  have hBadGapLe : μ_c BadGap ≤
      ENNReal.ofReal (((5 * (m + 1) : ℕ) : ℝ) *
        ((e_approx + Real.sqrt (ν_c.toMeasure.real Sᶜ) * Real.sqrt K_tot) / (e / 2))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ_c BadGap)]
    exact ENNReal.ofReal_le_ofReal hGapReal
  have hSub : Prod.fst ⁻¹' (G_gapᶜ ∪ H_approx)ᶜ ⊆ (Prod.snd ⁻¹' G_fbᶜ) ∪ BadGap := by
    intro p hp
    simp only [mem_preimage, compl_union, compl_compl, mem_inter_iff] at hp
    by_cases hFree : p.2 ∈ G_fb
    · apply Or.inr
      by_contra hNot
      have hAll : ∀ i : Fin (5 * (m + 1)),
          |c_scale * (p.1 ⟨i.val, by omega⟩ τ) - c_scale * (p.2 ⟨i.val, by omega⟩ τ)| ≤ e / 2 := by
        intro i
        by_contra hGt
        exact hNot ⟨i, lt_of_not_ge hGt⟩
      exact hp.2 (hImply p.1 p.2 hp.1 hFree hAll)
    · exact Or.inl hFree
  have hLHS : κ (G_gapᶜ ∪ H_approx)ᶜ = μ_c (Prod.fst ⁻¹' (G_gapᶜ ∪ H_approx)ᶜ) := by
    rw [← hμL, Measure.map_apply measurable_fst (hGgap_meas.compl.union hH_meas).compl]
  have hRHS1 : μ_c (Prod.snd ⁻¹' G_fbᶜ) = freeOrderedBridgeMeasure x y G_fbᶜ := by
    rw [← hμR, Measure.map_apply measurable_snd hGfb_meas.compl]
  rw [hLHS]
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  rw [hRHS1]
  exact add_le_add_right hBadGapLe _

end

end AggarwalHuang
