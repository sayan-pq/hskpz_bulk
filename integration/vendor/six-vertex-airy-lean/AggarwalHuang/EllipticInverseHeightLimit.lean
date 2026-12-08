import AggarwalHuang.EllipticCampanatoSchauder
import AggarwalHuang.InverseHeightMaximumPrinciple

/-!
# Continuum Limit of Discrete Inverse-Height Solutions (`C²` Classical Solutions)

This module bridges the discrete variational solver (`EllipticDiscreteEnergy`),
discrete Widman hole-filling (`EllipticDiscreteHoleFilling`), weak linear elliptic
continuum limit (`EllipticDiscreteContinuumLimit`), and interior Schauder engine
(`EllipticCampanatoSchauder`) to construct classical `C²` solutions of the
inverse-height PDE `SatisfiesInverseHeightEquation` (`F_tt + π² F_y⁻⁴ F_yy = 0`)
on rectangles:

1. Exact discrete linearizations and mesh-rescaling identities for `discDt u` and
   `discDy u`, plus exact nonlinear discrete summation by parts for `discEL`.
2. Geometric oscillation-to-Hölder converter (`holder_of_geometric_osc`) and
   local uniform Arzelà–Ascoli extraction for discrete linear elliptic solutions
   (`exists_subseq_local_unif_of_linElliptic`, with no prior convergence of `a`).
3. Classical `C²` upgrade from weak nonlinear Euler–Lagrange equation + `C¹`
   partials (`satisfiesInverseHeightEquation_of_weakEL_contDiff`).
4. Main limit theorem `exists_continuum_inverseHeight_of_discrete`: any sequence
   of discrete inverse-height solutions `u_k` with uniform gradient bounds
   `c_lo ≤ -D_y u_k ≤ c_hi`, `|D_t u_k| ≤ M_t` and boundary data `φ` converges
   (along a subsequence) to a classical solution `F ∈ C^0(\bar R) ∩ C^2(R°)` with
   `F|_{\partial R} = φ` and `∀ p ∈ R°, SatisfiesInverseHeightEquation F p`.
-/

namespace AggarwalHuang

open Set Finset Filter MeasureTheory
open scoped BigOperators Topology Real

noncomputable section

/-! ### Part 1: Discrete Linearizations, Mesh Rescaling, and Nonlinear Summation by Parts -/

/-- Rescaling the horizontal step `ht ↦ s * ht` (`s > 0`) scales `discLinElliptic` by `s⁻¹ ^ 2`
when the vertical coefficient `a` is scaled by `s⁻¹ ^ 2`. -/
lemma discLinElliptic_rescale_t {M N : ℕ} {ht hy s : ℝ} (hs : s ≠ 0)
    (a : Fin (M + 2) → Fin (N + 1) → ℝ) (w : GridFn M N) (i : Fin M) (j : Fin N) :
    discLinElliptic (s * ht) hy (fun p q => s⁻¹ ^ 2 * a p q) w i j =
      s⁻¹ ^ 2 * discLinElliptic ht hy a w i j := by
  unfold discLinElliptic discDt discDy
  field_simp [hs]

/-- Rescaling the vertical step `hy ↦ r * hy` (`r > 0`) leaves `discLinElliptic` invariant
when the vertical coefficient `a` is scaled by `r ^ 2`. -/
lemma discLinElliptic_rescale_y {M N : ℕ} {ht hy r : ℝ} (hr : r ≠ 0)
    (a : Fin (M + 2) → Fin (N + 1) → ℝ) (w : GridFn M N) (i : Fin M) (j : Fin N) :
    discLinElliptic ht (r * hy) (fun p q => r ^ 2 * a p q) w i j =
      discLinElliptic ht hy a w i j := by
  unfold discLinElliptic discDt discDy
  field_simp [hr]

/-- Scaling a solution `w` of `discLinElliptic` by a constant `c` scales `discLinElliptic` by `c`. -/
lemma discLinElliptic_const_mul {M N : ℕ} {ht hy c : ℝ}
    (a : Fin (M + 2) → Fin (N + 1) → ℝ) (w : GridFn M N) (i : Fin M) (j : Fin N) :
    discLinElliptic ht hy a (fun p q => c * w p q) i j = c * discLinElliptic ht hy a w i j := by
  unfold discLinElliptic discDt discDy
  ring

/-- The forward time difference `v_t i j := discDt ht u i j` of a discrete inverse-height
solution `u : GridFn (M + 1) N` solves `discLinElliptic ht hy a_t v_t = 0` on `GridFn M N`
with secant weights `a_t i j = inverseHeightSecant (discDy hy u i.succ j) (discDy hy u i.castSucc j)`. -/
theorem discDt_solves_linElliptic_eq {M N : ℕ} {ht hy : ℝ}
    {u : GridFn (M + 1) N}
    (huDec : ∀ i j, discDy hy u i j < 0)
    (huEL : ∀ i j, discEL ht hy u i j = 0) :
    let v_t : GridFn M N := fun i j => discDt ht u i j
    let a_t : Fin (M + 2) → Fin (N + 1) → ℝ :=
      fun i j => inverseHeightSecant (discDy hy u i.succ j) (discDy hy u i.castSucc j)
    ∀ i j, discLinElliptic ht hy a_t v_t i j = 0 := by
  intro v_t a_t i j
  let uR : GridFn M N := fun p q => u p.succ q
  let uL : GridFn M N := fun p q => u p.castSucc q
  have hSub := discEL_sub_solves_linElliptic (ht := ht) (hy := hy) (u := uR) (v := uL)
    (fun p q => huDec p.succ q) (fun p q => huDec p.castSucc q)
    (fun p q => by
      have h := huEL p.succ q
      unfold discEL discDt discDy at h ⊢
      exact h)
    (fun p q => by
      have h := huEL p.castSucc q
      unfold discEL discDt discDy at h ⊢
      dsimp only [uL]
      simpa only [Fin.succ_castSucc] using h) i j
  have hvEq : v_t = fun p q => ht⁻¹ * (uR p q - uL p q) := by
    funext p q; unfold v_t uR uL discDt; ring
  have haEq : a_t = fun p q => inverseHeightSecant (discDy hy uR p q) (discDy hy uL p q) := by
    funext p q; rfl
  rw [hvEq, haEq, discLinElliptic_const_mul, hSub, mul_zero]

/-- The forward vertical difference `v_y i j := discDy hy u i j` of a discrete inverse-height
solution `u : GridFn M (N + 1)` solves `discLinElliptic ht hy a_y v_y = 0` on `GridFn M N`
with secant weights `a_y i j = inverseHeightSecant (discDy hy u i j.succ) (discDy hy u i j.castSucc)`. -/
theorem discDy_solves_linElliptic_eq {M N : ℕ} {ht hy : ℝ}
    {u : GridFn M (N + 1)}
    (huDec : ∀ i j, discDy hy u i j < 0)
    (huEL : ∀ i j, discEL ht hy u i j = 0) :
    let v_y : GridFn M N := fun i j => discDy hy u i j
    let a_y : Fin (M + 2) → Fin (N + 1) → ℝ :=
      fun i j => inverseHeightSecant (discDy hy u i j.succ) (discDy hy u i j.castSucc)
    ∀ i j, discLinElliptic ht hy a_y v_y i j = 0 := by
  intro v_y a_y i j
  let uU : GridFn M N := fun p q => u p q.succ
  let uD : GridFn M N := fun p q => u p q.castSucc
  have hSub := discEL_sub_solves_linElliptic (ht := ht) (hy := hy) (u := uU) (v := uD)
    (fun p q => huDec p q.succ) (fun p q => huDec p q.castSucc)
    (fun p q => by
      have h := huEL p q.succ
      unfold discEL discDt discDy at h ⊢
      exact h)
    (fun p q => by
      have h := huEL p q.castSucc
      unfold discEL discDt discDy at h ⊢
      dsimp only [uD]
      simpa only [Fin.succ_castSucc] using h) i j
  have hvEq : v_y = fun p q => hy⁻¹ * (uU p q - uD p q) := by
    funext p q; unfold v_y uU uD discDy; ring
  have haEq : a_y = fun p q => inverseHeightSecant (discDy hy uU p q) (discDy hy uD p q) := by
    funext p q; rfl
  rw [hvEq, haEq, discLinElliptic_const_mul, hSub, mul_zero]

/-- Exact 2D discrete summation by parts for the nonlinear inverse-height Euler–Lagrange
operator `discEL ht hy u` tested against any grid function `φ` vanishing on the boundary. -/
theorem discEL_sum_by_parts {M N : ℕ} {ht hy : ℝ}
    (u φ : GridFn M N) (hφ : ∀ i j, isGridBoundary i j → φ i j = 0) :
    (∑ i : Fin M, ∑ j : Fin N, discEL ht hy u i j * φ i.succ.castSucc j.succ.castSucc) =
      -((∑ i : Fin (M + 1), ∑ j : Fin (N + 2), discDt ht u i j * discDt ht φ i j) +
        (∑ i : Fin (M + 2), ∑ j : Fin (N + 1), inverseHeightFlux (discDy hy u i j) * discDy hy φ i j)) := by
  have hSplit :
      (∑ i : Fin M, ∑ j : Fin N, discEL ht hy u i j * φ i.succ.castSucc j.succ.castSucc) =
      (∑ j : Fin N, ∑ i : Fin M,
        (discDt ht u i.succ j.succ.castSucc - discDt ht u i.castSucc j.succ.castSucc) / ht *
          φ i.succ.castSucc j.succ.castSucc) +
      (∑ i : Fin M, ∑ j : Fin N,
        (inverseHeightFlux (discDy hy u i.succ.castSucc j.succ) -
          inverseHeightFlux (discDy hy u i.succ.castSucc j.castSucc)) / hy *
          φ i.succ.castSucc j.succ.castSucc) := by
    unfold discEL
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  have hTime :
      (∑ j : Fin N, ∑ i : Fin M,
        (discDt ht u i.succ j.succ.castSucc - discDt ht u i.castSucc j.succ.castSucc) / ht *
          φ i.succ.castSucc j.succ.castSucc) =
      -(∑ i : Fin (M + 1), ∑ j : Fin (N + 2), discDt ht u i j * discDt ht φ i j) := by
    have hRow (j : Fin N) :
        (∑ i : Fin M, (discDt ht u i.succ j.succ.castSucc - discDt ht u i.castSucc j.succ.castSucc) / ht *
          φ i.succ.castSucc j.succ.castSucc) =
        -(∑ i : Fin (M + 1), discDt ht u i j.succ.castSucc * discDt ht φ i j.succ.castSucc) := by
      have hPull :
          (∑ i : Fin M, (discDt ht u i.succ j.succ.castSucc - discDt ht u i.castSucc j.succ.castSucc) / ht *
            φ i.succ.castSucc j.succ.castSucc) =
          (∑ i : Fin M, (discDt ht u i.succ j.succ.castSucc - discDt ht u i.castSucc j.succ.castSucc) *
            φ i.succ.castSucc j.succ.castSucc) / ht := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hPull, sum_by_parts_1d (fun i => discDt ht u i j.succ.castSucc) (fun i => φ i j.succ.castSucc)
        (hφ 0 _ (Or.inl rfl)) (hφ (Fin.last (M + 1)) _ (Or.inr (Or.inl rfl)))]
      rw [neg_div, div_eq_mul_inv, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => by unfold discDt; ring
    simp_rw [hRow, Finset.sum_neg_distrib]
    congr 1; symm; rw [Finset.sum_comm, Fin.sum_univ_succ]
    have hBot : (∑ i : Fin (M + 1), discDt ht u i 0 * discDt ht φ i 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have h0 : discDt ht φ i 0 = 0 := by
          unfold discDt; rw [hφ _ 0 (Or.inr (Or.inr (Or.inl rfl))), hφ _ 0 (Or.inr (Or.inr (Or.inl rfl))), sub_self, zero_div]
        rw [h0, mul_zero]
    rw [hBot, zero_add, Fin.sum_univ_castSucc]
    have hTop : (∑ i : Fin (M + 1), discDt ht u i (Fin.last N).succ * discDt ht φ i (Fin.last N).succ) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hLast : (Fin.last N).succ = Fin.last (N + 1) := by ext; simp
        have h0 : discDt ht φ i (Fin.last N).succ = 0 := by
          unfold discDt
          rw [hLast, hφ _ (Fin.last (N + 1)) (Or.inr (Or.inr (Or.inr rfl))),
            hφ _ (Fin.last (N + 1)) (Or.inr (Or.inr (Or.inr rfl))), sub_self, zero_div]
        rw [h0, mul_zero]
    rw [hTop, add_zero]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hj : j.castSucc.succ = j.succ.castSucc := by ext; simp
    rw [hj]
  have hSpace :
      (∑ i : Fin M, ∑ j : Fin N,
        (inverseHeightFlux (discDy hy u i.succ.castSucc j.succ) -
          inverseHeightFlux (discDy hy u i.succ.castSucc j.castSucc)) / hy *
          φ i.succ.castSucc j.succ.castSucc) =
      -(∑ i : Fin (M + 2), ∑ j : Fin (N + 1), inverseHeightFlux (discDy hy u i j) * discDy hy φ i j) := by
    have hCol (i : Fin M) :
        (∑ j : Fin N, (inverseHeightFlux (discDy hy u i.succ.castSucc j.succ) -
          inverseHeightFlux (discDy hy u i.succ.castSucc j.castSucc)) / hy *
          φ i.succ.castSucc j.succ.castSucc) =
        -(∑ j : Fin (N + 1), inverseHeightFlux (discDy hy u i.succ.castSucc j) * discDy hy φ i.succ.castSucc j) := by
      have hPull :
          (∑ j : Fin N, (inverseHeightFlux (discDy hy u i.succ.castSucc j.succ) -
            inverseHeightFlux (discDy hy u i.succ.castSucc j.castSucc)) / hy *
            φ i.succ.castSucc j.succ.castSucc) =
          (∑ j : Fin N, (inverseHeightFlux (discDy hy u i.succ.castSucc j.succ) -
            inverseHeightFlux (discDy hy u i.succ.castSucc j.castSucc)) *
            φ i.succ.castSucc j.succ.castSucc) / hy := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hPull, sum_by_parts_1d (fun j => inverseHeightFlux (discDy hy u i.succ.castSucc j))
        (fun j => φ i.succ.castSucc j)
        (hφ _ 0 (Or.inr (Or.inr (Or.inl rfl)))) (hφ _ (Fin.last (N + 1)) (Or.inr (Or.inr (Or.inr rfl))))]
      rw [neg_div, div_eq_mul_inv, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => by unfold discDy; ring
    simp_rw [hCol, Finset.sum_neg_distrib]
    congr 1; symm; rw [Fin.sum_univ_succ]
    have hLeft : (∑ j : Fin (N + 1), inverseHeightFlux (discDy hy u 0 j) * discDy hy φ 0 j) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have h0 : discDy hy φ 0 j = 0 := by
          unfold discDy; rw [hφ 0 _ (Or.inl rfl), hφ 0 _ (Or.inl rfl), sub_self, zero_div]
        rw [h0, mul_zero]
    rw [hLeft, zero_add, Fin.sum_univ_castSucc]
    have hRight : (∑ j : Fin (N + 1), inverseHeightFlux (discDy hy u (Fin.last M).succ j) *
        discDy hy φ (Fin.last M).succ j) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hLast : (Fin.last M).succ = Fin.last (M + 1) := by ext; simp
        have h0 : discDy hy φ (Fin.last M).succ j = 0 := by
          unfold discDy
          rw [hLast, hφ (Fin.last (M + 1)) _ (Or.inr (Or.inl rfl)),
            hφ (Fin.last (M + 1)) _ (Or.inr (Or.inl rfl)), sub_self, zero_div]
        rw [h0, mul_zero]
    rw [hRight, add_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi : i.castSucc.succ = i.succ.castSucc := by ext; simp
    rw [hi]
  rw [hSplit, hTime, hSpace]; ring

/-! ### Part 2: Geometric Oscillation-to-Hölder Converter and Local Equicontinuity Limit -/

/-- Convert dyadic/triadic geometric oscillation decay
`∀ s, dist p q ≤ r₀ / 3 ^ s → |f p - f q| ≤ M * q ^ s` (`0 < q < 1`)
plus `|f| ≤ W` on `K` into quantitative `C^{0, α}` Hölder continuity with
`α = min 1 (-log q / log 3) ∈ (0, 1]`. -/
lemma holder_of_geometric_osc {K : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {r₀ M W q : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 ≤ M) (_hW : 0 ≤ W) (hqPos : 0 < q) (hqLt : q < 1)
    (hBdd : ∀ p ∈ K, |f p| ≤ W)
    (hOsc : ∀ (s : ℕ), ∀ p ∈ K, ∀ q' ∈ K, dist p q' ≤ r₀ / (3 : ℝ) ^ s → |f p - f q'| ≤ M * q ^ s) :
    let α : ℝ := min 1 (-Real.log q / Real.log 3)
    let H : ℝ := max (3 * M / r₀ ^ α) (2 * W / r₀ ^ α)
    0 < α ∧ α ≤ 1 ∧ 0 ≤ H ∧ ∀ p ∈ K, ∀ q' ∈ K, |f p - f q'| ≤ H * dist p q' ^ α := by
  intro α H
  have hLog3Pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hLogqNeg : Real.log q < 0 := Real.log_neg hqPos hqLt
  have hαPos : 0 < α := lt_min zero_lt_one (div_pos (neg_pos.mpr hLogqNeg) hLog3Pos)
  have hαLe1 : α ≤ 1 := min_le_left _ _
  have hHNN : 0 ≤ H := le_trans (by positivity) (le_max_left _ _)
  have hqLePow : q ≤ (3 : ℝ) ^ (-α) := by
    have hαLeLog : α ≤ -Real.log q / Real.log 3 := min_le_right _ _
    have h1 : Real.log q ≤ -α * Real.log 3 := by
      have h2 := (le_div_iff₀ hLog3Pos).mp hαLeLog
      linarith only [h2]
    calc q = Real.exp (Real.log q) := (Real.exp_log hqPos).symm
      _ ≤ Real.exp (-α * Real.log 3) := Real.exp_le_exp.mpr h1
      _ = (3 : ℝ) ^ (-α) := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
  refine ⟨hαPos, hαLe1, hHNN, fun p hp q' hq' => ?_⟩
  by_cases hEq : p = q'
  · subst hEq; simp only [sub_self, abs_zero, dist_self, Real.zero_rpow hαPos.ne', mul_zero, le_rfl]
  · have hdPos : 0 < dist p q' := dist_pos.mpr hEq
    by_cases hdLe : dist p q' ≤ r₀
    · have hEx : ∃ s : ℕ, r₀ / (3 : ℝ) ^ (s + 1) < dist p q' := by
        have hLim : Tendsto (fun s : ℕ => r₀ / (3 : ℝ) ^ (s + 1)) atTop (𝓝 0) := by
          simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
            (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul r₀ |>.congr fun s => by
            simp only [Function.comp_apply, inv_pow, div_eq_mul_inv, one_mul]
        exact (hLim.eventually (Iio_mem_nhds hdPos)).exists
      classical
      let s := Nat.find hEx
      have hsLo : r₀ / (3 : ℝ) ^ (s + 1) < dist p q' := Nat.find_spec hEx
      have hsHi : dist p q' ≤ r₀ / (3 : ℝ) ^ s := by
        cases hs0 : s with
        | zero => simpa only [pow_zero, div_one] using hdLe
        | succ s' => exact le_of_not_gt (Nat.find_min hEx (by omega : s' < s))
      have h1 := hOsc s p hp q' hq' hsHi
      have hqs : q ^ s ≤ ((3 : ℝ) ^ s) ^ (-α) := by
        calc q ^ s ≤ ((3 : ℝ) ^ (-α)) ^ s := pow_le_pow_left₀ hqPos.le hqLePow s
          _ = (3 : ℝ) ^ (-α * (s : ℝ)) := by rw [← Real.rpow_natCast _ s, ← Real.rpow_mul (by norm_num)]
          _ = ((3 : ℝ) ^ s) ^ (-α) := by rw [← Real.rpow_natCast (3 : ℝ) s, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hRatio : r₀ / (3 * dist p q') < (3 : ℝ) ^ s := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 := (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 3) (s + 1))).mp hsLo
        rw [pow_succ] at h2; nlinarith only [h2]
      have hPowBound : ((3 : ℝ) ^ s) ^ (-α) ≤ (3 / r₀ ^ α) * dist p q' ^ α := by
        have hInv : ((3 : ℝ) ^ s) ^ (-α) ≤ (r₀ / (3 * dist p q')) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hRatio.le (neg_nonpos.mpr hαPos.le)
        have hEq1 : (r₀ / (3 * dist p q')) ^ (-α) = (3 : ℝ) ^ α / r₀ ^ α * dist p q' ^ α := by
          rw [Real.rpow_neg (by positivity), Real.div_rpow hr₀.le (by positivity), inv_div,
            Real.mul_rpow (by norm_num) hdPos.le]
          ring
        have h3Le : (3 : ℝ) ^ α ≤ 3 := by
          calc (3 : ℝ) ^ α ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hαLe1
            _ = 3 := Real.rpow_one 3
        rw [hEq1] at hInv
        refine hInv.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3Le (Real.rpow_nonneg hr₀.le _))
          (Real.rpow_nonneg hdPos.le _))
      have h2 : M * q ^ s ≤ (3 * M / r₀ ^ α) * dist p q' ^ α := by
        have hA := mul_le_mul_of_nonneg_left (hqs.trans hPowBound) hM
        linarith only [hA, show M * (3 / r₀ ^ α * dist p q' ^ α) = 3 * M / r₀ ^ α * dist p q' ^ α by ring]
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hdPos.le _))
    · push_neg at hdLe
      have hTri : |f p - f q'| ≤ 2 * W := by linarith only [abs_sub (f p) (f q'), hBdd p hp, hBdd q' hq']
      have hPow : r₀ ^ α ≤ dist p q' ^ α := Real.rpow_le_rpow hr₀.le hdLe.le hαPos.le
      have hEq1 : 2 * W = (2 * W / r₀ ^ α) * r₀ ^ α := (div_mul_cancel₀ (2 * W) (Real.rpow_pos_of_pos hr₀ _).ne').symm
      calc |f p - f q'| ≤ (2 * W / r₀ ^ α) * r₀ ^ α := hEq1 ▸ hTri
        _ ≤ H * r₀ ^ α := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr₀.le _)
        _ ≤ H * dist p q' ^ α := mul_le_mul_of_nonneg_left hPow hHNN

/-- Local uniform Arzelà–Ascoli subsequence extraction for discrete linear divergence-form
elliptic solutions `discLinElliptic ht_k hy_k (a_disc k) (w_disc k) = 0` with uniform
ellipticity `0 < lam ≤ a_disc k ≤ Lam` and uniform bound `|w_disc k| ≤ W` (requiring NO
prior convergence of `a_disc k`). -/
theorem exists_subseq_local_unif_of_linElliptic {t₁ t₂ y₁ y₂ lam Lam κ W : ℝ}
    (ht : t₁ < t₂) (hy : y₁ < y₂) (hlam : 0 < lam) (hW : 0 ≤ W) (hκ1 : 1 ≤ κ)
    {M N : ℕ → ℕ}
    (hMtop : Tendsto M atTop atTop) (hNtop : Tendsto N atTop atTop)
    (hκt : ∀ k, ((t₂ - t₁) / ((M k + 1 : ℕ) : ℝ)) / ((y₂ - y₁) / ((N k + 1 : ℕ) : ℝ)) ≤ κ)
    (hκy : ∀ k, ((y₂ - y₁) / ((N k + 1 : ℕ) : ℝ)) / ((t₂ - t₁) / ((M k + 1 : ℕ) : ℝ)) ≤ κ)
    (a_disc : ∀ k, Fin (M k + 2) → Fin (N k + 1) → ℝ)
    (haLo : ∀ k i j, lam ≤ a_disc k i j) (haHi : ∀ k i j, a_disc k i j ≤ Lam)
    (w_disc : ∀ k, GridFn (M k) (N k))
    (hwEL : ∀ k i j, discLinElliptic ((t₂ - t₁) / ((M k + 1 : ℕ) : ℝ)) ((y₂ - y₁) / ((N k + 1 : ℕ) : ℝ)) (a_disc k) (w_disc k) i j = 0)
    (hwBdd : ∀ k i j, |w_disc k i j| ≤ W) :
    let K_c : ℝ := (1600000 * max 1 Lam * κ ^ 2) / min 1 lam
    let θ : ℝ := K_c / (1 + K_c)
    let E_tot : ℝ := (400 * max 1 Lam * κ / min 1 lam) * W ^ 2
    ∃ (φ : ℕ → ℕ) (w : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      ContinuousOn w (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) ∧
      (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂, |w p| ≤ W) ∧
      (∀ {δ : ℝ}, 0 < δ → ∀ {s : ℕ} {p q : ℝ × ℝ},
        p ∈ Icc (t₁ + 2 * δ) (t₂ - 2 * δ) ×ˢ Icc (y₁ + 2 * δ) (y₂ - 2 * δ) →
        q ∈ Icc (t₁ + 2 * δ) (t₂ - 2 * δ) ×ˢ Icc (y₁ + 2 * δ) (y₂ - 2 * δ) →
        dist p q ≤ δ / (36 * κ * (3 : ℝ) ^ (s + 2)) →
        |w p - w q| ≤ (63 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂ →
        ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K,
          |gridBilinear t₁ t₂ y₁ y₂ (w_disc (φ n)) p - w p| ≤ ε) := by
  intro K_c θ E_tot
  let Ω : Set (ℝ × ℝ) := Ioo t₁ t₂ ×ˢ Ioo y₁ y₂
  let ht_seq (k : ℕ) : ℝ := (t₂ - t₁) / ((M k + 1 : ℕ) : ℝ)
  let hy_seq (k : ℕ) : ℝ := (y₂ - y₁) / ((N k + 1 : ℕ) : ℝ)
  have hhtPos (k : ℕ) : 0 < ht_seq k := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hhyPos (k : ℕ) : 0 < hy_seq k := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hhtZero : Tendsto ht_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hMtop))
  have hhyZero : Tendsto hy_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hNtop))
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  have hKcPos : 0 < K_c := by dsimp only [K_c]; positivity
  have hθ0 : 0 ≤ θ := div_nonneg hKcPos.le (by linarith only [hKcPos])
  have hθ1 : θ < 1 := (div_lt_one (by linarith only [hKcPos])).mpr (by linarith)
  have hq0 : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg θ
  have hq1 : Real.sqrt θ < 1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hθ0 hθ1
  have hqPos1 : 0 < 1 - Real.sqrt θ := sub_pos.mpr hq1
  let δ₀ : ℝ := min ((t₂ - t₁) / 8) ((y₂ - y₁) / 8)
  have hδ₀Pos : 0 < δ₀ := lt_min (by linarith only [ht]) (by linarith only [hy])
  let δ_seq (m : ℕ) : ℝ := δ₀ / ((m + 1 : ℕ) : ℝ)
  have hδPos (m : ℕ) : 0 < δ_seq m := div_pos hδ₀Pos (Nat.cast_pos.mpr (Nat.succ_pos m))
  let K_box (m : ℕ) : Set (ℝ × ℝ) :=
    Icc (t₁ + 2 * δ_seq m) (t₂ - 2 * δ_seq m) ×ˢ Icc (y₁ + 2 * δ_seq m) (y₂ - 2 * δ_seq m)
  have hKCompact (m : ℕ) : IsCompact (K_box m) := isCompact_Icc.prod isCompact_Icc
  have hKSubΩ (m : ℕ) : K_box m ⊆ Ω := fun p hp => by
    have hd := hδPos m
    exact ⟨⟨by linarith only [hp.1.1, hd], by linarith only [hp.1.2, hd]⟩,
      ⟨by linarith only [hp.2.1, hd], by linarith only [hp.2.2, hd]⟩⟩
  have hKMono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : K_box m₁ ⊆ K_box m₂ := fun p hp => by
    have hδLe : δ_seq m₂ ≤ δ_seq m₁ := div_le_div_of_nonneg_left hδ₀Pos.le
      (Nat.cast_pos.mpr (Nat.succ_pos m₁)) (by exact_mod_cast Nat.succ_le_succ h)
    exact ⟨⟨by linarith only [hp.1.1, hδLe], by linarith only [hp.1.2, hδLe]⟩,
      ⟨by linarith only [hp.2.1, hδLe], by linarith only [hp.2.2, hδLe]⟩⟩
  have hCompactInK (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hSub : K ⊆ Ω) : ∃ m : ℕ, K ⊆ K_box m := by
    obtain ⟨δ, hδp, _, _, hδSub⟩ := exists_margin_of_compact_subset_Ioo ht hy hK hSub
    obtain ⟨m, hm⟩ := exists_nat_gt (δ₀ / δ)
    refine ⟨m, hδSub.trans fun p hp => ?_⟩
    have hδLe : δ_seq m ≤ δ := by
      dsimp only [δ_seq]
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos m))]
      have h1 : δ₀ < (m : ℝ) * δ := (div_lt_iff₀ hδp).mp hm
      push_cast; nlinarith only [h1, hδp]
    exact ⟨⟨by linarith only [hp.1.1, hδLe], by linarith only [hp.1.2, hδLe]⟩,
      ⟨by linarith only [hp.2.1, hδLe], by linarith only [hp.2.2, hδLe]⟩⟩
  let W_seq (k : ℕ) : ℝ × ℝ → ℝ := gridBilinear t₁ t₂ y₁ y₂ (w_disc k)
  -- Equicontinuity of `W_seq` on every `K_box m` via `gridBilinear_interior_osc_of_linElliptic`!
  have hEqui (m : ℕ) : ∀ ε > 0, ∃ η > 0, ∀ k, ∀ p ∈ K_box m, ∀ q ∈ K_box m,
      dist p q < η → |W_seq k p - W_seq k q| ≤ ε := by
    intro ε hε
    have hLim0 : Tendsto (fun s : ℕ => (63 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul _
    obtain ⟨s, hs⟩ := (hLim0.eventually (Iio_mem_nhds hε)).exists
    let r_s : ℝ := δ_seq m / (36 * κ * (3 : ℝ) ^ (s + 2))
    have hrsPos : 0 < r_s := by dsimp only [r_s]; positivity
    have hr3Pos : 0 < δ_seq m / (36 * (3 : ℝ) ^ (s + 2)) := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhtZero) _ hr3Pos
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hhyZero) _ hr3Pos
    let N_cut := max N₁ N₂
    have hUnifFin (k : ℕ) : ∃ η_k > 0, ∀ p ∈ K_box m, ∀ q ∈ K_box m, dist p q < η_k → |W_seq k p - W_seq k q| ≤ ε := by
      have hUC := Metric.uniformContinuousOn_iff.mp ((hKCompact m).uniformContinuousOn_of_continuous
        (gridBilinear_continuous ht hy (w_disc k)).continuousOn)
      obtain ⟨η_k, hηkPos, hηk⟩ := hUC ε hε
      exact ⟨η_k, hηkPos, fun p hp q hq hD => le_of_lt (by simpa only [Real.dist_eq] using hηk p hp q hq hD)⟩
    choose η_fin hηFinPos hηFin using hUnifFin
    -- Build minimum of `r_s` and `{η_fin k | k < N_cut}` by `Finset.fold min r_s`!
    let η_all : ℝ := (Finset.range N_cut).fold min r_s η_fin
    have hηAllPos : 0 < η_all := by
      have hAux : ∀ n : ℕ, 0 < (Finset.range n).fold min r_s η_fin := fun n => by
        induction n with
        | zero => simpa using hrsPos
        | succ n ih =>
          rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
          exact lt_min (hηFinPos n) ih
      exact hAux N_cut
    have hηAllLeRs : η_all ≤ r_s := by
      have hAux : ∀ n : ℕ, (Finset.range n).fold min r_s η_fin ≤ r_s := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
          exact (min_le_right _ _).trans ih
      exact hAux N_cut
    have hηAllLeFin (k : ℕ) (hk : k < N_cut) : η_all ≤ η_fin k := by
      have hAux : ∀ n : ℕ, k < n → (Finset.range n).fold min r_s η_fin ≤ η_fin k := fun n => by
        induction n with
        | zero => intro h; omega
        | succ n ih =>
          intro h
          rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
          · exact (min_le_right _ _).trans (ih hlt)
          · exact min_le_left _ _
      exact hAux N_cut hk
    refine ⟨η_all, hηAllPos, fun k p hp q hq hDist => ?_⟩
    by_cases hk : k < N_cut
    · exact hηFin k p hp q hq (hDist.trans_le (hηAllLeFin k hk))
    · push_neg at hk
      have hMt : ht_seq k ≤ δ_seq m / (36 * (3 : ℝ) ^ (s + 2)) := by
        have h1 := hN₁ k ((le_max_left N₁ N₂).trans hk)
        rw [Real.dist_eq, sub_zero, abs_of_pos (hhtPos k)] at h1; exact h1.le
      have hMy : hy_seq k ≤ δ_seq m / (36 * (3 : ℝ) ^ (s + 2)) := by
        have h1 := hN₂ k ((le_max_right N₁ N₂).trans hk)
        rw [Real.dist_eq, sub_zero, abs_of_pos (hhyPos k)] at h1; exact h1.le
      have hOsc := gridBilinear_interior_osc_of_linElliptic ht hy (hδPos m) hlam hW hκ1 (hκt k) (hκy k)
        (haLo k) (haHi k) (hwEL k) (hwBdd k) hp hq hMt hMy (hDist.le.trans hηAllLeRs)
      exact hOsc.trans hs.le
  -- Diagonalize across `K_box m` (`m = 0, 1, 2, ...`):
  have hStep : ∀ (m : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ (τ : ℕ → ℕ) (w_m : ℝ × ℝ → ℝ), StrictMono τ ∧ ContinuousOn w_m (K_box m) ∧
        (∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K_box m, |W_seq (σ (τ n)) p - w_m p| ≤ ε) := by
    intro m σ _
    exact exists_subseq_uniform_limit_on_compact (hKCompact m) (fun n => W_seq (σ n))
      (fun n p _ => gridBilinear_abs_le (w_disc (σ n)) (hwBdd (σ n)) p)
      (fun ε hε => by
        obtain ⟨η, hηPos, hη⟩ := hEqui m ε hε
        exact ⟨η, hηPos, fun n p hp q hq hd => hη (σ n) p hp q hq hd⟩)
  choose stepSub stepW stepMono stepCont stepUnif using hStep
  let tower : ℕ → {σ : ℕ → ℕ // StrictMono σ} := fun m =>
    Nat.rec ⟨id, strictMono_id⟩
      (fun k acc => ⟨acc.1 ∘ stepSub k acc.1 acc.2, acc.2.comp (stepMono k acc.1 acc.2)⟩) m
  have hTowerSub : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (tower m₂).1 = (tower m₁).1 ∘ ρ := by
    intro m₁ m₂ hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => exact ⟨id, strictMono_id, by simp⟩
    | succ d ih =>
      obtain ⟨ρ, hρM, hρEq⟩ := ih (Nat.le_add_right m₁ d)
      refine ⟨ρ ∘ stepSub (m₁ + d) (tower (m₁ + d)).1 (tower (m₁ + d)).2,
        hρM.comp (stepMono (m₁ + d) (tower (m₁ + d)).1 (tower (m₁ + d)).2), ?_⟩
      funext n
      exact congrArg (fun f => f (stepSub (m₁ + d) (tower (m₁ + d)).1 (tower (m₁ + d)).2 n)) hρEq
  let φ : ℕ → ℕ := fun n => (tower n).1 n
  have hφMono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨ρ, hρM, hρEq⟩ := hTowerSub n (n + 1) (Nat.le_succ n)
    have hLt : n < ρ (n + 1) := lt_of_le_of_lt (hρM.id_le n) (hρM (Nat.lt_succ_self n))
    change (tower n).1 n < (tower (n + 1)).1 (n + 1)
    rw [hρEq, Function.comp_apply]; exact (tower n).2 hLt
  let w_loc (m : ℕ) : ℝ × ℝ → ℝ := stepW m (tower m).1 (tower m).2
  have hφUnif (m : ℕ) : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K_box m, |W_seq (φ n) p - w_loc m p| ≤ ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := stepUnif m (tower m).1 (tower m).2 ε hε
    refine ⟨max N₀ (m + 1), fun n hn p hp => ?_⟩
    obtain ⟨ρ, hρM, hρEq⟩ := hTowerSub (m + 1) n ((le_max_right N₀ (m + 1)).trans hn)
    have hρn : N₀ ≤ ρ n := ((le_max_left N₀ (m + 1)).trans hn).trans (hρM.id_le n)
    have hEq : φ n = (tower m).1 (stepSub m (tower m).1 (tower m).2 (ρ n)) := by
      change (tower n).1 n = _; rw [hρEq]; rfl
    rw [hEq]; exact hN₀ (ρ n) hρn p hp
  have hAgree {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {p : ℝ × ℝ} (hp : p ∈ K_box m₁) : w_loc m₁ p = w_loc m₂ p := by
    have hLim1 : Tendsto (fun n => W_seq (φ n) p) atTop (𝓝 (w_loc m₁ p)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hφUnif m₁ (ε / 2) (half_pos hε)
      exact ⟨N₀, fun n hn => by rw [Real.dist_eq]; exact (hN₀ n hn p hp).trans_lt (half_lt_self hε)⟩
    have hLim2 : Tendsto (fun n => W_seq (φ n) p) atTop (𝓝 (w_loc m₂ p)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hφUnif m₂ (ε / 2) (half_pos hε)
      exact ⟨N₀, fun n hn => by rw [Real.dist_eq]; exact (hN₀ n hn p (hKMono h hp)).trans_lt (half_lt_self hε)⟩
    exact tendsto_nhds_unique hLim1 hLim2
  classical
  have hMemBox (p : ℝ × ℝ) (hp : p ∈ Ω) : ∃ m : ℕ, p ∈ K_box m := by
    obtain ⟨m, hm⟩ := hCompactInK {p} isCompact_singleton (Set.singleton_subset_iff.mpr hp)
    exact ⟨m, hm rfl⟩
  let w (p : ℝ × ℝ) : ℝ := if hp : p ∈ Ω then w_loc (hMemBox p hp).choose p else 0
  have hwEqLoc (m : ℕ) {p : ℝ × ℝ} (hp : p ∈ K_box m) : w p = w_loc m p := by
    have hpΩ : p ∈ Ω := hKSubΩ m hp
    simp only [w, dif_pos hpΩ]
    let m' := (hMemBox p hpΩ).choose
    have hm' : p ∈ K_box m' := (hMemBox p hpΩ).choose_spec
    rcases le_total m' m with hle | hle
    · exact hAgree hle hm'
    · exact (hAgree hle hp).symm
  have hUnifAll : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |W_seq (φ n) p - w p| ≤ ε := by
    intro K hK hSub ε hε
    obtain ⟨m, hm⟩ := hCompactInK K hK hSub
    obtain ⟨N₀, hN₀⟩ := hφUnif m ε hε
    exact ⟨N₀, fun n hn p hp => by rw [hwEqLoc m (hm hp)]; exact hN₀ n hn p (hm hp)⟩
  have hwCont : ContinuousOn w Ω := by
    intro p hp
    obtain ⟨m, hm⟩ := hMemBox p hp
    have hMemN : K_box (m + 1) ∈ 𝓝 p := by
      have hInt : p ∈ Ioo (t₁ + 2 * δ_seq (m + 1)) (t₂ - 2 * δ_seq (m + 1)) ×ˢ
          Ioo (y₁ + 2 * δ_seq (m + 1)) (y₂ - 2 * δ_seq (m + 1)) := by
        have hLt : δ_seq (m + 1) < δ_seq m := div_lt_div_of_pos_left hδ₀Pos
          (Nat.cast_pos.mpr (Nat.succ_pos m)) (by exact_mod_cast Nat.lt_succ_self (m + 1))
        exact ⟨⟨by linarith only [hm.1.1, hLt], by linarith only [hm.1.2, hLt]⟩,
          ⟨by linarith only [hm.2.1, hLt], by linarith only [hm.2.2, hLt]⟩⟩
      exact Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hInt)
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hCAt : ContinuousAt (w_loc (m + 1)) p := (stepCont (m + 1) (tower (m + 1)).1 (tower (m + 1)).2).continuousAt hMemN
    have hEqAt : w =ᶠ[𝓝 p] w_loc (m + 1) := Filter.eventually_of_mem hMemN fun q hq => hwEqLoc (m + 1) hq
    exact (hCAt.congr hEqAt.symm).continuousWithinAt
  have hwBddLim : ∀ p ∈ Ω, |w p| ≤ W := fun p hp => by
    have hLim : Tendsto (fun n => |W_seq (φ n) p|) atTop (𝓝 |w p|) := by
      apply Tendsto.abs
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hUnifAll {p} isCompact_singleton (Set.singleton_subset_iff.mpr hp) (ε / 2) (half_pos hε)
      exact ⟨N₀, fun n hn => by rw [Real.dist_eq]; exact (hN₀ n hn p rfl).trans_lt (half_lt_self hε)⟩
    exact le_of_tendsto hLim (Eventually.of_forall fun n => gridBilinear_abs_le (w_disc (φ n)) (hwBdd (φ n)) p)
  have hwOsc : ∀ {δ : ℝ}, 0 < δ → ∀ {s : ℕ} {p q : ℝ × ℝ},
      p ∈ Icc (t₁ + 2 * δ) (t₂ - 2 * δ) ×ˢ Icc (y₁ + 2 * δ) (y₂ - 2 * δ) →
      q ∈ Icc (t₁ + 2 * δ) (t₂ - 2 * δ) ×ˢ Icc (y₁ + 2 * δ) (y₂ - 2 * δ) →
      dist p q ≤ δ / (36 * κ * (3 : ℝ) ^ (s + 2)) →
      |w p - w q| ≤ (63 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s := by
    intro δ hδ s p q hp hq hDist
    have hpΩ : p ∈ Ω := ⟨⟨by linarith only [hp.1.1, hδ], by linarith only [hp.1.2, hδ]⟩,
      ⟨by linarith only [hp.2.1, hδ], by linarith only [hp.2.2, hδ]⟩⟩
    have hqΩ : q ∈ Ω := ⟨⟨by linarith only [hq.1.1, hδ], by linarith only [hq.1.2, hδ]⟩,
      ⟨by linarith only [hq.2.1, hδ], by linarith only [hq.2.2, hδ]⟩⟩
    have hPtLim (x : ℝ × ℝ) (hx : x ∈ Ω) : Tendsto (fun n => W_seq (φ n) x) atTop (𝓝 (w x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hUnifAll {x} isCompact_singleton (Set.singleton_subset_iff.mpr hx) (ε / 2) (half_pos hε)
      exact ⟨N₀, fun n hn => by rw [Real.dist_eq]; exact (hN₀ n hn x rfl).trans_lt (half_lt_self hε)⟩
    have hLimDiff : Tendsto (fun n => |W_seq (φ n) p - W_seq (φ n) q|) atTop (𝓝 |w p - w q|) :=
      ((hPtLim p hpΩ).sub (hPtLim q hqΩ)).abs
    have hCutPos : 0 < δ / (36 * (3 : ℝ) ^ (s + 2)) := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hhtZero.comp hφMono.tendsto_atTop)) _ hCutPos
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hhyZero.comp hφMono.tendsto_atTop)) _ hCutPos
    refine le_of_tendsto hLimDiff (eventually_atTop.mpr ⟨max N₁ N₂, fun n hn => ?_⟩)
    have hMt : ht_seq (φ n) ≤ δ / (36 * (3 : ℝ) ^ (s + 2)) := by
      have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
      simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_pos (hhtPos (φ n))] at h1; exact h1.le
    have hMy : hy_seq (φ n) ≤ δ / (36 * (3 : ℝ) ^ (s + 2)) := by
      have h1 := hN₂ n ((le_max_right N₁ N₂).trans hn)
      simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_pos (hhyPos (φ n))] at h1; exact h1.le
    exact gridBilinear_interior_osc_of_linElliptic ht hy hδ hlam hW hκ1 (hκt (φ n)) (hκy (φ n))
      (haLo (φ n)) (haHi (φ n)) (hwEL (φ n)) (hwBdd (φ n)) hp hq hMt hMy hDist
  exact ⟨φ, w, hφMono, hwCont, hwBddLim, hwOsc, hUnifAll⟩

/-! ### Part 3: Classical `C²` Upgrade from Weak Nonlinear Euler–Lagrange Equation -/

/-- Exact derivative of the nonlinear flux `inverseHeightFlux u = -(π²/3) u⁻³` for `u ≠ 0`. -/
lemma hasDerivAt_inverseHeightFlux {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt inverseHeightFlux (Real.pi ^ 2 * u⁻¹ ^ 4) u := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-(3 : ℤ))) (((-(3 : ℤ) : ℤ) : ℝ) * u ^ (-(3 : ℤ) - 1)) u :=
    hasDerivAt_zpow (-(3 : ℤ)) u (Or.inl hu)
  have h2 := h1.const_mul (-(Real.pi ^ 2 / 3))
  have hVal : -(Real.pi ^ 2 / 3) * (((-(3 : ℤ) : ℤ) : ℝ) * u ^ (-(3 : ℤ) - 1)) = Real.pi ^ 2 * u⁻¹ ^ 4 := by
    have hz : u ^ (-(3 : ℤ) - 1) = u⁻¹ ^ 4 := by
      rw [show (-(3 : ℤ) - 1 : ℤ) = -((4 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast, inv_pow]
    rw [hz]; push_cast; ring
  rw [hVal] at h2
  exact h2

set_option maxHeartbeats 1000000 in
/-- If `F` has `C¹` partial derivatives `(F_t, F_y)` on an open set `Ω` with `F_y < 0` on `Ω`
and satisfies the weak nonlinear inverse-height Euler–Lagrange equation on `Ω`, then `F` is
classically `C²` on `Ω` (`ContDiffOn ℝ 2 F Ω`) and satisfies `SatisfiesInverseHeightEquation F p`
at every `p ∈ Ω`. -/
theorem satisfiesInverseHeightEquation_of_weakEL_contDiff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F F_t F_y : ℝ × ℝ → ℝ}
    (hFDeriv : ∀ p ∈ Ω,
      HasFDerivAt F (F_t p • ContinuousLinearMap.fst ℝ ℝ ℝ + F_y p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hFtCD1 : ContDiffOn ℝ 1 F_t Ω) (hFyCD1 : ContDiffOn ℝ 1 F_y Ω)
    (hFyNeg : ∀ p ∈ Ω, F_y p < 0)
    (hWeakEL : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, (F_t p * fderiv ℝ ψ p (1, 0) + inverseHeightFlux (F_y p) * fderiv ℝ ψ p (0, 1))) = 0) :
    ContDiffOn ℝ 2 F Ω ∧
    (∀ p ∈ Ω, inverseHeightPartialY F p = F_y p) ∧
    (∀ p ∈ Ω, SatisfiesInverseHeightEquation F p) := by
  -- Step 1: `ContDiffOn ℝ 2 F Ω` since `fderivWithin ℝ F Ω = F_t • fst + F_y • snd` is `ContDiffOn ℝ 1`!
  have hFCD2 : ContDiffOn ℝ 2 F Ω := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin hΩ.uniqueDiffOn]
    refine ⟨fun p hp => (hFDeriv p hp).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    have hL : ContDiffOn ℝ 1
        (fun p => F_t p • ContinuousLinearMap.fst ℝ ℝ ℝ + F_y p • ContinuousLinearMap.snd ℝ ℝ ℝ) Ω :=
      (hFtCD1.smul contDiffOn_const).add (hFyCD1.smul contDiffOn_const)
    refine hL.congr fun p hp => ?_
    rw [fderivWithin_of_isOpen hΩ hp, (hFDeriv p hp).fderiv]
  -- Step 2: Identify 1D partial derivatives of `F` with `F_t`, `F_y`, and second partials!
  have hProdX (x y : ℝ) : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x := by
    exact (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  have hProdY (x y : ℝ) : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) y := by
    exact (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have hPartT (p : ℝ × ℝ) (hp : p ∈ Ω) : deriv (fun t => F (t, p.2)) p.1 = F_t p := by
    have h := (hFDeriv p hp).comp_hasDerivAt p.1 (hProdX p.1 p.2)
    simpa [Function.comp_def] using h.deriv
  have hPartY (p : ℝ × ℝ) (hp : p ∈ Ω) : inverseHeightPartialY F p = F_y p := by
    have h := (hFDeriv p hp).comp_hasDerivAt p.2 (hProdY p.1 p.2)
    simpa [inverseHeightPartialY,Function.comp_def] using h.deriv
  have hSecT (p : ℝ × ℝ) (hp : p ∈ Ω) :
      inverseHeightSecondT F p = fderiv ℝ F_t p (1, 0) := by
    have hNhds : {t : ℝ | (t, p.2) ∈ Ω} ∈ 𝓝 p.1 :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
    have hEv : deriv (fun t => F (t, p.2)) =ᶠ[𝓝 p.1] fun t => F_t (t, p.2) :=
      Filter.eventually_of_mem hNhds fun t ht => hPartT (t, p.2) ht
    unfold inverseHeightSecondT
    rw [hEv.deriv_eq]
    have hCD := hFtCD1.contDiffAt (hΩ.mem_nhds hp)
    exact ((hCD.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.1 (hProdX p.1 p.2)).deriv
  have hSecY (p : ℝ × ℝ) (hp : p ∈ Ω) :
      inverseHeightSecondY F p = fderiv ℝ F_y p (0, 1) := by
    have hNhds : {s : ℝ | (p.1, s) ∈ Ω} ∈ 𝓝 p.2 :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
    have hEv : deriv (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun s => F_y (p.1, s) :=
      Filter.eventually_of_mem hNhds fun s hs => hPartY (p.1, s) hs
    unfold inverseHeightSecondY
    rw [hEv.deriv_eq]
    have hCD := hFyCD1.contDiffAt (hΩ.mem_nhds hp)
    exact ((hCD.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.2 (hProdY p.1 p.2)).deriv
  -- Step 3: Pointwise PDE residual `R(p) := fderiv F_t p (1, 0) + π² (F_y p)⁻¹^4 fderiv F_y p (0, 1)` is continuous on `Ω`!
  let R_res (p : ℝ × ℝ) : ℝ := fderiv ℝ F_t p (1, 0) + Real.pi ^ 2 * (F_y p)⁻¹ ^ 4 * fderiv ℝ F_y p (0, 1)
  have hDtC : ContinuousOn (fun p => fderiv ℝ F_t p (1, 0)) Ω := by
    have hF := hFtCD1.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl
    have hEval : ContinuousOn (fun p => fderivWithin ℝ F_t Ω p (1, 0)) Ω :=
      hF.clm_apply continuousOn_const
    exact hEval.congr fun p hp => by
      change fderiv ℝ F_t p (1, 0) = fderivWithin ℝ F_t Ω p (1, 0)
      rw [fderivWithin_of_isOpen hΩ hp]
  have hDyC : ContinuousOn (fun p => fderiv ℝ F_y p (0, 1)) Ω := by
    have hF := hFyCD1.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl
    have hEval : ContinuousOn (fun p => fderivWithin ℝ F_y Ω p (0, 1)) Ω :=
      hF.clm_apply continuousOn_const
    exact hEval.congr fun p hp => by
      change fderiv ℝ F_y p (0, 1) = fderivWithin ℝ F_y Ω p (0, 1)
      rw [fderivWithin_of_isOpen hΩ hp]
  have hFluxCont : ContinuousOn (fun p => inverseHeightFlux (F_y p)) Ω := by
    have hPow : ContinuousOn (fun p => F_y p ^ (-3 : ℤ)) Ω :=
      hFyCD1.continuousOn.zpow₀ _ fun p hp => Or.inl (hFyNeg p hp).ne
    exact continuousOn_const.mul hPow
  have hResCont : ContinuousOn R_res Ω := by
    have hInvC : ContinuousOn (fun p => (F_y p)⁻¹ ^ 4) Ω :=
      (hFyCD1.continuousOn.inv₀ fun p hp => (hFyNeg p hp).ne).pow 4
    exact hDtC.add ((continuousOn_const.mul hInvC).mul hDyC)
  -- Step 4: Integration by parts on any closed box `closedBall p₀ r ⊆ Ω` against a `ContDiffBump p₀` shows `R_res p₀ = 0`!
  have hResZero (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ Ω) : R_res p₀ = 0 := by
    by_contra hNe
    -- Pick `r > 0` with `closedBall p₀ r ⊆ Ω` and `R_res` strictly same sign as `R_res p₀` on `closedBall p₀ r`!
    obtain ⟨r₁, hr₁Pos, hr₁Sub⟩ := Metric.isOpen_iff.mp hΩ p₀ hp₀
    have hPosAbs : 0 < |R_res p₀| / 2 := half_pos (abs_pos.mpr hNe)
    obtain ⟨r₂, hr₂Pos, hr₂⟩ := Metric.continuousAt_iff.mp (hResCont.continuousAt (hΩ.mem_nhds hp₀))
      (|R_res p₀| / 2) hPosAbs
    let r : ℝ := min (r₁ / 2) (r₂ / 2)
    have hrPos : 0 < r := lt_min (half_pos hr₁Pos) (half_pos hr₂Pos)
    have hClosSub : Metric.closedBall p₀ r ⊆ Ω :=
      (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁Pos))).trans hr₁Sub
    let χ : ContDiffBump p₀ :=
      { rIn := r / 2
        rOut := r
        rIn_pos := half_pos hrPos
        rIn_lt_rOut := half_lt_self hrPos }
    have hχSub : tsupport χ ⊆ Metric.closedBall p₀ r := by rw [χ.tsupport_eq]
    have hχSubΩ : tsupport χ ⊆ Ω := hχSub.trans hClosSub
    -- 1D FTC integration by parts on `B := Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Icc (p₀.2 - r) (p₀.2 + r) = closedBall p₀ r`:
    have hBoxEq : Metric.closedBall p₀ r = Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Icc (p₀.2 - r) (p₀.2 + r) := by
      ext q; simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le, Set.mem_prod, Set.mem_Icc]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hIBP_t : (∫ p : ℝ × ℝ, F_t p * fderiv ℝ χ p (1, 0)) = -(∫ p in Metric.closedBall p₀ r, fderiv ℝ F_t p (1, 0) * χ p) := by
      have hOut : (∫ p : ℝ × ℝ, F_t p * fderiv ℝ χ p (1, 0)) = ∫ p in Metric.closedBall p₀ r, F_t p * fderiv ℝ χ p (1, 0) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          have h0 : fderiv ℝ χ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hχSub (tsupport_fderiv_subset ℝ h))
          simp [h0]).symm
      rw [hOut, hBoxEq]
      have hIntL : IntegrableOn (fun p : ℝ × ℝ => F_t p * fderiv ℝ χ p (1, 0))
          (Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Icc (p₀.2 - r) (p₀.2 + r)) :=
        ((hFtCD1.continuousOn.mono (hBoxEq ▸ hClosSub)).mul
          ((χ.contDiff (n := (⊤ : ℕ∞)).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hIntR : IntegrableOn (fun p : ℝ × ℝ => fderiv ℝ F_t p (1, 0) * χ p)
          (Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Icc (p₀.2 - r) (p₀.2 + r)) := by
        have hC := hDtC
        exact ((hC.mono (hBoxEq ▸ hClosSub)).mul χ.continuous.continuousOn).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hIntL hIntR
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      rw [MeasureTheory.integral_prod_symm _ hIntL, MeasureTheory.integral_prod_symm _ hIntR, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith only [hrPos] : p₀.1 - r ≤ p₀.1 + r),
        ← intervalIntegral.integral_of_le (by linarith only [hrPos] : p₀.1 - r ≤ p₀.1 + r)]
      have hFTC : (∫ t in (p₀.1 - r)..(p₀.1 + r), (fderiv ℝ F_t (t, y) (1, 0) * χ (t, y) + F_t (t, y) * fderiv ℝ χ (t, y) (1, 0))) = 0 := by
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := p₀.1 - r) (b := p₀.1 + r)
          (f := fun t => F_t (t, y) * χ (t, y))
          (f' := fun t => fderiv ℝ F_t (t, y) (1, 0) * χ (t, y) + F_t (t, y) * fderiv ℝ χ (t, y) (1, 0))
          (fun t ht => by
            rw [Set.uIcc_of_le (by linarith only [hrPos])] at ht
            have hMem : (t, y) ∈ Ω := hClosSub (hBoxEq ▸ ⟨ht, hy⟩)
            have hd1 : HasDerivAt (fun s => F_t (s, y)) (fderiv ℝ F_t (t, y) (1, 0)) t :=
              ((hFtCD1.contDiffAt (hΩ.mem_nhds hMem)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hProdX t y)
            have hDerivX : ∀ (g : ℝ × ℝ → ℝ), DifferentiableAt ℝ g (t, y) →
                HasDerivAt (fun s => g (s, y)) (fderiv ℝ g (t, y) (1, 0)) t := fun g hg =>
              hg.hasFDerivAt.comp_hasDerivAt t (hProdX t y)
            have hd2 : HasDerivAt (fun s => (χ : ℝ × ℝ → ℝ) (s, y)) (fderiv ℝ (χ : ℝ × ℝ → ℝ) (t, y) (1, 0)) t :=
              hDerivX (χ : ℝ × ℝ → ℝ) (χ.contDiff (n := (⊤ : ℕ∞)).differentiable (by simp) (t, y))
            exact hd1.mul hd2)
          (by
            have hC1 : ContinuousOn (fun t => fderiv ℝ F_t (t, y) (1, 0) * χ (t, y)) (Icc (p₀.1 - r) (p₀.1 + r)) := by
              have hC := hDtC
              exact (hC.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => hClosSub (hBoxEq ▸ ⟨ht, hy⟩)).mul
                (χ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
            have hC2 : ContinuousOn (fun t => F_t (t, y) * fderiv ℝ χ (t, y) (1, 0)) (Icc (p₀.1 - r) (p₀.1 + r)) :=
              (hFtCD1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => hClosSub (hBoxEq ▸ ⟨ht, hy⟩)).mul
                (((χ.contDiff (n := (⊤ : ℕ∞)).continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_id.prodMk continuous_const)).continuousOn
            exact (hC1.add hC2).intervalIntegrable_of_Icc (by linarith only [hrPos]))
        have hEnd1 : χ (p₀.1 + r, y) = 0 := χ.zero_of_le_dist (by
          dsimp only [χ]; rw [Prod.dist_eq, Real.dist_eq]; exact le_trans (by simp [abs_of_pos hrPos]) (le_max_left _ _))
        have hEnd2 : χ (p₀.1 - r, y) = 0 := χ.zero_of_le_dist (by
          dsimp only [χ]; rw [Prod.dist_eq, Real.dist_eq]; exact le_trans (by simp [abs_of_pos hrPos]) (le_max_left _ _))
        rw [h1]; simp only [hEnd1, hEnd2, mul_zero, sub_self]
      have hI1 : IntervalIntegrable (fun t => fderiv ℝ F_t (t, y) (1, 0) * χ (t, y)) volume (p₀.1 - r) (p₀.1 + r) := by
        have hC := hDtC
        exact ((hC.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => hClosSub (hBoxEq ▸ ⟨ht, hy⟩)).mul
          (χ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn).intervalIntegrable_of_Icc (by linarith only [hrPos])
      have hI2 : IntervalIntegrable (fun t => F_t (t, y) * fderiv ℝ χ (t, y) (1, 0)) volume (p₀.1 - r) (p₀.1 + r) :=
        ((hFtCD1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => hClosSub (hBoxEq ▸ ⟨ht, hy⟩)).mul
          (((χ.contDiff (n := (⊤ : ℕ∞)).continuous_fderiv (by simp)).clm_apply continuous_const).comp
            (continuous_id.prodMk continuous_const)).continuousOn).intervalIntegrable_of_Icc (by linarith only [hrPos])
      rw [intervalIntegral.integral_add hI1 hI2] at hFTC
      linarith only [hFTC]
    have hIBP_y : (∫ p : ℝ × ℝ, inverseHeightFlux (F_y p) * fderiv ℝ χ p (0, 1)) =
        -(∫ p in Metric.closedBall p₀ r, (Real.pi ^ 2 * (F_y p)⁻¹ ^ 4 * fderiv ℝ F_y p (0, 1)) * χ p) := by
      have hOut : (∫ p : ℝ × ℝ, inverseHeightFlux (F_y p) * fderiv ℝ χ p (0, 1)) =
          ∫ p in Metric.closedBall p₀ r, inverseHeightFlux (F_y p) * fderiv ℝ χ p (0, 1) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          have h0 : fderiv ℝ χ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hχSub (tsupport_fderiv_subset ℝ h))
          simp [h0]).symm
      rw [hOut, hBoxEq]
      have hIntL : IntegrableOn (fun p : ℝ × ℝ => inverseHeightFlux (F_y p) * fderiv ℝ χ p (0, 1))
          (Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Icc (p₀.2 - r) (p₀.2 + r)) :=
        ((hFluxCont.mono (hBoxEq ▸ hClosSub)).mul
          ((χ.contDiff (n := (⊤ : ℕ∞)).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hFluxDerC : ContinuousOn (fun p => Real.pi ^ 2 * (F_y p)⁻¹ ^ 4 * fderiv ℝ F_y p (0, 1)) Ω := by
        exact (continuousOn_const.mul ((hFyCD1.continuousOn.inv₀ fun p hp => (hFyNeg p hp).ne).pow 4)).mul hDyC
      have hIntR : IntegrableOn (fun p : ℝ × ℝ => (Real.pi ^ 2 * (F_y p)⁻¹ ^ 4 * fderiv ℝ F_y p (0, 1)) * χ p)
          (Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Icc (p₀.2 - r) (p₀.2 + r)) :=
        ((hFluxDerC.mono (hBoxEq ▸ hClosSub)).mul χ.continuous.continuousOn).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hIntL hIntR
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      rw [MeasureTheory.integral_prod _ hIntL, MeasureTheory.integral_prod _ hIntR, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith only [hrPos] : p₀.2 - r ≤ p₀.2 + r),
        ← intervalIntegral.integral_of_le (by linarith only [hrPos] : p₀.2 - r ≤ p₀.2 + r)]
      have hFTC : (∫ s in (p₀.2 - r)..(p₀.2 + r),
          ((Real.pi ^ 2 * (F_y (t, s))⁻¹ ^ 4 * fderiv ℝ F_y (t, s) (0, 1)) * χ (t, s) +
            inverseHeightFlux (F_y (t, s)) * fderiv ℝ χ (t, s) (0, 1))) = 0 := by
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := p₀.2 - r) (b := p₀.2 + r)
          (f := fun s => inverseHeightFlux (F_y (t, s)) * χ (t, s))
          (f' := fun s => (Real.pi ^ 2 * (F_y (t, s))⁻¹ ^ 4 * fderiv ℝ F_y (t, s) (0, 1)) * χ (t, s) +
            inverseHeightFlux (F_y (t, s)) * fderiv ℝ χ (t, s) (0, 1))
          (fun s hs => by
            rw [Set.uIcc_of_le (by linarith only [hrPos])] at hs
            have hMem : (t, s) ∈ Ω := hClosSub (hBoxEq ▸ ⟨ht, hs⟩)
            have hdFy : HasDerivAt (fun u => F_y (t, u)) (fderiv ℝ F_y (t, s) (0, 1)) s :=
              ((hFyCD1.contDiffAt (hΩ.mem_nhds hMem)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hProdY t s)
            have hCompFlux : ∀ (φ : ℝ → ℝ) (φ' : ℝ), HasDerivAt φ φ' s → φ s ≠ 0 →
                HasDerivAt (fun u => inverseHeightFlux (φ u)) (Real.pi ^ 2 * (φ s)⁻¹ ^ 4 * φ') s :=
              fun φ φ' hφ hNe => (hasDerivAt_inverseHeightFlux hNe).comp s hφ
            have hd1 : HasDerivAt (fun u => inverseHeightFlux (F_y (t, u)))
                (Real.pi ^ 2 * (F_y (t, s))⁻¹ ^ 4 * fderiv ℝ F_y (t, s) (0, 1)) s :=
              hCompFlux (fun u => F_y (t, u)) (fderiv ℝ F_y (t, s) (0, 1)) hdFy (hFyNeg (t, s) hMem).ne
            have hDerivY : ∀ (g : ℝ × ℝ → ℝ), DifferentiableAt ℝ g (t, s) →
                HasDerivAt (fun u => g (t, u)) (fderiv ℝ g (t, s) (0, 1)) s := fun g hg =>
              hg.hasFDerivAt.comp_hasDerivAt s (hProdY t s)
            have hd2 : HasDerivAt (fun u => (χ : ℝ × ℝ → ℝ) (t, u)) (fderiv ℝ (χ : ℝ × ℝ → ℝ) (t, s) (0, 1)) s :=
              hDerivY (χ : ℝ × ℝ → ℝ) (χ.contDiff (n := (⊤ : ℕ∞)).differentiable (by simp) (t, s))
            exact hd1.mul hd2)
          (by
            have hC1 : ContinuousOn (fun s => (Real.pi ^ 2 * (F_y (t, s))⁻¹ ^ 4 * fderiv ℝ F_y (t, s) (0, 1)) * χ (t, s))
                (Icc (p₀.2 - r) (p₀.2 + r)) :=
              (hFluxDerC.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => hClosSub (hBoxEq ▸ ⟨ht, hs⟩)).mul
                (χ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
            have hC2 : ContinuousOn (fun s => inverseHeightFlux (F_y (t, s)) * fderiv ℝ χ (t, s) (0, 1))
                (Icc (p₀.2 - r) (p₀.2 + r)) :=
              (hFluxCont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => hClosSub (hBoxEq ▸ ⟨ht, hs⟩)).mul
                (((χ.contDiff (n := (⊤ : ℕ∞)).continuous_fderiv (by simp)).clm_apply continuous_const).comp
                  (continuous_const.prodMk continuous_id)).continuousOn
            exact (hC1.add hC2).intervalIntegrable_of_Icc (by linarith only [hrPos]))
        have hEnd1 : χ (t, p₀.2 + r) = 0 := χ.zero_of_le_dist (by
          dsimp only [χ]; rw [Prod.dist_eq, Real.dist_eq]; exact le_trans (by simp [abs_of_pos hrPos]) (le_max_right _ _))
        have hEnd2 : χ (t, p₀.2 - r) = 0 := χ.zero_of_le_dist (by
          dsimp only [χ]; rw [Prod.dist_eq, Real.dist_eq]; exact le_trans (by simp [abs_of_pos hrPos]) (le_max_right _ _))
        rw [h1]; simp only [hEnd1, hEnd2, mul_zero, sub_self]
      have hI1 : IntervalIntegrable (fun s => (Real.pi ^ 2 * (F_y (t, s))⁻¹ ^ 4 * fderiv ℝ F_y (t, s) (0, 1)) * χ (t, s))
          volume (p₀.2 - r) (p₀.2 + r) :=
        ((hFluxDerC.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => hClosSub (hBoxEq ▸ ⟨ht, hs⟩)).mul
          (χ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn).intervalIntegrable_of_Icc (by linarith only [hrPos])
      have hI2 : IntervalIntegrable (fun s => inverseHeightFlux (F_y (t, s)) * fderiv ℝ χ (t, s) (0, 1))
          volume (p₀.2 - r) (p₀.2 + r) :=
        ((hFluxCont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => hClosSub (hBoxEq ▸ ⟨ht, hs⟩)).mul
          (((χ.contDiff (n := (⊤ : ℕ∞)).continuous_fderiv (by simp)).clm_apply continuous_const).comp
            (continuous_const.prodMk continuous_id)).continuousOn).intervalIntegrable_of_Icc (by linarith only [hrPos])
      rw [intervalIntegral.integral_add hI1 hI2] at hFTC
      linarith only [hFTC]
    -- Combine `hWeakEL χ` with `hIBP_t` and `hIBP_y`: `∫_{closedBall p₀ r} R_res p * χ p = 0`!
    have hInt1 : Integrable (fun p : ℝ × ℝ => F_t p * fderiv ℝ χ p (1, 0)) volume := by
      have hI : IntegrableOn (fun p : ℝ × ℝ => F_t p * fderiv ℝ χ p (1, 0)) (Metric.closedBall p₀ r) volume :=
        ((hFtCD1.continuousOn.mono hClosSub).mul
          ((χ.contDiff (n := (⊤ : ℕ∞)).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).integrableOn_compact
          (isCompact_closedBall p₀ r)
      refine (integrable_indicator_iff measurableSet_closedBall).mpr hI |>.congr (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ Metric.closedBall p₀ r
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]
        have h0 : fderiv ℝ χ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hχSub (tsupport_fderiv_subset ℝ h))
        simp [h0]
    have hInt2 : Integrable (fun p : ℝ × ℝ => inverseHeightFlux (F_y p) * fderiv ℝ χ p (0, 1)) volume := by
      have hI : IntegrableOn (fun p : ℝ × ℝ => inverseHeightFlux (F_y p) * fderiv ℝ χ p (0, 1)) (Metric.closedBall p₀ r) volume :=
        ((hFluxCont.mono hClosSub).mul
          ((χ.contDiff (n := (⊤ : ℕ∞)).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).integrableOn_compact
          (isCompact_closedBall p₀ r)
      refine (integrable_indicator_iff measurableSet_closedBall).mpr hI |>.congr (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ Metric.closedBall p₀ r
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]
        have h0 : fderiv ℝ χ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hχSub (tsupport_fderiv_subset ℝ h))
        simp [h0]
    have hEL0 := hWeakEL χ χ.contDiff χ.hasCompactSupport hχSubΩ
    rw [integral_add hInt1 hInt2, hIBP_t, hIBP_y] at hEL0
    have hI_R1 : IntegrableOn (fun p => fderiv ℝ F_t p (1, 0) * χ p) (Metric.closedBall p₀ r) := by
      have hC := hDtC
      exact ((hC.mono hClosSub).mul χ.continuous.continuousOn).integrableOn_compact (isCompact_closedBall p₀ r)
    have hI_R2 : IntegrableOn (fun p => (Real.pi ^ 2 * (F_y p)⁻¹ ^ 4 * fderiv ℝ F_y p (0, 1)) * χ p) (Metric.closedBall p₀ r) := by
      have hC : ContinuousOn (fun p => Real.pi ^ 2 * (F_y p)⁻¹ ^ 4 * fderiv ℝ F_y p (0, 1)) Ω :=
        (continuousOn_const.mul ((hFyCD1.continuousOn.inv₀ fun p hp => (hFyNeg p hp).ne).pow 4)).mul hDyC
      exact ((hC.mono hClosSub).mul χ.continuous.continuousOn).integrableOn_compact (isCompact_closedBall p₀ r)
    have hIntZero : (∫ p in Metric.closedBall p₀ r, R_res p * χ p) = 0 := by
      have hEq : (fun p => R_res p * χ p) = fun p => fderiv ℝ F_t p (1, 0) * χ p +
          (Real.pi ^ 2 * (F_y p)⁻¹ ^ 4 * fderiv ℝ F_y p (0, 1)) * χ p := funext fun p => by dsimp only [R_res]; ring
      rw [hEq, integral_add hI_R1 hI_R2]; linarith only [hEL0]
    -- Contradiction: `R_res` has strict constant sign on `closedBall p₀ r` and `χ = 1` on `ball p₀ (r / 2)`!
    have hSign : (∀ p ∈ Metric.closedBall p₀ r, |R_res p₀| / 2 ≤ R_res p) ∨
        (∀ p ∈ Metric.closedBall p₀ r, R_res p ≤ -(|R_res p₀| / 2)) := by
      rcases lt_or_gt_of_ne hNe with hNeg | hPos
      · right; intro p hp
        have hD : dist p p₀ < r₂ := lt_of_le_of_lt (Metric.mem_closedBall.mp hp) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂Pos))
        have h1 := hr₂ hD; rw [Real.dist_eq, abs_lt] at h1
        rw [abs_of_neg hNeg] at h1 ⊢; linarith only [h1.2]
      · left; intro p hp
        have hD : dist p p₀ < r₂ := lt_of_le_of_lt (Metric.mem_closedBall.mp hp) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂Pos))
        have h1 := hr₂ hD; rw [Real.dist_eq, abs_lt] at h1
        rw [abs_of_pos hPos] at h1 ⊢; linarith only [h1.1]
    have hChiPos : 0 < ∫ p in Metric.closedBall p₀ r, χ p := by
      have hSub : Metric.ball p₀ (r / 2) ⊆ Metric.closedBall p₀ r :=
        (Metric.ball_subset_ball (half_lt_self hrPos).le).trans Metric.ball_subset_closedBall
      have h1 : (∫ p in Metric.ball p₀ (r / 2), χ p) ≤ ∫ p in Metric.closedBall p₀ r, χ p :=
        setIntegral_mono_set (χ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall p₀ r))
          (Eventually.of_forall fun _ => χ.nonneg) (Eventually.of_forall fun _ h => hSub h)
      have h2 : (∫ p in Metric.ball p₀ (r / 2), χ p) = volume.real (Metric.ball p₀ (r / 2)) := by
        have hEq : Set.EqOn (fun p => χ p) (fun _ => (1 : ℝ)) (Metric.ball p₀ (r / 2)) := fun p hp =>
          χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)
        rw [setIntegral_congr_fun measurableSet_ball hEq, setIntegral_const, smul_eq_mul, mul_one]
      rw [h2, volume_real_sqBall p₀ (half_pos hrPos)] at h1
      linarith only [h1, show (0 : ℝ) < 4 * (r / 2) ^ 2 by positivity]
    have hIntRχ : IntegrableOn (fun p => R_res p * χ p) (Metric.closedBall p₀ r) :=
      ((hResCont.mono hClosSub).mul χ.continuous.continuousOn).integrableOn_compact (isCompact_closedBall p₀ r)
    have hIntχ : IntegrableOn (fun p => χ p) (Metric.closedBall p₀ r) :=
      χ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall p₀ r)
    rcases hSign with hPosAll | hNegAll
    · have hGe : (|R_res p₀| / 2) * (∫ p in Metric.closedBall p₀ r, χ p) ≤ ∫ p in Metric.closedBall p₀ r, R_res p * χ p := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hIntχ.const_mul _) hIntRχ measurableSet_closedBall fun p hp =>
          mul_le_mul_of_nonneg_right (hPosAll p hp) χ.nonneg
      nlinarith only [hGe, hIntZero, hPosAbs, hChiPos]
    · have hLe : (∫ p in Metric.closedBall p₀ r, R_res p * χ p) ≤ (-(|R_res p₀| / 2)) * (∫ p in Metric.closedBall p₀ r, χ p) := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on hIntRχ (hIntχ.const_mul _) measurableSet_closedBall fun p hp =>
          mul_le_mul_of_nonneg_right (hNegAll p hp) χ.nonneg
      nlinarith only [hLe, hIntZero, hPosAbs, hChiPos]
  refine ⟨hFCD2, hPartY, fun p hp => ?_⟩
  unfold SatisfiesInverseHeightEquation
  rw [hSecT p hp, hPartY p hp, hSecY p hp]
  exact hResZero p hp

/-! ### Part 4: Continuum `C²` Limit of Discrete Inverse-Height Solutions -/

private lemma gridCell_corner_dist_le {t₀ ht y₀ hy : ℝ} (_hht : 0 < ht) (_hhy : 0 < hy)
    {i j dt dy : ℕ} (hdt : dt ≤ 1) (hdy : dy ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ gridCell t₀ ht y₀ hy i j) :
    |(t₀ + ((i + dt : ℕ) : ℝ) * ht) - p.1| ≤ ht ∧
    |(y₀ + ((j + dy : ℕ) : ℝ) * hy) - p.2| ≤ hy := by
  simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hp
  have hdtR : (dt : ℝ) ≤ 1 := by exact_mod_cast hdt
  have hdyR : (dy : ℝ) ≤ 1 := by exact_mod_cast hdy
  constructor <;> rw [abs_le] <;> push_cast at hp ⊢
  · constructor <;> nlinarith only [hp.1.1, hp.1.2, _hht, hdtR, Nat.cast_nonneg (α := ℝ) dt]
  · constructor <;> nlinarith only [hp.2.1, hp.2.2, _hhy, hdyR, Nat.cast_nonneg (α := ℝ) dy]

/-- Domain restriction of `IsWeakDivElliptic` to any subset `Ω₁ ⊆ Ω₂`. -/
lemma IsWeakDivElliptic.mono {Ω₁ Ω₂ : Set (ℝ × ℝ)} (hSub : Ω₁ ⊆ Ω₂)
    {a w g_t g_y : ℝ × ℝ → ℝ} (h : IsWeakDivElliptic Ω₂ a w g_t g_y) :
    IsWeakDivElliptic Ω₁ a w g_t g_y where
  w_memLp K hK hK1 := h.w_memLp K hK (hK1.trans hSub)
  gt_memLp K hK hK1 := h.gt_memLp K hK (hK1.trans hSub)
  gy_memLp K hK hK1 := h.gy_memLp K hK (hK1.trans hSub)
  weak_dt ψ hψ hS hSub1 := h.weak_dt ψ hψ hS (hSub1.trans hSub)
  weak_dy ψ hψ hS hSub1 := h.weak_dy ψ hψ hS (hSub1.trans hSub)
  weak_pde ψ hψ hS hSub1 := h.weak_pde ψ hψ hS (hSub1.trans hSub)

lemma inverseHeightSecant_self {u : ℝ} (hu : u ≠ 0) :
    inverseHeightSecant u u = Real.pi ^ 2 / u ^ 4 := by
  unfold inverseHeightSecant
  field_simp [hu]
  ring

lemma abs_piSq_div_pow4_sub_le {c_lo c_hi p q : ℝ} (hclo : 0 < c_lo)
    (hpLo : c_lo ≤ -p) (hpHi : -p ≤ c_hi) (hqLo : c_lo ≤ -q) (hqHi : -q ≤ c_hi) :
    |Real.pi ^ 2 / p ^ 4 - Real.pi ^ 2 / q ^ 4| ≤ (4 * Real.pi ^ 2 * c_hi ^ 3 / c_lo ^ 8) * |p - q| := by
  have hpNeg : 0 < -p := hclo.trans_le hpLo
  have hqNeg : 0 < -q := hclo.trans_le hqLo
  have hp0 : p ≠ 0 := by linarith only [hpNeg]
  have hq0 : q ≠ 0 := by linarith only [hqNeg]
  have hpAbs : |p| ≤ c_hi := by rw [abs_of_neg (by linarith only [hpNeg])]; exact hpHi
  have hqAbs : |q| ≤ c_hi := by rw [abs_of_neg (by linarith only [hqNeg])]; exact hqHi
  have hp4 : c_lo ^ 4 ≤ p ^ 4 := by
    have hEq : p ^ 4 = (-p) ^ 4 := by ring
    rw [hEq]; exact pow_le_pow_left₀ hclo.le hpLo 4
  have hq4 : c_lo ^ 4 ≤ q ^ 4 := by
    have hEq : q ^ 4 = (-q) ^ 4 := by ring
    rw [hEq]; exact pow_le_pow_left₀ hclo.le hqLo 4
  have hDen : c_lo ^ 8 ≤ p ^ 4 * q ^ 4 := by
    calc c_lo ^ 8 = c_lo ^ 4 * c_lo ^ 4 := by ring
      _ ≤ p ^ 4 * q ^ 4 := mul_le_mul hp4 hq4 (by positivity) (by positivity)
  have hEq : Real.pi ^ 2 / p ^ 4 - Real.pi ^ 2 / q ^ 4 =
      Real.pi ^ 2 * (q - p) * (q ^ 3 + q ^ 2 * p + q * p ^ 2 + p ^ 3) / (p ^ 4 * q ^ 4) := by
    field_simp [pow_ne_zero 4 hp0, pow_ne_zero 4 hq0]; ring
  rw [hEq, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi ^ 2),
    abs_sub_comm q p, abs_of_pos (by positivity : 0 < p ^ 4 * q ^ 4)]
  have hPoly : |q ^ 3 + q ^ 2 * p + q * p ^ 2 + p ^ 3| ≤ 4 * c_hi ^ 3 := by
    have h1 : |q ^ 3| ≤ c_hi ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg q) hqAbs 3
    have h2 : |q ^ 2 * p| ≤ c_hi ^ 3 := by
      rw [abs_mul, abs_pow]
      calc |q| ^ 2 * |p| ≤ c_hi ^ 2 * c_hi :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg q) hqAbs 2) hpAbs (abs_nonneg p) (by positivity)
        _ = c_hi ^ 3 := by ring
    have h3 : |q * p ^ 2| ≤ c_hi ^ 3 := by
      rw [abs_mul, abs_pow]
      calc |q| * |p| ^ 2 ≤ c_hi * c_hi ^ 2 :=
            mul_le_mul hqAbs (pow_le_pow_left₀ (abs_nonneg p) hpAbs 2) (by positivity) (by linarith only [hclo, hpLo, hpHi])
        _ = c_hi ^ 3 := by ring
    have h4 : |p ^ 3| ≤ c_hi ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg p) hpAbs 3
    have hT1 := abs_add_le (q ^ 3 + q ^ 2 * p + q * p ^ 2) (p ^ 3)
    have hT2 := abs_add_le (q ^ 3 + q ^ 2 * p) (q * p ^ 2)
    have hT3 := abs_add_le (q ^ 3) (q ^ 2 * p)
    linarith only [hT1, hT2, hT3, h1, h2, h3, h4]
  have hchiNN : 0 ≤ c_hi := by linarith only [hclo, hpLo, hpHi]
  calc Real.pi ^ 2 * |p - q| * |q ^ 3 + q ^ 2 * p + q * p ^ 2 + p ^ 3| / (p ^ 4 * q ^ 4)
      ≤ Real.pi ^ 2 * |p - q| * (4 * c_hi ^ 3) / c_lo ^ 8 := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hDen
        exact mul_le_mul_of_nonneg_left hPoly (by positivity)
    _ = (4 * Real.pi ^ 2 * c_hi ^ 3 / c_lo ^ 8) * |p - q| := by ring

lemma abs_inverseHeightFlux_sub_le {c_lo c_hi p q : ℝ} (hclo : 0 < c_lo)
    (hpLo : c_lo ≤ -p) (hpHi : -p ≤ c_hi) (hqLo : c_lo ≤ -q) (hqHi : -q ≤ c_hi) :
    |inverseHeightFlux p - inverseHeightFlux q| ≤ (Real.pi ^ 2 / c_lo ^ 4) * |p - q| := by
  have hp0 : p ≠ 0 := by linarith only [hclo, hpLo]
  have hq0 : q ≠ 0 := by linarith only [hclo, hqLo]
  have hB := inverseHeightSecant_bounds hclo hpLo hpHi hqLo hqHi
  have hPos : 0 < inverseHeightSecant p q :=
    lt_of_lt_of_le (div_pos (by positivity) (pow_pos (hclo.trans_le (hpLo.trans hpHi)) 4)) hB.1
  rw [inverseHeightFlux_sub_eq_secant hp0 hq0, abs_mul, abs_of_pos hPos]
  exact mul_le_mul_of_nonneg_right hB.2 (abs_nonneg _)

/-- Uniform convergence of products on a compact set implies convergence of set integrals. -/
lemma tendsto_setIntegral_mul_of_unif {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {f g : ℝ × ℝ → ℝ} (hfCont : ContinuousOn f K) (hgCont : ContinuousOn g K)
    {f_n g_n : ℕ → ℝ × ℝ → ℝ}
    (hIntProd : ∀ n, IntegrableOn (fun p => f_n n p * g_n n p) K)
    (hfUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |f_n n p - f p| ≤ ε)
    (hgUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |g_n n p - g p| ≤ ε) :
    Tendsto (fun n => ∫ p in K, f_n n p * g_n n p) atTop (𝓝 (∫ p in K, f p * g p)) := by
  have hIntLim : IntegrableOn (fun p => f p * g p) K := (hfCont.mul hgCont).integrableOn_compact hK
  obtain ⟨M_f0, hMf0⟩ := (hK.image_of_continuousOn hfCont.abs).bddAbove
  obtain ⟨M_g0, hMg0⟩ := (hK.image_of_continuousOn hgCont.abs).bddAbove
  let M_f : ℝ := max M_f0 0
  let M_g : ℝ := max M_g0 0
  have hMfNN : 0 ≤ M_f := le_max_right _ _
  have hMgNN : 0 ≤ M_g := le_max_right _ _
  have hMfB (p : ℝ × ℝ) (hp : p ∈ K) : |f p| ≤ M_f := (hMf0 ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  have hMgB (p : ℝ × ℝ) (hp : p ∈ K) : |g p| ≤ M_g := (hMg0 ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  obtain ⟨N_g1, hNg1⟩ := hgUnif 1 zero_lt_one
  rw [Metric.tendsto_atTop]
  intro ε hε
  let V := volume.real K
  have hVNN : 0 ≤ V := measureReal_nonneg
  let η : ℝ := ε / (2 * (V + 1) * (M_f + M_g + 2))
  have hηPos : 0 < η := by dsimp only [η]; positivity
  obtain ⟨N_f, hNf⟩ := hfUnif η hηPos
  obtain ⟨N_g, hNg⟩ := hgUnif η hηPos
  refine ⟨max N_g1 (max N_f N_g), fun n hn => ?_⟩
  have hSubInt : (∫ p in K, f_n n p * g_n n p) - (∫ p in K, f p * g p) =
      ∫ p in K, (f_n n p * g_n n p - f p * g p) := (integral_sub (hIntProd n) hIntLim).symm
  rw [Real.dist_eq, hSubInt]
  have hPt (p : ℝ × ℝ) (hp : p ∈ K) : |f_n n p * g_n n p - f p * g p| ≤ ε / (2 * (V + 1)) := by
    have hgn : |g_n n p| ≤ M_g + 1 := by
      have h1 := hNg1 n ((le_max_left N_g1 _).trans hn) p hp
      have h2 := hMgB p hp
      have hTri : |g_n n p| ≤ |g_n n p - g p| + |g p| := by
        simpa only [sub_add_cancel] using abs_add_le (g_n n p - g p) (g p)
      linarith only [hTri, h1, h2]
    have hfD := hNf n ((le_max_left N_f N_g).trans ((le_max_right N_g1 _).trans hn)) p hp
    have hgD := hNg n ((le_max_right N_f N_g).trans ((le_max_right N_g1 _).trans hn)) p hp
    have hSp : f_n n p * g_n n p - f p * g p = (f_n n p - f p) * g_n n p + f p * (g_n n p - g p) := by ring
    rw [hSp]
    have hT := abs_add_le ((f_n n p - f p) * g_n n p) (f p * (g_n n p - g p))
    rw [abs_mul, abs_mul] at hT
    have hA : |f_n n p - f p| * |g_n n p| ≤ η * (M_g + 1) :=
      mul_le_mul hfD hgn (abs_nonneg _) hηPos.le
    have hB : |f p| * |g_n n p - g p| ≤ M_f * η :=
      mul_le_mul (hMfB p hp) hgD (abs_nonneg _) hMfNN
    have hSum : η * (M_g + 1) + M_f * η ≤ ε / (2 * (V + 1)) := by
      have hEq : η * (M_g + 1) + M_f * η = η * (M_f + M_g + 1) := by ring
      rw [hEq]; dsimp only [η]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hε, hVNN, hMfNN, hMgNN]
    linarith only [hT, hA, hB, hSum]
  have hBound : |∫ p in K, (f_n n p * g_n n p - f p * g p)| ≤ (ε / (2 * (V + 1))) * V := by
    have h1 := MeasureTheory.norm_integral_le_integral_norm (f := fun p => f_n n p * g_n n p - f p * g p)
      (μ := volume.restrict K)
    have h2 : (∫ p in K, ‖f_n n p * g_n n p - f p * g p‖) ≤ ∫ _p in K, (ε / (2 * (V + 1))) := by
      refine setIntegral_mono_on ((hIntProd n).sub hIntLim).norm
        (integrableOn_const (C := ε / (2 * (V + 1))) (hs := hK.measure_lt_top.ne)) hK.measurableSet fun p hp => ?_
      simpa only [Real.norm_eq_abs] using hPt p hp
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
    exact le_trans (by simpa only [Real.norm_eq_abs] using h1) h2
  have hLt : (ε / (2 * (V + 1))) * V < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith only [hε, hVNN]
  exact hBound.trans_lt hLt

/-- Every point inside a margin-shrunk subbox `[t₁ + 2δ, t₂ - 2δ] × [y₁ + 2δ, y₂ - 2δ]`
belongs to an interior cell `gridCell t₁ ht' y₁ hy' i j` with `i < A'` and `j < B'`
once `ht' < δ` and `hy' < δ`. -/
lemma exists_gridCell_of_mem_margin {t₁ t₂ y₁ y₂ δ : ℝ} (ht : t₁ < t₂) (hy : y₁ < y₂) (hδ : 0 < δ)
    {A' B' : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ Icc (t₁ + 2 * δ) (t₂ - 2 * δ) ×ˢ Icc (y₁ + 2 * δ) (y₂ - 2 * δ))
    (hhtLt : (t₂ - t₁) / ((A' + 1 : ℕ) : ℝ) < δ)
    (hhyLt : (y₂ - y₁) / ((B' + 1 : ℕ) : ℝ) < δ) :
    ∃ (i j : ℕ), i < A' ∧ j < B' ∧
      p ∈ gridCell t₁ ((t₂ - t₁) / ((A' + 1 : ℕ) : ℝ)) y₁ ((y₂ - y₁) / ((B' + 1 : ℕ) : ℝ)) i j := by
  let ht' := (t₂ - t₁) / ((A' + 1 : ℕ) : ℝ)
  let hy' := (y₂ - y₁) / ((B' + 1 : ℕ) : ℝ)
  have hhtLt' : ht' < δ := hhtLt
  have hhyLt' : hy' < δ := hhyLt
  have hhtPos : 0 < ht' := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (Nat.succ_pos A'))
  have hhyPos : 0 < hy' := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos B'))
  let i : ℕ := ⌊(p.1 - t₁) / ht'⌋₊
  let j : ℕ := ⌊(p.2 - y₁) / hy'⌋₊
  have h1NN : 0 ≤ (p.1 - t₁) / ht' := div_nonneg (by linarith only [hp.1.1, hδ]) hhtPos.le
  have h2NN : 0 ≤ (p.2 - y₁) / hy' := div_nonneg (by linarith only [hp.2.1, hδ]) hhyPos.le
  have hiLt : i < A' := by
    rw [Nat.floor_lt h1NN, div_lt_iff₀ hhtPos]
    have hEnd : ((A' + 1 : ℕ) : ℝ) * ht' = t₂ - t₁ := by
      dsimp only [ht']; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos A')).ne']
    push_cast at hEnd; ring_nf at hEnd; linarith only [hp.1.2, hhtLt', hEnd, hδ]
  have hjLt : j < B' := by
    rw [Nat.floor_lt h2NN, div_lt_iff₀ hhyPos]
    have hEnd : ((B' + 1 : ℕ) : ℝ) * hy' = y₂ - y₁ := by
      dsimp only [hy']; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos B')).ne']
    push_cast at hEnd; ring_nf at hEnd; linarith only [hp.2.2, hhyLt', hEnd, hδ]
  refine ⟨i, j, hiLt, hjLt, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · change t₁ + (i : ℝ) * ht' ≤ p.1
    have h := (le_div_iff₀ hhtPos).mp (Nat.floor_le h1NN)
    linarith only [h]
  · change p.1 < t₁ + ((i + 1 : ℕ) : ℝ) * ht'
    have h := (div_lt_iff₀ hhtPos).mp (Nat.lt_floor_add_one ((p.1 - t₁) / ht'))
    change p.1 - t₁ < ((i : ℝ) + 1) * ht' at h
    push_cast; linarith only [h]
  · change y₁ + (j : ℝ) * hy' ≤ p.2
    have h := (le_div_iff₀ hhyPos).mp (Nat.floor_le h2NN)
    linarith only [h]
  · change p.2 < y₁ + ((j + 1 : ℕ) : ℝ) * hy'
    have h := (div_lt_iff₀ hhyPos).mp (Nat.lt_floor_add_one ((p.2 - y₁) / hy'))
    change p.2 - y₁ < ((j : ℝ) + 1) * hy' at h
    push_cast; linarith only [h]

/-- If `gridBilinear (w n) → f` locally uniformly on `Ω = Ioo t₁ t₂ ×ˢ Ioo y₁ y₂`, then
for any nearby mesh `(A' n, B' n)` (`|A' n - A n| ≤ 1`, `|B' n - B n| ≤ 1`) and offsets
`dt, dy ∈ {0, 1}`, node evaluations `w n (i + dt, j + dy)` over cells containing `p ∈ K`
converge uniformly to `f p` on every compact `K ⊆ Ω`. -/
lemma node_unif_of_gridBilinear_rescaled {t₁ t₂ y₁ y₂ : ℝ} (ht : t₁ < t₂) (hy : y₁ < y₂)
    {A B A' B' : ℕ → ℕ}
    (hAtop : Tendsto A atTop atTop) (hBtop : Tendsto B atTop atTop)
    (hAA' : ∀ n, A' n ≤ A n + 1 ∧ A n ≤ A' n + 1)
    (hBB' : ∀ n, B' n ≤ B n + 1 ∧ B n ≤ B' n + 1)
    {w : ∀ n, GridFn (A n) (B n)} {f : ℝ × ℝ → ℝ}
    (hfCont : ContinuousOn f (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂))
    (hUnif : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂ →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |gridBilinear t₁ t₂ y₁ y₂ (w n) p - f p| ≤ ε)
    {dt dy : ℕ} (hdt : dt ≤ 1) (hdy : dy ≤ 1)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKSub : K ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, ∀ (i j : ℕ),
      p ∈ gridCell t₁ ((t₂ - t₁) / ((A' n + 1 : ℕ) : ℝ)) y₁ ((y₂ - y₁) / ((B' n + 1 : ℕ) : ℝ)) i j →
      ∃ (hi : i + dt < A n + 2) (hj : j + dy < B n + 2),
        |w n ⟨i + dt, hi⟩ ⟨j + dy, hj⟩ - f p| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδPos, _, _, hKδ⟩ := exists_margin_of_compact_subset_Ioo ht hy hK hKSub
  let K_pad : Set (ℝ × ℝ) := Icc (t₁ + δ) (t₂ - δ) ×ˢ Icc (y₁ + δ) (y₂ - δ)
  have hKpadComp : IsCompact K_pad := isCompact_Icc.prod isCompact_Icc
  have hKpadSub : K_pad ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂ := fun p hp =>
    ⟨⟨by linarith only [hp.1.1, hδPos], by linarith only [hp.1.2, hδPos]⟩,
     ⟨by linarith only [hp.2.1, hδPos], by linarith only [hp.2.2, hδPos]⟩⟩
  have hKSubPad : K ⊆ K_pad := hKδ.trans fun p hp =>
    ⟨⟨by linarith only [hp.1.1, hδPos], by linarith only [hp.1.2, hδPos]⟩,
     ⟨by linarith only [hp.2.1, hδPos], by linarith only [hp.2.2, hδPos]⟩⟩
  have hUC := Metric.uniformContinuousOn_iff.mp (hKpadComp.uniformContinuousOn_of_continuous (hfCont.mono hKpadSub))
  obtain ⟨r, hrPos, hr⟩ := hUC (ε / 2) (half_pos hε)
  obtain ⟨N_u, hNu⟩ := hUnif K_pad hKpadComp hKpadSub (ε / 2) (half_pos hε)
  let ht_n (n : ℕ) : ℝ := (t₂ - t₁) / ((A n + 1 : ℕ) : ℝ)
  let hy_n (n : ℕ) : ℝ := (y₂ - y₁) / ((B n + 1 : ℕ) : ℝ)
  let ht'_n (n : ℕ) : ℝ := (t₂ - t₁) / ((A' n + 1 : ℕ) : ℝ)
  let hy'_n (n : ℕ) : ℝ := (y₂ - y₁) / ((B' n + 1 : ℕ) : ℝ)
  have hA'top : Tendsto A' atTop atTop := by
    rw [tendsto_atTop_atTop] at hAtop ⊢
    intro b; obtain ⟨N₀, hN₀⟩ := hAtop (b + 1)
    exact ⟨N₀, fun n hn => by have := (hAA' n).2; have := hN₀ n hn; omega⟩
  have hB'top : Tendsto B' atTop atTop := by
    rw [tendsto_atTop_atTop] at hBtop ⊢
    intro b; obtain ⟨N₀, hN₀⟩ := hBtop (b + 1)
    exact ⟨N₀, fun n hn => by have := (hBB' n).2; have := hN₀ n hn; omega⟩
  have hZero (S : ℕ → ℕ) (hStop : Tendsto S atTop atTop) {c : ℝ} (hc : 0 < c) :
      Tendsto (fun n => c / ((S n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hStop))
  let h_cut : ℝ := min (δ / 4) (r / 4)
  have hhCutPos : 0 < h_cut := lt_min (by positivity) (by positivity)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hZero A hAtop (sub_pos.mpr ht))) h_cut hhCutPos
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hZero B hBtop (sub_pos.mpr hy))) h_cut hhCutPos
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp (hZero A' hA'top (sub_pos.mpr ht))) h_cut hhCutPos
  obtain ⟨N₄, hN₄⟩ := (Metric.tendsto_atTop.mp (hZero B' hB'top (sub_pos.mpr hy))) h_cut hhCutPos
  refine ⟨max N_u (max (max N₁ N₂) (max N₃ N₄)), fun n hn p hp i j hpC => ?_⟩
  have hhtPos : 0 < ht_n n := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hhyPos : 0 < hy_n n := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hht'Pos : 0 < ht'_n n := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hhy'Pos : 0 < hy'_n n := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have h1 : ht_n n < h_cut := by
    have h := hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans ((le_max_right N_u _).trans hn)))
    change dist (ht_n n) 0 < h_cut at h
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hhtPos] using h
  have h2 : hy_n n < h_cut := by
    have h := hN₂ n ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans ((le_max_right N_u _).trans hn)))
    change dist (hy_n n) 0 < h_cut at h
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hhyPos] using h
  have h3 : ht'_n n < h_cut := by
    have h := hN₃ n ((le_max_left N₃ N₄).trans ((le_max_right _ _).trans ((le_max_right N_u _).trans hn)))
    change dist (ht'_n n) 0 < h_cut at h
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hht'Pos] using h
  have h4 : hy'_n n < h_cut := by
    have h := hN₄ n ((le_max_right N₃ N₄).trans ((le_max_right _ _).trans ((le_max_right N_u _).trans hn)))
    change dist (hy'_n n) 0 < h_cut at h
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hhy'Pos] using h
  have hpδ := hKδ hp
  have hpC' : (t₁ + (i : ℝ) * ht'_n n ≤ p.1 ∧ p.1 < t₁ + ((i + 1 : ℕ) : ℝ) * ht'_n n) ∧
      (y₁ + (j : ℝ) * hy'_n n ≤ p.2 ∧ p.2 < y₁ + ((j + 1 : ℕ) : ℝ) * hy'_n n) := by
    simpa only [gridCell, Set.mem_prod, Set.mem_Ico] using hpC
  have hiLtA' : i < A' n := by
    have hEnd : ((A' n + 1 : ℕ) : ℝ) * ht'_n n = t₂ - t₁ := by
      dsimp only [ht'_n]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']
    have hLtR : (i : ℝ) * ht'_n n < (A' n : ℝ) * ht'_n n := by
      have h3δ : ht'_n n < δ := h3.trans_le ((min_le_left _ _).trans (by linarith only [hδPos]))
      push_cast at hEnd; ring_nf at hEnd; linarith only [hpC'.1.1, hpδ.1.2, h3δ, hEnd, hδPos]
    exact_mod_cast lt_of_mul_lt_mul_right hLtR hht'Pos.le
  have hjLtB' : j < B' n := by
    have hEnd : ((B' n + 1 : ℕ) : ℝ) * hy'_n n = y₂ - y₁ := by
      dsimp only [hy'_n]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']
    have hLtR : (j : ℝ) * hy'_n n < (B' n : ℝ) * hy'_n n := by
      have h4δ : hy'_n n < δ := h4.trans_le ((min_le_left _ _).trans (by linarith only [hδPos]))
      push_cast at hEnd; ring_nf at hEnd; linarith only [hpC'.2.1, hpδ.2.2, h4δ, hEnd, hδPos]
    exact_mod_cast lt_of_mul_lt_mul_right hLtR hhy'Pos.le
  have hi : i + dt < A n + 2 := by have := (hAA' n).1; omega
  have hj : j + dy < B n + 2 := by have := (hBB' n).1; omega
  refine ⟨hi, hj, ?_⟩
  let q : ℝ × ℝ := (t₁ + ((i + dt : ℕ) : ℝ) * ht_n n, y₁ + ((j + dy : ℕ) : ℝ) * hy_n n)
  have hNode : w n ⟨i + dt, hi⟩ ⟨j + dy, hj⟩ = gridBilinear t₁ t₂ y₁ y₂ (w n) q :=
    (gridBilinear_node ht hy (w n) ⟨i + dt, hi⟩ ⟨j + dy, hj⟩).symm
  have hDiffT : |q.1 - p.1| ≤ ht'_n n + 2 * ht_n n := by
    have hStepDiff : |ht_n n - ht'_n n| ≤ ht_n n / ((A' n + 1 : ℕ) : ℝ) := by
      dsimp only [ht_n, ht'_n]
      have hEq : (t₂ - t₁) / ((A n + 1 : ℕ) : ℝ) - (t₂ - t₁) / ((A' n + 1 : ℕ) : ℝ) =
          (t₂ - t₁) * (((A' n : ℝ) - (A n : ℝ)) / (((A n + 1 : ℕ) : ℝ) * ((A' n + 1 : ℕ) : ℝ))) := by
        have hA0 : ((A n + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
        have hA'0 : ((A' n + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
        field_simp [hA0, hA'0]; push_cast; ring
      have hDenPos : 0 < ((A n + 1 : ℕ) : ℝ) * ((A' n + 1 : ℕ) : ℝ) := by positivity
      rw [hEq, abs_mul, abs_div, abs_of_pos (sub_pos.mpr ht), abs_of_pos hDenPos]
      have hAbs1 : |(A' n : ℝ) - (A n : ℝ)| ≤ 1 := by
        rw [abs_le]; have hA1 : (A' n : ℝ) ≤ (A n : ℝ) + 1 := by exact_mod_cast (hAA' n).1
        have hA2 : (A n : ℝ) ≤ (A' n : ℝ) + 1 := by exact_mod_cast (hAA' n).2
        constructor <;> linarith only [hA1, hA2]
      calc (t₂ - t₁) * (|(A' n : ℝ) - (A n : ℝ)| / (((A n + 1 : ℕ) : ℝ) * ((A' n + 1 : ℕ) : ℝ)))
          ≤ (t₂ - t₁) * (1 / (((A n + 1 : ℕ) : ℝ) * ((A' n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hAbs1 (by positivity)) (sub_pos.mpr ht).le
        _ = (t₂ - t₁) / ((A n + 1 : ℕ) : ℝ) / ((A' n + 1 : ℕ) : ℝ) := by ring
    have hCellT : |p.1 - (t₁ + (i : ℝ) * ht'_n n)| ≤ ht'_n n := by
      rw [abs_le]; push_cast at hpC'; constructor <;> linarith only [hpC'.1.1, hpC'.1.2, hht'Pos]
    have hShiftT : |((i : ℝ) * (ht_n n - ht'_n n))| ≤ ht_n n := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
      have hiLe : (i : ℝ) ≤ ((A' n + 1 : ℕ) : ℝ) := by exact_mod_cast (hiLtA'.le.trans (Nat.le_succ _))
      calc (i : ℝ) * |ht_n n - ht'_n n|
          ≤ ((A' n + 1 : ℕ) : ℝ) * (ht_n n / ((A' n + 1 : ℕ) : ℝ)) :=
            mul_le_mul hiLe hStepDiff (abs_nonneg _) (by positivity)
        _ = ht_n n := mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
    have hDtT : |(dt : ℝ) * ht_n n| ≤ ht_n n := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg dt), abs_of_pos hhtPos]
      have hdtR : (dt : ℝ) ≤ 1 := by exact_mod_cast hdt
      nlinarith only [hdtR, hhtPos]
    have hSp : q.1 - p.1 = (i : ℝ) * (ht_n n - ht'_n n) + (dt : ℝ) * ht_n n - (p.1 - (t₁ + (i : ℝ) * ht'_n n)) := by
      dsimp only [q]; push_cast; ring
    rw [hSp]
    have hT1 := abs_sub ((i : ℝ) * (ht_n n - ht'_n n) + (dt : ℝ) * ht_n n) (p.1 - (t₁ + (i : ℝ) * ht'_n n))
    have hT2 := abs_add_le ((i : ℝ) * (ht_n n - ht'_n n)) ((dt : ℝ) * ht_n n)
    linarith only [hT1, hT2, hCellT, hShiftT, hDtT]
  have hDiffY : |q.2 - p.2| ≤ hy'_n n + 2 * hy_n n := by
    have hStepDiff : |hy_n n - hy'_n n| ≤ hy_n n / ((B' n + 1 : ℕ) : ℝ) := by
      dsimp only [hy_n, hy'_n]
      have hEq : (y₂ - y₁) / ((B n + 1 : ℕ) : ℝ) - (y₂ - y₁) / ((B' n + 1 : ℕ) : ℝ) =
          (y₂ - y₁) * (((B' n : ℝ) - (B n : ℝ)) / (((B n + 1 : ℕ) : ℝ) * ((B' n + 1 : ℕ) : ℝ))) := by
        have hB0 : ((B n + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
        have hB'0 : ((B' n + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
        field_simp [hB0, hB'0]; push_cast; ring
      have hDenPos : 0 < ((B n + 1 : ℕ) : ℝ) * ((B' n + 1 : ℕ) : ℝ) := by positivity
      rw [hEq, abs_mul, abs_div, abs_of_pos (sub_pos.mpr hy), abs_of_pos hDenPos]
      have hAbs1 : |(B' n : ℝ) - (B n : ℝ)| ≤ 1 := by
        rw [abs_le]; have hB1 : (B' n : ℝ) ≤ (B n : ℝ) + 1 := by exact_mod_cast (hBB' n).1
        have hB2 : (B n : ℝ) ≤ (B' n : ℝ) + 1 := by exact_mod_cast (hBB' n).2
        constructor <;> linarith only [hB1, hB2]
      calc (y₂ - y₁) * (|(B' n : ℝ) - (B n : ℝ)| / (((B n + 1 : ℕ) : ℝ) * ((B' n + 1 : ℕ) : ℝ)))
          ≤ (y₂ - y₁) * (1 / (((B n + 1 : ℕ) : ℝ) * ((B' n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hAbs1 (by positivity)) (sub_pos.mpr hy).le
        _ = (y₂ - y₁) / ((B n + 1 : ℕ) : ℝ) / ((B' n + 1 : ℕ) : ℝ) := by ring
    have hCellY : |p.2 - (y₁ + (j : ℝ) * hy'_n n)| ≤ hy'_n n := by
      rw [abs_le]; push_cast at hpC'; constructor <;> linarith only [hpC'.2.1, hpC'.2.2, hhy'Pos]
    have hShiftY : |((j : ℝ) * (hy_n n - hy'_n n))| ≤ hy_n n := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
      have hjLe : (j : ℝ) ≤ ((B' n + 1 : ℕ) : ℝ) := by exact_mod_cast (hjLtB'.le.trans (Nat.le_succ _))
      calc (j : ℝ) * |hy_n n - hy'_n n|
          ≤ ((B' n + 1 : ℕ) : ℝ) * (hy_n n / ((B' n + 1 : ℕ) : ℝ)) :=
            mul_le_mul hjLe hStepDiff (abs_nonneg _) (by positivity)
        _ = hy_n n := mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
    have hDyY : |(dy : ℝ) * hy_n n| ≤ hy_n n := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg dy), abs_of_pos hhyPos]
      have hdyR : (dy : ℝ) ≤ 1 := by exact_mod_cast hdy
      nlinarith only [hdyR, hhyPos]
    have hSp : q.2 - p.2 = (j : ℝ) * (hy_n n - hy'_n n) + (dy : ℝ) * hy_n n - (p.2 - (y₁ + (j : ℝ) * hy'_n n)) := by
      dsimp only [q]; push_cast; ring
    rw [hSp]
    have hT1 := abs_sub ((j : ℝ) * (hy_n n - hy'_n n) + (dy : ℝ) * hy_n n) (p.2 - (y₁ + (j : ℝ) * hy'_n n))
    have hT2 := abs_add_le ((j : ℝ) * (hy_n n - hy'_n n)) ((dy : ℝ) * hy_n n)
    linarith only [hT1, hT2, hCellY, hShiftY, hDyY]
  have hDistR : dist q p < r := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hr4 : h_cut ≤ r / 4 := min_le_right _ _
    exact max_lt (by linarith only [hDiffT, h1, h3, hr4, hrPos]) (by linarith only [hDiffY, h2, h4, hr4, hrPos])
  have hqPad : q ∈ K_pad := by
    have hδ4 : h_cut ≤ δ / 4 := min_le_left _ _
    have hAT := abs_le.mp (hDiffT.trans (by linarith only [h1, h3, hδ4, hδPos] : ht'_n n + 2 * ht_n n ≤ δ))
    have hAY := abs_le.mp (hDiffY.trans (by linarith only [h2, h4, hδ4, hδPos] : hy'_n n + 2 * hy_n n ≤ δ))
    exact ⟨⟨by linarith only [hpδ.1.1, hAT.1], by linarith only [hpδ.1.2, hAT.2]⟩,
      ⟨by linarith only [hpδ.2.1, hAY.1], by linarith only [hpδ.2.2, hAY.2]⟩⟩
  rw [hNode]
  have hA := hNu n ((le_max_left N_u _).trans hn) q hqPad
  have hB : |f q - f p| < ε / 2 := by simpa only [Real.dist_eq] using hr q hqPad p (hKSubPad hp) hDistR
  have hTri := abs_sub_le (gridBilinear t₁ t₂ y₁ y₂ (w n) q) (f q) (f p)
  linarith only [hTri, hA, hB]

set_option maxHeartbeats 800000 in
/-- **Main Continuum Limit Theorem for Discrete Inverse-Height Solutions**:
given any sequence of discrete inverse-height solutions `u_disc k : GridFn (M k + 1) (N k + 1)`
on `[t₁, t₂] × [y₁, y₂]` with `M k, N k → ∞`, bounded aspect ratio `κ ≥ 1`, uniform gradient
bounds `c_lo ≤ -D_y u_k ≤ c_hi` and `|D_t u_k| ≤ M_t`, and continuous boundary data `φ_bdry`,
there exists a subsequence `σ` and a classical solution `F ∈ C^0(\bar R) ∩ C^2(R°)` such that:
1. `gridBilinear (u_disc (σ n)) → F` uniformly on `\bar R = [t₁, t₂] × [y₁, y₂]`;
2. `F = φ_bdry` on all four boundary edges of `\bar R`;
3. `ContDiffOn ℝ 2 F R°` and `∀ p ∈ R°, SatisfiesInverseHeightEquation F p`;
4. `∀ p ∈ R°, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi ∧ |fderiv ℝ F p (1, 0)| ≤ M_t`. -/
theorem exists_continuum_inverseHeight_of_discrete
    {t₁ t₂ y₁ y₂ c_lo c_hi M_t κ : ℝ}
    (ht : t₁ < t₂) (hy : y₁ < y₂) (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) (hMt : 0 ≤ M_t) (hκ1 : 1 ≤ κ)
    {φ_bdry : ℝ × ℝ → ℝ} (hφCont : ContinuousOn φ_bdry (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    {M N : ℕ → ℕ} (hMtop : Tendsto M atTop atTop) (hNtop : Tendsto N atTop atTop)
    (hκt : ∀ k, ((t₂ - t₁) / ((M k + 2 : ℕ) : ℝ)) / ((y₂ - y₁) / ((N k + 2 : ℕ) : ℝ)) ≤ κ)
    (hκy : ∀ k, ((y₂ - y₁) / ((N k + 2 : ℕ) : ℝ)) / ((t₂ - t₁) / ((M k + 2 : ℕ) : ℝ)) ≤ κ)
    (u_disc : ∀ k, GridFn (M k + 1) (N k + 1))
    (huEL : ∀ k i j, discEL ((t₂ - t₁) / ((M k + 2 : ℕ) : ℝ)) ((y₂ - y₁) / ((N k + 2 : ℕ) : ℝ)) (u_disc k) i j = 0)
    (huDyLo : ∀ k i j, c_lo ≤ -discDy ((y₂ - y₁) / ((N k + 2 : ℕ) : ℝ)) (u_disc k) i j)
    (huDyHi : ∀ k i j, -discDy ((y₂ - y₁) / ((N k + 2 : ℕ) : ℝ)) (u_disc k) i j ≤ c_hi)
    (huDt : ∀ k i j, |discDt ((t₂ - t₁) / ((M k + 2 : ℕ) : ℝ)) (u_disc k) i j| ≤ M_t)
    (huBdry : ∀ k i j, isGridBoundary i j →
      u_disc k i j = φ_bdry (t₁ + (i.val : ℝ) * ((t₂ - t₁) / ((M k + 2 : ℕ) : ℝ)),
        y₁ + (j.val : ℝ) * ((y₂ - y₁) / ((N k + 2 : ℕ) : ℝ)))) :
    ∃ (σ : ℕ → ℕ) (F : ℝ × ℝ → ℝ),
      StrictMono σ ∧
      ContinuousOn F (Icc t₁ t₂ ×ˢ Icc y₁ y₂) ∧
      (∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂,
        (p.1 = t₁ ∨ p.1 = t₂ ∨ p.2 = y₁ ∨ p.2 = y₂) → F p = φ_bdry p) ∧
      ContDiffOn ℝ 2 F (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) ∧
      (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂, SatisfiesInverseHeightEquation F p) ∧
      (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂,
        c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi ∧
        |fderiv ℝ F p (1, 0)| ≤ M_t) ∧
      (∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂,
        |gridBilinear t₁ t₂ y₁ y₂ (u_disc (σ n)) p - F p| ≤ ε) := by
  let R_cl : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc y₁ y₂
  let Ω : Set (ℝ × ℝ) := Ioo t₁ t₂ ×ˢ Ioo y₁ y₂
  have hRclComp : IsCompact R_cl := isCompact_Icc.prod isCompact_Icc
  have hΩOpen : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hΩSubR : Ω ⊆ R_cl := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  let ht_u (k : ℕ) : ℝ := (t₂ - t₁) / ((M k + 2 : ℕ) : ℝ)
  let hy_u (k : ℕ) : ℝ := (y₂ - y₁) / ((N k + 2 : ℕ) : ℝ)
  let ht_vt (k : ℕ) : ℝ := (t₂ - t₁) / ((M k + 1 : ℕ) : ℝ)
  let hy_vy (k : ℕ) : ℝ := (y₂ - y₁) / ((N k + 1 : ℕ) : ℝ)
  let s_k (k : ℕ) : ℝ := ((M k + 2 : ℕ) : ℝ) / ((M k + 1 : ℕ) : ℝ)
  let r_k (k : ℕ) : ℝ := ((N k + 2 : ℕ) : ℝ) / ((N k + 1 : ℕ) : ℝ)
  have hhtuPos (k : ℕ) : 0 < ht_u k := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hhyuPos (k : ℕ) : 0 < hy_u k := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hskBounds (k : ℕ) : 1 ≤ s_k k ∧ s_k k ≤ 2 := by
    dsimp only [s_k]
    constructor
    · rw [one_le_div (Nat.cast_pos.mpr (Nat.succ_pos _))]; exact_mod_cast Nat.le_succ (M k + 1)
    · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]; push_cast; linarith
  have hrkBounds (k : ℕ) : 1 ≤ r_k k ∧ r_k k ≤ 2 := by
    dsimp only [r_k]
    constructor
    · rw [one_le_div (Nat.cast_pos.mpr (Nat.succ_pos _))]; exact_mod_cast Nat.le_succ (N k + 1)
    · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]; push_cast; linarith
  have hhtvtEq (k : ℕ) : ht_vt k = s_k k * ht_u k := by
    dsimp only [ht_vt, s_k, ht_u]
    have h1 : ((M k + 2 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
    have h2 : ((M k + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
    field_simp [h1, h2]
  have hhyvyEq (k : ℕ) : hy_vy k = r_k k * hy_u k := by
    dsimp only [hy_vy, r_k, hy_u]
    have h1 : ((N k + 2 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
    have h2 : ((N k + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
    field_simp [h1, h2]
  have hskTend : Tendsto s_k atTop (𝓝 1) := by
    have hEq : s_k = fun k => (1 : ℝ) + 1 / ((M k + 1 : ℕ) : ℝ) := funext fun k => by
      dsimp only [s_k]
      have h0 : ((M k + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
      field_simp [h0]; push_cast; ring
    rw [hEq]
    simpa only [add_zero,Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hMtop)))
  have hrkTend : Tendsto r_k atTop (𝓝 1) := by
    have hEq : r_k = fun k => (1 : ℝ) + 1 / ((N k + 1 : ℕ) : ℝ) := funext fun k => by
      dsimp only [r_k]
      have h0 : ((N k + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
      field_simp [h0]; push_cast; ring
    rw [hEq]
    simpa only [add_zero,Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hNtop)))
  have huDec (k : ℕ) (i : Fin (M k + 3)) (j : Fin (N k + 2)) : discDy (hy_u k) (u_disc k) i j < 0 := by
    linarith only [hclo, huDyLo k i j]
  have huDyAbs (k : ℕ) (i : Fin (M k + 3)) (j : Fin (N k + 2)) : |discDy (hy_u k) (u_disc k) i j| ≤ c_hi := by
    rw [abs_of_neg (huDec k i j)]; exact huDyHi k i j
  -- Step 1: Uniform Lipschitz Arzelà–Ascoli for `U_k := gridBilinear (u_disc k)` on compact `R_cl`!
  let U_seq (k : ℕ) : ℝ × ℝ → ℝ := gridBilinear t₁ t₂ y₁ y₂ (u_disc k)
  have hULip (k : ℕ) (p q : ℝ × ℝ) : |U_seq k p - U_seq k q| ≤ M_t * |p.1 - q.1| + c_hi * |p.2 - q.2| :=
    gridBilinear_lipschitz ht hy hMt hchiPos.le (u_disc k) (huDt k) (huDyAbs k) p q
  have hU0 (k : ℕ) : U_seq k (t₁, y₁) = φ_bdry (t₁, y₁) := by
    have hN := gridBilinear_node ht hy (u_disc k) 0 0
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hN
    have hB := huBdry k 0 0 (Or.inl rfl)
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hB
    exact hN.trans hB
  let B_U : ℝ := |φ_bdry (t₁, y₁)| + M_t * (t₂ - t₁) + c_hi * (y₂ - y₁)
  have hUBdd (k : ℕ) (p : ℝ × ℝ) (hp : p ∈ R_cl) : |U_seq k p| ≤ B_U := by
    have h1 := hULip k p (t₁, y₁)
    rw [hU0 k] at h1
    have hA1 : |p.1 - t₁| ≤ t₂ - t₁ := by rw [abs_of_nonneg (by linarith only [hp.1.1])]; linarith only [hp.1.2]
    have hA2 : |p.2 - y₁| ≤ y₂ - y₁ := by rw [abs_of_nonneg (by linarith only [hp.2.1])]; linarith only [hp.2.2]
    have hTri : |U_seq k p| ≤ |U_seq k p - φ_bdry (t₁, y₁)| + |φ_bdry (t₁, y₁)| := by
      simpa only [sub_add_cancel] using abs_add_le (U_seq k p - φ_bdry (t₁, y₁)) (φ_bdry (t₁, y₁))
    dsimp only [B_U]; nlinarith only [hTri, h1, hA1, hA2, hMt, hchiPos]
  have hUEqui : ∀ ε > 0, ∃ δ > 0, ∀ k, ∀ p ∈ R_cl, ∀ q ∈ R_cl, dist p q < δ → |U_seq k p - U_seq k q| ≤ ε := by
    intro ε hε
    refine ⟨ε / (M_t + c_hi + 1), by positivity, fun k p _ q _ hDist => ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hDist
    have h1 := hULip k p q
    have hLe : (M_t + c_hi) * (ε / (M_t + c_hi + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith only [hε, hMt, hchiPos]
    nlinarith only [h1, hDist.1, hDist.2, hLe, hMt, hchiPos]
  obtain ⟨φ₁, F, hφ₁Mono, hFContR, hFUnif₁⟩ := exists_subseq_uniform_limit_on_compact hRclComp U_seq hUBdd hUEqui
  -- Verify `F = φ_bdry` on all four boundary edges of `R_cl`!
  have hFBdry : ∀ p ∈ R_cl, (p.1 = t₁ ∨ p.1 = t₂ ∨ p.2 = y₁ ∨ p.2 = y₂) → F p = φ_bdry p := by
    intro p hp hEdge
    have hConvZero (S : ℕ → ℕ) (hStop : Tendsto S atTop atTop) {c : ℝ} (hc : 0 < c) :
        Tendsto (fun n => c / ((S (φ₁ n) + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 2).comp (hStop.comp hφ₁Mono.tendsto_atTop)))
    -- Build sequence of boundary grid nodes `q_n` with `dist q_n p → 0` and `U_seq (φ₁ n) q_n = φ_bdry q_n`!
    have hNearNode (n : ℕ) : ∃ (i : Fin (M (φ₁ n) + 3)) (j : Fin (N (φ₁ n) + 3)),
        isGridBoundary i j ∧
        |t₁ + (i.val : ℝ) * ht_u (φ₁ n) - p.1| ≤ ht_u (φ₁ n) ∧
        |y₁ + (j.val : ℝ) * hy_u (φ₁ n) - p.2| ≤ hy_u (φ₁ n) := by
      have hNear1D {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (L : ℕ) :
          ∃ i : Fin (L + 3), |a + (i.val : ℝ) * ((b - a) / ((L + 2 : ℕ) : ℝ)) - x| ≤ (b - a) / ((L + 2 : ℕ) : ℝ) := by
        let h := (b - a) / ((L + 2 : ℕ) : ℝ)
        have hhPos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.succ_pos _))
        let k := min (L + 2) ⌊(x - a) / h⌋₊
        refine ⟨⟨k, by omega⟩, ?_⟩
        have hNN : 0 ≤ (x - a) / h := div_nonneg (sub_nonneg.mpr hx.1) hhPos.le
        by_cases hfl : ⌊(x - a) / h⌋₊ ≤ L + 2
        · have hkEq : k = ⌊(x - a) / h⌋₊ := min_eq_right hfl
          change |a + (k : ℝ) * h - x| ≤ h
          rw [hkEq, abs_le]
          have hLo := (le_div_iff₀ hhPos).mp (Nat.floor_le hNN)
          have hHi := (div_lt_iff₀ hhPos).mp (Nat.lt_floor_add_one ((x - a) / h))
          constructor <;> linarith only [hLo, hHi]
        · have hkEq : k = L + 2 := min_eq_left (by omega)
          have hEnd : a + ((L + 2 : ℕ) : ℝ) * h = b := by
            dsimp only [h]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
          have hGe : b ≤ x := by
            have h1 : ((L + 2 : ℕ) : ℝ) ≤ (x - a) / h := by
              have h2 : L + 2 < ⌊(x - a) / h⌋₊ := by omega
              exact (by exact_mod_cast h2.le : ((L + 2 : ℕ) : ℝ) ≤ (⌊(x - a) / h⌋₊ : ℝ)).trans (Nat.floor_le hNN)
            have h2 := (le_div_iff₀ hhPos).mp h1
            linarith only [h2, hEnd]
          have hEq : x = b := le_antisymm hx.2 hGe
          change |a + (k : ℝ) * h - x| ≤ h
          rw [hkEq, hEnd, hEq, sub_self, abs_zero]; exact hhPos.le
      obtain ⟨i₀, hi₀⟩ := hNear1D ht hp.1 (M (φ₁ n))
      obtain ⟨j₀, hj₀⟩ := hNear1D hy hp.2 (N (φ₁ n))
      rcases hEdge with hE | hE | hE | hE
      · exact ⟨0, j₀, Or.inl rfl, by rw [hE]; simp [(hhtuPos _).le], hj₀⟩
      · refine ⟨Fin.last (M (φ₁ n) + 2), j₀, Or.inr (Or.inl rfl), ?_, hj₀⟩
        have hEnd : t₁ + ((M (φ₁ n) + 2 : ℕ) : ℝ) * ht_u (φ₁ n) = t₂ := by
          dsimp only [ht_u]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
        rw [hE]; simp only [Fin.val_last, hEnd, sub_self, abs_zero]; exact (hhtuPos _).le
      · exact ⟨i₀, 0, Or.inr (Or.inr (Or.inl rfl)), hi₀, by rw [hE]; simp [(hhyuPos _).le]⟩
      · refine ⟨i₀, Fin.last (N (φ₁ n) + 2), Or.inr (Or.inr (Or.inr rfl)), hi₀, ?_⟩
        have hEnd : y₁ + ((N (φ₁ n) + 2 : ℕ) : ℝ) * hy_u (φ₁ n) = y₂ := by
          dsimp only [hy_u]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
        rw [hE]; simp only [Fin.val_last, hEnd, sub_self, abs_zero]; exact (hhyuPos _).le
    choose i_n j_n hB_n hDT_n hDY_n using hNearNode
    let q_n (n : ℕ) : ℝ × ℝ := (t₁ + ((i_n n).val : ℝ) * ht_u (φ₁ n), y₁ + ((j_n n).val : ℝ) * hy_u (φ₁ n))
    have hqInR (n : ℕ) : q_n n ∈ R_cl := by
      have hEndT : t₁ + ((M (φ₁ n) + 2 : ℕ) : ℝ) * ht_u (φ₁ n) = t₂ := by
        dsimp only [ht_u]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
      have hEndY : y₁ + ((N (φ₁ n) + 2 : ℕ) : ℝ) * hy_u (φ₁ n) = y₂ := by
        dsimp only [hy_u]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
      have hiLe : ((i_n n).val : ℝ) ≤ ((M (φ₁ n) + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (i_n n).isLt
      have hjLe : ((j_n n).val : ℝ) ≤ ((N (φ₁ n) + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (j_n n).isLt
      exact ⟨⟨by linarith only [mul_nonneg (Nat.cast_nonneg (i_n n).val) (hhtuPos (φ₁ n)).le],
        by nlinarith only [hiLe, hhtuPos (φ₁ n), hEndT]⟩,
        ⟨by linarith only [mul_nonneg (Nat.cast_nonneg (j_n n).val) (hhyuPos (φ₁ n)).le],
        by nlinarith only [hjLe, hhyuPos (φ₁ n), hEndY]⟩⟩
    have hqTend : Tendsto q_n atTop (𝓝 p) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hConvZero M hMtop (sub_pos.mpr ht))) ε hε
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hConvZero N hNtop (sub_pos.mpr hy))) ε hε
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : ht_u (φ₁ n) < ε := by
        have := hN₁ n ((le_max_left N₁ N₂).trans hn)
        change dist (ht_u (φ₁ n)) 0 < ε at this
        simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos (φ₁ n))] using this
      have h2 : hy_u (φ₁ n) < ε := by
        have := hN₂ n ((le_max_right N₁ N₂).trans hn)
        change dist (hy_u (φ₁ n)) 0 < ε at this
        simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos (φ₁ n))] using this
      exact max_lt ((hDT_n n).trans_lt h1) ((hDY_n n).trans_lt h2)
    have hLim1 : Tendsto (fun n => U_seq (φ₁ n) (q_n n)) atTop (𝓝 (φ_bdry p)) := by
      have hEq (n : ℕ) : U_seq (φ₁ n) (q_n n) = φ_bdry (q_n n) :=
        (gridBilinear_node ht hy (u_disc (φ₁ n)) (i_n n) (j_n n)).trans (huBdry (φ₁ n) (i_n n) (j_n n) (hB_n n))
      simp_rw [hEq]
      exact (hφCont p hp).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqTend
        (Eventually.of_forall hqInR))
    have hLim2 : Tendsto (fun n => U_seq (φ₁ n) (q_n n)) atTop (𝓝 (F p)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := hFUnif₁ (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hFContR p hp |>.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqTend (Eventually.of_forall hqInR)))) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hA := hN₁ n ((le_max_left N₁ N₂).trans hn) (q_n n) (hqInR n)
      have hB : |F (q_n n) - F p| < ε / 2 := by simpa only [Real.dist_eq,Function.comp_def] using hN₂ n ((le_max_right N₁ N₂).trans hn)
      have hTri := abs_sub_le (U_seq (φ₁ n) (q_n n)) (F (q_n n)) (F p)
      linarith only [hTri, hA, hB]
    exact tendsto_nhds_unique hLim2 hLim1
  -- Step 2: Set up discrete gradient grids `v_y` and `v_t` with rescaled linear elliptic PDEs!
  let v_y (k : ℕ) : GridFn (M k + 1) (N k) := fun i j => discDy (hy_u k) (u_disc k) i j
  let a_y (k : ℕ) : Fin (M k + 3) → Fin (N k + 1) → ℝ :=
    fun i j => r_k k ^ 2 * inverseHeightSecant (discDy (hy_u k) (u_disc k) i j.succ) (discDy (hy_u k) (u_disc k) i j.castSucc)
  let v_t (k : ℕ) : GridFn (M k) (N k + 1) := fun i j => discDt (ht_u k) (u_disc k) i j
  let a_t (k : ℕ) : Fin (M k + 2) → Fin (N k + 2) → ℝ :=
    fun i j => (s_k k)⁻¹ ^ 2 * inverseHeightSecant (discDy (hy_u k) (u_disc k) i.succ j) (discDy (hy_u k) (u_disc k) i.castSucc j)
  let lam_g : ℝ := Real.pi ^ 2 / (4 * c_hi ^ 4)
  let Lam_g : ℝ := 4 * Real.pi ^ 2 / c_lo ^ 4
  have hlamgPos : 0 < lam_g := by dsimp only [lam_g]; positivity
  have hayBounds (k : ℕ) (i : Fin (M k + 3)) (j : Fin (N k + 1)) : lam_g ≤ a_y k i j ∧ a_y k i j ≤ Lam_g := by
    have hB := inverseHeightSecant_bounds hclo (huDyLo k i j.succ) (huDyHi k i j.succ) (huDyLo k i j.castSucc) (huDyHi k i j.castSucc)
    have hr := hrkBounds k
    have hr2Lo : 1 ≤ r_k k ^ 2 := by nlinarith only [hr.1]
    have hr2Hi : r_k k ^ 2 ≤ 4 := by nlinarith only [hr.1, hr.2]
    dsimp only [a_y, lam_g, Lam_g]
    constructor
    · calc Real.pi ^ 2 / (4 * c_hi ^ 4) ≤ 1 * (Real.pi ^ 2 / c_hi ^ 4) := by
            rw [one_mul]; refine div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [pow_pos hchiPos 4])
        _ ≤ r_k k ^ 2 * inverseHeightSecant _ _ := mul_le_mul hr2Lo hB.1 (by positivity) (by positivity)
    · calc r_k k ^ 2 * inverseHeightSecant _ _ ≤ 4 * (Real.pi ^ 2 / c_lo ^ 4) :=
            mul_le_mul hr2Hi hB.2 (le_trans (by positivity) hB.1) (by positivity)
        _ = 4 * Real.pi ^ 2 / c_lo ^ 4 := by ring
  have hatBounds (k : ℕ) (i : Fin (M k + 2)) (j : Fin (N k + 2)) : lam_g ≤ a_t k i j ∧ a_t k i j ≤ Lam_g := by
    have hB := inverseHeightSecant_bounds hclo (huDyLo k i.succ j) (huDyHi k i.succ j) (huDyLo k i.castSucc j) (huDyHi k i.castSucc j)
    have hs := hskBounds k
    have hsPos : 0 < s_k k := lt_of_lt_of_le zero_lt_one hs.1
    have hsInvLo : (1 / 2 : ℝ) ≤ (s_k k)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) hsPos]; exact hs.2
    have hsInvHi : (s_k k)⁻¹ ≤ 1 := by
      rw [← inv_one]; exact inv_anti₀ zero_lt_one hs.1
    have hs2Lo : (1 / 4 : ℝ) ≤ (s_k k)⁻¹ ^ 2 := by nlinarith only [hsInvLo]
    have hs2Hi : (s_k k)⁻¹ ^ 2 ≤ 1 := by nlinarith only [hsInvHi, inv_nonneg.mpr hsPos.le]
    dsimp only [a_t, lam_g, Lam_g]
    constructor
    · calc Real.pi ^ 2 / (4 * c_hi ^ 4) = (1 / 4 : ℝ) * (Real.pi ^ 2 / c_hi ^ 4) := by ring
        _ ≤ (s_k k)⁻¹ ^ 2 * inverseHeightSecant _ _ := mul_le_mul hs2Lo hB.1 (by positivity) (by positivity)
    · calc (s_k k)⁻¹ ^ 2 * inverseHeightSecant _ _ ≤ 1 * (Real.pi ^ 2 / c_lo ^ 4) :=
            mul_le_mul hs2Hi hB.2 (le_trans (by positivity) hB.1) (by positivity)
        _ ≤ 4 * Real.pi ^ 2 / c_lo ^ 4 := by
            rw [one_mul]; refine div_le_div_of_nonneg_right (by nlinarith [sq_nonneg Real.pi]) (by positivity)
  have hvyEL (k : ℕ) (i : Fin (M k + 1)) (j : Fin (N k)) :
      discLinElliptic (ht_u k) (hy_vy k) (a_y k) (v_y k) i j = 0 := by
    rw [hhyvyEq k]
    have hr0 : r_k k ≠ 0 := (lt_of_lt_of_le zero_lt_one (hrkBounds k).1).ne'
    exact (discLinElliptic_rescale_y hr0 _ (v_y k) i j).trans (discDy_solves_linElliptic_eq (huDec k) (huEL k) i j)
  have hvtEL (k : ℕ) (i : Fin (M k)) (j : Fin (N k + 1)) :
      discLinElliptic (ht_vt k) (hy_u k) (a_t k) (v_t k) i j = 0 := by
    rw [hhtvtEq k]
    have hs0 : s_k k ≠ 0 := (lt_of_lt_of_le zero_lt_one (hskBounds k).1).ne'
    rw [discLinElliptic_rescale_t hs0 _ (v_t k) i j, discDt_solves_linElliptic_eq (huDec k) (huEL k) i j, mul_zero]
  have hκ2Ge1 : 1 ≤ 2 * κ := by linarith only [hκ1]
  have hκt' (k : ℕ) : ht_u k / hy_u k ≤ κ := hκt k
  have hκy' (k : ℕ) : hy_u k / ht_u k ≤ κ := hκy k
  have hκvy1 (k : ℕ) : ht_u k / hy_vy k ≤ 2 * κ := by
    rw [hhyvyEq k, mul_comm (r_k k), ← div_div]
    have h1 : ht_u k / hy_u k / r_k k ≤ ht_u k / hy_u k :=
      div_le_self (div_nonneg (hhtuPos k).le (hhyuPos k).le) (hrkBounds k).1
    linarith only [h1, hκt' k, hκ1]
  have hκvy2 (k : ℕ) : hy_vy k / ht_u k ≤ 2 * κ := by
    rw [hhyvyEq k, mul_div_assoc]
    have h1 := mul_le_mul (hrkBounds k).2 (hκy' k) (div_nonneg (hhyuPos k).le (hhtuPos k).le) (by norm_num)
    linarith only [h1]
  have hκvt1 (k : ℕ) : ht_vt k / hy_u k ≤ 2 * κ := by
    rw [hhtvtEq k, mul_div_assoc]
    have h1 := mul_le_mul (hskBounds k).2 (hκt' k) (div_nonneg (hhtuPos k).le (hhyuPos k).le) (by norm_num)
    linarith only [h1]
  have hκvt2 (k : ℕ) : hy_u k / ht_vt k ≤ 2 * κ := by
    rw [hhtvtEq k, mul_comm (s_k k), ← div_div]
    have h1 : hy_u k / ht_u k / s_k k ≤ hy_u k / ht_u k :=
      div_le_self (div_nonneg (hhyuPos k).le (hhtuPos k).le) (hskBounds k).1
    linarith only [h1, hκy' k, hκ1]
  -- Step 3: Extract `φ₂` along which `v_y` converges locally uniformly to `F_y` with geometric oscillation!
  obtain ⟨φ₂, F_y, hφ₂Mono, hFyCont, _, hFyOsc, hFyUnif₂⟩ :=
    exists_subseq_local_unif_of_linElliptic ht hy hlamgPos hchiPos.le hκ2Ge1
      (M := fun n => M (φ₁ n) + 1) (N := fun n => N (φ₁ n))
      ((tendsto_add_atTop_nat 1).comp (hMtop.comp hφ₁Mono.tendsto_atTop))
      (hNtop.comp hφ₁Mono.tendsto_atTop)
      (fun n => hκvy1 (φ₁ n)) (fun n => hκvy2 (φ₁ n))
      (fun n => a_y (φ₁ n)) (fun n i j => (hayBounds (φ₁ n) i j).1) (fun n i j => (hayBounds (φ₁ n) i j).2)
      (fun n => v_y (φ₁ n)) (fun n i j => hvyEL (φ₁ n) i j) (fun n i j => huDyAbs (φ₁ n) i j)
  let σ₂ : ℕ → ℕ := φ₁ ∘ φ₂
  have hσ₂Mono : StrictMono σ₂ := hφ₁Mono.comp hφ₂Mono
  -- Verify `c_lo ≤ -F_y p ≤ c_hi` on `Ω`!
  have hFyBounds (p : ℝ × ℝ) (hp : p ∈ Ω) : c_lo ≤ -F_y p ∧ -F_y p ≤ c_hi := by
    have hPtLim : Tendsto (fun n => gridBilinear t₁ t₂ y₁ y₂ (v_y (σ₂ n)) p) atTop (𝓝 (F_y p)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hFyUnif₂ {p} isCompact_singleton (Set.singleton_subset_iff.mpr hp) (ε / 2) (half_pos hε)
      exact ⟨N₀, fun n hn => by rw [Real.dist_eq]; exact (hN₀ n hn p rfl).trans_lt (half_lt_self hε)⟩
    have hNegLim : Tendsto (fun n => -gridBilinear t₁ t₂ y₁ y₂ (v_y (σ₂ n)) p) atTop (𝓝 (-F_y p)) := hPtLim.neg
    have hEvalBounds (k : ℕ) : c_lo ≤ -gridBilinear t₁ t₂ y₁ y₂ (v_y k) p ∧ -gridBilinear t₁ t₂ y₁ y₂ (v_y k) p ≤ c_hi := by
      have hShift (i : Fin (M k + 3)) (j : Fin (N k + 2)) :
          |v_y k i j + (c_lo + c_hi) / 2| ≤ (c_hi - c_lo) / 2 := by
        rw [abs_le]; constructor <;> linarith only [huDyLo k i j, huDyHi k i j]
      have hBilinearShift : |gridBilinear t₁ t₂ y₁ y₂ (v_y k) p + (c_lo + c_hi) / 2| ≤ (c_hi - c_lo) / 2 := by
        have hConst : ∀ (q : ℝ × ℝ), gridBilinear t₁ t₂ y₁ y₂ (fun (i : Fin (M k + 3)) (j : Fin (N k + 2)) => v_y k i j + (c_lo + c_hi) / 2) q =
            gridBilinear t₁ t₂ y₁ y₂ (v_y k) q + (c_lo + c_hi) / 2 := fun q => by
          unfold gridBilinear linInterp1D eval1D; dsimp only; ring
        rw [← hConst p]
        exact gridBilinear_abs_le _ hShift p
      rw [abs_le] at hBilinearShift
      constructor <;> linarith only [hBilinearShift.1, hBilinearShift.2]
    exact ⟨ge_of_tendsto hNegLim (Eventually.of_forall fun n => (hEvalBounds (σ₂ n)).1),
      le_of_tendsto hNegLim (Eventually.of_forall fun n => (hEvalBounds (σ₂ n)).2)⟩
  -- Define limit ellipticity coefficient `a(p) := π² / (F_y p)^4` on `Ω` and show `a_y, a_t → a` locally uniformly!
  let a (p : ℝ × ℝ) : ℝ := Real.pi ^ 2 / (F_y p) ^ 4
  have haCont : ContinuousOn a Ω :=
    continuousOn_const.div (hFyCont.pow 4) fun p hp => pow_ne_zero 4 (by linarith only [(hFyBounds p hp).1, hclo])
  have haSecUnif : ∀ ε > 0, ∃ η > 0, ∀ x₁ x₂ u : ℝ,
      c_lo ≤ -x₁ → -x₁ ≤ c_hi → c_lo ≤ -x₂ → -x₂ ≤ c_hi → c_lo ≤ -u → -u ≤ c_hi →
      |x₁ - u| < η → |x₂ - u| < η → |inverseHeightSecant x₁ x₂ - Real.pi ^ 2 / u ^ 4| ≤ ε := by
    intro ε hε
    let S : Set (ℝ × ℝ) := Icc (-c_hi) (-c_lo) ×ˢ Icc (-c_hi) (-c_lo)
    have hSComp : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have hSCont : ContinuousOn (fun z : ℝ × ℝ => inverseHeightSecant z.1 z.2) S := by
      unfold inverseHeightSecant
      refine (continuousOn_const.mul (((continuousOn_fst.pow 2).add (continuousOn_fst.mul continuousOn_snd)).add
        (continuousOn_snd.pow 2))).div ((continuousOn_fst.pow 3).mul (continuousOn_snd.pow 3)) fun z hz => ?_
      exact mul_ne_zero (pow_ne_zero 3 (by linarith only [hz.1.2, hclo])) (pow_ne_zero 3 (by linarith only [hz.2.2, hclo]))
    obtain ⟨η, hηPos, hη⟩ := Metric.uniformContinuousOn_iff.mp (hSComp.uniformContinuousOn_of_continuous hSCont) ε hε
    refine ⟨η, hηPos, fun x₁ x₂ u hx₁L hx₁H hx₂L hx₂H huL huH hd1 hd2 => ?_⟩
    have hu0 : u ≠ 0 := by linarith only [huL, hclo]
    rw [← inverseHeightSecant_self hu0]
    have hz1 : (x₁, x₂) ∈ S := ⟨⟨by linarith only [hx₁H], by linarith only [hx₁L]⟩, ⟨by linarith only [hx₂H], by linarith only [hx₂L]⟩⟩
    have hz2 : (u, u) ∈ S := ⟨⟨by linarith only [huH], by linarith only [huL]⟩, ⟨by linarith only [huH], by linarith only [huL]⟩⟩
    have hDist : dist (x₁, x₂) (u, u) < η := by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hd1 hd2
    exact le_of_lt (by simpa only [Real.dist_eq] using hη (x₁, x₂) hz1 (u, u) hz2 hDist)
  have hayConv : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K,
        |gridCellConst t₁ (ht_u (σ₂ n)) y₁ (hy_vy (σ₂ n)) (a_y (σ₂ n)) p - a p| ≤ ε := by
    intro K hK hKSub ε hε
    obtain ⟨δ, hδPos, _, _, hKδ⟩ := exists_margin_of_compact_subset_Ioo ht hy hK hKSub
    have hSecHi : Real.pi ^ 2 / c_lo ^ 4 ≤ Lam_g := by
      dsimp only [Lam_g]; refine div_le_div_of_nonneg_right (by nlinarith [sq_nonneg Real.pi]) (by positivity)
    obtain ⟨η, hηPos, hη⟩ := haSecUnif (ε / 8) (by positivity)
    have hNode0 := node_unif_of_gridBilinear_rescaled ht hy
      (A := fun n => M (σ₂ n) + 1) (B := fun n => N (σ₂ n))
      (A' := fun n => M (σ₂ n) + 1) (B' := fun n => N (σ₂ n))
      ((tendsto_add_atTop_nat 1).comp (hMtop.comp hσ₂Mono.tendsto_atTop))
      (hNtop.comp hσ₂Mono.tendsto_atTop)
      (fun n => ⟨Nat.le_succ _, Nat.le_succ _⟩) (fun n => ⟨Nat.le_succ _, Nat.le_succ _⟩)
      hFyCont hFyUnif₂ (dt := 0) (dy := 0) (by decide) (by decide) hK hKSub (η / 2) (half_pos hηPos)
    have hNode1 := node_unif_of_gridBilinear_rescaled ht hy
      (A := fun n => M (σ₂ n) + 1) (B := fun n => N (σ₂ n))
      (A' := fun n => M (σ₂ n) + 1) (B' := fun n => N (σ₂ n))
      ((tendsto_add_atTop_nat 1).comp (hMtop.comp hσ₂Mono.tendsto_atTop))
      (hNtop.comp hσ₂Mono.tendsto_atTop)
      (fun n => ⟨Nat.le_succ _, Nat.le_succ _⟩) (fun n => ⟨Nat.le_succ _, Nat.le_succ _⟩)
      hFyCont hFyUnif₂ (dt := 0) (dy := 1) (by decide) (by decide) hK hKSub (η / 2) (half_pos hηPos)
    obtain ⟨N₀, hN₀⟩ := hNode0
    obtain ⟨N₁, hN₁⟩ := hNode1
    have hrSqTend : Tendsto (fun n => r_k (σ₂ n) ^ 2) atTop (𝓝 1) := by
      simpa only [one_pow,Function.comp_def] using (hrkTend.comp hσ₂Mono.tendsto_atTop).pow 2
    obtain ⟨N_r, hNr⟩ := (Metric.tendsto_atTop.mp hrSqTend) (ε / (2 * (Lam_g + 1))) (by positivity)
    have hhtZero : Tendsto (fun n => ht_u (σ₂ n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 2).comp (hMtop.comp hσ₂Mono.tendsto_atTop)))
    have hhyZero : Tendsto (fun n => hy_vy (σ₂ n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (hNtop.comp hσ₂Mono.tendsto_atTop)))
    obtain ⟨N_t, hNt⟩ := (Metric.tendsto_atTop.mp hhtZero) δ hδPos
    obtain ⟨N_y, hNy⟩ := (Metric.tendsto_atTop.mp hhyZero) δ hδPos
    refine ⟨max (max N₀ N₁) (max N_r (max N_t N_y)), fun n hn p hp => ?_⟩
    have hhtLt : ht_u (σ₂ n) < δ := by
      have h := hNt n ((le_max_left N_t N_y).trans ((le_max_right N_r _).trans ((le_max_right _ _).trans hn)))
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using h
    have hhyLt : hy_vy (σ₂ n) < δ := by
      have h := hNy n ((le_max_right N_t N_y).trans ((le_max_right N_r _).trans ((le_max_right _ _).trans hn)))
      have hPos : 0 < hy_vy (σ₂ n) := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos _))
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hPos] using h
    obtain ⟨i, j, hiLt, hjLt, hpC⟩ := exists_gridCell_of_mem_margin ht hy hδPos (hKδ hp) hhtLt hhyLt
    have hhyPos : 0 < hy_vy (σ₂ n) := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos _))
    let fi : Fin (M (σ₂ n) + 3) := ⟨i, by omega⟩
    let fj : Fin (N (σ₂ n) + 1) := ⟨j, by omega⟩
    rw [gridCellConst_apply_mem (hhtuPos (σ₂ n)) hhyPos (a_y (σ₂ n)) (i₀ := fi) (j₀ := fj) hpC]
    obtain ⟨hi0, hj0, hD0⟩ := hN₀ n ((le_max_left N₀ N₁).trans ((le_max_left _ _).trans hn)) p hp i j hpC
    obtain ⟨hi1, hj1, hD1⟩ := hN₁ n ((le_max_right N₀ N₁).trans ((le_max_left _ _).trans hn)) p hp i j hpC
    have hEq0 : discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi fj.castSucc = v_y (σ₂ n) ⟨i + 0, hi0⟩ ⟨j + 0, hj0⟩ := rfl
    have hEq1 : discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi fj.succ = v_y (σ₂ n) ⟨i + 0, hi1⟩ ⟨j + 1, hj1⟩ := rfl
    have hSecErr : |inverseHeightSecant (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi fj.succ)
        (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi fj.castSucc) - a p| ≤ ε / 8 := by
      refine hη _ _ (F_y p) (huDyLo _ _ _) (huDyHi _ _ _) (huDyLo _ _ _) (huDyHi _ _ _)
        (hFyBounds p (hKSub hp)).1 (hFyBounds p (hKSub hp)).2 ?_ ?_
      · rw [hEq1]; exact hD1.trans_lt (half_lt_self hηPos)
      · rw [hEq0]; exact hD0.trans_lt (half_lt_self hηPos)
    have hrErr : |r_k (σ₂ n) ^ 2 - 1| < ε / (2 * (Lam_g + 1)) := by
      simpa only [Real.dist_eq] using hNr n ((le_max_left N_r _).trans ((le_max_right _ _).trans hn))
    have haBdd : |a p| ≤ Lam_g := by
      have hPow : c_lo ^ 4 ≤ (F_y p) ^ 4 := by
        rw [show (F_y p) ^ 4 = (-F_y p) ^ 4 by ring]; exact pow_le_pow_left₀ hclo.le (hFyBounds p (hKSub hp)).1 4
      have haP : 0 < a p := div_pos (by positivity) (lt_of_lt_of_le (by positivity) hPow)
      rw [abs_of_pos haP]; dsimp only [a]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hPow).trans hSecHi
    have hr2Hi : r_k (σ₂ n) ^ 2 ≤ 4 := by have := hrkBounds (σ₂ n); nlinarith only [this.1, this.2]
    dsimp only [a_y]
    have hSp : r_k (σ₂ n) ^ 2 * inverseHeightSecant (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi fj.succ)
          (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi fj.castSucc) - a p =
        r_k (σ₂ n) ^ 2 * (inverseHeightSecant (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi fj.succ)
          (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi fj.castSucc) - a p) + (r_k (σ₂ n) ^ 2 - 1) * a p := by ring
    rw [hSp]
    have hT := abs_add_le
      (r_k (σ₂ n) ^ 2 * (inverseHeightSecant (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi fj.succ)
        (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi fj.castSucc) - a p))
      ((r_k (σ₂ n) ^ 2 - 1) * a p)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (r_k (σ₂ n)))] at hT
    have hT1 : r_k (σ₂ n) ^ 2 * |inverseHeightSecant _ _ - a p| ≤ 4 * (ε / 8) :=
      mul_le_mul hr2Hi hSecErr (abs_nonneg _) (by norm_num)
    have hT2 : |r_k (σ₂ n) ^ 2 - 1| * |a p| ≤ (ε / (2 * (Lam_g + 1))) * Lam_g :=
      mul_le_mul hrErr.le haBdd (abs_nonneg _) (by positivity)
    have hT2' : (ε / (2 * (Lam_g + 1))) * Lam_g ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hε, hlamgPos]
    linarith only [hT, hT1, hT2, hT2']
  have hatConv : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K,
        |gridCellConst t₁ (ht_vt (σ₂ n)) y₁ (hy_u (σ₂ n)) (a_t (σ₂ n)) p - a p| ≤ ε := by
    intro K hK hKSub ε hε
    obtain ⟨δ, hδPos, _, _, hKδ⟩ := exists_margin_of_compact_subset_Ioo ht hy hK hKSub
    have hSecHi : Real.pi ^ 2 / c_lo ^ 4 ≤ Lam_g := by
      dsimp only [Lam_g]; refine div_le_div_of_nonneg_right (by nlinarith [sq_nonneg Real.pi]) (by positivity)
    obtain ⟨η, hηPos, hη⟩ := haSecUnif (ε / 2) (half_pos hε)
    have hNode0 := node_unif_of_gridBilinear_rescaled ht hy
      (A := fun n => M (σ₂ n) + 1) (B := fun n => N (σ₂ n))
      (A' := fun n => M (σ₂ n)) (B' := fun n => N (σ₂ n) + 1)
      ((tendsto_add_atTop_nat 1).comp (hMtop.comp hσ₂Mono.tendsto_atTop))
      (hNtop.comp hσ₂Mono.tendsto_atTop)
      (fun n => ⟨by omega, le_rfl⟩) (fun n => ⟨le_rfl, by omega⟩)
      hFyCont hFyUnif₂ (dt := 0) (dy := 0) (by decide) (by decide) hK hKSub (η / 2) (half_pos hηPos)
    have hNode1 := node_unif_of_gridBilinear_rescaled ht hy
      (A := fun n => M (σ₂ n) + 1) (B := fun n => N (σ₂ n))
      (A' := fun n => M (σ₂ n)) (B' := fun n => N (σ₂ n) + 1)
      ((tendsto_add_atTop_nat 1).comp (hMtop.comp hσ₂Mono.tendsto_atTop))
      (hNtop.comp hσ₂Mono.tendsto_atTop)
      (fun n => ⟨by omega, le_rfl⟩) (fun n => ⟨le_rfl, by omega⟩)
      hFyCont hFyUnif₂ (dt := 1) (dy := 0) (by decide) (by decide) hK hKSub (η / 2) (half_pos hηPos)
    obtain ⟨N₀, hN₀⟩ := hNode0
    obtain ⟨N₁, hN₁⟩ := hNode1
    have hsSqTend : Tendsto (fun n => (s_k (σ₂ n))⁻¹ ^ 2) atTop (𝓝 1) := by
      simpa only [inv_one, one_pow,Function.comp_def] using ((hskTend.comp hσ₂Mono.tendsto_atTop).inv₀ one_ne_zero).pow 2
    obtain ⟨N_s, hNs⟩ := (Metric.tendsto_atTop.mp hsSqTend) (ε / (2 * (Lam_g + 1))) (by positivity)
    have hhtZero : Tendsto (fun n => ht_vt (σ₂ n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (hMtop.comp hσ₂Mono.tendsto_atTop)))
    have hhyZero : Tendsto (fun n => hy_u (σ₂ n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 2).comp (hNtop.comp hσ₂Mono.tendsto_atTop)))
    obtain ⟨N_t, hNt⟩ := (Metric.tendsto_atTop.mp hhtZero) δ hδPos
    obtain ⟨N_y, hNy⟩ := (Metric.tendsto_atTop.mp hhyZero) δ hδPos
    refine ⟨max (max N₀ N₁) (max N_s (max N_t N_y)), fun n hn p hp => ?_⟩
    have hhtPos : 0 < ht_vt (σ₂ n) := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (Nat.succ_pos _))
    have hhtLt : ht_vt (σ₂ n) < δ := by
      have h := hNt n ((le_max_left N_t N_y).trans ((le_max_right N_s _).trans ((le_max_right _ _).trans hn)))
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hhtPos] using h
    have hhyLt : hy_u (σ₂ n) < δ := by
      have h := hNy n ((le_max_right N_t N_y).trans ((le_max_right N_s _).trans ((le_max_right _ _).trans hn)))
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using h
    obtain ⟨i, j, hiLt, hjLt, hpC⟩ := exists_gridCell_of_mem_margin ht hy hδPos (hKδ hp) hhtLt hhyLt
    let fi : Fin (M (σ₂ n) + 2) := ⟨i, by omega⟩
    let fj : Fin (N (σ₂ n) + 2) := ⟨j, by omega⟩
    rw [gridCellConst_apply_mem hhtPos (hhyuPos (σ₂ n)) (a_t (σ₂ n)) (i₀ := fi) (j₀ := fj) hpC]
    obtain ⟨hi0, hj0, hD0⟩ := hN₀ n ((le_max_left N₀ N₁).trans ((le_max_left _ _).trans hn)) p hp i j hpC
    obtain ⟨hi1, hj1, hD1⟩ := hN₁ n ((le_max_right N₀ N₁).trans ((le_max_left _ _).trans hn)) p hp i j hpC
    have hEq0 : discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi.castSucc fj = v_y (σ₂ n) ⟨i + 0, hi0⟩ ⟨j + 0, hj0⟩ := rfl
    have hEq1 : discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi.succ fj = v_y (σ₂ n) ⟨i + 1, hi1⟩ ⟨j + 0, hj1⟩ := rfl
    have hSecErr : |inverseHeightSecant (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi.succ fj)
        (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi.castSucc fj) - a p| ≤ ε / 2 := by
      refine hη _ _ (F_y p) (huDyLo _ _ _) (huDyHi _ _ _) (huDyLo _ _ _) (huDyHi _ _ _)
        (hFyBounds p (hKSub hp)).1 (hFyBounds p (hKSub hp)).2 ?_ ?_
      · rw [hEq1]; exact hD1.trans_lt (half_lt_self hηPos)
      · rw [hEq0]; exact hD0.trans_lt (half_lt_self hηPos)
    have hsErr : |(s_k (σ₂ n))⁻¹ ^ 2 - 1| < ε / (2 * (Lam_g + 1)) := by
      simpa only [Real.dist_eq] using hNs n ((le_max_left N_s _).trans ((le_max_right _ _).trans hn))
    have haBdd : |a p| ≤ Lam_g := by
      have hPow : c_lo ^ 4 ≤ (F_y p) ^ 4 := by
        rw [show (F_y p) ^ 4 = (-F_y p) ^ 4 by ring]; exact pow_le_pow_left₀ hclo.le (hFyBounds p (hKSub hp)).1 4
      have haP : 0 < a p := div_pos (by positivity) (lt_of_lt_of_le (by positivity) hPow)
      rw [abs_of_pos haP]; dsimp only [a]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hPow).trans hSecHi
    have hs2Hi : (s_k (σ₂ n))⁻¹ ^ 2 ≤ 1 := by
      have hs := hskBounds (σ₂ n)
      have h1 : (s_k (σ₂ n))⁻¹ ≤ 1 := by rw [← inv_one]; exact inv_anti₀ zero_lt_one hs.1
      have h0 : 0 ≤ (s_k (σ₂ n))⁻¹ := inv_nonneg.mpr (zero_lt_one.trans_le hs.1).le
      nlinarith only [h0, h1]
    dsimp only [a_t]
    have hSp : (s_k (σ₂ n))⁻¹ ^ 2 * inverseHeightSecant (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi.succ fj)
          (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi.castSucc fj) - a p =
        (s_k (σ₂ n))⁻¹ ^ 2 * (inverseHeightSecant (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi.succ fj)
          (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi.castSucc fj) - a p) + ((s_k (σ₂ n))⁻¹ ^ 2 - 1) * a p := by ring
    rw [hSp]
    have hT := abs_add_le
      ((s_k (σ₂ n))⁻¹ ^ 2 * (inverseHeightSecant (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi.succ fj)
        (discDy (hy_u (σ₂ n)) (u_disc (σ₂ n)) fi.castSucc fj) - a p))
      (((s_k (σ₂ n))⁻¹ ^ 2 - 1) * a p)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (s_k (σ₂ n))⁻¹)] at hT
    have hT1 : (s_k (σ₂ n))⁻¹ ^ 2 * |inverseHeightSecant _ _ - a p| ≤ 1 * (ε / 2) :=
      mul_le_mul hs2Hi hSecErr (abs_nonneg _) zero_le_one
    have hT2 : |(s_k (σ₂ n))⁻¹ ^ 2 - 1| * |a p| ≤ (ε / (2 * (Lam_g + 1))) * Lam_g :=
      mul_le_mul hsErr.le haBdd (abs_nonneg _) (by positivity)
    have hT2' : (ε / (2 * (Lam_g + 1))) * Lam_g ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hε, hlamgPos]
    linarith only [hT, hT1, hT2, hT2']
  -- Step 4: Extract weak divergence-form elliptic limits for `v_y` (`φ₃`) and `v_t` (`φ₄`)!
  obtain ⟨φ₃, F_y', g_yt, g_yy, hφ₃Mono, _, _, _, hFyUnif₃, hFyPDE'⟩ :=
    exists_weakDivElliptic_limit_of_discrete ht hy hlamgPos hchiPos.le hκ2Ge1
      (M := fun n => M (σ₂ n) + 1) (N := fun n => N (σ₂ n))
      ((tendsto_add_atTop_nat 1).comp (hMtop.comp hσ₂Mono.tendsto_atTop))
      (hNtop.comp hσ₂Mono.tendsto_atTop)
      (fun n => hκvy1 (σ₂ n)) (fun n => hκvy2 (σ₂ n))
      (fun n => a_y (σ₂ n)) (fun n i j => (hayBounds (σ₂ n) i j).1) (fun n i j => (hayBounds (σ₂ n) i j).2)
      haCont hayConv
      (fun n => v_y (σ₂ n)) (fun n i j => hvyEL (σ₂ n) i j) (fun n i j => huDyAbs (σ₂ n) i j)
  let σ₃ : ℕ → ℕ := σ₂ ∘ φ₃
  have hσ₃Mono : StrictMono σ₃ := hσ₂Mono.comp hφ₃Mono
  have hFyEqOnΩ : ∀ p ∈ Ω, F_y' p = F_y p := fun p hp => by
    have hL1 : Tendsto (fun n => gridBilinear t₁ t₂ y₁ y₂ (v_y (σ₃ n)) p) atTop (𝓝 (F_y' p)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hFyUnif₃ {p} isCompact_singleton (Set.singleton_subset_iff.mpr hp) (ε / 2) (half_pos hε)
      exact ⟨N₀, fun n hn => by rw [Real.dist_eq]; exact (hN₀ n hn p rfl).trans_lt (half_lt_self hε)⟩
    have hL2 : Tendsto (fun n => gridBilinear t₁ t₂ y₁ y₂ (v_y (σ₃ n)) p) atTop (𝓝 (F_y p)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hFyUnif₂ {p} isCompact_singleton (Set.singleton_subset_iff.mpr hp) (ε / 2) (half_pos hε)
      exact ⟨N₀, fun n hn => by
        rw [Real.dist_eq]; exact (hN₀ (φ₃ n) (hn.trans (hφ₃Mono.id_le n)) p rfl).trans_lt (half_lt_self hε)⟩
    exact tendsto_nhds_unique hL1 hL2
  have hFyPDE : IsWeakDivElliptic Ω a F_y g_yt g_yy :=
    { w_memLp := fun K hK hSub => (hFyPDE'.w_memLp K hK hSub).ae_eq (ae_restrict_of_forall_mem hK.measurableSet fun p hp => hFyEqOnΩ p (hSub hp))
      gt_memLp := hFyPDE'.gt_memLp
      gy_memLp := hFyPDE'.gy_memLp
      weak_dt := fun ψ hψ hS hSub => by
        rw [hFyPDE'.weak_dt ψ hψ hS hSub]; congr 1
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        by_cases hp : p ∈ Ω
        · dsimp only; rw [hFyEqOnΩ p hp]
        · have h0 : deriv (fun t => ψ (t, p.2)) p.1 = 0 := by
            rw [deriv_fst_eq_fderiv hψ p]
            have hf0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hSub (tsupport_fderiv_subset ℝ h))
            simp [hf0]
          dsimp only; rw [h0, mul_zero, mul_zero]
      weak_dy := fun ψ hψ hS hSub => by
        rw [hFyPDE'.weak_dy ψ hψ hS hSub]; congr 1
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        by_cases hp : p ∈ Ω
        · dsimp only; rw [hFyEqOnΩ p hp]
        · have h0 : deriv (fun s => ψ (p.1, s)) p.2 = 0 := by
            rw [deriv_snd_eq_fderiv hψ p]
            have hf0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hSub (tsupport_fderiv_subset ℝ h))
            simp [hf0]
          dsimp only; rw [h0, mul_zero, mul_zero]
      weak_pde := hFyPDE'.weak_pde }
  obtain ⟨φ₄, F_t, g_tt, g_ty, hφ₄Mono, hFtCont, hFtBdd, _, hFtUnif₄, hFtPDE⟩ :=
    exists_weakDivElliptic_limit_of_discrete ht hy hlamgPos hMt hκ2Ge1
      (M := fun n => M (σ₃ n)) (N := fun n => N (σ₃ n) + 1)
      (hMtop.comp hσ₃Mono.tendsto_atTop)
      ((tendsto_add_atTop_nat 1).comp (hNtop.comp hσ₃Mono.tendsto_atTop))
      (fun n => hκvt1 (σ₃ n)) (fun n => hκvt2 (σ₃ n))
      (fun n => a_t (σ₃ n)) (fun n i j => (hatBounds (σ₃ n) i j).1) (fun n i j => (hatBounds (σ₃ n) i j).2)
      haCont (fun K hK hSub ε hε => by
        obtain ⟨N₀, hN₀⟩ := hatConv K hK hSub ε hε
        exact ⟨N₀, fun n hn p hp => hN₀ (φ₃ n) (hn.trans (hφ₃Mono.id_le n)) p hp⟩)
      (fun n => v_t (σ₃ n)) (fun n i j => hvtEL (σ₃ n) i j) (fun n i j => huDt (σ₃ n) i j)
  let σ : ℕ → ℕ := σ₃ ∘ φ₄
  have hσMono : StrictMono σ := hσ₃Mono.comp hφ₄Mono
  have hFUnifσ : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ R_cl, |U_seq (σ n) p - F p| ≤ ε := fun ε hε => by
    obtain ⟨N₀, hN₀⟩ := hFUnif₁ ε hε
    exact ⟨N₀, fun n hn p hp => hN₀ (φ₂ (φ₃ (φ₄ n)))
      (hn.trans ((hφ₄Mono.id_le n).trans ((hφ₃Mono.id_le _).trans (hφ₂Mono.id_le _)))) p hp⟩
  have hFyUnifσ : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |gridBilinear t₁ t₂ y₁ y₂ (v_y (σ n)) p - F_y p| ≤ ε :=
    fun K hK hSub ε hε => by
      obtain ⟨N₀, hN₀⟩ := hFyUnif₂ K hK hSub ε hε
      exact ⟨N₀, fun n hn p hp => hN₀ (φ₃ (φ₄ n)) (hn.trans ((hφ₄Mono.id_le n).trans (hφ₃Mono.id_le _))) p hp⟩
  -- Step 5: Uniform convergence on compact `K ⊆ Ω` of cell-constant `discDt u_σ`, `discDy u_σ`, `Φ(discDy u_σ)`, and shifted `u_σ`!
  have hDtCellUnif : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K,
        |gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDt (ht_u (σ n)) (u_disc (σ n))) p - F_t p| ≤ ε := by
    intro K hK hKSub ε hε
    obtain ⟨δ, hδPos, _, _, hKδ⟩ := exists_margin_of_compact_subset_Ioo ht hy hK hKSub
    obtain ⟨N₁, hN₁⟩ := node_unif_of_gridBilinear_rescaled ht hy
      (A := fun n => M (σ n)) (B := fun n => N (σ n) + 1)
      (A' := fun n => M (σ n) + 1) (B' := fun n => N (σ n) + 1)
      (hMtop.comp hσMono.tendsto_atTop) ((tendsto_add_atTop_nat 1).comp (hNtop.comp hσMono.tendsto_atTop))
      (fun n => ⟨le_rfl, by omega⟩) (fun n => ⟨Nat.le_succ _, Nat.le_succ _⟩)
      hFtCont hFtUnif₄ (dt := 0) (dy := 0) (by decide) (by decide) hK hKSub ε hε
    have hhtZero : Tendsto (fun n => ht_u (σ n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 2).comp (hMtop.comp hσMono.tendsto_atTop)))
    have hhyZero : Tendsto (fun n => hy_u (σ n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 2).comp (hNtop.comp hσMono.tendsto_atTop)))
    obtain ⟨N_t, hNt⟩ := (Metric.tendsto_atTop.mp hhtZero) δ hδPos
    obtain ⟨N_y, hNy⟩ := (Metric.tendsto_atTop.mp hhyZero) δ hδPos
    refine ⟨max N₁ (max N_t N_y), fun n hn p hp => ?_⟩
    have hhtLt : ht_u (σ n) < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using hNt n ((le_max_left N_t N_y).trans ((le_max_right N₁ _).trans hn))
    have hhyLt : hy_u (σ n) < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using hNy n ((le_max_right N_t N_y).trans ((le_max_right N₁ _).trans hn))
    obtain ⟨i, j, hiLt, hjLt, hpC⟩ := exists_gridCell_of_mem_margin ht hy hδPos (hKδ hp) hhtLt hhyLt
    let fi : Fin (M (σ n) + 2) := ⟨i, by omega⟩
    let fj : Fin (N (σ n) + 3) := ⟨j, by omega⟩
    rw [gridCellConst_apply_mem (hhtuPos (σ n)) (hhyuPos (σ n)) _ (i₀ := fi) (j₀ := fj) hpC]
    obtain ⟨hi0, hj0, hD⟩ := hN₁ n ((le_max_left N₁ _).trans hn) p hp i j hpC
    exact hD
  have hDyCellUnif : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K,
        |gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDy (hy_u (σ n)) (u_disc (σ n))) p - F_y p| ≤ ε := by
    intro K hK hKSub ε hε
    obtain ⟨δ, hδPos, _, _, hKδ⟩ := exists_margin_of_compact_subset_Ioo ht hy hK hKSub
    obtain ⟨N₁, hN₁⟩ := node_unif_of_gridBilinear_rescaled ht hy
      (A := fun n => M (σ n) + 1) (B := fun n => N (σ n))
      (A' := fun n => M (σ n) + 1) (B' := fun n => N (σ n) + 1)
      ((tendsto_add_atTop_nat 1).comp (hMtop.comp hσMono.tendsto_atTop)) (hNtop.comp hσMono.tendsto_atTop)
      (fun n => ⟨Nat.le_succ _, Nat.le_succ _⟩) (fun n => ⟨le_rfl, by omega⟩)
      hFyCont hFyUnifσ (dt := 0) (dy := 0) (by decide) (by decide) hK hKSub ε hε
    have hhtZero : Tendsto (fun n => ht_u (σ n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 2).comp (hMtop.comp hσMono.tendsto_atTop)))
    have hhyZero : Tendsto (fun n => hy_u (σ n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 2).comp (hNtop.comp hσMono.tendsto_atTop)))
    obtain ⟨N_t, hNt⟩ := (Metric.tendsto_atTop.mp hhtZero) δ hδPos
    obtain ⟨N_y, hNy⟩ := (Metric.tendsto_atTop.mp hhyZero) δ hδPos
    refine ⟨max N₁ (max N_t N_y), fun n hn p hp => ?_⟩
    have hhtLt : ht_u (σ n) < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using hNt n ((le_max_left N_t N_y).trans ((le_max_right N₁ _).trans hn))
    have hhyLt : hy_u (σ n) < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using hNy n ((le_max_right N_t N_y).trans ((le_max_right N₁ _).trans hn))
    obtain ⟨i, j, hiLt, hjLt, hpC⟩ := exists_gridCell_of_mem_margin ht hy hδPos (hKδ hp) hhtLt hhyLt
    let fi : Fin (M (σ n) + 3) := ⟨i, by omega⟩
    let fj : Fin (N (σ n) + 2) := ⟨j, by omega⟩
    rw [gridCellConst_apply_mem (hhtuPos (σ n)) (hhyuPos (σ n)) _ (i₀ := fi) (j₀ := fj) hpC]
    obtain ⟨hi0, hj0, hD⟩ := hN₁ n ((le_max_left N₁ _).trans hn) p hp i j hpC
    exact hD
  -- Step 6: Weak partials `(F_t, F_y)` of `F` and weak nonlinear Euler–Lagrange equation on `Ω`!
  have hWeakPartials :
      (∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        (∫ p : ℝ × ℝ, F_t p * ψ p) = -(∫ p : ℝ × ℝ, F p * fderiv ℝ ψ p (1, 0))) ∧
      (∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        (∫ p : ℝ × ℝ, F_y p * ψ p) = -(∫ p : ℝ × ℝ, F p * fderiv ℝ ψ p (0, 1))) ∧
      (∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        (∫ p : ℝ × ℝ, (F_t p * fderiv ℝ ψ p (1, 0) + inverseHeightFlux (F_y p) * fderiv ℝ ψ p (0, 1))) = 0) := by
    -- Shared setup for any test function `ψ ∈ C^∞_c(Ω)`:
    have hSetup (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hS : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Ω) :
        ((∫ p : ℝ × ℝ, F_t p * ψ p) = -(∫ p : ℝ × ℝ, F p * fderiv ℝ ψ p (1, 0))) ∧
        ((∫ p : ℝ × ℝ, F_y p * ψ p) = -(∫ p : ℝ × ℝ, F p * fderiv ℝ ψ p (0, 1))) ∧
        ((∫ p : ℝ × ℝ, (F_t p * fderiv ℝ ψ p (1, 0) + inverseHeightFlux (F_y p) * fderiv ℝ ψ p (0, 1))) = 0) := by
      have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
      obtain ⟨δ, hδPos, _, _, hSuppδ⟩ := exists_margin_of_compact_subset_Ioo ht hy hS hSub
      let K : Set (ℝ × ℝ) := Icc (t₁ + δ) (t₂ - δ) ×ˢ Icc (y₁ + δ) (y₂ - δ)
      have hKComp : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hKSubΩ : K ⊆ Ω := fun p hp =>
        ⟨⟨by linarith only [hp.1.1, hδPos], by linarith only [hp.1.2, hδPos]⟩,
         ⟨by linarith only [hp.2.1, hδPos], by linarith only [hp.2.2, hδPos]⟩⟩
      have hSuppK : tsupport ψ ⊆ K := hSuppδ.trans fun p hp =>
        ⟨⟨by linarith only [hp.1.1, hδPos], by linarith only [hp.1.2, hδPos]⟩,
         ⟨by linarith only [hp.2.1, hδPos], by linarith only [hp.2.2, hδPos]⟩⟩
      have hhtZero : Tendsto (fun n => ht_u (σ n)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 2).comp (hMtop.comp hσMono.tendsto_atTop)))
      have hhyZero : Tendsto (fun n => hy_u (σ n)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 2).comp (hNtop.comp hσMono.tendsto_atTop)))
      let ψ_g (n : ℕ) : GridFn (M (σ n) + 1) (N (σ n) + 1) :=
        fun i j => ψ (t₁ + (i.val : ℝ) * ht_u (σ n), y₁ + (j.val : ℝ) * hy_u (σ n))
      let ψ_t (p : ℝ × ℝ) : ℝ := fderiv ℝ ψ p (1, 0)
      let ψ_y (p : ℝ × ℝ) : ℝ := fderiv ℝ ψ p (0, 1)
      have hψtCont : Continuous ψ_t := (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hψyCont : Continuous ψ_y := (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hDψtUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K,
          |gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDt (ht_u (σ n)) (ψ_g n)) p - ψ_t p| ≤ ε := by
        intro ε hε
        obtain ⟨h₀, hh₀Pos, hApp⟩ := gridCellConst_C1c_approx ht hy hψ1 hS hSub ε hε
        obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhtZero) h₀ hh₀Pos
        obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hhyZero) h₀ hh₀Pos
        refine ⟨max N₁ N₂, fun n hn p _ => ?_⟩
        have h1 : ht_u (σ n) < h₀ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using hN₁ n ((le_max_left N₁ N₂).trans hn)
        have h2 : hy_u (σ n) < h₀ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using hN₂ n ((le_max_right N₁ N₂).trans hn)
        have h3 := (hApp h1 h2).2.2.1 p
        rwa [deriv_fst_eq_fderiv hψ1 p] at h3
      have hDψyUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K,
          |gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDy (hy_u (σ n)) (ψ_g n)) p - ψ_y p| ≤ ε := by
        intro ε hε
        obtain ⟨h₀, hh₀Pos, hApp⟩ := gridCellConst_C1c_approx ht hy hψ1 hS hSub ε hε
        obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhtZero) h₀ hh₀Pos
        obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hhyZero) h₀ hh₀Pos
        refine ⟨max N₁ N₂, fun n hn p _ => ?_⟩
        have h1 : ht_u (σ n) < h₀ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using hN₁ n ((le_max_left N₁ N₂).trans hn)
        have h2 : hy_u (σ n) < h₀ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using hN₂ n ((le_max_right N₁ N₂).trans hn)
        have h3 := (hApp h1 h2).2.2.2 p
        rwa [deriv_snd_eq_fderiv hψ1 p] at h3
      -- Helper: any `gridCellConst` of a product is integrable on `K`!
      have hIntCellProd {A B : ℕ} {ht' hy' : ℝ} (hht' : 0 < ht') (hhy' : 0 < hy')
          (f1 f2 : Fin A → Fin B → ℝ) :
          IntegrableOn (fun p => gridCellConst t₁ ht' y₁ hy' f1 p * gridCellConst t₁ ht' y₁ hy' f2 p) K := by
        have hEq : (fun p => gridCellConst t₁ ht' y₁ hy' f1 p * gridCellConst t₁ ht' y₁ hy' f2 p) =
            gridCellConst t₁ ht' y₁ hy' (fun i j => f1 i j * f2 i j) :=
          funext fun p => gridCellConst_mul hht' hhy' f1 f2 p
        rw [hEq]; exact (gridCellConst_integrable hht' hhy' _).integrableOn
      -- Helper: vanishing outside `K` for small mesh (`ht_u, hy_u < δ`):
      have hOutZero (n : ℕ) (h1 : ht_u (σ n) < δ) (h2 : hy_u (σ n) < δ) :
          (∀ i j, isGridBoundary i j → ψ_g n i j = 0) ∧
          (∀ p ∉ K, gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDt (ht_u (σ n)) (ψ_g n)) p = 0) ∧
          (∀ p ∉ K, gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDy (hy_u (σ n)) (ψ_g n)) p = 0) ∧
          (∀ p ∉ K, gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun (i : Fin (M (σ n) + 2)) (j : Fin (N (σ n) + 3)) => ψ_g n i.castSucc j) p = 0) ∧
          (∀ p ∉ K, gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun (i : Fin (M (σ n) + 3)) (j : Fin (N (σ n) + 2)) => ψ_g n i j.castSucc) p = 0) := by
        have hNotSupp (p : ℝ × ℝ) (hpNotK : p ∉ K) (q : ℝ × ℝ) (hq1 : |q.1 - p.1| ≤ ht_u (σ n)) (hq2 : |q.2 - p.2| ≤ hy_u (σ n)) :
            q ∉ tsupport ψ := fun hMem => by
          apply hpNotK
          have hIn := hSuppδ hMem
          have ha1 := abs_le.mp hq1; have ha2 := abs_le.mp hq2
          exact ⟨⟨by linarith only [hIn.1.1, ha1.2, h1], by linarith only [hIn.1.2, ha1.1, h1]⟩,
            ⟨by linarith only [hIn.2.1, ha2.2, h2], by linarith only [hIn.2.2, ha2.1, h2]⟩⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i j hb; dsimp only [ψ_g]
          refine image_eq_zero_of_notMem_tsupport fun h => ?_
          have hIn := hSuppδ h
          rcases hb with hi0 | hiEnd | hj0 | hjEnd
          · rw [hi0] at hIn
            simp only [Set.mem_prod, Set.mem_Icc, Nat.cast_zero, zero_mul, add_zero] at hIn
            linarith only [hIn.1.1, hδPos]
          · have hEnd : t₁ + (i.val : ℝ) * ht_u (σ n) = t₂ := by
              rw [hiEnd]; dsimp only [ht_u]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
            linarith only [hIn.1.2, hEnd, hδPos]
          · rw [hj0] at hIn
            simp only [Set.mem_prod, Set.mem_Icc, Nat.cast_zero, zero_mul, add_zero] at hIn
            linarith only [hIn.2.1, hδPos]
          · have hEnd : y₁ + (j.val : ℝ) * hy_u (σ n) = y₂ := by
              rw [hjEnd]; dsimp only [hy_u]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
            linarith only [hIn.2.2, hEnd, hδPos]
        · intro p hpNotK
          by_cases hEx : ∃ (i : Fin (M (σ n) + 2)) (j : Fin (N (σ n) + 3)),
              p ∈ gridCell t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) i.val j.val
          · rcases hEx with ⟨i, j, hpC⟩
            rw [gridCellConst_apply_mem (hhtuPos _) (hhyuPos _) _ hpC]
            have hC00 := gridCell_corner_dist_le (hhtuPos (σ n)) (hhyuPos (σ n)) (Nat.zero_le 1) (Nat.zero_le 1) hpC
            have hC10 := gridCell_corner_dist_le (hhtuPos (σ n)) (hhyuPos (σ n)) le_rfl (Nat.zero_le 1) hpC
            have hz0 : ψ_g n i.castSucc j = 0 := by
              dsimp only [ψ_g]
              exact image_eq_zero_of_notMem_tsupport
                (hNotSupp p hpNotK _ (by simpa only [Fin.coe_castSucc, add_zero] using hC00.1) (by simpa only [add_zero] using hC00.2))
            have hz1 : ψ_g n i.succ j = 0 := by
              dsimp only [ψ_g]
              exact image_eq_zero_of_notMem_tsupport
                (hNotSupp p hpNotK _ (by simpa only [Fin.val_succ] using hC10.1) (by simpa only [add_zero] using hC10.2))
            unfold discDt; rw [hz1, hz0, sub_self, zero_div]
          · push_neg at hEx; exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _
        · intro p hpNotK
          by_cases hEx : ∃ (i : Fin (M (σ n) + 3)) (j : Fin (N (σ n) + 2)),
              p ∈ gridCell t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) i.val j.val
          · rcases hEx with ⟨i, j, hpC⟩
            rw [gridCellConst_apply_mem (hhtuPos _) (hhyuPos _) _ hpC]
            have hC00 := gridCell_corner_dist_le (hhtuPos (σ n)) (hhyuPos (σ n)) (Nat.zero_le 1) (Nat.zero_le 1) hpC
            have hC01 := gridCell_corner_dist_le (hhtuPos (σ n)) (hhyuPos (σ n)) (Nat.zero_le 1) le_rfl hpC
            have hz0 : ψ_g n i j.castSucc = 0 := by
              dsimp only [ψ_g]
              exact image_eq_zero_of_notMem_tsupport
                (hNotSupp p hpNotK _ (by simpa only [add_zero] using hC00.1) (by simpa only [Fin.coe_castSucc, add_zero] using hC00.2))
            have hz1 : ψ_g n i j.succ = 0 := by
              dsimp only [ψ_g]
              exact image_eq_zero_of_notMem_tsupport
                (hNotSupp p hpNotK _ (by simpa only [add_zero] using hC01.1) (by simpa only [Fin.val_succ] using hC01.2))
            unfold discDy; rw [hz1, hz0, sub_self, zero_div]
          · push_neg at hEx; exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _
        · intro p hpNotK
          by_cases hEx : ∃ (i : Fin (M (σ n) + 2)) (j : Fin (N (σ n) + 3)),
              p ∈ gridCell t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) i.val j.val
          · rcases hEx with ⟨i, j, hpC⟩
            rw [gridCellConst_apply_mem (hhtuPos _) (hhyuPos _) _ hpC]
            have hC00 := gridCell_corner_dist_le (hhtuPos (σ n)) (hhyuPos (σ n)) (Nat.zero_le 1) (Nat.zero_le 1) hpC
            dsimp only [ψ_g]
            exact image_eq_zero_of_notMem_tsupport
              (hNotSupp p hpNotK _ (by simpa only [Fin.coe_castSucc, add_zero] using hC00.1) (by simpa only [add_zero] using hC00.2))
          · push_neg at hEx; exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _
        · intro p hpNotK
          by_cases hEx : ∃ (i : Fin (M (σ n) + 3)) (j : Fin (N (σ n) + 2)),
              p ∈ gridCell t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) i.val j.val
          · rcases hEx with ⟨i, j, hpC⟩
            rw [gridCellConst_apply_mem (hhtuPos _) (hhyuPos _) _ hpC]
            have hC00 := gridCell_corner_dist_le (hhtuPos (σ n)) (hhyuPos (σ n)) (Nat.zero_le 1) (Nat.zero_le 1) hpC
            dsimp only [ψ_g]
            exact image_eq_zero_of_notMem_tsupport
              (hNotSupp p hpNotK _ (by simpa only [add_zero] using hC00.1) (by simpa only [Fin.coe_castSucc, add_zero] using hC00.2))
          · push_neg at hEx; exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _
      refine ⟨?_, ?_, ?_⟩
      · -- (1) Weak `∂_t F = F_t`:
        have hOutL : (∫ p : ℝ × ℝ, F_t p * ψ p) = ∫ p in K, F_t p * ψ p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
            rw [image_eq_zero_of_notMem_tsupport fun h => hp (hSuppK h), mul_zero]).symm
        have hOutR : (∫ p : ℝ × ℝ, F p * ψ_t p) = ∫ p in K, F p * ψ_t p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
            have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hSuppK (tsupport_fderiv_subset ℝ h))
            dsimp only [ψ_t]; simp [h0]).symm
        rw [hOutL, hOutR]
        let ψ_c (n : ℕ) : ℝ × ℝ → ℝ :=
          gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun (i : Fin (M (σ n) + 2)) (j : Fin (N (σ n) + 3)) => ψ_g n i.castSucc j)
        let U_sh (n : ℕ) : ℝ × ℝ → ℝ :=
          gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun (i : Fin (M (σ n) + 2)) (j : Fin (N (σ n) + 3)) => u_disc (σ n) i.succ j)
        have hψcUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |ψ_c n p - ψ p| ≤ ε := by
          intro ε hε
          obtain ⟨h₀, hh₀Pos, hApp⟩ := gridCellConst_C1c_approx ht hy hψ1 hS hSub ε hε
          obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhtZero) (min h₀ δ) (lt_min hh₀Pos hδPos)
          obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hhyZero) (min h₀ δ) (lt_min hh₀Pos hδPos)
          refine ⟨max N₁ N₂, fun n hn p hp => ?_⟩
          have h1 : ht_u (σ n) < min h₀ δ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using hN₁ n ((le_max_left N₁ N₂).trans hn)
          have h2 : hy_u (σ n) < min h₀ δ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using hN₂ n ((le_max_right N₁ N₂).trans hn)
          have hEqC : ψ_c n p = gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (ψ_g n) p := by
            have hNotL (j : Fin (N (σ n) + 3)) : p ∉ gridCell t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (M (σ n) + 2) j.val := fun hpL => by
              simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hpL
              have hEnd : t₁ + ((M (σ n) + 2 : ℕ) : ℝ) * ht_u (σ n) = t₂ := by
                dsimp only [ht_u]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
              linarith only [hpL.1.1, hp.1.2, hEnd, hδPos]
            unfold ψ_c gridCellConst; rw [Fin.sum_univ_castSucc (n := M (σ n) + 2)]
            have hZ : (∑ j : Fin (N (σ n) + 3), Set.indicator (gridCell t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (Fin.last (M (σ n) + 2)).val j.val)
                (fun _ => ψ_g n (Fin.last (M (σ n) + 2)) j) p) = 0 :=
              Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hNotL j) _
            rw [hZ, add_zero]; rfl
          rw [hEqC]; exact (hApp (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _))).2.1 p
        have hUshUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |U_sh n p - F p| ≤ ε := by
          intro ε hε
          obtain ⟨N₁, hN₁⟩ := node_unif_of_gridBilinear_rescaled ht hy
            (A := fun n => M (σ n) + 1) (B := fun n => N (σ n) + 1)
            (A' := fun n => M (σ n) + 1) (B' := fun n => N (σ n) + 1)
            ((tendsto_add_atTop_nat 1).comp (hMtop.comp hσMono.tendsto_atTop))
            ((tendsto_add_atTop_nat 1).comp (hNtop.comp hσMono.tendsto_atTop))
            (fun n => ⟨Nat.le_succ _, Nat.le_succ _⟩) (fun n => ⟨Nat.le_succ _, Nat.le_succ _⟩)
            (hFContR.mono hΩSubR) (fun K' hK' hSub' ε' hε' => by
              obtain ⟨N₀, hN₀⟩ := hFUnifσ ε' hε'
              exact ⟨N₀, fun n hn p hp => hN₀ n hn p (hΩSubR (hSub' hp))⟩)
            (dt := 1) (dy := 0) le_rfl (by decide) hKComp hKSubΩ ε hε
          obtain ⟨N_t, hNt⟩ := (Metric.tendsto_atTop.mp hhtZero) (δ / 2) (half_pos hδPos)
          obtain ⟨N_y, hNy⟩ := (Metric.tendsto_atTop.mp hhyZero) (δ / 2) (half_pos hδPos)
          refine ⟨max N₁ (max N_t N_y), fun n hn p hp => ?_⟩
          have h1 : ht_u (σ n) < δ / 2 := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using hNt n ((le_max_left N_t N_y).trans ((le_max_right N₁ _).trans hn))
          have h2 : hy_u (σ n) < δ / 2 := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using hNy n ((le_max_right N_t N_y).trans ((le_max_right N₁ _).trans hn))
          have hpM : p ∈ Icc (t₁ + 2 * (δ / 2)) (t₂ - 2 * (δ / 2)) ×ˢ Icc (y₁ + 2 * (δ / 2)) (y₂ - 2 * (δ / 2)) := by
            simpa only [mul_div_cancel₀ δ (two_ne_zero (α := ℝ))] using hp
          obtain ⟨i, j, hiLt, hjLt, hpC⟩ := exists_gridCell_of_mem_margin ht hy (half_pos hδPos) hpM h1 h2
          let fi : Fin (M (σ n) + 2) := ⟨i, by omega⟩
          let fj : Fin (N (σ n) + 3) := ⟨j, by omega⟩
          dsimp only [U_sh]
          rw [gridCellConst_apply_mem (hhtuPos _) (hhyuPos _) _ (i₀ := fi) (j₀ := fj) hpC]
          obtain ⟨hi1, hj1, hD⟩ := hN₁ n ((le_max_left N₁ _).trans hn) p hp i j hpC
          exact hD
        have hLimL := tendsto_setIntegral_mul_of_unif hKComp (hFtCont.mono hKSubΩ) hψ.continuous.continuousOn
          (fun n => hIntCellProd (hhtuPos (σ n)) (hhyuPos (σ n)) _ _) (hDtCellUnif K hKComp hKSubΩ) hψcUnif
        have hLimR := (tendsto_setIntegral_mul_of_unif hKComp ((hFContR.mono hΩSubR).mono hKSubΩ) hψtCont.continuousOn
          (fun n => hIntCellProd (hhtuPos (σ n)) (hhyuPos (σ n)) _ _) hUshUnif hDψtUnif).neg
        have hEvEq : ∀ᶠ n in atTop,
            (∫ p in K, gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDt (ht_u (σ n)) (u_disc (σ n))) p * ψ_c n p) =
            -(∫ p in K, U_sh n p * gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDt (ht_u (σ n)) (ψ_g n)) p) := by
          obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhtZero) δ hδPos
          obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hhyZero) δ hδPos
          refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn => ?_⟩
          have h1 : ht_u (σ n) < δ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using hN₁ n ((le_max_left N₁ N₂).trans hn)
          have h2 : hy_u (σ n) < δ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using hN₂ n ((le_max_right N₁ N₂).trans hn)
          obtain ⟨hBdry0, hOutDt, _, hOutψt, _⟩ := hOutZero n h1 h2
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by dsimp only [ψ_c]; rw [hOutψt p hp, mul_zero],
            setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [hOutDt p hp, mul_zero]]
          have hEq1 : (fun p => gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDt (ht_u (σ n)) (u_disc (σ n))) p * ψ_c n p) =
              gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun i j => discDt (ht_u (σ n)) (u_disc (σ n)) i j * ψ_g n i.castSucc j) :=
            funext fun p => gridCellConst_mul (hhtuPos _) (hhyuPos _) _ _ p
          have hEq2 : (fun p => U_sh n p * gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDt (ht_u (σ n)) (ψ_g n)) p) =
              gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun i j => u_disc (σ n) i.succ j * discDt (ht_u (σ n)) (ψ_g n) i j) :=
            funext fun p => gridCellConst_mul (hhtuPos _) (hhyuPos _) _ _ p
          rw [hEq1, hEq2, integral_gridCellConst (hhtuPos _) (hhyuPos _), integral_gridCellConst (hhtuPos _) (hhyuPos _), ← mul_neg]
          congr 1
          rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (M (σ n) + 2)))),
            Finset.sum_comm (s := (Finset.univ : Finset (Fin (M (σ n) + 2)))), ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hSBP := sum_by_parts_1d_forward (fun i => u_disc (σ n) i j) (fun i => ψ_g n i j)
            (hBdry0 0 j (Or.inl rfl)) (hBdry0 (Fin.last _) j (Or.inr (Or.inl rfl)))
          have hL : (∑ i : Fin (M (σ n) + 2), discDt (ht_u (σ n)) (u_disc (σ n)) i j * ψ_g n i.castSucc j) =
              (∑ i : Fin (M (σ n) + 2), (u_disc (σ n) i.succ j - u_disc (σ n) i.castSucc j) * ψ_g n i.castSucc j) / ht_u (σ n) := by
            rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by unfold discDt; ring
          have hR : (∑ i : Fin (M (σ n) + 2), u_disc (σ n) i.succ j * discDt (ht_u (σ n)) (ψ_g n) i j) =
              (∑ i : Fin (M (σ n) + 2), u_disc (σ n) i.succ j * (ψ_g n i.succ j - ψ_g n i.castSucc j)) / ht_u (σ n) := by
            rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by unfold discDt; ring
          rw [hL, hR, hSBP, neg_div]
        exact tendsto_nhds_unique hLimL (hLimR.congr' (hEvEq.mono fun _ h => h.symm))
      · -- (2) Weak `∂_y F = F_y`:
        have hOutL : (∫ p : ℝ × ℝ, F_y p * ψ p) = ∫ p in K, F_y p * ψ p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
            rw [image_eq_zero_of_notMem_tsupport fun h => hp (hSuppK h), mul_zero]).symm
        have hOutR : (∫ p : ℝ × ℝ, F p * ψ_y p) = ∫ p in K, F p * ψ_y p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
            have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hSuppK (tsupport_fderiv_subset ℝ h))
            dsimp only [ψ_y]; simp [h0]).symm
        rw [hOutL, hOutR]
        let ψ_c (n : ℕ) : ℝ × ℝ → ℝ :=
          gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun (i : Fin (M (σ n) + 3)) (j : Fin (N (σ n) + 2)) => ψ_g n i j.castSucc)
        let U_sh (n : ℕ) : ℝ × ℝ → ℝ :=
          gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun (i : Fin (M (σ n) + 3)) (j : Fin (N (σ n) + 2)) => u_disc (σ n) i j.succ)
        have hψcUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |ψ_c n p - ψ p| ≤ ε := by
          intro ε hε
          obtain ⟨h₀, hh₀Pos, hApp⟩ := gridCellConst_C1c_approx ht hy hψ1 hS hSub ε hε
          obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhtZero) (min h₀ δ) (lt_min hh₀Pos hδPos)
          obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hhyZero) (min h₀ δ) (lt_min hh₀Pos hδPos)
          refine ⟨max N₁ N₂, fun n hn p hp => ?_⟩
          have h1 : ht_u (σ n) < min h₀ δ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using hN₁ n ((le_max_left N₁ N₂).trans hn)
          have h2 : hy_u (σ n) < min h₀ δ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using hN₂ n ((le_max_right N₁ N₂).trans hn)
          have hEqC : ψ_c n p = gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (ψ_g n) p := by
            have hNotL (i : Fin (M (σ n) + 3)) : p ∉ gridCell t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) i.val (N (σ n) + 2) := fun hpL => by
              simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hpL
              have hEnd : y₁ + ((N (σ n) + 2 : ℕ) : ℝ) * hy_u (σ n) = y₂ := by
                dsimp only [hy_u]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
              linarith only [hpL.2.1, hp.2.2, hEnd, hδPos]
            unfold ψ_c gridCellConst
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Fin.sum_univ_castSucc (n := N (σ n) + 2), Fin.val_last, Set.indicator_of_notMem (hNotL i), add_zero]
            rfl
          rw [hEqC]; exact (hApp (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _))).2.1 p
        have hUshUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |U_sh n p - F p| ≤ ε := by
          intro ε hε
          obtain ⟨N₁, hN₁⟩ := node_unif_of_gridBilinear_rescaled ht hy
            (A := fun n => M (σ n) + 1) (B := fun n => N (σ n) + 1)
            (A' := fun n => M (σ n) + 1) (B' := fun n => N (σ n) + 1)
            ((tendsto_add_atTop_nat 1).comp (hMtop.comp hσMono.tendsto_atTop))
            ((tendsto_add_atTop_nat 1).comp (hNtop.comp hσMono.tendsto_atTop))
            (fun n => ⟨Nat.le_succ _, Nat.le_succ _⟩) (fun n => ⟨Nat.le_succ _, Nat.le_succ _⟩)
            (hFContR.mono hΩSubR) (fun K' hK' hSub' ε' hε' => by
              obtain ⟨N₀, hN₀⟩ := hFUnifσ ε' hε'
              exact ⟨N₀, fun n hn p hp => hN₀ n hn p (hΩSubR (hSub' hp))⟩)
            (dt := 0) (dy := 1) (by decide) le_rfl hKComp hKSubΩ ε hε
          obtain ⟨N_t, hNt⟩ := (Metric.tendsto_atTop.mp hhtZero) (δ / 2) (half_pos hδPos)
          obtain ⟨N_y, hNy⟩ := (Metric.tendsto_atTop.mp hhyZero) (δ / 2) (half_pos hδPos)
          refine ⟨max N₁ (max N_t N_y), fun n hn p hp => ?_⟩
          have h1 : ht_u (σ n) < δ / 2 := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using hNt n ((le_max_left N_t N_y).trans ((le_max_right N₁ _).trans hn))
          have h2 : hy_u (σ n) < δ / 2 := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using hNy n ((le_max_right N_t N_y).trans ((le_max_right N₁ _).trans hn))
          have hpM : p ∈ Icc (t₁ + 2 * (δ / 2)) (t₂ - 2 * (δ / 2)) ×ˢ Icc (y₁ + 2 * (δ / 2)) (y₂ - 2 * (δ / 2)) := by
            simpa only [mul_div_cancel₀ δ (two_ne_zero (α := ℝ))] using hp
          obtain ⟨i, j, hiLt, hjLt, hpC⟩ := exists_gridCell_of_mem_margin ht hy (half_pos hδPos) hpM h1 h2
          let fi : Fin (M (σ n) + 3) := ⟨i, by omega⟩
          let fj : Fin (N (σ n) + 2) := ⟨j, by omega⟩
          dsimp only [U_sh]
          rw [gridCellConst_apply_mem (hhtuPos _) (hhyuPos _) _ (i₀ := fi) (j₀ := fj) hpC]
          obtain ⟨hi1, hj1, hD⟩ := hN₁ n ((le_max_left N₁ _).trans hn) p hp i j hpC
          exact hD
        have hLimL := tendsto_setIntegral_mul_of_unif hKComp (hFyCont.mono hKSubΩ) hψ.continuous.continuousOn
          (fun n => hIntCellProd (hhtuPos (σ n)) (hhyuPos (σ n)) _ _) (hDyCellUnif K hKComp hKSubΩ) hψcUnif
        have hLimR := (tendsto_setIntegral_mul_of_unif hKComp ((hFContR.mono hΩSubR).mono hKSubΩ) hψyCont.continuousOn
          (fun n => hIntCellProd (hhtuPos (σ n)) (hhyuPos (σ n)) _ _) hUshUnif hDψyUnif).neg
        have hEvEq : ∀ᶠ n in atTop,
            (∫ p in K, gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDy (hy_u (σ n)) (u_disc (σ n))) p * ψ_c n p) =
            -(∫ p in K, U_sh n p * gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDy (hy_u (σ n)) (ψ_g n)) p) := by
          obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhtZero) δ hδPos
          obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hhyZero) δ hδPos
          refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn => ?_⟩
          have h1 : ht_u (σ n) < δ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using hN₁ n ((le_max_left N₁ N₂).trans hn)
          have h2 : hy_u (σ n) < δ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using hN₂ n ((le_max_right N₁ N₂).trans hn)
          obtain ⟨hBdry0, _, hOutDy, _, hOutψy⟩ := hOutZero n h1 h2
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by dsimp only [ψ_c]; rw [hOutψy p hp, mul_zero],
            setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [hOutDy p hp, mul_zero]]
          have hEq1 : (fun p => gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDy (hy_u (σ n)) (u_disc (σ n))) p * ψ_c n p) =
              gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun i j => discDy (hy_u (σ n)) (u_disc (σ n)) i j * ψ_g n i j.castSucc) :=
            funext fun p => gridCellConst_mul (hhtuPos _) (hhyuPos _) _ _ p
          have hEq2 : (fun p => U_sh n p * gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDy (hy_u (σ n)) (ψ_g n)) p) =
              gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun i j => u_disc (σ n) i j.succ * discDy (hy_u (σ n)) (ψ_g n) i j) :=
            funext fun p => gridCellConst_mul (hhtuPos _) (hhyuPos _) _ _ p
          rw [hEq1, hEq2, integral_gridCellConst (hhtuPos _) (hhyuPos _), integral_gridCellConst (hhtuPos _) (hhyuPos _),
            ← mul_neg, ← Finset.sum_neg_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          have hSBP := sum_by_parts_1d_forward (fun j => u_disc (σ n) i j) (fun j => ψ_g n i j)
            (hBdry0 i 0 (Or.inr (Or.inr (Or.inl rfl)))) (hBdry0 i (Fin.last _) (Or.inr (Or.inr (Or.inr rfl))))
          have hL : (∑ j : Fin (N (σ n) + 2), discDy (hy_u (σ n)) (u_disc (σ n)) i j * ψ_g n i j.castSucc) =
              (∑ j : Fin (N (σ n) + 2), (u_disc (σ n) i j.succ - u_disc (σ n) i j.castSucc) * ψ_g n i j.castSucc) / hy_u (σ n) := by
            rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by unfold discDy; ring
          have hR : (∑ j : Fin (N (σ n) + 2), u_disc (σ n) i j.succ * discDy (hy_u (σ n)) (ψ_g n) i j) =
              (∑ j : Fin (N (σ n) + 2), u_disc (σ n) i j.succ * (ψ_g n i j.succ - ψ_g n i j.castSucc)) / hy_u (σ n) := by
            rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by unfold discDy; ring
          rw [hL, hR, hSBP, neg_div]
        exact tendsto_nhds_unique hLimL (hLimR.congr' (hEvEq.mono fun _ h => h.symm))
      · -- (3) Weak nonlinear Euler–Lagrange equation:
        have hFluxCont : ContinuousOn (fun p => inverseHeightFlux (F_y p)) Ω := by
          have hPow : ContinuousOn (fun p => F_y p ^ (-3 : ℤ)) Ω :=
            hFyCont.zpow₀ _ fun p hp => Or.inl (by linarith only [(hFyBounds p hp).1, hclo])
          exact continuousOn_const.mul hPow
        have hIntSplit : (∫ p : ℝ × ℝ, (F_t p * ψ_t p + inverseHeightFlux (F_y p) * ψ_y p)) =
            (∫ p in K, F_t p * ψ_t p) + (∫ p in K, inverseHeightFlux (F_y p) * ψ_y p) := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
            have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hSuppK (tsupport_fderiv_subset ℝ h))
            dsimp only [ψ_t, ψ_y]; simp [h0]]
          exact integral_add ((hFtCont.mono hKSubΩ).mul hψtCont.continuousOn |>.integrableOn_compact hKComp)
            ((hFluxCont.mono hKSubΩ).mul hψyCont.continuousOn |>.integrableOn_compact hKComp)
        rw [hIntSplit]
        have hFluxCellUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K,
            |gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n))
              (fun i j => inverseHeightFlux (discDy (hy_u (σ n)) (u_disc (σ n)) i j)) p -
              inverseHeightFlux (F_y p)| ≤ ε := by
          intro ε hε
          let L_fl : ℝ := Real.pi ^ 2 / c_lo ^ 4
          have hLflPos : 0 < L_fl := by dsimp only [L_fl]; positivity
          obtain ⟨N₁, hN₁⟩ := hDyCellUnif K hKComp hKSubΩ (ε / L_fl) (div_pos hε hLflPos)
          obtain ⟨N_t, hNt⟩ := (Metric.tendsto_atTop.mp hhtZero) (δ / 2) (half_pos hδPos)
          obtain ⟨N_y, hNy⟩ := (Metric.tendsto_atTop.mp hhyZero) (δ / 2) (half_pos hδPos)
          refine ⟨max N₁ (max N_t N_y), fun n hn p hp => ?_⟩
          have h1 : ht_u (σ n) < δ / 2 := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using hNt n ((le_max_left N_t N_y).trans ((le_max_right N₁ _).trans hn))
          have h2 : hy_u (σ n) < δ / 2 := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using hNy n ((le_max_right N_t N_y).trans ((le_max_right N₁ _).trans hn))
          have hpM : p ∈ Icc (t₁ + 2 * (δ / 2)) (t₂ - 2 * (δ / 2)) ×ˢ Icc (y₁ + 2 * (δ / 2)) (y₂ - 2 * (δ / 2)) := by
            simpa only [mul_div_cancel₀ δ (two_ne_zero (α := ℝ))] using hp
          obtain ⟨i, j, hiLt, hjLt, hpC⟩ := exists_gridCell_of_mem_margin ht hy (half_pos hδPos) hpM h1 h2
          let fi : Fin (M (σ n) + 3) := ⟨i, by omega⟩
          let fj : Fin (N (σ n) + 2) := ⟨j, by omega⟩
          rw [gridCellConst_apply_mem (hhtuPos _) (hhyuPos _) _ (i₀ := fi) (j₀ := fj) hpC]
          have hDyE := hN₁ n ((le_max_left N₁ _).trans hn) p hp
          rw [gridCellConst_apply_mem (hhtuPos _) (hhyuPos _) _ (i₀ := fi) (j₀ := fj) hpC] at hDyE
          have hLip := abs_inverseHeightFlux_sub_le hclo (huDyLo (σ n) fi fj) (huDyHi (σ n) fi fj)
            (hFyBounds p (hKSubΩ hp)).1 (hFyBounds p (hKSubΩ hp)).2
          exact hLip.trans ((mul_le_mul_of_nonneg_left hDyE hLflPos.le).trans_eq (mul_div_cancel₀ ε hLflPos.ne'))
        have hLim1 := tendsto_setIntegral_mul_of_unif hKComp (hFtCont.mono hKSubΩ) hψtCont.continuousOn
          (fun n => hIntCellProd (hhtuPos (σ n)) (hhyuPos (σ n)) _ _) (hDtCellUnif K hKComp hKSubΩ) hDψtUnif
        have hLim2 := tendsto_setIntegral_mul_of_unif hKComp (hFluxCont.mono hKSubΩ) hψyCont.continuousOn
          (fun n => hIntCellProd (hhtuPos (σ n)) (hhyuPos (σ n)) _ _) hFluxCellUnif hDψyUnif
        have hEv0 : ∀ᶠ n in atTop,
            (∫ p in K, gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDt (ht_u (σ n)) (u_disc (σ n))) p *
              gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDt (ht_u (σ n)) (ψ_g n)) p) +
            (∫ p in K, gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun i j => inverseHeightFlux (discDy (hy_u (σ n)) (u_disc (σ n)) i j)) p *
              gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDy (hy_u (σ n)) (ψ_g n)) p) = 0 := by
          obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhtZero) δ hδPos
          obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hhyZero) δ hδPos
          refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn => ?_⟩
          have h1 : ht_u (σ n) < δ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhtuPos _)] using hN₁ n ((le_max_left N₁ N₂).trans hn)
          have h2 : hy_u (σ n) < δ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhyuPos _)] using hN₂ n ((le_max_right N₁ N₂).trans hn)
          obtain ⟨hBdry0, hOutDt, hOutDy, _, _⟩ := hOutZero n h1 h2
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [hOutDt p hp, mul_zero],
            setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [hOutDy p hp, mul_zero]]
          have hEq1 : (fun p => gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDt (ht_u (σ n)) (u_disc (σ n))) p *
                gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDt (ht_u (σ n)) (ψ_g n)) p) =
              gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun i j => discDt (ht_u (σ n)) (u_disc (σ n)) i j * discDt (ht_u (σ n)) (ψ_g n) i j) :=
            funext fun p => gridCellConst_mul (hhtuPos _) (hhyuPos _) _ _ p
          have hEq2 : (fun p => gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun i j => inverseHeightFlux (discDy (hy_u (σ n)) (u_disc (σ n)) i j)) p *
                gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (discDy (hy_u (σ n)) (ψ_g n)) p) =
              gridCellConst t₁ (ht_u (σ n)) y₁ (hy_u (σ n)) (fun i j => inverseHeightFlux (discDy (hy_u (σ n)) (u_disc (σ n)) i j) * discDy (hy_u (σ n)) (ψ_g n) i j) :=
            funext fun p => gridCellConst_mul (hhtuPos _) (hhyuPos _) _ _ p
          rw [hEq1, hEq2, integral_gridCellConst (hhtuPos _) (hhyuPos _), integral_gridCellConst (hhtuPos _) (hhyuPos _), ← mul_add]
          have hSBP := discEL_sum_by_parts (ht := ht_u (σ n)) (hy := hy_u (σ n)) (u_disc (σ n)) (ψ_g n) hBdry0
          have hLHS0 : (∑ i : Fin (M (σ n) + 1), ∑ j : Fin (N (σ n) + 1),
              discEL (ht_u (σ n)) (hy_u (σ n)) (u_disc (σ n)) i j * ψ_g n i.succ.castSucc j.succ.castSucc) = 0 :=
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [huEL (σ n) i j, zero_mul]
          rw [hLHS0] at hSBP
          have hSum0 : (∑ i : Fin (M (σ n) + 2), ∑ j : Fin (N (σ n) + 3),
                discDt (ht_u (σ n)) (u_disc (σ n)) i j * discDt (ht_u (σ n)) (ψ_g n) i j) +
              (∑ i : Fin (M (σ n) + 3), ∑ j : Fin (N (σ n) + 2),
                inverseHeightFlux (discDy (hy_u (σ n)) (u_disc (σ n)) i j) * discDy (hy_u (σ n)) (ψ_g n) i j) = 0 := by
            linarith only [hSBP]
          rw [hSum0, mul_zero]
        exact tendsto_nhds_unique (hLim1.add hLim2) (tendsto_const_nhds.congr' (hEv0.mono fun _ h => h.symm))
    exact ⟨fun ψ h1 h2 h3 => (hSetup ψ h1 h2 h3).1,
      fun ψ h1 h2 h3 => (hSetup ψ h1 h2 h3).2.1,
      fun ψ h1 h2 h3 => (hSetup ψ h1 h2 h3).2.2⟩
  -- Step 7: Upgrade `F` to `C¹(Ω)` via `contDiffOn_one_of_weak_continuous_partials`, and `F_t, F_y` to `C¹(Ω)` via Schauder!
  obtain ⟨_, hFDerivAll⟩ := contDiffOn_one_of_weak_continuous_partials hΩOpen (hFContR.mono hΩSubR) hFtCont hFyCont
    hWeakPartials.1 hWeakPartials.2.1
  -- Helper: any `IsWeakDivElliptic Ω a w g₁ g₂` with continuous `w` is `ContDiffOn ℝ 1 w Ω` by Schauder on every interior ball!
  have hSchauderUpgrade {w g₁ g₂ : ℝ × ℝ → ℝ} (hwCont : ContinuousOn w Ω)
      (hPDE : IsWeakDivElliptic Ω a w g₁ g₂) : ContDiffOn ℝ 1 w Ω := by
    intro p₀ hp₀
    obtain ⟨δ, hδPos, _, _, hSubδ⟩ := exists_margin_of_compact_subset_Ioo ht hy isCompact_singleton (Set.singleton_subset_iff.mpr hp₀)
    have hp₀δ : p₀ ∈ Icc (t₁ + 2 * δ) (t₂ - 2 * δ) ×ˢ Icc (y₁ + 2 * δ) (y₂ - 2 * δ) := hSubδ rfl
    let r : ℝ := δ / 4
    have hrPos : 0 < r := by positivity
    let B_loc : Set (ℝ × ℝ) := Metric.ball p₀ (2 * r)
    let U_loc : Set (ℝ × ℝ) := Metric.ball p₀ r
    have hClosInBox : Metric.closedBall p₀ (2 * r) ⊆ Icc (t₁ + δ) (t₂ - δ) ×ˢ Icc (y₁ + δ) (y₂ - δ) := fun q hq => by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hq
      dsimp only [r] at hq
      exact ⟨⟨by linarith only [hp₀δ.1.1, hq.1.1, hδPos], by linarith only [hp₀δ.1.2, hq.1.2, hδPos]⟩,
        ⟨by linarith only [hp₀δ.2.1, hq.2.1, hδPos], by linarith only [hp₀δ.2.2, hq.2.2, hδPos]⟩⟩
    have hBoxSubΩ : Icc (t₁ + δ) (t₂ - δ) ×ˢ Icc (y₁ + δ) (y₂ - δ) ⊆ Ω := fun q hq =>
      ⟨⟨by linarith only [hq.1.1, hδPos], by linarith only [hq.1.2, hδPos]⟩,
       ⟨by linarith only [hq.2.1, hδPos], by linarith only [hq.2.2, hδPos]⟩⟩
    have hClosSubΩ : Metric.closedBall p₀ (2 * r) ⊆ Ω := hClosInBox.trans hBoxSubΩ
    have hBlocSubΩ : B_loc ⊆ Ω := Metric.ball_subset_closedBall.trans hClosSubΩ
    -- Convert `hFyOsc` on `Icc (t₁ + 2*(δ/2)) ...` to Hölder continuity of `F_y` and hence `a` on `B_loc`!
    let K_c : ℝ := (1600000 * max 1 Lam_g * (2 * κ) ^ 2) / min 1 lam_g
    let θ : ℝ := K_c / (1 + K_c)
    let E_osc : ℝ := (400 * max 1 Lam_g * (2 * κ) / min 1 lam_g) * c_hi ^ 2
    have hKcPos : 0 < K_c := by
      have h1 : 0 < min 1 lam_g := lt_min zero_lt_one hlamgPos
      have h2 : 0 < max 1 Lam_g := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam_g)
      dsimp only [K_c]; positivity
    have hθPos : 0 < θ := div_pos hKcPos (by linarith only [hKcPos])
    have hθLt1 : θ < 1 := (div_lt_one (by linarith only [hKcPos])).mpr (by linarith)
    have hqPos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθPos
    have hqLt1 : Real.sqrt θ < 1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hθPos.le hθLt1
    let r₀_osc : ℝ := (δ / 2) / (36 * (2 * κ) * 9)
    have hr₀Pos : 0 < r₀_osc := by dsimp only [r₀_osc]; positivity
    let M_osc : ℝ := (63 / (1 - Real.sqrt θ)) * Real.sqrt ((2 * κ) * E_osc)
    have hMoscNN : 0 ≤ M_osc := mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr hqLt1).le) (Real.sqrt_nonneg _)
    have hFyHold := holder_of_geometric_osc (K := B_loc) (f := F_y) hr₀Pos hMoscNN hchiPos.le hqPos hqLt1
      (fun p hp => by rw [abs_of_neg (by linarith only [(hFyBounds p (hBlocSubΩ hp)).1, hclo])]; exact (hFyBounds p (hBlocSubΩ hp)).2)
      (fun s p hp q hq hDist => by
        have hp' : p ∈ Icc (t₁ + 2 * (δ / 2)) (t₂ - 2 * (δ / 2)) ×ˢ Icc (y₁ + 2 * (δ / 2)) (y₂ - 2 * (δ / 2)) := by
          simpa only [mul_div_cancel₀ δ (two_ne_zero (α := ℝ))] using hClosInBox (Metric.ball_subset_closedBall hp)
        have hq' : q ∈ Icc (t₁ + 2 * (δ / 2)) (t₂ - 2 * (δ / 2)) ×ˢ Icc (y₁ + 2 * (δ / 2)) (y₂ - 2 * (δ / 2)) := by
          simpa only [mul_div_cancel₀ δ (two_ne_zero (α := ℝ))] using hClosInBox (Metric.ball_subset_closedBall hq)
        have hD' : dist p q ≤ (δ / 2) / (36 * (2 * κ) * (3 : ℝ) ^ (s + 2)) := by
          refine hDist.trans_eq ?_; dsimp only [r₀_osc]; rw [pow_add]; ring
        exact hFyOsc (half_pos hδPos) hp' hq' hD')
    let α := min 1 (-Real.log (Real.sqrt θ) / Real.log 3)
    let H_y := max (3 * M_osc / r₀_osc ^ α) (2 * c_hi / r₀_osc ^ α)
    have hαPos : 0 < α := hFyHold.1
    have hαLt2 : α < 2 := lt_of_le_of_lt hFyHold.2.1 (by norm_num)
    have hHyNN : 0 ≤ H_y := hFyHold.2.2.1
    let L_a : ℝ := 4 * Real.pi ^ 2 * c_hi ^ 3 / c_lo ^ 8
    have hLaNN : 0 ≤ L_a := by dsimp only [L_a]; positivity
    have haHold : ∀ p ∈ B_loc, ∀ q ∈ B_loc, |a p - a q| ≤ (L_a * H_y) * dist p q ^ α := fun p hp q hq => by
      have h1 : |a p - a q| ≤ L_a * |F_y p - F_y q| :=
        abs_piSq_div_pow4_sub_le hclo (hFyBounds p (hBlocSubΩ hp)).1 (hFyBounds p (hBlocSubΩ hp)).2
          (hFyBounds q (hBlocSubΩ hq)).1 (hFyBounds q (hBlocSubΩ hq)).2
      have h2 : |F_y p - F_y q| ≤ H_y * dist p q ^ α := hFyHold.2.2.2 p hp q hq
      exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hLaNN)
    -- Total Dirichlet energy on `closedBall p₀ (2 * r)`:
    let E_loc : ℝ := ∫ q in Metric.closedBall p₀ (2 * r), ((g₁ q) ^ 2 + (g₂ q) ^ 2)
    have hElocNN : 0 ≤ E_loc := setIntegral_nonneg measurableSet_closedBall fun _ _ => by positivity
    have hg1Lp := hPDE.gt_memLp (Metric.closedBall p₀ (2 * r)) (isCompact_closedBall p₀ (2 * r)) hClosSubΩ
    have hg2Lp := hPDE.gy_memLp (Metric.closedBall p₀ (2 * r)) (isCompact_closedBall p₀ (2 * r)) hClosSubΩ
    have hEnergy : ∀ p ∈ U_loc, (∫ q in Metric.ball p (r / 2), ((g₁ q) ^ 2 + (g₂ q) ^ 2)) ≤ E_loc := fun p hp => by
      refine setIntegral_mono_set (hg1Lp.integrable_sq.add hg2Lp.integrable_sq)
        (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun q hq => ?_)
      change q ∈ Metric.closedBall p₀ (2 * r)
      change q ∈ Metric.ball p (r / 2) at hq
      rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hp hq
      exact le_of_lt (calc dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle _ _ _
        _ < r / 2 + r := add_lt_add hq hp
        _ ≤ 2 * r := by linarith only [hrPos])
    have hPadSub : ∀ p ∈ U_loc, Metric.closedBall p (r / 2) ⊆ B_loc := fun p hp q hq => by
      rw [Metric.mem_ball]; rw [Metric.mem_ball] at hp; rw [Metric.mem_closedBall] at hq
      calc dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle _ _ _
        _ < r / 2 + r := add_lt_add_of_le_of_lt hq hp
        _ < 2 * r := by linarith only [hrPos]
    have haGe : ∀ p ∈ B_loc, Real.pi ^ 2 / c_hi ^ 4 ≤ a p := fun p hp => by
      dsimp only [a]
      have hPos4 : 0 < (F_y p) ^ 4 := by
        rw [show (F_y p) ^ 4 = (-F_y p) ^ 4 by ring]
        exact pow_pos (hclo.trans_le (hFyBounds p (hBlocSubΩ hp)).1) 4
      have hPow : (F_y p) ^ 4 ≤ c_hi ^ 4 := by
        rw [show (F_y p) ^ 4 = (-F_y p) ^ 4 by ring]
        exact pow_le_pow_left₀ (hclo.trans_le (hFyBounds p (hBlocSubΩ hp)).1).le (hFyBounds p (hBlocSubΩ hp)).2 4
      exact div_le_div_of_nonneg_left (by positivity) hPos4 hPow
    have haLe : ∀ p ∈ B_loc, a p ≤ Real.pi ^ 2 / c_lo ^ 4 := fun p hp => by
      dsimp only [a]
      have hPow : c_lo ^ 4 ≤ (F_y p) ^ 4 := by
        rw [show (F_y p) ^ 4 = (-F_y p) ^ 4 by ring]
        exact pow_le_pow_left₀ hclo.le (hFyBounds p (hBlocSubΩ hp)).1 4
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hPow
    have hSch := schauder_interior_holder_of_weakDivElliptic
      (Ω := B_loc) (U := U_loc) Metric.isOpen_ball
      (lam := Real.pi ^ 2 / c_hi ^ 4) (Lam := Real.pi ^ 2 / c_lo ^ 4)
      (α := α) (H_a := L_a * H_y) (H_f := 0) (R_pad := r / 2) (E_tot := E_loc)
      (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hclo.le hchi 4))
      hαPos hαLt2 (mul_nonneg hLaNN hHyNN) le_rfl (half_pos hrPos) hElocNN hPadSub
      haGe haLe haHold
      (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
      (hwCont.mono hBlocSubΩ) (hPDE.mono hBlocSubΩ).toRHS hEnergy
    exact (hSch.2.1.contDiffAt (Metric.ball_mem_nhds p₀ hrPos)).contDiffWithinAt
  have hFtCD1 : ContDiffOn ℝ 1 F_t Ω := hSchauderUpgrade hFtCont hFtPDE
  have hFyCD1 : ContDiffOn ℝ 1 F_y Ω := hSchauderUpgrade hFyCont hFyPDE
  -- Step 8: Classical `C²` upgrade + pointwise `SatisfiesInverseHeightEquation`!
  obtain ⟨hFCD2, hPartY, hPDEAll⟩ := satisfiesInverseHeightEquation_of_weakEL_contDiff hΩOpen
    (fun p hp => (hFDerivAll p hp).1) hFtCD1 hFyCD1
    (fun p hp => by linarith only [(hFyBounds p hp).1, hclo]) hWeakPartials.2.2
  refine ⟨σ, F, hσMono, hFContR, hFBdry, hFCD2, hPDEAll, fun p hp => ?_, hFUnifσ⟩
  rw [hPartY p hp, (hFDerivAll p hp).2.1]
  exact ⟨(hFyBounds p hp).1, (hFyBounds p hp).2, hFtBdd p hp⟩

end

end AggarwalHuang
