import AggarwalHuang.EllipticInverseHeightLimit
import AggarwalHuang.EllipticContinuumRegularity
import AggarwalHuang.InverseHeightAdmissibility

/-!
# Inverse-Height PDE Regularity Engine: Existence, Uniqueness, Interior `C²` Difference Estimates & `C^k` Bootstrap

This module assembles the shared Pillar 1 elliptic PDE engine for the inverse-height equation
`SatisfiesInverseHeightEquation F p` (`F_tt + π² F_y⁻⁴ F_yy = 0`) on rectangles and interior balls:

1. **Part 1 — Existence & Uniqueness on Rectangles from Barriers**:
   - `disc_grad_bounds_of_boundary_barriers`: discrete gradient maximum principle propagating boundary
     bounds on `discDt u` and `discDy u` across the entire grid.
   - `existsUnique_inverseHeight_dirichlet_of_discrete_barriers`: proportional-mesh (`κ = 2`)
     discrete variational existence + continuum limit + maximum-principle uniqueness.
   - `discEL_of_contDiff2_strict_subsolution`, `discEL_of_contDiff2_strict_supersolution`, and
     `existsUnique_inverseHeight_dirichlet_of_C2_barriers`: automatic conversion of strict `C²`
     classical barriers on a neighborhood of `[t₁, t₂] × [y₁, y₂]` into discrete barriers for all
     sufficiently fine grids.
2. **Part 2 — Weak Divergence-Form Equations from `C²`, Interior `C^{2, α}`, and `C²` Difference Bound**:
   - `inverseHeight_weakEL_of_C2`, `inverseHeight_weakDivElliptic_Fy_of_C2`,
     `inverseHeight_weakDivElliptic_Ft_of_C2`, `inverseHeight_weakDivElliptic_sub_of_C2`: weak
     divergence-form PDEs requiring ONLY `ContDiffOn ℝ 2` (via Schwarz symmetry).
   - `inverseHeight_unitBall_Fy_C1_holder_bound`: uniform `C^{1, α₀/2}` bound on `F_y` on
     `Metric.ball 0 (13/16)` depending ONLY on `(c_lo, c_hi)` (Caccioppoli → Widman → Schauder).
   - `inverseHeight_difference_secondDeriv_bound`: for any two `C²` solutions `F, G` with
     `-F_y, -G_y ∈ [c_lo, c_hi]` on `closedBall p₀ r`,
     `|inverseHeightSecondT (F - G) p| ≤ C(c_lo, c_hi) * r⁻² * D` on `ball p₀ (r / 2)`.
-/

namespace AggarwalHuang

open Set MeasureTheory Filter Finset
open scoped BigOperators Topology Real ENNReal InnerProductSpace

noncomputable section

/-! ### Part 1: Discrete Gradient Propagation and Dirichlet Existence/Uniqueness on Rectangles -/

/-- Discrete gradient maximum principle: if `u : GridFn (M + 1) (N + 1)` solves `discEL ht hy u = 0`
with `discDy hy u < 0` everywhere, then boundary bounds on `discDy hy u` and `discDt ht u` propagate
to the entire grid. -/
theorem disc_grad_bounds_of_boundary_barriers {M N : ℕ} {ht hy c_lo c_hi M_t : ℝ}
    (hht : 0 < ht) (hhy : 0 < hy)
    {u : GridFn (M + 1) (N + 1)}
    (huDec : ∀ i j, discDy hy u i j < 0)
    (huEL : ∀ i j, discEL ht hy u i j = 0)
    (hDyBdry : ∀ (i : Fin (M + 3)) (j : Fin (N + 2)), isGridBoundary i j →
      c_lo ≤ -discDy hy u i j ∧ -discDy hy u i j ≤ c_hi)
    (hDtBdry : ∀ (i : Fin (M + 2)) (j : Fin (N + 3)), isGridBoundary i j →
      |discDt ht u i j| ≤ M_t) :
    (∀ i j, c_lo ≤ -discDy hy u i j ∧ -discDy hy u i j ≤ c_hi) ∧
    (∀ i j, |discDt ht u i j| ≤ M_t) := by
  have hSecPos {p q : ℝ} (hp : p < 0) (hq : q < 0) : 0 < inverseHeightSecant p q := by
    have hMinPos : 0 < min (-p) (-q) := lt_min (neg_pos.mpr hp) (neg_pos.mpr hq)
    have hMaxPos : 0 < max (-p) (-q) := lt_of_lt_of_le hMinPos (le_trans (min_le_left _ _) (le_max_left _ _))
    have hB := inverseHeightSecant_bounds hMinPos (min_le_left _ _) (le_max_left _ _)
      (min_le_right _ _) (le_max_right _ _)
    exact lt_of_lt_of_le (div_pos (by positivity) (pow_pos hMaxPos 4)) hB.1
  -- Vertical difference `v_y : GridFn (M + 1) N`:
  have hVyEq := discDy_solves_linElliptic_eq (M := M + 1) (N := N) huDec huEL
  have hVyHi : ∀ i j, discDy hy u i j ≤ -c_lo :=
    discLinElliptic_le_of_boundary (M := M + 1) (N := N) hht hhy
      (fun i j => hSecPos (huDec i j.succ) (huDec i j.castSucc))
      (fun i j hB => by linarith only [(hDyBdry i j hB).1])
      (fun i j => (hVyEq i j).ge)
  have hVyLo : ∀ i j, -c_hi ≤ discDy hy u i j :=
    discLinElliptic_ge_of_boundary (M := M + 1) (N := N) hht hhy
      (fun i j => hSecPos (huDec i j.succ) (huDec i j.castSucc))
      (fun i j hB => by linarith only [(hDyBdry i j hB).2])
      (fun i j => (hVyEq i j).le)
  -- Horizontal difference `v_t : GridFn M (N + 1)`:
  have hVtEq := discDt_solves_linElliptic_eq (M := M) (N := N + 1) huDec huEL
  have hVtHi : ∀ i j, discDt ht u i j ≤ M_t :=
    discLinElliptic_le_of_boundary (M := M) (N := N + 1) hht hhy
      (fun i j => hSecPos (huDec i.succ j) (huDec i.castSucc j))
      (fun i j hB => (abs_le.mp (hDtBdry i j hB)).2)
      (fun i j => (hVtEq i j).ge)
  have hVtLo : ∀ i j, -M_t ≤ discDt ht u i j :=
    discLinElliptic_ge_of_boundary (M := M) (N := N + 1) hht hhy
      (fun i j => hSecPos (huDec i.succ j) (huDec i.castSucc j))
      (fun i j hB => (abs_le.mp (hDtBdry i j hB)).1)
      (fun i j => (hVtEq i j).le)
  exact ⟨fun i j => ⟨by linarith only [hVyHi i j], by linarith only [hVyLo i j]⟩,
    fun i j => abs_le.mpr ⟨hVtLo i j, hVtHi i j⟩⟩

/-- Existence and uniqueness of a classical `C²` inverse-height PDE solution on `[t₁, t₂] × [y₁, y₂]`
from discrete admissible extensions and boundary-edge gradient bounds on sufficiently fine meshes
with bounded aspect ratio (`≤ 2`). -/
theorem existsUnique_inverseHeight_dirichlet_of_discrete_barriers
    {t₁ t₂ y₁ y₂ c_lo c_hi M_t : ℝ}
    (ht : t₁ < t₂) (hy : y₁ < y₂) (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) (hMt : 0 ≤ M_t)
    {φ : ℝ × ℝ → ℝ} (hφCont : ContinuousOn φ (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hExistDisc : ∃ h₀ > 0, ∀ (M N : ℕ),
      let ht_g : ℝ := (t₂ - t₁) / ((M + 2 : ℕ) : ℝ)
      let hy_g : ℝ := (y₂ - y₁) / ((N + 2 : ℕ) : ℝ)
      ht_g ≤ h₀ → hy_g ≤ h₀ →
      let φ_g : GridFn (M + 1) (N + 1) := fun i j =>
        φ (t₁ + (i.val : ℝ) * ht_g, y₁ + (j.val : ℝ) * hy_g)
      (∃ u₀ : GridFn (M + 1) (N + 1), u₀ ∈ DiscAdmissible hy_g φ_g) ∧
      (∀ u : GridFn (M + 1) (N + 1), u ∈ DiscAdmissible hy_g φ_g →
        (∀ i j, discEL ht_g hy_g u i j = 0) →
        (∀ i j, isGridBoundary i j → c_lo ≤ -discDy hy_g u i j ∧ -discDy hy_g u i j ≤ c_hi) ∧
        (∀ i j, isGridBoundary i j → |discDt ht_g u i j| ≤ M_t))) :
    ∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (Icc t₁ t₂ ×ˢ Icc y₁ y₂) ∧
      (∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, (p.1 = t₁ ∨ p.1 = t₂ ∨ p.2 = y₁ ∨ p.2 = y₂) → F p = φ p) ∧
      ContDiffOn ℝ 2 F (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) ∧
      (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂, SatisfiesInverseHeightEquation F p) ∧
      (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂,
        c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi ∧
        |fderiv ℝ F p (1, 0)| ≤ M_t) ∧
      (∀ G : ℝ × ℝ → ℝ,
        ContinuousOn G (Icc t₁ t₂ ×ˢ Icc y₁ y₂) →
        (∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, (p.1 = t₁ ∨ p.1 = t₂ ∨ p.2 = y₁ ∨ p.2 = y₂) → G p = φ p) →
        ContDiffOn ℝ 2 G (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) →
        (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂, SatisfiesInverseHeightEquation G p) →
        ∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, G p = F p) := by
  obtain ⟨h₀, hh₀Pos, hDisc⟩ := hExistDisc
  let L_t : ℝ := t₂ - t₁
  let L_y : ℝ := y₂ - y₁
  have hLtPos : 0 < L_t := sub_pos.mpr ht
  have hLyPos : 0 < L_y := sub_pos.mpr hy
  -- Proportional mesh `(M k, N k)` with exact aspect ratio `≤ 2` and steps `≤ h₀`!
  let r_t : ℝ := max 1 (L_t / L_y)
  let r_y : ℝ := max 1 (L_y / L_t)
  have hrtGe1 : 1 ≤ r_t := le_max_left 1 _
  have hryGe1 : 1 ≤ r_y := le_max_left 1 _
  have hRatioEq : r_t / r_y = L_t / L_y := by
    by_cases h : L_t ≤ L_y
    · have h1 : L_t / L_y ≤ 1 := (div_le_one hLyPos).mpr h
      have h2 : 1 ≤ L_y / L_t := (one_le_div hLtPos).mpr h
      dsimp only [r_t, r_y]
      rw [max_eq_left h1, max_eq_right h2, one_div_div]
    · push_neg at h
      have h1 : 1 ≤ L_t / L_y := (one_le_div hLyPos).mpr h.le
      have h2 : L_y / L_t ≤ 1 := (div_le_one hLtPos).mpr h.le
      dsimp only [r_t, r_y]
      rw [max_eq_right h1, max_eq_left h2, div_one]
  let a_t : ℕ := Nat.ceil r_t
  let a_y : ℕ := Nat.ceil r_y
  have hatPos : 1 ≤ a_t := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have hC : r_t ≤ (a_t : ℝ) := Nat.le_ceil r_t
    rw [h0] at hC; norm_num at hC; linarith only [hC, hrtGe1]
  have hayPos : 1 ≤ a_y := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have hC : r_y ≤ (a_y : ℝ) := Nat.le_ceil r_y
    rw [h0] at hC; norm_num at hC; linarith only [hC, hryGe1]
  have hatBounds : r_t ≤ (a_t : ℝ) ∧ (a_t : ℝ) ≤ 2 * r_t :=
    ⟨Nat.le_ceil r_t, (Nat.ceil_lt_add_one (by linarith only [hrtGe1])).le.trans (by linarith only [hrtGe1])⟩
  have hayBounds : r_y ≤ (a_y : ℝ) ∧ (a_y : ℝ) ≤ 2 * r_y :=
    ⟨Nat.le_ceil r_y, (Nat.ceil_lt_add_one (by linarith only [hryGe1])).le.trans (by linarith only [hryGe1])⟩
  let K₀ : ℕ := max 2 (Nat.ceil (max L_t L_y / h₀))
  have hK₀Pos : 2 ≤ K₀ := le_max_left 2 _
  let M : ℕ → ℕ := fun k => (k + K₀) * a_t - 2
  let N : ℕ → ℕ := fun k => (k + K₀) * a_y - 2
  have hM2 (k : ℕ) : M k + 2 = (k + K₀) * a_t := by
    have hGe : 2 ≤ (k + K₀) * a_t := by nlinarith only [hK₀Pos, hatPos]
    dsimp only [M]; omega
  have hN2 (k : ℕ) : N k + 2 = (k + K₀) * a_y := by
    have hGe : 2 ≤ (k + K₀) * a_y := by nlinarith only [hK₀Pos, hayPos]
    dsimp only [N]; omega
  have hMtop : Tendsto M atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; refine ⟨b + 2, fun k hk => ?_⟩
    have h1 := hM2 k; nlinarith only [h1, hk, hatPos, hK₀Pos]
  have hNtop : Tendsto N atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; refine ⟨b + 2, fun k hk => ?_⟩
    have h1 := hN2 k; nlinarith only [h1, hk, hayPos, hK₀Pos]
  have hhtLe (k : ℕ) : L_t / ((M k + 2 : ℕ) : ℝ) ≤ h₀ := by
    rw [hM2 k, Nat.cast_mul, div_le_iff₀ (by positivity)]
    have h1 : L_t / h₀ ≤ (K₀ : ℝ) := (div_le_div_of_nonneg_right (le_max_left L_t L_y) hh₀Pos.le).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _))
    have h2 : L_t ≤ h₀ * (K₀ : ℝ) := by have := (div_le_iff₀ hh₀Pos).mp h1; linarith only [this]
    have h3 : (K₀ : ℝ) ≤ ((k + K₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K₀ k
    have h4 : (1 : ℝ) ≤ (a_t : ℝ) := by exact_mod_cast hatPos
    have hK0NN : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg K₀
    calc L_t ≤ h₀ * (K₀ : ℝ) := h2
      _ ≤ h₀ * (((k + K₀ : ℕ) : ℝ) * (a_t : ℝ)) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [h3, h4, hK0NN]) hh₀Pos.le
  have hhyLe (k : ℕ) : L_y / ((N k + 2 : ℕ) : ℝ) ≤ h₀ := by
    rw [hN2 k, Nat.cast_mul, div_le_iff₀ (by positivity)]
    have h1 : L_y / h₀ ≤ (K₀ : ℝ) := (div_le_div_of_nonneg_right (le_max_right L_t L_y) hh₀Pos.le).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _))
    have h2 : L_y ≤ h₀ * (K₀ : ℝ) := by have := (div_le_iff₀ hh₀Pos).mp h1; linarith only [this]
    have h3 : (K₀ : ℝ) ≤ ((k + K₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K₀ k
    have h4 : (1 : ℝ) ≤ (a_y : ℝ) := by exact_mod_cast hayPos
    have hK0NN : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg K₀
    calc L_y ≤ h₀ * (K₀ : ℝ) := h2
      _ ≤ h₀ * (((k + K₀ : ℕ) : ℝ) * (a_y : ℝ)) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [h3, h4, hK0NN]) hh₀Pos.le
  have hκt (k : ℕ) : (L_t / ((M k + 2 : ℕ) : ℝ)) / (L_y / ((N k + 2 : ℕ) : ℝ)) ≤ 2 := by
    rw [hM2 k, hN2 k, Nat.cast_mul, Nat.cast_mul]
    have hKPos : (0 : ℝ) < ((k + K₀ : ℕ) : ℝ) := by positivity
    have hatRPos : (0 : ℝ) < (a_t : ℝ) := by positivity
    have hayRPos : (0 : ℝ) < (a_y : ℝ) := by positivity
    have hEq : (L_t / (((k + K₀ : ℕ) : ℝ) * (a_t : ℝ))) / (L_y / (((k + K₀ : ℕ) : ℝ) * (a_y : ℝ))) =
        (r_t / (a_t : ℝ)) * ((a_y : ℝ) / r_y) := by
      have h1 : (L_t / (((k + K₀ : ℕ) : ℝ) * (a_t : ℝ))) / (L_y / (((k + K₀ : ℕ) : ℝ) * (a_y : ℝ))) =
          (L_t / L_y) * ((a_y : ℝ) / (a_t : ℝ)) := by
        field_simp [hKPos.ne', hatRPos.ne', hayRPos.ne', hLyPos.ne']
      rw [h1, ← hRatioEq]; ring
    rw [hEq]
    have h1 : r_t / (a_t : ℝ) ≤ 1 := (div_le_one hatRPos).mpr hatBounds.1
    have h2 : (a_y : ℝ) / r_y ≤ 2 := (div_le_iff₀ (by linarith only [hryGe1])).mpr hayBounds.2
    nlinarith only [h1, h2, show 0 ≤ r_t / (a_t : ℝ) by positivity, show 0 ≤ (a_y : ℝ) / r_y by positivity]
  have hκy (k : ℕ) : (L_y / ((N k + 2 : ℕ) : ℝ)) / (L_t / ((M k + 2 : ℕ) : ℝ)) ≤ 2 := by
    rw [hM2 k, hN2 k, Nat.cast_mul, Nat.cast_mul]
    have hKPos : (0 : ℝ) < ((k + K₀ : ℕ) : ℝ) := by positivity
    have hatRPos : (0 : ℝ) < (a_t : ℝ) := by positivity
    have hayRPos : (0 : ℝ) < (a_y : ℝ) := by positivity
    have hEq : (L_y / (((k + K₀ : ℕ) : ℝ) * (a_y : ℝ))) / (L_t / (((k + K₀ : ℕ) : ℝ) * (a_t : ℝ))) =
        (r_y / (a_y : ℝ)) * ((a_t : ℝ) / r_t) := by
      have h1 : (L_y / (((k + K₀ : ℕ) : ℝ) * (a_y : ℝ))) / (L_t / (((k + K₀ : ℕ) : ℝ) * (a_t : ℝ))) =
          (L_y / L_t) * ((a_t : ℝ) / (a_y : ℝ)) := by
        field_simp [hKPos.ne', hatRPos.ne', hayRPos.ne', hLtPos.ne']
      have hInv : L_y / L_t = r_y / r_t := by
        rw [← inv_div L_t L_y, ← hRatioEq, inv_div]
      rw [h1, hInv]; ring
    rw [hEq]
    have h1 : r_y / (a_y : ℝ) ≤ 1 := (div_le_one hayRPos).mpr hayBounds.1
    have h2 : (a_t : ℝ) / r_t ≤ 2 := (div_le_iff₀ (by linarith only [hrtGe1])).mpr hatBounds.2
    nlinarith only [h1, h2, show 0 ≤ r_y / (a_y : ℝ) by positivity, show 0 ≤ (a_t : ℝ) / r_t by positivity]
  -- Solve discrete variational problem at every level `k`:
  have hSolEx (k : ℕ) :
      ∃ u : GridFn (M k + 1) (N k + 1),
        (∀ i j, discEL (L_t / ((M k + 2 : ℕ) : ℝ)) (L_y / ((N k + 2 : ℕ) : ℝ)) u i j = 0) ∧
        (∀ i j, c_lo ≤ -discDy (L_y / ((N k + 2 : ℕ) : ℝ)) u i j) ∧
        (∀ i j, -discDy (L_y / ((N k + 2 : ℕ) : ℝ)) u i j ≤ c_hi) ∧
        (∀ i j, |discDt (L_t / ((M k + 2 : ℕ) : ℝ)) u i j| ≤ M_t) ∧
        (∀ i j, isGridBoundary i j → u i j =
          φ (t₁ + (i.val : ℝ) * (L_t / ((M k + 2 : ℕ) : ℝ)),
            y₁ + (j.val : ℝ) * (L_y / ((N k + 2 : ℕ) : ℝ)))) := by
    obtain ⟨⟨u₀, hu₀⟩, hBdryGrad⟩ := hDisc (M k) (N k) (hhtLe k) (hhyLe k)
    have hhtPos : 0 < L_t / ((M k + 2 : ℕ) : ℝ) := div_pos hLtPos (by positivity)
    have hhyPos : 0 < L_y / ((N k + 2 : ℕ) : ℝ) := div_pos hLyPos (by positivity)
    obtain ⟨u, ⟨huAdm, huEL⟩, _⟩ := existsUnique_discEL_solution hhtPos hhyPos hu₀
    obtain ⟨hDyB, hDtB⟩ := hBdryGrad u huAdm huEL
    obtain ⟨hDyAll, hDtAll⟩ := disc_grad_bounds_of_boundary_barriers hhtPos hhyPos huAdm.2 huEL hDyB hDtB
    exact ⟨u, huEL, fun i j => (hDyAll i j).1, fun i j => (hDyAll i j).2, hDtAll, huAdm.1⟩
  choose u_disc huEL huDyLo huDyHi huDt huBdry using hSolEx
  obtain ⟨_, F, _, hFCont, hFBdry, hFCD2, hFPDE, hFGrad, _⟩ :=
    exists_continuum_inverseHeight_of_discrete ht hy hclo hchi hMt (by norm_num : (1 : ℝ) ≤ 2)
      hφCont hMtop hNtop hκt hκy u_disc huEL huDyLo huDyHi huDt huBdry
  refine ⟨F, hFCont, hFBdry, hFCD2, hFPDE, hFGrad, fun G hGCont hGBdry hGCD2 hGPDE p hp => ?_⟩
  -- Uniqueness by `inverseHeightEquation_comparison` on `Ω = Ioo t₁ t₂ ×ˢ Ioo y₁ y₂`!
  let Ω : Set (ℝ × ℝ) := Ioo t₁ t₂ ×ˢ Ioo y₁ y₂
  have hClos : closure Ω = Icc t₁ t₂ ×ˢ Icc y₁ y₂ := by
    rw [closure_prod_eq, closure_Ioo ht.ne, closure_Ioo hy.ne]
  have hFront : ∀ q ∈ frontier Ω, q ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂ ∧ (q.1 = t₁ ∨ q.1 = t₂ ∨ q.2 = y₁ ∨ q.2 = y₂) := by
    intro q hq
    rw [frontier_eq_closure_inter_closure, hClos] at hq
    refine ⟨hq.1, ?_⟩
    by_contra hNot
    push_neg at hNot
    have hIn : q ∈ Ω := ⟨⟨lt_of_le_of_ne hq.1.1.1 hNot.1.symm, lt_of_le_of_ne hq.1.1.2 hNot.2.1⟩,
      ⟨lt_of_le_of_ne hq.1.2.1 hNot.2.2.1.symm, lt_of_le_of_ne hq.1.2.2 hNot.2.2.2⟩⟩
    exact (mem_closure_iff_nhds.mp hq.2 Ω ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hIn)).elim fun _ hx => hx.2 hx.1
  have hBdd : Bornology.IsBounded Ω :=
    (isCompact_Icc.prod isCompact_Icc).isBounded.subset (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hLe := inverseHeightEquation_comparison (isOpen_Ioo.prod isOpen_Ioo) hBdd
    (hClos ▸ hGCont) (hClos ▸ hFCont) hGCD2 hFCD2 hGPDE hFPDE
    (fun q hq => by obtain ⟨hq1, hq2⟩ := hFront q hq; rw [hGBdry q hq1 hq2, hFBdry q hq1 hq2])
  have hGe := inverseHeightEquation_comparison (isOpen_Ioo.prod isOpen_Ioo) hBdd
    (hClos ▸ hFCont) (hClos ▸ hGCont) hFCD2 hGCD2 hFPDE hGPDE
    (fun q hq => by obtain ⟨hq1, hq2⟩ := hFront q hq; rw [hFBdry q hq1 hq2, hGBdry q hq1 hq2])
  exact le_antisymm (hLe p (hClos ▸ hp)) (hGe p (hClos ▸ hp))

set_option maxHeartbeats 800000 in
/-- Uniform discrete-to-continuum Euler–Lagrange consistency for a `C²` function `W` on an open
neighborhood `Ω_W` of `R_cl = [t₁, t₂] × [y₁, y₂]` with `-W_y ∈ [c_lo, c_hi]`: for any `ε > 0`,
there exists `h₀ > 0` such that on every grid with `ht, hy ≤ h₀`, the discrete operator `discEL`
approximates `W_tt + π² W_y⁻⁴ W_yy` uniformly within `ε`. -/
theorem discEL_approx_of_contDiff2 {t₁ t₂ y₁ y₂ c_lo c_hi : ℝ}
    (ht : t₁ < t₂) (hy : y₁ < y₂) (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    {Ω_W : Set (ℝ × ℝ)} (hΩW : IsOpen Ω_W) (hRSub : Icc t₁ t₂ ×ˢ Icc y₁ y₂ ⊆ Ω_W)
    {W : ℝ × ℝ → ℝ} (hW : ContDiffOn ℝ 2 W Ω_W)
    (hWyLo : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, c_lo ≤ -inverseHeightPartialY W p)
    (hWyHi : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, -inverseHeightPartialY W p ≤ c_hi)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ > 0, ∀ (M N : ℕ),
      let ht_g : ℝ := (t₂ - t₁) / ((M + 2 : ℕ) : ℝ)
      let hy_g : ℝ := (y₂ - y₁) / ((N + 2 : ℕ) : ℝ)
      ht_g ≤ h₀ → hy_g ≤ h₀ →
      let W_g : GridFn (M + 1) (N + 1) := fun i j =>
        W (t₁ + (i.val : ℝ) * ht_g, y₁ + (j.val : ℝ) * hy_g)
      (∀ i j, c_lo ≤ -discDy hy_g W_g i j ∧ -discDy hy_g W_g i j ≤ c_hi) ∧
      (∀ (i : Fin (M + 1)) (j : Fin (N + 1)),
        let p : ℝ × ℝ := (t₁ + (i.succ.castSucc.val : ℝ) * ht_g, y₁ + (j.succ.castSucc.val : ℝ) * hy_g)
        |discEL ht_g hy_g W_g i j -
          (inverseHeightSecondT W p + Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 *
            inverseHeightSecondY W p)| ≤ ε) := by
  let R_cl : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc y₁ y₂
  have hRComp : IsCompact R_cl := isCompact_Icc.prod isCompact_Icc
  have hW1 : ContDiffOn ℝ 1 (fun p => fderiv ℝ W p (1, 0)) Ω_W :=
    ((hW.fderiv_of_isOpen hΩW (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const)
  have hW2 : ContDiffOn ℝ 1 (fun p => fderiv ℝ W p (0, 1)) Ω_W :=
    ((hW.fderiv_of_isOpen hΩW (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const)
  have hWyEq (p : ℝ × ℝ) (hp : p ∈ Ω_W) : inverseHeightPartialY W p = fderiv ℝ W p (0, 1) :=
    inverseHeightPartialY_eq_fderiv ((hW.contDiffAt (hΩW.mem_nhds hp)).differentiableAt (by norm_num))
  have hWttEq (p : ℝ × ℝ) (hp : p ∈ Ω_W) :
      inverseHeightSecondT W p = fderiv ℝ (fun q => fderiv ℝ W q (1, 0)) p (1, 0) := by
    have hNear : deriv (fun s => W (s, p.2)) =ᶠ[𝓝 p.1] fun t => fderiv ℝ W (t, p.2) (1, 0) := by
      filter_upwards [(hΩW.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with t ht'
      have hd := ((hW.contDiffAt (hΩW.mem_nhds ht')).differentiableAt (by norm_num)).hasFDerivAt
      exact (hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p.2))).deriv
    unfold inverseHeightSecondT
    rw [hNear.deriv_eq]
    have hd := ((hW1.contDiffAt (hΩW.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    exact (hd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hWyyEq (p : ℝ × ℝ) (hp : p ∈ Ω_W) :
      inverseHeightSecondY W p = fderiv ℝ (fun q => fderiv ℝ W q (0, 1)) p (0, 1) := by
    have hNear : deriv (fun s => W (p.1, s)) =ᶠ[𝓝 p.2] fun y => fderiv ℝ W (p.1, y) (0, 1) := by
      filter_upwards [(hΩW.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp] with y hy'
      have hd := ((hW.contDiffAt (hΩW.mem_nhds hy')).differentiableAt (by norm_num)).hasFDerivAt
      exact (hd.comp_hasDerivAt y ((hasDerivAt_const y p.1).prodMk (hasDerivAt_id y))).deriv
    unfold inverseHeightSecondY
    rw [hNear.deriv_eq]
    have hd := ((hW2.contDiffAt (hΩW.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    exact (hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  -- Uniform continuity of `W_y`, `W_tt`, `W_yy` on compact `R_cl`:
  have hWyCont : ContinuousOn (inverseHeightPartialY W) R_cl :=
    ((hW2.continuousOn.mono hRSub).congr fun p hp => hWyEq p (hRSub hp))
  have hWttCont : ContinuousOn (inverseHeightSecondT W) R_cl :=
    (((hW1.continuousOn_fderiv_of_isOpen hΩW le_rfl).clm_apply continuousOn_const).mono hRSub).congr
      fun p hp => hWttEq p (hRSub hp)
  have hWyyCont : ContinuousOn (inverseHeightSecondY W) R_cl :=
    (((hW2.continuousOn_fderiv_of_isOpen hΩW le_rfl).clm_apply continuousOn_const).mono hRSub).congr
      fun p hp => hWyyEq p (hRSub hp)
  obtain ⟨M_yy0, hMyy0⟩ := (hRComp.image_of_continuousOn hWyyCont.norm).bddAbove
  let M_yy : ℝ := max M_yy0 0 + 1
  have hMyyPos : 0 < M_yy := by dsimp only [M_yy]; linarith only [le_max_right M_yy0 0]
  have hMyyBd (p : ℝ × ℝ) (hp : p ∈ R_cl) : |inverseHeightSecondY W p| ≤ M_yy := by
    have h1 := hMyy0 ⟨p, hp, rfl⟩; dsimp only at h1; rw [Real.norm_eq_abs] at h1
    dsimp only [M_yy]; linarith only [h1, le_max_left M_yy0 0]
  let Lam : ℝ := Real.pi ^ 2 / c_lo ^ 4
  have hLamPos : 0 < Lam := by dsimp only [Lam]; positivity
  let L_sec : ℝ := 4 * Real.pi ^ 2 * c_hi ^ 3 / c_lo ^ 8
  have hLsecPos : 0 < L_sec := by have := hclo.trans_le hchi; dsimp only [L_sec]; positivity
  -- Moduli of uniform continuity on `R_cl`:
  obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp (hRComp.uniformContinuousOn_of_continuous hWttCont)
    (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp (hRComp.uniformContinuousOn_of_continuous hWyyCont)
    (ε / (3 * Lam)) (by positivity)
  obtain ⟨δ₃, hδ₃Pos, hδ₃⟩ := Metric.uniformContinuousOn_iff.mp (hRComp.uniformContinuousOn_of_continuous hWyCont)
    (ε / (3 * (L_sec * M_yy))) (by positivity)
  let h₀ : ℝ := min (δ₁ / 3) (min (δ₂ / 3) (δ₃ / 3))
  have hh₀Pos : 0 < h₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨h₀, hh₀Pos, fun M N hhtLe hhyLe => ?_⟩
  let ht_g : ℝ := (t₂ - t₁) / ((M + 2 : ℕ) : ℝ)
  let hy_g : ℝ := (y₂ - y₁) / ((N + 2 : ℕ) : ℝ)
  have hhtPos : 0 < ht_g := div_pos (sub_pos.mpr ht) (by positivity)
  have hhyPos : 0 < hy_g := div_pos (sub_pos.mpr hy) (by positivity)
  let W_g : GridFn (M + 1) (N + 1) := fun i j =>
    W (t₁ + (i.val : ℝ) * ht_g, y₁ + (j.val : ℝ) * hy_g)
  have hNodeT (i : Fin (M + 3)) : t₁ + (i.val : ℝ) * ht_g ∈ Icc t₁ t₂ := by
    have hiLe : (i.val : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    constructor
    · linarith only [mul_nonneg (Nat.cast_nonneg i.val) hhtPos.le]
    · have hMul : (i.val : ℝ) * ht_g ≤ t₂ - t₁ := by
        calc (i.val : ℝ) * ht_g ≤ ((M + 2 : ℕ) : ℝ) * ht_g := mul_le_mul_of_nonneg_right hiLe hhtPos.le
          _ = t₂ - t₁ := by dsimp only [ht_g]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']
      linarith only [hMul]
  have hNodeY (j : Fin (N + 3)) : y₁ + (j.val : ℝ) * hy_g ∈ Icc y₁ y₂ := by
    have hjLe : (j.val : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    constructor
    · linarith only [mul_nonneg (Nat.cast_nonneg j.val) hhyPos.le]
    · have hMul : (j.val : ℝ) * hy_g ≤ y₂ - y₁ := by
        calc (j.val : ℝ) * hy_g ≤ ((N + 2 : ℕ) : ℝ) * hy_g := mul_le_mul_of_nonneg_right hjLe hhyPos.le
          _ = y₂ - y₁ := by dsimp only [hy_g]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']
      linarith only [hMul]
  -- Integral representation of `discDy` and `discDt`:
  have hDyInt (i : Fin (M + 3)) (j : Fin (N + 2)) :
      discDy hy_g W_g i j = ∫ s in (0 : ℝ)..1,
        inverseHeightPartialY W (t₁ + (i.val : ℝ) * ht_g, y₁ + ((j.val : ℝ) + s) * hy_g) := by
    let t_i : ℝ := t₁ + (i.val : ℝ) * ht_g
    let y_j : ℝ := y₁ + (j.val : ℝ) * hy_g
    have hSeg (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) : (t_i, y_j + s * hy_g) ∈ R_cl := by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have h0 := (hNodeY j.castSucc).1; simp only [Fin.coe_castSucc] at h0
      refine ⟨hNodeT i, ⟨by dsimp only [y_j]; linarith only [h0, mul_nonneg hs.1 hhyPos.le], ?_⟩⟩
      have h1 := (hNodeY j.succ).2
      have hEq : y₁ + (j.succ.val : ℝ) * hy_g = y_j + hy_g := by dsimp only [y_j]; simp only [Fin.val_succ]; push_cast; ring
      rw [hEq] at h1; nlinarith only [h1, hs.2, hhyPos]
    have hDer (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun τ : ℝ => W (t_i, y_j + τ * hy_g))
          (hy_g * inverseHeightPartialY W (t_i, y_j + s * hy_g)) s := by
      have hp := hRSub (hSeg s hs)
      have hd1 := ((hW.contDiffAt (hΩW.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
      have hd2 : HasDerivAt (fun τ : ℝ => (t_i, y_j + τ * hy_g)) (0, hy_g) s :=
        (hasDerivAt_const s t_i).prodMk (by simpa using ((hasDerivAt_id s).mul_const hy_g).const_add y_j)
      have hC := hd1.comp_hasDerivAt s hd2
      have hEqV : (0, hy_g) = hy_g • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hEqV, ContinuousLinearMap.map_smul, smul_eq_mul, ← hWyEq _ hp] at hC
      exact hC
    have hCont : ContinuousOn (fun s : ℝ => hy_g * inverseHeightPartialY W (t_i, y_j + s * hy_g)) (Icc 0 1) :=
      continuousOn_const.mul (hWyCont.comp (continuousOn_const.prodMk (continuousOn_const.add
        (continuousOn_id.mul continuousOn_const))) fun s hs => hSeg s (by rwa [Set.uIcc_of_le zero_le_one]))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hDer
      (hCont.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_const_mul] at hFTC
    simp only [one_mul, zero_mul, add_zero] at hFTC
    have hEnd : W (t_i, y_j + hy_g) - W (t_i, y_j) = W_g i j.succ - W_g i j.castSucc := by
      dsimp only [W_g, t_i, y_j]; congr 2; congr 1; simp only [Fin.val_succ, Fin.coe_castSucc]; push_cast; ring
    rw [hEnd] at hFTC
    have hEq := congr_arg (fun x => x / hy_g) hFTC
    rw [mul_div_cancel_left₀ _ hhyPos.ne'] at hEq
    rw [show discDy hy_g W_g i j = (W_g i j.succ - W_g i j.castSucc) / hy_g from rfl, ← hEq]
    refine intervalIntegral.integral_congr fun s _ => ?_
    congr 2; dsimp only [y_j]; ring
  have hDyBds (i : Fin (M + 3)) (j : Fin (N + 2)) :
      c_lo ≤ -discDy hy_g W_g i j ∧ -discDy hy_g W_g i j ≤ c_hi := by
    rw [hDyInt i j, ← intervalIntegral.integral_neg]
    have hSeg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        (t₁ + (i.val : ℝ) * ht_g, y₁ + ((j.val : ℝ) + s) * hy_g) ∈ R_cl := by
      have h0 := (hNodeY j.castSucc).1; simp only [Fin.coe_castSucc] at h0
      refine ⟨hNodeT i, ⟨by linarith only [h0, mul_nonneg hs.1 hhyPos.le,
        show y₁ + ((j.val : ℝ) + s) * hy_g = (y₁ + (j.val : ℝ) * hy_g) + s * hy_g by ring], ?_⟩⟩
      have h1 := (hNodeY j.succ).2; simp only [Fin.val_succ] at h1; push_cast at h1
      nlinarith only [h1, hs.2, hhyPos]
    have hInt : IntervalIntegrable (fun s : ℝ => -inverseHeightPartialY W
        (t₁ + (i.val : ℝ) * ht_g, y₁ + ((j.val : ℝ) + s) * hy_g)) volume 0 1 :=
      (hWyCont.neg.comp (continuousOn_const.prodMk (continuousOn_const.add
        ((continuousOn_const.add continuousOn_id).mul continuousOn_const))) hSeg).intervalIntegrable_of_Icc zero_le_one
    constructor
    · have h := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (μ := volume) (c := c_lo)) hInt
        fun s hs => hWyLo _ (hSeg s hs)
      simpa using h
    · have h := intervalIntegral.integral_mono_on zero_le_one hInt (intervalIntegrable_const (μ := volume) (c := c_hi))
        fun s hs => hWyHi _ (hSeg s hs)
      simpa using h
  refine ⟨hDyBds, fun i j => ?_⟩
  let t₀ : ℝ := t₁ + (i.succ.castSucc.val : ℝ) * ht_g
  let y₀ : ℝ := y₁ + (j.succ.castSucc.val : ℝ) * hy_g
  let p : ℝ × ℝ := (t₀, y₀)
  have hpR : p ∈ R_cl := ⟨hNodeT i.succ.castSucc, hNodeY j.succ.castSucc⟩
  -- 1. Second `t`-difference `(discDt (i+1) - discDt i) / ht_g`:
  have hDiffT : |(discDt ht_g W_g i.succ j.succ.castSucc - discDt ht_g W_g i.castSucc j.succ.castSucc) / ht_g -
      inverseHeightSecondT W p| ≤ ε / 3 := by
    have hSegT (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : (t₀ + s * ht_g, y₀) ∈ R_cl := by
      refine ⟨⟨?_, ?_⟩, hNodeY j.succ.castSucc⟩
      · have h1 := (hNodeT i.castSucc.castSucc).1
        have hEq : t₁ + (i.castSucc.castSucc.val : ℝ) * ht_g = t₀ - ht_g := by
          dsimp only [t₀]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; ring
        rw [hEq] at h1; nlinarith only [h1, hs.1, hhtPos]
      · have h1 := (hNodeT i.succ.succ).2
        have hEq : t₁ + (i.succ.succ.val : ℝ) * ht_g = t₀ + ht_g := by
          dsimp only [t₀]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; ring
        rw [hEq] at h1; nlinarith only [h1, hs.2, hhtPos]
    have hDtInt (a : ℝ) (ha : a = 0 ∨ a = -1) :
        (W (t₀ + (a + 1) * ht_g, y₀) - W (t₀ + a * ht_g, y₀)) / ht_g =
        ∫ s in (0 : ℝ)..1, fderiv ℝ W (t₀ + (a + s) * ht_g, y₀) (1, 0) := by
      have hSubS (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) : (t₀ + (a + s) * ht_g, y₀) ∈ R_cl := by
        rw [Set.uIcc_of_le zero_le_one] at hs
        refine hSegT (a + s) ?_; rcases ha with rfl | rfl <;> constructor <;> linarith only [hs.1, hs.2]
      have hDer (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
          HasDerivAt (fun τ : ℝ => W (t₀ + (a + τ) * ht_g, y₀))
            (ht_g * fderiv ℝ W (t₀ + (a + s) * ht_g, y₀) (1, 0)) s := by
        have hd1 := ((hW.contDiffAt (hΩW.mem_nhds (hRSub (hSubS s hs)))).differentiableAt (by norm_num)).hasFDerivAt
        have hd2 : HasDerivAt (fun τ : ℝ => (t₀ + (a + τ) * ht_g, y₀)) (ht_g, 0) s :=
          (show HasDerivAt (fun τ : ℝ => t₀ + (a + τ) * ht_g) ht_g s by
            simpa using (((hasDerivAt_id s).const_add a).mul_const ht_g).const_add t₀).prodMk (hasDerivAt_const s y₀)
        have hC := hd1.comp_hasDerivAt s hd2
        have hEqV : (ht_g, (0 : ℝ)) = ht_g • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
        rw [hEqV, ContinuousLinearMap.map_smul, smul_eq_mul] at hC; exact hC
      have hCont : ContinuousOn (fun s : ℝ => ht_g * fderiv ℝ W (t₀ + (a + s) * ht_g, y₀) (1, 0)) (Icc 0 1) :=
        continuousOn_const.mul ((hW1.continuousOn.mono hRSub).comp
          ((continuousOn_const.add ((continuousOn_const.add continuousOn_id).mul continuousOn_const)).prodMk continuousOn_const)
          fun s hs => hSubS s (by rwa [Set.uIcc_of_le zero_le_one]))
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hDer
        (hCont.intervalIntegrable_of_Icc zero_le_one)
      rw [intervalIntegral.integral_const_mul] at hFTC
      simp only [add_zero] at hFTC
      have hEq := congr_arg (fun x => x / ht_g) hFTC
      rw [mul_div_cancel_left₀ _ hhtPos.ne'] at hEq
      exact hEq.symm
    have hDtR : discDt ht_g W_g i.succ j.succ.castSucc =
        ∫ s in (0 : ℝ)..1, fderiv ℝ W (t₀ + s * ht_g, y₀) (1, 0) := by
      have h := hDtInt 0 (Or.inl rfl); simp only [zero_add] at h
      refine Eq.trans ?_ h; unfold discDt; dsimp only [W_g, t₀, y₀]
      congr 2 <;> congr 1 <;> simp only [Fin.val_succ, Fin.coe_castSucc] <;> push_cast <;> ring
    have hDtL : discDt ht_g W_g i.castSucc j.succ.castSucc =
        ∫ s in (0 : ℝ)..1, fderiv ℝ W (t₀ + (-1 + s) * ht_g, y₀) (1, 0) := by
      have h := hDtInt (-1) (Or.inr rfl)
      refine Eq.trans ?_ h; unfold discDt; dsimp only [W_g, t₀, y₀]
      congr 2 <;> congr 1 <;> simp only [Fin.val_succ, Fin.coe_castSucc] <;> push_cast <;> ring
    have hContR : IntervalIntegrable (fun s : ℝ => fderiv ℝ W (t₀ + s * ht_g, y₀) (1, 0)) volume 0 1 :=
      ((hW1.continuousOn.mono hRSub).comp
        ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).prodMk continuousOn_const)
        fun s (hs : s ∈ Icc (0:ℝ) 1) => hSegT s ⟨by linarith only [hs.1], hs.2⟩).intervalIntegrable_of_Icc zero_le_one
    have hContL : IntervalIntegrable (fun s : ℝ => fderiv ℝ W (t₀ + (-1 + s) * ht_g, y₀) (1, 0)) volume 0 1 :=
      ((hW1.continuousOn.mono hRSub).comp
        ((continuousOn_const.add ((continuousOn_const.add continuousOn_id).mul continuousOn_const)).prodMk continuousOn_const)
        fun s hs => hSegT (-1 + s) ⟨by linarith only [hs.1], by linarith only [hs.2]⟩).intervalIntegrable_of_Icc zero_le_one
    rw [hDtR, hDtL, ← intervalIntegral.integral_sub hContR hContL, ← intervalIntegral.integral_div]
    rw [show (∫ s in (0 : ℝ)..1, (fderiv ℝ W (t₀ + s * ht_g, y₀) (1, 0) -
          fderiv ℝ W (t₀ + (-1 + s) * ht_g, y₀) (1, 0)) / ht_g) - inverseHeightSecondT W p =
        ∫ s in (0 : ℝ)..1, ((fderiv ℝ W (t₀ + s * ht_g, y₀) (1, 0) -
          fderiv ℝ W (t₀ + (-1 + s) * ht_g, y₀) (1, 0)) / ht_g - inverseHeightSecondT W p) by
      rw [intervalIntegral.integral_sub ((hContR.sub hContL).div_const ht_g)
        (intervalIntegrable_const (μ := volume) (c := inverseHeightSecondT W p))]
      simp]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have hPt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        |(fderiv ℝ W (t₀ + s * ht_g, y₀) (1, 0) - fderiv ℝ W (t₀ + (-1 + s) * ht_g, y₀) (1, 0)) / ht_g -
          inverseHeightSecondT W p| ≤ ε / 3 := by
      have hSubτ (τ : ℝ) (hτ : τ ∈ Set.uIcc (0 : ℝ) 1) : (t₀ + (-1 + s + τ) * ht_g, y₀) ∈ R_cl := by
        rw [Set.uIcc_of_le zero_le_one] at hτ
        exact hSegT (-1 + s + τ) ⟨by linarith only [hs.1, hτ.1], by linarith only [hs.2, hτ.2]⟩
      have hDer2 (τ : ℝ) (hτ : τ ∈ Set.uIcc (0 : ℝ) 1) :
          HasDerivAt (fun r : ℝ => fderiv ℝ W (t₀ + (-1 + s + r) * ht_g, y₀) (1, 0))
            (ht_g * inverseHeightSecondT W (t₀ + (-1 + s + τ) * ht_g, y₀)) τ := by
        have hp' := hRSub (hSubτ τ hτ)
        have hd1 := ((hW1.contDiffAt (hΩW.mem_nhds hp')).differentiableAt one_ne_zero).hasFDerivAt
        have hd2 : HasDerivAt (fun r : ℝ => (t₀ + (-1 + s + r) * ht_g, y₀)) (ht_g, 0) τ :=
          (show HasDerivAt (fun r : ℝ => t₀ + (-1 + s + r) * ht_g) ht_g τ by
            simpa using (((hasDerivAt_id τ).const_add (-1 + s)).mul_const ht_g).const_add t₀).prodMk (hasDerivAt_const τ y₀)
        have hC := hd1.comp_hasDerivAt τ hd2
        have hEqV : (ht_g, (0 : ℝ)) = ht_g • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
        rw [hEqV, ContinuousLinearMap.map_smul, smul_eq_mul, ← hWttEq _ hp'] at hC; exact hC
      have hC2 : ContinuousOn (fun τ : ℝ => ht_g * inverseHeightSecondT W (t₀ + (-1 + s + τ) * ht_g, y₀)) (Icc 0 1) :=
        continuousOn_const.mul (hWttCont.comp
          ((continuousOn_const.add ((continuousOn_const.add continuousOn_id).mul continuousOn_const)).prodMk continuousOn_const)
          fun τ hτ => hSubτ τ (by rwa [Set.uIcc_of_le zero_le_one]))
      have hFTC2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hDer2
        (hC2.intervalIntegrable_of_Icc zero_le_one)
      rw [intervalIntegral.integral_const_mul] at hFTC2
      have hEq1 : (fderiv ℝ W (t₀ + s * ht_g, y₀) (1, 0) - fderiv ℝ W (t₀ + (-1 + s) * ht_g, y₀) (1, 0)) / ht_g =
          ∫ τ in (0 : ℝ)..1, inverseHeightSecondT W (t₀ + (-1 + s + τ) * ht_g, y₀) := by
        have hEnd : fderiv ℝ W (t₀ + (-1 + s + 1) * ht_g, y₀) (1, 0) -
            fderiv ℝ W (t₀ + (-1 + s + 0) * ht_g, y₀) (1, 0) =
            fderiv ℝ W (t₀ + s * ht_g, y₀) (1, 0) - fderiv ℝ W (t₀ + (-1 + s) * ht_g, y₀) (1, 0) := by ring_nf
        rw [hEnd] at hFTC2
        have hQ := congr_arg (fun x => x / ht_g) hFTC2
        rw [mul_div_cancel_left₀ _ hhtPos.ne'] at hQ; exact hQ.symm
      rw [hEq1]
      have hI2 : IntervalIntegrable (fun τ : ℝ => inverseHeightSecondT W (t₀ + (-1 + s + τ) * ht_g, y₀)) volume 0 1 :=
        (hWttCont.comp ((continuousOn_const.add ((continuousOn_const.add continuousOn_id).mul continuousOn_const)).prodMk continuousOn_const)
          fun τ hτ => hSubτ τ (by rwa [Set.uIcc_of_le zero_le_one])).intervalIntegrable_of_Icc zero_le_one
      rw [show (∫ τ in (0 : ℝ)..1, inverseHeightSecondT W (t₀ + (-1 + s + τ) * ht_g, y₀)) - inverseHeightSecondT W p =
          ∫ τ in (0 : ℝ)..1, (inverseHeightSecondT W (t₀ + (-1 + s + τ) * ht_g, y₀) - inverseHeightSecondT W p) by
        rw [intervalIntegral.integral_sub hI2 (intervalIntegrable_const (μ := volume) (c := inverseHeightSecondT W p))]; simp]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      have hM := intervalIntegral.integral_mono_on zero_le_one
        ((hI2.sub (intervalIntegrable_const (μ := volume) (c := inverseHeightSecondT W p))).abs)
        (intervalIntegrable_const (μ := volume) (c := ε / 3)) fun τ hτ => by
          have hDist : dist (t₀ + (-1 + s + τ) * ht_g, y₀) p < δ₁ := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
              show t₀ + (-1 + s + τ) * ht_g - t₀ = (-1 + s + τ) * ht_g by ring, abs_mul, abs_of_pos hhtPos]
            have hAbs1 : |-1 + s + τ| ≤ 1 := abs_le.mpr ⟨by linarith only [hs.1, hτ.1], by linarith only [hs.2, hτ.2]⟩
            have h1 : |-1 + s + τ| * ht_g ≤ ht_g := by nlinarith only [hAbs1, hhtPos]
            have h2 : ht_g ≤ δ₁ / 3 := hhtLe.trans (min_le_left _ _)
            exact max_lt (by linarith only [h1, h2, hδ₁Pos]) hδ₁Pos
          have hClose := hδ₁ _ (hSubτ τ (by rwa [Set.uIcc_of_le zero_le_one])) p hpR hDist
          rw [Real.dist_eq] at hClose; exact hClose.le
      simpa using hM
    have hM := intervalIntegral.integral_mono_on zero_le_one
      (((hContR.sub hContL).div_const ht_g).sub (intervalIntegrable_const (μ := volume) (c := inverseHeightSecondT W p))).abs
      (intervalIntegrable_const (μ := volume) (c := ε / 3)) hPt
    simpa using hM
  -- 2. Vertical flux difference `(inverseHeightFlux (discDy (j+1)) - inverseHeightFlux (discDy j)) / hy_g`:
  have hDiffY : |(inverseHeightFlux (discDy hy_g W_g i.succ.castSucc j.succ) -
        inverseHeightFlux (discDy hy_g W_g i.succ.castSucc j.castSucc)) / hy_g -
      Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 * inverseHeightSecondY W p| ≤ 2 * ε / 3 := by
    let p₁ : ℝ := discDy hy_g W_g i.succ.castSucc j.succ
    let p₀ : ℝ := discDy hy_g W_g i.succ.castSucc j.castSucc
    have hp₁B := hDyBds i.succ.castSucc j.succ
    have hp₀B := hDyBds i.succ.castSucc j.castSucc
    have hp₁Ne : p₁ ≠ 0 := by linarith only [hp₁B.1, hclo]
    have hp₀Ne : p₀ ≠ 0 := by linarith only [hp₀B.1, hclo]
    have hSecEq : (inverseHeightFlux p₁ - inverseHeightFlux p₀) / hy_g =
        inverseHeightSecant p₁ p₀ * ((p₁ - p₀) / hy_g) := by
      rw [inverseHeightFlux_sub_eq_secant hp₁Ne hp₀Ne, mul_div_assoc]
    rw [hSecEq]
    have hSegY (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : (t₀, y₀ + s * hy_g) ∈ R_cl := by
      refine ⟨hNodeT i.succ.castSucc, ⟨?_, ?_⟩⟩
      · have h1 := (hNodeY j.castSucc.castSucc).1
        have hEq : y₁ + (j.castSucc.castSucc.val : ℝ) * hy_g = y₀ - hy_g := by
          dsimp only [y₀]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; ring
        rw [hEq] at h1; nlinarith only [h1, hs.1, hhyPos]
      · have h1 := (hNodeY j.succ.succ).2
        have hEq : y₁ + (j.succ.succ.val : ℝ) * hy_g = y₀ + hy_g := by
          dsimp only [y₀]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; ring
        rw [hEq] at h1; nlinarith only [h1, hs.2, hhyPos]
    -- 2a. `|(p₁ - p₀) / hy_g - W_yy p| ≤ ε / (3 * Lam)`:
    have hDyDiff : |(p₁ - p₀) / hy_g - inverseHeightSecondY W p| ≤ ε / (3 * Lam) := by
      have hp1I : p₁ = ∫ s in (0 : ℝ)..1, inverseHeightPartialY W (t₀, y₀ + s * hy_g) := by
        dsimp only [p₁]; rw [hDyInt i.succ.castSucc j.succ]
        refine intervalIntegral.integral_congr fun s _ => ?_
        congr 2; dsimp only [y₀]; simp only [Fin.val_succ, Fin.coe_castSucc]; push_cast; ring
      have hp0I : p₀ = ∫ s in (0 : ℝ)..1, inverseHeightPartialY W (t₀, y₀ + (-1 + s) * hy_g) := by
        dsimp only [p₀]; rw [hDyInt i.succ.castSucc j.castSucc]
        refine intervalIntegral.integral_congr fun s _ => ?_
        congr 2; dsimp only [y₀]; simp only [Fin.val_succ, Fin.coe_castSucc]; push_cast; ring
      have hContR : IntervalIntegrable (fun s : ℝ => inverseHeightPartialY W (t₀, y₀ + s * hy_g)) volume 0 1 :=
        (hWyCont.comp (continuousOn_const.prodMk (continuousOn_const.add (continuousOn_id.mul continuousOn_const)))
          fun s (hs : s ∈ Icc (0:ℝ) 1) => hSegY s ⟨by linarith only [hs.1], hs.2⟩).intervalIntegrable_of_Icc zero_le_one
      have hContL : IntervalIntegrable (fun s : ℝ => inverseHeightPartialY W (t₀, y₀ + (-1 + s) * hy_g)) volume 0 1 :=
        (hWyCont.comp (continuousOn_const.prodMk (continuousOn_const.add ((continuousOn_const.add continuousOn_id).mul continuousOn_const)))
          fun s hs => hSegY (-1 + s) ⟨by linarith only [hs.1], by linarith only [hs.2]⟩).intervalIntegrable_of_Icc zero_le_one
      rw [hp1I, hp0I, ← intervalIntegral.integral_sub hContR hContL, ← intervalIntegral.integral_div]
      rw [show (∫ s in (0 : ℝ)..1, (inverseHeightPartialY W (t₀, y₀ + s * hy_g) -
            inverseHeightPartialY W (t₀, y₀ + (-1 + s) * hy_g)) / hy_g) - inverseHeightSecondY W p =
          ∫ s in (0 : ℝ)..1, ((inverseHeightPartialY W (t₀, y₀ + s * hy_g) -
            inverseHeightPartialY W (t₀, y₀ + (-1 + s) * hy_g)) / hy_g - inverseHeightSecondY W p) by
        rw [intervalIntegral.integral_sub ((hContR.sub hContL).div_const hy_g)
          (intervalIntegrable_const (μ := volume) (c := inverseHeightSecondY W p))]; simp]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      have hPt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          |(inverseHeightPartialY W (t₀, y₀ + s * hy_g) - inverseHeightPartialY W (t₀, y₀ + (-1 + s) * hy_g)) / hy_g -
            inverseHeightSecondY W p| ≤ ε / (3 * Lam) := by
        have hSubτ (τ : ℝ) (hτ : τ ∈ Set.uIcc (0 : ℝ) 1) : (t₀, y₀ + (-1 + s + τ) * hy_g) ∈ R_cl := by
          rw [Set.uIcc_of_le zero_le_one] at hτ
          exact hSegY (-1 + s + τ) ⟨by linarith only [hs.1, hτ.1], by linarith only [hs.2, hτ.2]⟩
        have hDer2 (τ : ℝ) (hτ : τ ∈ Set.uIcc (0 : ℝ) 1) :
            HasDerivAt (fun r : ℝ => fderiv ℝ W (t₀, y₀ + (-1 + s + r) * hy_g) (0, 1))
              (hy_g * inverseHeightSecondY W (t₀, y₀ + (-1 + s + τ) * hy_g)) τ := by
          have hp' := hRSub (hSubτ τ hτ)
          have hd1 := ((hW2.contDiffAt (hΩW.mem_nhds hp')).differentiableAt one_ne_zero).hasFDerivAt
          have hd2 : HasDerivAt (fun r : ℝ => (t₀, y₀ + (-1 + s + r) * hy_g)) (0, hy_g) τ :=
            (hasDerivAt_const τ t₀).prodMk (by simpa using (((hasDerivAt_id τ).const_add (-1 + s)).mul_const hy_g).const_add y₀)
          have hC := hd1.comp_hasDerivAt τ hd2
          have hEqV : (0, hy_g) = hy_g • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          rw [hEqV, ContinuousLinearMap.map_smul, smul_eq_mul, ← hWyyEq _ hp'] at hC; exact hC
        have hC2 : ContinuousOn (fun τ : ℝ => hy_g * inverseHeightSecondY W (t₀, y₀ + (-1 + s + τ) * hy_g)) (Icc 0 1) :=
          continuousOn_const.mul (hWyyCont.comp
            (continuousOn_const.prodMk (continuousOn_const.add ((continuousOn_const.add continuousOn_id).mul continuousOn_const)))
            fun τ hτ => hSubτ τ (by rwa [Set.uIcc_of_le zero_le_one]))
        have hFTC2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hDer2
          (hC2.intervalIntegrable_of_Icc zero_le_one)
        rw [intervalIntegral.integral_const_mul] at hFTC2
        have hEq1 : (inverseHeightPartialY W (t₀, y₀ + s * hy_g) -
            inverseHeightPartialY W (t₀, y₀ + (-1 + s) * hy_g)) / hy_g =
            ∫ τ in (0 : ℝ)..1, inverseHeightSecondY W (t₀, y₀ + (-1 + s + τ) * hy_g) := by
          rw [hWyEq _ (hRSub (hSegY s ⟨by linarith only [hs.1], hs.2⟩)),
            hWyEq _ (hRSub (hSegY (-1 + s) ⟨by linarith only [hs.1], by linarith only [hs.2]⟩))]
          have hEnd : fderiv ℝ W (t₀, y₀ + (-1 + s + 1) * hy_g) (0, 1) -
              fderiv ℝ W (t₀, y₀ + (-1 + s + 0) * hy_g) (0, 1) =
              fderiv ℝ W (t₀, y₀ + s * hy_g) (0, 1) - fderiv ℝ W (t₀, y₀ + (-1 + s) * hy_g) (0, 1) := by ring_nf
          rw [hEnd] at hFTC2
          have hQ := congr_arg (fun x => x / hy_g) hFTC2
          rw [mul_div_cancel_left₀ _ hhyPos.ne'] at hQ; exact hQ.symm
        rw [hEq1]
        have hI2 : IntervalIntegrable (fun τ : ℝ => inverseHeightSecondY W (t₀, y₀ + (-1 + s + τ) * hy_g)) volume 0 1 :=
          (hWyyCont.comp (continuousOn_const.prodMk (continuousOn_const.add ((continuousOn_const.add continuousOn_id).mul continuousOn_const)))
            fun τ hτ => hSubτ τ (by rwa [Set.uIcc_of_le zero_le_one])).intervalIntegrable_of_Icc zero_le_one
        rw [show (∫ τ in (0 : ℝ)..1, inverseHeightSecondY W (t₀, y₀ + (-1 + s + τ) * hy_g)) - inverseHeightSecondY W p =
            ∫ τ in (0 : ℝ)..1, (inverseHeightSecondY W (t₀, y₀ + (-1 + s + τ) * hy_g) - inverseHeightSecondY W p) by
          rw [intervalIntegral.integral_sub hI2 (intervalIntegrable_const (μ := volume) (c := inverseHeightSecondY W p))]; simp]
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        have hM := intervalIntegral.integral_mono_on zero_le_one
          ((hI2.sub (intervalIntegrable_const (μ := volume) (c := inverseHeightSecondY W p))).abs)
          (intervalIntegrable_const (μ := volume) (c := ε / (3 * Lam))) fun τ hτ => by
            have hDist : dist (t₀, y₀ + (-1 + s + τ) * hy_g) p < δ₂ := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
                show y₀ + (-1 + s + τ) * hy_g - y₀ = (-1 + s + τ) * hy_g by ring, abs_mul, abs_of_pos hhyPos]
              have hAbs1 : |-1 + s + τ| ≤ 1 := abs_le.mpr ⟨by linarith only [hs.1, hτ.1], by linarith only [hs.2, hτ.2]⟩
              have h1 : |-1 + s + τ| * hy_g ≤ hy_g := by nlinarith only [hAbs1, hhyPos]
              have h2 : hy_g ≤ δ₂ / 3 := hhyLe.trans ((min_le_right _ _).trans (min_le_left _ _))
              exact max_lt hδ₂Pos (by linarith only [h1, h2, hδ₂Pos])
            have hClose := hδ₂ _ (hSubτ τ (by rwa [Set.uIcc_of_le zero_le_one])) p hpR hDist
            rw [Real.dist_eq] at hClose; exact hClose.le
        simpa using hM
      have hM := intervalIntegral.integral_mono_on zero_le_one
        (((hContR.sub hContL).div_const hy_g).sub (intervalIntegrable_const (μ := volume) (c := inverseHeightSecondY W p))).abs
        (intervalIntegrable_const (μ := volume) (c := ε / (3 * Lam))) hPt
      simpa using hM
    -- 2b. `|inverseHeightSecant p₁ p₀ - π² / (W_y p)⁴| ≤ ε / (3 * M_yy)`:
    have hSecClose : |inverseHeightSecant p₁ p₀ - Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4| ≤ ε / (3 * M_yy) := by
      have hpClose (a : ℝ) (ha : a = 0 ∨ a = -1) :
          |(∫ s in (0 : ℝ)..1, inverseHeightPartialY W (t₀, y₀ + (a + s) * hy_g)) - inverseHeightPartialY W p| ≤
          ε / (3 * (L_sec * M_yy)) := by
        have hSubS (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (t₀, y₀ + (a + s) * hy_g) ∈ R_cl :=
          hSegY (a + s) (by rcases ha with rfl | rfl <;> constructor <;> linarith only [hs.1, hs.2])
        have hI : IntervalIntegrable (fun s : ℝ => inverseHeightPartialY W (t₀, y₀ + (a + s) * hy_g)) volume 0 1 :=
          (hWyCont.comp (continuousOn_const.prodMk (continuousOn_const.add ((continuousOn_const.add continuousOn_id).mul continuousOn_const)))
            hSubS).intervalIntegrable_of_Icc zero_le_one
        rw [show (∫ s in (0 : ℝ)..1, inverseHeightPartialY W (t₀, y₀ + (a + s) * hy_g)) - inverseHeightPartialY W p =
            ∫ s in (0 : ℝ)..1, (inverseHeightPartialY W (t₀, y₀ + (a + s) * hy_g) - inverseHeightPartialY W p) by
          rw [intervalIntegral.integral_sub hI (intervalIntegrable_const (μ := volume) (c := inverseHeightPartialY W p))]; simp]
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        have hM := intervalIntegral.integral_mono_on zero_le_one
          ((hI.sub (intervalIntegrable_const (μ := volume) (c := inverseHeightPartialY W p))).abs)
          (intervalIntegrable_const (μ := volume) (c := ε / (3 * (L_sec * M_yy)))) fun s hs => by
            have hDist : dist (t₀, y₀ + (a + s) * hy_g) p < δ₃ := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
                show y₀ + (a + s) * hy_g - y₀ = (a + s) * hy_g by ring, abs_mul, abs_of_pos hhyPos]
              have hAbs1 : |a + s| ≤ 1 := abs_le.mpr (by rcases ha with rfl | rfl <;> constructor <;> linarith only [hs.1, hs.2])
              have h1 : |a + s| * hy_g ≤ hy_g := by nlinarith only [hAbs1, hhyPos]
              have h2 : hy_g ≤ δ₃ / 3 := hhyLe.trans ((min_le_right _ _).trans (min_le_right _ _))
              exact max_lt hδ₃Pos (by linarith only [h1, h2, hδ₃Pos])
            have hClose := hδ₃ _ (hSubS s hs) p hpR hDist
            rw [Real.dist_eq] at hClose; exact hClose.le
        simpa using hM
      have hp₁Close : |p₁ - inverseHeightPartialY W p| ≤ ε / (3 * (L_sec * M_yy)) := by
        have hp1I : p₁ = ∫ s in (0 : ℝ)..1, inverseHeightPartialY W (t₀, y₀ + (0 + s) * hy_g) := by
          dsimp only [p₁]; rw [hDyInt i.succ.castSucc j.succ]
          refine intervalIntegral.integral_congr fun s _ => ?_
          congr 2; dsimp only [y₀]; simp only [Fin.val_succ, Fin.coe_castSucc]; push_cast; ring
        rw [hp1I]; exact hpClose 0 (Or.inl rfl)
      have hp₀Close : |p₀ - inverseHeightPartialY W p| ≤ ε / (3 * (L_sec * M_yy)) := by
        have hp0I : p₀ = ∫ s in (0 : ℝ)..1, inverseHeightPartialY W (t₀, y₀ + (-1 + s) * hy_g) := by
          dsimp only [p₀]; rw [hDyInt i.succ.castSucc j.castSucc]
          refine intervalIntegral.integral_congr fun s _ => ?_
          congr 2; dsimp only [y₀]; simp only [Fin.val_succ, Fin.coe_castSucc]; push_cast; ring
        rw [hp0I]; exact hpClose (-1) (Or.inr rfl)
      -- Sandwich `inverseHeightSecant p₁ p₀` between `π² / (max (-p₁) (-p₀))⁴` and `π² / (min (-p₁) (-p₀))⁴`!
      let a_hi : ℝ := max (-p₁) (-p₀)
      let a_lo : ℝ := min (-p₁) (-p₀)
      have haLoGe : c_lo ≤ a_lo := le_min hp₁B.1 hp₀B.1
      have haHiLe : a_hi ≤ c_hi := max_le hp₁B.2 hp₀B.2
      have hSecB := inverseHeightSecant_bounds (c := a_lo) (C := a_hi) (hclo.trans_le haLoGe)
        (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
      have hTarget : Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 =
          Real.pi ^ 2 / (inverseHeightPartialY W p) ^ 4 := by rw [inv_pow, div_eq_mul_inv]
      rw [hTarget]
      have hBoundAt (q : ℝ) (hqLo : c_lo ≤ -q) (hqHi : -q ≤ c_hi)
          (hqClose : |q - inverseHeightPartialY W p| ≤ ε / (3 * (L_sec * M_yy))) :
          |Real.pi ^ 2 / q ^ 4 - Real.pi ^ 2 / (inverseHeightPartialY W p) ^ 4| ≤ ε / (3 * M_yy) := by
        have hLip := abs_piSq_div_pow4_sub_le hclo hqLo hqHi (hWyLo p hpR) (hWyHi p hpR)
        refine hLip.trans ((mul_le_mul_of_nonneg_left hqClose hLsecPos.le).trans_eq ?_)
        change L_sec * (ε / (3 * (L_sec * M_yy))) = ε / (3 * M_yy)
        field_simp [hLsecPos.ne', hMyyPos.ne']
      have hEqHi : Real.pi ^ 2 / a_hi ^ 4 = Real.pi ^ 2 / (-a_hi) ^ 4 := by congr 1; ring
      have hEqLo : Real.pi ^ 2 / a_lo ^ 4 = Real.pi ^ 2 / (-a_lo) ^ 4 := by congr 1; ring
      have hB1 : |Real.pi ^ 2 / a_hi ^ 4 - Real.pi ^ 2 / (inverseHeightPartialY W p) ^ 4| ≤ ε / (3 * M_yy) := by
        rw [hEqHi]
        by_cases hM : -p₁ ≤ -p₀
        · have hA : -a_hi = p₀ := by dsimp only [a_hi]; rw [max_eq_right hM, neg_neg]
          rw [hA]; exact hBoundAt p₀ hp₀B.1 hp₀B.2 hp₀Close
        · have hA : -a_hi = p₁ := by dsimp only [a_hi]; rw [max_eq_left (le_of_not_ge hM), neg_neg]
          rw [hA]; exact hBoundAt p₁ hp₁B.1 hp₁B.2 hp₁Close
      have hB2 : |Real.pi ^ 2 / a_lo ^ 4 - Real.pi ^ 2 / (inverseHeightPartialY W p) ^ 4| ≤ ε / (3 * M_yy) := by
        rw [hEqLo]
        by_cases hM : -p₁ ≤ -p₀
        · have hA : -a_lo = p₁ := by dsimp only [a_lo]; rw [min_eq_left hM, neg_neg]
          rw [hA]; exact hBoundAt p₁ hp₁B.1 hp₁B.2 hp₁Close
        · have hA : -a_lo = p₀ := by dsimp only [a_lo]; rw [min_eq_right (le_of_not_ge hM), neg_neg]
          rw [hA]; exact hBoundAt p₀ hp₀B.1 hp₀B.2 hp₀Close
      rw [abs_le] at hB1 hB2 ⊢
      exact ⟨by linarith only [hSecB.1, hB1.1], by linarith only [hSecB.2, hB2.2]⟩
    -- Combine 2a + 2b by triangle inequality!
    have hSecB := inverseHeightSecant_bounds hclo hp₁B.1 hp₁B.2 hp₀B.1 hp₀B.2
    have hSecAbs : |inverseHeightSecant p₁ p₀| ≤ Lam := by
      rw [abs_of_pos (lt_of_lt_of_le (div_pos (by positivity) (pow_pos (hclo.trans_le hchi) 4)) hSecB.1)]
      exact hSecB.2
    have hSplit : inverseHeightSecant p₁ p₀ * ((p₁ - p₀) / hy_g) -
        Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 * inverseHeightSecondY W p =
        inverseHeightSecant p₁ p₀ * ((p₁ - p₀) / hy_g - inverseHeightSecondY W p) +
        (inverseHeightSecant p₁ p₀ - Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4) * inverseHeightSecondY W p := by
      ring
    rw [hSplit]
    have hT1 : |inverseHeightSecant p₁ p₀ * ((p₁ - p₀) / hy_g - inverseHeightSecondY W p)| ≤ ε / 3 := by
      rw [abs_mul]
      exact (mul_le_mul hSecAbs hDyDiff (abs_nonneg _) hLamPos.le).trans_eq (by field_simp [hLamPos.ne'])
    have hT2 : |(inverseHeightSecant p₁ p₀ - Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4) *
        inverseHeightSecondY W p| ≤ ε / 3 := by
      rw [abs_mul]
      exact (mul_le_mul hSecClose (hMyyBd p hpR) (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hMyyPos.ne'])
    have hTri := abs_add_le (inverseHeightSecant p₁ p₀ * ((p₁ - p₀) / hy_g - inverseHeightSecondY W p))
      ((inverseHeightSecant p₁ p₀ - Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4) * inverseHeightSecondY W p)
    linarith only [hTri, hT1, hT2]
  -- Combine time & space errors:
  unfold discEL
  dsimp only
  change |(discDt ht_g W_g i.succ j.succ.castSucc - discDt ht_g W_g i.castSucc j.succ.castSucc) / ht_g +
    (inverseHeightFlux (discDy hy_g W_g i.succ.castSucc j.succ) -
      inverseHeightFlux (discDy hy_g W_g i.succ.castSucc j.castSucc)) / hy_g -
    (inverseHeightSecondT W p + Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 * inverseHeightSecondY W p)| ≤ ε
  have hTri := abs_add_le
    ((discDt ht_g W_g i.succ j.succ.castSucc - discDt ht_g W_g i.castSucc j.succ.castSucc) / ht_g -
      inverseHeightSecondT W p)
    ((inverseHeightFlux (discDy hy_g W_g i.succ.castSucc j.succ) -
      inverseHeightFlux (discDy hy_g W_g i.succ.castSucc j.castSucc)) / hy_g -
      Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 * inverseHeightSecondY W p)
  have hEq : (discDt ht_g W_g i.succ j.succ.castSucc - discDt ht_g W_g i.castSucc j.succ.castSucc) / ht_g +
      (inverseHeightFlux (discDy hy_g W_g i.succ.castSucc j.succ) -
        inverseHeightFlux (discDy hy_g W_g i.succ.castSucc j.castSucc)) / hy_g -
      (inverseHeightSecondT W p + Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 * inverseHeightSecondY W p) =
      ((discDt ht_g W_g i.succ j.succ.castSucc - discDt ht_g W_g i.castSucc j.succ.castSucc) / ht_g -
        inverseHeightSecondT W p) +
      ((inverseHeightFlux (discDy hy_g W_g i.succ.castSucc j.succ) -
        inverseHeightFlux (discDy hy_g W_g i.succ.castSucc j.castSucc)) / hy_g -
        Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 * inverseHeightSecondY W p) := by ring
  rw [hEq]; linarith only [hTri, hDiffT, hDiffY]

/-- Existence and uniqueness of a classical `C²` inverse-height PDE solution on `[t₁, t₂] × [y₁, y₂]`
from strict classical `C²` sub/supersolution barriers touching `φ` along each of the four sides
(plus a strictly `y`-decreasing continuous extension `φ` on `[t₁, t₂] × [y₁, y₂]`). -/
theorem existsUnique_inverseHeight_dirichlet_of_C2_barriers
    {t₁ t₂ y₁ y₂ c_lo c_hi M_t δ : ℝ}
    (ht : t₁ < t₂) (hy : y₁ < y₂) (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) (hMt : 0 ≤ M_t) (hδ : 0 < δ)
    {Ω_W : Set (ℝ × ℝ)} (hΩW : IsOpen Ω_W) (hRSub : Icc t₁ t₂ ×ˢ Icc y₁ y₂ ⊆ Ω_W)
    {φ : ℝ × ℝ → ℝ} (hφCont : ContinuousOn φ (Icc t₁ t₂ ×ˢ Icc y₁ y₂))
    (hφAnti : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc y₁ y₂, ∀ y' ∈ Icc y₁ y₂, y < y' → φ (t, y') < φ (t, y))
    (hφVert : ∀ t ∈ ({t₁, t₂} : Set ℝ), ∀ y ∈ Icc y₁ y₂, ∀ y' ∈ Icc y₁ y₂, y < y' →
      c_lo * (y' - y) ≤ φ (t, y) - φ (t, y') ∧ φ (t, y) - φ (t, y') ≤ c_hi * (y' - y))
    (hφHoriz : ∀ y ∈ ({y₁, y₂} : Set ℝ), ∀ t ∈ Icc t₁ t₂, ∀ t' ∈ Icc t₁ t₂, t < t' →
      |φ (t', y) - φ (t, y)| ≤ M_t * (t' - t))
    -- 8 strict `C²` classical barriers touching `φ` on the 4 edges:
    {W_bot_sub W_bot_sup W_top_sub W_top_sup W_left_sub W_left_sup W_right_sub W_right_sup : ℝ × ℝ → ℝ}
    (hSubSpec : ∀ W ∈ ({W_bot_sub, W_top_sub, W_left_sub, W_right_sub} : Set (ℝ × ℝ → ℝ)),
      ContDiffOn ℝ 2 W Ω_W ∧
      (∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, c_lo ≤ -inverseHeightPartialY W p ∧ -inverseHeightPartialY W p ≤ c_hi) ∧
      (∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, δ ≤ inverseHeightSecondT W p +
        Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 * inverseHeightSecondY W p) ∧
      (∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, (p.1 = t₁ ∨ p.1 = t₂ ∨ p.2 = y₁ ∨ p.2 = y₂) → W p ≤ φ p))
    (hSupSpec : ∀ W ∈ ({W_bot_sup, W_top_sup, W_left_sup, W_right_sup} : Set (ℝ × ℝ → ℝ)),
      ContDiffOn ℝ 2 W Ω_W ∧
      (∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, c_lo ≤ -inverseHeightPartialY W p ∧ -inverseHeightPartialY W p ≤ c_hi) ∧
      (∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, inverseHeightSecondT W p +
        Real.pi ^ 2 * (inverseHeightPartialY W p)⁻¹ ^ 4 * inverseHeightSecondY W p ≤ -δ) ∧
      (∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, (p.1 = t₁ ∨ p.1 = t₂ ∨ p.2 = y₁ ∨ p.2 = y₂) → φ p ≤ W p))
    (hTouchBot : ∀ t ∈ Icc t₁ t₂, W_bot_sub (t, y₁) = φ (t, y₁) ∧ W_bot_sup (t, y₁) = φ (t, y₁))
    (hTouchTop : ∀ t ∈ Icc t₁ t₂, W_top_sub (t, y₂) = φ (t, y₂) ∧ W_top_sup (t, y₂) = φ (t, y₂))
    (hTouchLeft : ∀ y ∈ Icc y₁ y₂, W_left_sub (t₁, y) = φ (t₁, y) ∧ W_left_sup (t₁, y) = φ (t₁, y))
    (hTouchRight : ∀ y ∈ Icc y₁ y₂, W_right_sub (t₂, y) = φ (t₂, y) ∧ W_right_sup (t₂, y) = φ (t₂, y))
    (hLeftSlope : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂,
      |fderiv ℝ W_left_sub p (1, 0)| ≤ M_t ∧ |fderiv ℝ W_left_sup p (1, 0)| ≤ M_t)
    (hRightSlope : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂,
      |fderiv ℝ W_right_sub p (1, 0)| ≤ M_t ∧ |fderiv ℝ W_right_sup p (1, 0)| ≤ M_t) :
    ∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (Icc t₁ t₂ ×ˢ Icc y₁ y₂) ∧
      (∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, (p.1 = t₁ ∨ p.1 = t₂ ∨ p.2 = y₁ ∨ p.2 = y₂) → F p = φ p) ∧
      ContDiffOn ℝ 2 F (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) ∧
      (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂, SatisfiesInverseHeightEquation F p) ∧
      (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂,
        c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi ∧
        |fderiv ℝ F p (1, 0)| ≤ M_t) ∧
      (∀ G : ℝ × ℝ → ℝ,
        ContinuousOn G (Icc t₁ t₂ ×ˢ Icc y₁ y₂) →
        (∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, (p.1 = t₁ ∨ p.1 = t₂ ∨ p.2 = y₁ ∨ p.2 = y₂) → G p = φ p) →
        ContDiffOn ℝ 2 G (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) →
        (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂, SatisfiesInverseHeightEquation G p) →
        ∀ p ∈ Icc t₁ t₂ ×ˢ Icc y₁ y₂, G p = F p) := by
  let R_cl : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc y₁ y₂
  -- Helper: get threshold `h > 0` for each strict sub/supersolution!
  have hSubDisc {W : ℝ × ℝ → ℝ} (hW : W ∈ ({W_bot_sub, W_top_sub, W_left_sub, W_right_sub} : Set (ℝ × ℝ → ℝ))) :
      ∃ h₁ > 0, ∀ (M N : ℕ),
        let ht_g : ℝ := (t₂ - t₁) / ((M + 2 : ℕ) : ℝ)
        let hy_g : ℝ := (y₂ - y₁) / ((N + 2 : ℕ) : ℝ)
        ht_g ≤ h₁ → hy_g ≤ h₁ →
        let W_g : GridFn (M + 1) (N + 1) := fun i j =>
          W (t₁ + (i.val : ℝ) * ht_g, y₁ + (j.val : ℝ) * hy_g)
        (∀ i j, c_lo ≤ -discDy hy_g W_g i j ∧ -discDy hy_g W_g i j ≤ c_hi) ∧
        (∀ i j, 0 ≤ discEL ht_g hy_g W_g i j) := by
    obtain ⟨hCD, hWy, hEL, _⟩ := hSubSpec W hW
    obtain ⟨h₁, hh₁, hApp⟩ := discEL_approx_of_contDiff2 ht hy hclo hchi hΩW hRSub hCD
      (fun p hp => (hWy p hp).1) (fun p hp => (hWy p hp).2) (half_pos hδ)
    refine ⟨h₁, hh₁, fun M N h1 h2 => ?_⟩
    obtain ⟨hDy, hEst⟩ := hApp M N h1 h2
    refine ⟨hDy, fun i j => ?_⟩
    let ht_g : ℝ := (t₂ - t₁) / ((M + 2 : ℕ) : ℝ)
    let hy_g : ℝ := (y₂ - y₁) / ((N + 2 : ℕ) : ℝ)
    have hhtPos : 0 < ht_g := div_pos (sub_pos.mpr ht) (by positivity)
    have hhyPos : 0 < hy_g := div_pos (sub_pos.mpr hy) (by positivity)
    have hpR : (t₁ + (i.succ.castSucc.val : ℝ) * ht_g, y₁ + (j.succ.castSucc.val : ℝ) * hy_g) ∈ R_cl := by
      have hiLe : (i.succ.castSucc.val : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.succ.castSucc.isLt
      have hjLe : (j.succ.castSucc.val : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.succ.castSucc.isLt
      have hMt1 : (i.succ.castSucc.val : ℝ) * ht_g ≤ t₂ - t₁ :=
        (mul_le_mul_of_nonneg_right hiLe hhtPos.le).trans_eq (by dsimp only [ht_g]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne'])
      have hMy1 : (j.succ.castSucc.val : ℝ) * hy_g ≤ y₂ - y₁ :=
        (mul_le_mul_of_nonneg_right hjLe hhyPos.le).trans_eq (by dsimp only [hy_g]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne'])
      exact ⟨⟨by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.succ.castSucc.val) hhtPos.le], by linarith only [hMt1]⟩,
        ⟨by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j.succ.castSucc.val) hhyPos.le], by linarith only [hMy1]⟩⟩
    have hE := abs_le.mp (hEst i j)
    have hL := hEL _ hpR
    linarith only [hE.1, hL, hδ]
  have hSupDisc {W : ℝ × ℝ → ℝ} (hW : W ∈ ({W_bot_sup, W_top_sup, W_left_sup, W_right_sup} : Set (ℝ × ℝ → ℝ))) :
      ∃ h₁ > 0, ∀ (M N : ℕ),
        let ht_g : ℝ := (t₂ - t₁) / ((M + 2 : ℕ) : ℝ)
        let hy_g : ℝ := (y₂ - y₁) / ((N + 2 : ℕ) : ℝ)
        ht_g ≤ h₁ → hy_g ≤ h₁ →
        let W_g : GridFn (M + 1) (N + 1) := fun i j =>
          W (t₁ + (i.val : ℝ) * ht_g, y₁ + (j.val : ℝ) * hy_g)
        (∀ i j, c_lo ≤ -discDy hy_g W_g i j ∧ -discDy hy_g W_g i j ≤ c_hi) ∧
        (∀ i j, discEL ht_g hy_g W_g i j ≤ 0) := by
    obtain ⟨hCD, hWy, hEL, _⟩ := hSupSpec W hW
    obtain ⟨h₁, hh₁, hApp⟩ := discEL_approx_of_contDiff2 ht hy hclo hchi hΩW hRSub hCD
      (fun p hp => (hWy p hp).1) (fun p hp => (hWy p hp).2) (half_pos hδ)
    refine ⟨h₁, hh₁, fun M N h1 h2 => ?_⟩
    obtain ⟨hDy, hEst⟩ := hApp M N h1 h2
    refine ⟨hDy, fun i j => ?_⟩
    let ht_g : ℝ := (t₂ - t₁) / ((M + 2 : ℕ) : ℝ)
    let hy_g : ℝ := (y₂ - y₁) / ((N + 2 : ℕ) : ℝ)
    have hhtPos : 0 < ht_g := div_pos (sub_pos.mpr ht) (by positivity)
    have hhyPos : 0 < hy_g := div_pos (sub_pos.mpr hy) (by positivity)
    have hpR : (t₁ + (i.succ.castSucc.val : ℝ) * ht_g, y₁ + (j.succ.castSucc.val : ℝ) * hy_g) ∈ R_cl := by
      have hiLe : (i.succ.castSucc.val : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.succ.castSucc.isLt
      have hjLe : (j.succ.castSucc.val : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.succ.castSucc.isLt
      have hMt1 : (i.succ.castSucc.val : ℝ) * ht_g ≤ t₂ - t₁ :=
        (mul_le_mul_of_nonneg_right hiLe hhtPos.le).trans_eq (by dsimp only [ht_g]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne'])
      have hMy1 : (j.succ.castSucc.val : ℝ) * hy_g ≤ y₂ - y₁ :=
        (mul_le_mul_of_nonneg_right hjLe hhyPos.le).trans_eq (by dsimp only [hy_g]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne'])
      exact ⟨⟨by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.succ.castSucc.val) hhtPos.le], by linarith only [hMt1]⟩,
        ⟨by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j.succ.castSucc.val) hhyPos.le], by linarith only [hMy1]⟩⟩
    have hE := abs_le.mp (hEst i j)
    have hL := hEL _ hpR
    linarith only [hE.2, hL, hδ]
  obtain ⟨h1, hh1, hBotSub⟩ := hSubDisc (Or.inl rfl)
  obtain ⟨h2, hh2, hTopSub⟩ := hSubDisc (Or.inr (Or.inl rfl))
  obtain ⟨h3, hh3, hLeftSub⟩ := hSubDisc (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨h4, hh4, hRightSub⟩ := hSubDisc (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨h5, hh5, hBotSup⟩ := hSupDisc (Or.inl rfl)
  obtain ⟨h6, hh6, hTopSup⟩ := hSupDisc (Or.inr (Or.inl rfl))
  obtain ⟨h7, hh7, hLeftSup⟩ := hSupDisc (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨h8, hh8, hRightSup⟩ := hSupDisc (Or.inr (Or.inr (Or.inr rfl)))
  let h₀ : ℝ := min (min (min h1 h2) (min h3 h4)) (min (min h5 h6) (min h7 h8))
  have hh₀ : 0 < h₀ := lt_min (lt_min (lt_min hh1 hh2) (lt_min hh3 hh4)) (lt_min (lt_min hh5 hh6) (lt_min hh7 hh8))
  refine existsUnique_inverseHeight_dirichlet_of_discrete_barriers ht hy hclo hchi hMt hφCont
    ⟨h₀, hh₀, fun M N hhtLe hhyLe => ?_⟩
  let ht_g : ℝ := (t₂ - t₁) / ((M + 2 : ℕ) : ℝ)
  let hy_g : ℝ := (y₂ - y₁) / ((N + 2 : ℕ) : ℝ)
  have hhtPos : 0 < ht_g := div_pos (sub_pos.mpr ht) (by positivity)
  have hhyPos : 0 < hy_g := div_pos (sub_pos.mpr hy) (by positivity)
  let pt (i : Fin (M + 3)) (j : Fin (N + 3)) : ℝ × ℝ := (t₁ + (i.val : ℝ) * ht_g, y₁ + (j.val : ℝ) * hy_g)
  have hPtIn (i : Fin (M + 3)) (j : Fin (N + 3)) : pt i j ∈ R_cl := by
    have hiLe : (i.val : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hjLe : (j.val : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hMt1 : (i.val : ℝ) * ht_g ≤ t₂ - t₁ :=
      (mul_le_mul_of_nonneg_right hiLe hhtPos.le).trans_eq (by dsimp only [ht_g]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne'])
    have hMy1 : (j.val : ℝ) * hy_g ≤ y₂ - y₁ :=
      (mul_le_mul_of_nonneg_right hjLe hhyPos.le).trans_eq (by dsimp only [hy_g]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne'])
    exact ⟨⟨by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hhtPos.le], by linarith only [hMt1]⟩,
      ⟨by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hhyPos.le], by linarith only [hMy1]⟩⟩
  have hBdryCoord (i : Fin (M + 3)) (j : Fin (N + 3)) (hB : isGridBoundary i j) :
      (pt i j).1 = t₁ ∨ (pt i j).1 = t₂ ∨ (pt i j).2 = y₁ ∨ (pt i j).2 = y₂ := by
    rcases hB with hi0 | hiL | hj0 | hjL
    · left; dsimp only [pt]; rw [hi0]; simp
    · right; left; dsimp only [pt, ht_g]; rw [hiL]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
    · right; right; left; dsimp only [pt]; rw [hj0]; simp
    · right; right; right; dsimp only [pt, hy_g]; rw [hjL]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
  let φ_g : GridFn (M + 1) (N + 1) := fun i j => φ (pt i j)
  constructor
  · -- Admissible extension: `φ_g` itself!
    refine ⟨φ_g, fun _ _ _ => rfl, fun i j => ?_⟩
    unfold discDy; apply div_neg_of_neg_of_pos _ hhyPos
    have hLt : (pt i j.castSucc).2 < (pt i j.succ).2 := by
      dsimp only [pt]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; linarith only [hhyPos]
    exact sub_neg.mpr (hφAnti _ (hPtIn i j.castSucc).1 _ (hPtIn i j.castSucc).2 _ (hPtIn i j.succ).2 hLt)
  · intro u huAdm huEL
    have hLe1 := hhtLe.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hLe2 := hhtLe.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hLe3 := hhtLe.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hLe4 := hhtLe.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hLe5 := hhtLe.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hLe6 := hhtLe.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hLe7 := hhtLe.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hLe8 := hhtLe.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hLy1 := hhyLe.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hLy2 := hhyLe.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hLy3 := hhyLe.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hLy4 := hhyLe.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hLy5 := hhyLe.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hLy6 := hhyLe.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hLy7 := hhyLe.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hLy8 := hhyLe.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    obtain ⟨hBS_dy, hBS_el⟩ := hBotSub M N hLe1 hLy1
    obtain ⟨hTS_dy, hTS_el⟩ := hTopSub M N hLe2 hLy2
    obtain ⟨hLS_dy, hLS_el⟩ := hLeftSub M N hLe3 hLy3
    obtain ⟨hRS_dy, hRS_el⟩ := hRightSub M N hLe4 hLy4
    obtain ⟨hBP_dy, hBP_el⟩ := hBotSup M N hLe5 hLy5
    obtain ⟨hTP_dy, hTP_el⟩ := hTopSup M N hLe6 hLy6
    obtain ⟨hLP_dy, hLP_el⟩ := hLeftSup M N hLe7 hLy7
    obtain ⟨hRP_dy, hRP_el⟩ := hRightSup M N hLe8 hLy8
    -- Compare `u` against all 8 discrete barriers!
    have hCmpSub {W : ℝ × ℝ → ℝ} (hW : W ∈ ({W_bot_sub, W_top_sub, W_left_sub, W_right_sub} : Set (ℝ × ℝ → ℝ)))
        (hDy : ∀ i j, c_lo ≤ -discDy hy_g (fun a b => W (pt a b)) i j ∧ -discDy hy_g (fun a b => W (pt a b)) i j ≤ c_hi)
        (hEL : ∀ i j, 0 ≤ discEL ht_g hy_g (fun a b => W (pt a b)) i j) :
        ∀ i j, W (pt i j) ≤ u i j :=
      discEL_comparison hhtPos hhyPos
        (fun i j => by linarith only [(hDy i j).1, hclo]) huAdm.2
        (fun i j hB => by rw [huAdm.1 i j hB]; exact (hSubSpec W hW).2.2.2 _ (hPtIn i j) (hBdryCoord i j hB))
        hEL (fun i j => (huEL i j).le)
    have hCmpSup {W : ℝ × ℝ → ℝ} (hW : W ∈ ({W_bot_sup, W_top_sup, W_left_sup, W_right_sup} : Set (ℝ × ℝ → ℝ)))
        (hDy : ∀ i j, c_lo ≤ -discDy hy_g (fun a b => W (pt a b)) i j ∧ -discDy hy_g (fun a b => W (pt a b)) i j ≤ c_hi)
        (hEL : ∀ i j, discEL ht_g hy_g (fun a b => W (pt a b)) i j ≤ 0) :
        ∀ i j, u i j ≤ W (pt i j) :=
      discEL_comparison hhtPos hhyPos
        huAdm.2 (fun i j => by linarith only [(hDy i j).1, hclo])
        (fun i j hB => by rw [huAdm.1 i j hB]; exact (hSupSpec W hW).2.2.2 _ (hPtIn i j) (hBdryCoord i j hB))
        (fun i j => (huEL i j).ge) hEL
    have hU_ge_bot := hCmpSub (Or.inl rfl) hBS_dy hBS_el
    have hU_ge_top := hCmpSub (Or.inr (Or.inl rfl)) hTS_dy hTS_el
    have hU_ge_left := hCmpSub (Or.inr (Or.inr (Or.inl rfl))) hLS_dy hLS_el
    have hU_ge_right := hCmpSub (Or.inr (Or.inr (Or.inr rfl))) hRS_dy hRS_el
    have hU_le_bot := hCmpSup (Or.inl rfl) hBP_dy hBP_el
    have hU_le_top := hCmpSup (Or.inr (Or.inl rfl)) hTP_dy hTP_el
    have hU_le_left := hCmpSup (Or.inr (Or.inr (Or.inl rfl))) hLP_dy hLP_el
    have hU_le_right := hCmpSup (Or.inr (Or.inr (Or.inr rfl))) hRP_dy hRP_el
    -- Helper: MVT bound `|discDt ht_g W_g i j| ≤ M_t` from `|fderiv W · (1, 0)| ≤ M_t`!
    have hDtOfSlope {W : ℝ × ℝ → ℝ} (hW : ContDiffOn ℝ 2 W Ω_W)
        (hSl : ∀ p ∈ R_cl, |fderiv ℝ W p (1, 0)| ≤ M_t) (i : Fin (M + 2)) (j : Fin (N + 3)) :
        |discDt ht_g (fun a b => W (pt a b)) i j| ≤ M_t := by
      let t_i : ℝ := (pt i.castSucc j).1
      let y_j : ℝ := (pt i.castSucc j).2
      have hSeg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (t_i + s * ht_g, y_j) ∈ R_cl := by
        refine ⟨⟨by linarith only [(hPtIn i.castSucc j).1.1, mul_nonneg hs.1 hhtPos.le], ?_⟩, (hPtIn i.castSucc j).2⟩
        have h1 := (hPtIn i.succ j).1.2
        have hEq : (pt i.succ j).1 = t_i + ht_g := by dsimp only [pt, t_i]; simp only [Fin.val_succ, Fin.coe_castSucc]; push_cast; ring
        rw [hEq] at h1; nlinarith only [h1, hs.2, hhtPos]
      have hDer (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
          HasDerivAt (fun τ : ℝ => W (t_i + τ * ht_g, y_j)) (ht_g * fderiv ℝ W (t_i + s * ht_g, y_j) (1, 0)) s := by
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hd1 := ((hW.contDiffAt (hΩW.mem_nhds (hRSub (hSeg s hs)))).differentiableAt (by norm_num)).hasFDerivAt
        have hd2 : HasDerivAt (fun τ : ℝ => (t_i + τ * ht_g, y_j)) (ht_g, 0) s :=
          (show HasDerivAt (fun τ : ℝ => t_i + τ * ht_g) ht_g s by
            simpa using ((hasDerivAt_id s).mul_const ht_g).const_add t_i).prodMk (hasDerivAt_const s y_j)
        have hC := hd1.comp_hasDerivAt s hd2
        have hEqV : (ht_g, (0 : ℝ)) = ht_g • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
        rw [hEqV, ContinuousLinearMap.map_smul, smul_eq_mul] at hC; exact hC
      have hW1C : ContinuousOn (fun p => fderiv ℝ W p (1, 0)) R_cl :=
        ((hW.continuousOn_fderiv_of_isOpen hΩW (by norm_num)).clm_apply continuousOn_const).mono hRSub
      have hCont : ContinuousOn (fun s : ℝ => ht_g * fderiv ℝ W (t_i + s * ht_g, y_j) (1, 0)) (Icc 0 1) :=
        continuousOn_const.mul (hW1C.comp ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).prodMk continuousOn_const) hSeg)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hDer (hCont.intervalIntegrable_of_Icc zero_le_one)
      rw [intervalIntegral.integral_const_mul] at hFTC; simp only [one_mul, zero_mul, add_zero] at hFTC
      have hEq1 : discDt ht_g (fun a b => W (pt a b)) i j = ∫ s in (0 : ℝ)..1, fderiv ℝ W (t_i + s * ht_g, y_j) (1, 0) := by
        unfold discDt
        have hEnd : W (t_i + ht_g, y_j) - W (t_i, y_j) = W (pt i.succ j) - W (pt i.castSucc j) := by
          dsimp only [pt, t_i, y_j]; congr 2; congr 1; simp only [Fin.val_succ, Fin.coe_castSucc]; push_cast; ring
        rw [hEnd] at hFTC
        have hQ := congr_arg (fun x => x / ht_g) hFTC
        rw [mul_div_cancel_left₀ _ hhtPos.ne'] at hQ; exact hQ.symm
      rw [hEq1]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      have hI : IntervalIntegrable (fun s : ℝ => fderiv ℝ W (t_i + s * ht_g, y_j) (1, 0)) volume 0 1 :=
        (hW1C.comp ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).prodMk continuousOn_const) hSeg).intervalIntegrable_of_Icc zero_le_one
      have hM := intervalIntegral.integral_mono_on zero_le_one hI.abs (intervalIntegrable_const (μ := volume) (c := M_t))
        fun s hs => hSl _ (hSeg s hs)
      simpa using hM
    constructor
    · -- Boundary bounds on `-discDy hy_g u i j`:
      intro i j hB
      rcases hB with hi0 | hiL | hj0 | hjL
      · -- `i = 0` (`t = t₁`):
        have hi : i = 0 := Fin.ext hi0; subst hi
        unfold discDy
        rw [huAdm.1 0 j.succ (Or.inl rfl), huAdm.1 0 j.castSucc (Or.inl rfl)]
        have hV := hφVert t₁ (Or.inl rfl) _ (hPtIn 0 j.castSucc).2 _ (hPtIn 0 j.succ).2
          (by dsimp only [pt]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; linarith only [hhyPos])
        have hDiffY : (pt 0 j.succ).2 - (pt 0 j.castSucc).2 = hy_g := by
          dsimp only [pt]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; ring
        have hT0 : (pt 0 j.castSucc).1 = t₁ := by dsimp only [pt]; simp
        have hT1 : (pt 0 j.succ).1 = t₁ := by dsimp only [pt]; simp
        rw [hDiffY] at hV
        change c_lo ≤ -((φ_g 0 j.succ - φ_g 0 j.castSucc) / hy_g) ∧ -((φ_g 0 j.succ - φ_g 0 j.castSucc) / hy_g) ≤ c_hi
        have hEq0 : φ_g 0 j.castSucc = φ (t₁, (pt 0 j.castSucc).2) := by dsimp only [φ_g]; rw [← hT0]
        have hEq1 : φ_g 0 j.succ = φ (t₁, (pt 0 j.succ).2) := by dsimp only [φ_g]; rw [← hT1]
        rw [hEq0, hEq1, ← neg_div, neg_sub]
        exact ⟨(le_div_iff₀ hhyPos).mpr hV.1, (div_le_iff₀ hhyPos).mpr hV.2⟩
      · -- `i = Fin.last (M + 2)` (`t = t₂`):
        have hi : i = Fin.last (M + 2) := Fin.ext hiL; subst hi
        unfold discDy
        rw [huAdm.1 (Fin.last (M + 2)) j.succ (Or.inr (Or.inl rfl)),
          huAdm.1 (Fin.last (M + 2)) j.castSucc (Or.inr (Or.inl rfl))]
        have hV := hφVert t₂ (Or.inr rfl) _ (hPtIn (Fin.last (M + 2)) j.castSucc).2 _ (hPtIn (Fin.last (M + 2)) j.succ).2
          (by dsimp only [pt]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; linarith only [hhyPos])
        have hDiffY : (pt (Fin.last (M + 2)) j.succ).2 - (pt (Fin.last (M + 2)) j.castSucc).2 = hy_g := by
          dsimp only [pt]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; ring
        have hT2 : (pt (Fin.last (M + 2)) j.castSucc).1 = t₂ := by
          simp only [pt, ht_g, Fin.val_last]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
        have hT2' : (pt (Fin.last (M + 2)) j.succ).1 = t₂ := by
          simp only [pt, ht_g, Fin.val_last]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
        rw [hDiffY] at hV
        change c_lo ≤ -((φ_g (Fin.last (M + 2)) j.succ - φ_g (Fin.last (M + 2)) j.castSucc) / hy_g) ∧
          -((φ_g (Fin.last (M + 2)) j.succ - φ_g (Fin.last (M + 2)) j.castSucc) / hy_g) ≤ c_hi
        have hEq0 : φ_g (Fin.last (M + 2)) j.castSucc = φ (t₂, (pt (Fin.last (M + 2)) j.castSucc).2) := by
          dsimp only [φ_g]; rw [← hT2]
        have hEq1 : φ_g (Fin.last (M + 2)) j.succ = φ (t₂, (pt (Fin.last (M + 2)) j.succ).2) := by
          dsimp only [φ_g]; rw [← hT2']
        rw [hEq0, hEq1, ← neg_div, neg_sub]
        exact ⟨(le_div_iff₀ hhyPos).mpr hV.1, (div_le_iff₀ hhyPos).mpr hV.2⟩
      · -- `j = 0` (bottom edge `y = y₁`):
        have hj : j = 0 := Fin.ext hj0; subst hj
        have hPt0 : pt i (0 : Fin (N + 2)).castSucc = ((pt i 0).1, y₁) := by ext <;> simp [pt]
        have hU0 : u i (0 : Fin (N + 2)).castSucc = φ ((pt i 0).1, y₁) := by
          rw [huAdm.1 i (0 : Fin (N + 2)).castSucc (Or.inr (Or.inr (Or.inl rfl)))]
          change φ (pt i (0 : Fin (N + 2)).castSucc) = _; rw [hPt0]
        have hBot1 := (hTouchBot (pt i 0).1 (hPtIn i 0).1).1
        have hBot2 := (hTouchBot (pt i 0).1 (hPtIn i 0).1).2
        have hLo : -discDy hy_g (fun a b => W_bot_sup (pt a b)) i 0 ≤ -discDy hy_g u i 0 := by
          unfold discDy; rw [← neg_div, ← neg_div, neg_sub, neg_sub]
          apply div_le_div_of_nonneg_right _ hhyPos.le
          dsimp only; rw [hU0, hPt0, hBot2]; linarith only [hU_le_bot i (0 : Fin (N + 2)).succ]
        have hHi : -discDy hy_g u i 0 ≤ -discDy hy_g (fun a b => W_bot_sub (pt a b)) i 0 := by
          unfold discDy; rw [← neg_div, ← neg_div, neg_sub, neg_sub]
          apply div_le_div_of_nonneg_right _ hhyPos.le
          dsimp only; rw [hU0, hPt0, hBot1]; linarith only [hU_ge_bot i (0 : Fin (N + 2)).succ]
        exact ⟨(hBP_dy i 0).1.trans hLo, hHi.trans (hBS_dy i 0).2⟩
      · -- `j = Fin.last (N + 1)` (top edge `y = y₂`):
        have hj : j = Fin.last (N + 1) := Fin.ext hjL; subst hj
        have hLast : (Fin.last (N + 1)).succ = Fin.last (N + 2) := by ext; simp
        have hPt2 : pt i (Fin.last (N + 1)).succ = ((pt i 0).1, y₂) := by
          ext; · simp [pt]
          · simp only [hLast, pt, Fin.val_last, hy_g]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
        have hU2 : u i (Fin.last (N + 1)).succ = φ ((pt i 0).1, y₂) := by
          rw [hLast, huAdm.1 i (Fin.last (N + 2)) (Or.inr (Or.inr (Or.inr rfl)))]
          change φ (pt i (Fin.last (N + 2))) = _; rw [← hLast, hPt2]
        have hTop1 := (hTouchTop (pt i 0).1 (hPtIn i 0).1).1
        have hTop2 := (hTouchTop (pt i 0).1 (hPtIn i 0).1).2
        have hLo : -discDy hy_g (fun a b => W_top_sub (pt a b)) i (Fin.last (N + 1)) ≤
            -discDy hy_g u i (Fin.last (N + 1)) := by
          unfold discDy; rw [← neg_div, ← neg_div, neg_sub, neg_sub]
          apply div_le_div_of_nonneg_right _ hhyPos.le
          dsimp only; rw [hU2, hPt2, hTop1]; linarith only [hU_ge_top i (Fin.last (N + 1)).castSucc]
        have hHi : -discDy hy_g u i (Fin.last (N + 1)) ≤
            -discDy hy_g (fun a b => W_top_sup (pt a b)) i (Fin.last (N + 1)) := by
          unfold discDy; rw [← neg_div, ← neg_div, neg_sub, neg_sub]
          apply div_le_div_of_nonneg_right _ hhyPos.le
          dsimp only; rw [hU2, hPt2, hTop2]; linarith only [hU_le_top i (Fin.last (N + 1)).castSucc]
        exact ⟨(hTS_dy i (Fin.last (N + 1))).1.trans hLo, hHi.trans (hTP_dy i (Fin.last (N + 1))).2⟩
    · -- Boundary bounds on `|discDt ht_g u i j|`:
      intro i j hB
      rcases hB with hi0 | hiL | hj0 | hjL
      · -- `i = 0` (left edge `t = t₁`):
        have hi : i = 0 := Fin.ext hi0; subst hi
        have hPt0 : pt (0 : Fin (M + 2)).castSucc j = (t₁, (pt 0 j).2) := by ext <;> simp [pt]
        have hU0 : u (0 : Fin (M + 2)).castSucc j = φ (t₁, (pt 0 j).2) := by
          rw [huAdm.1 (0 : Fin (M + 2)).castSucc j (Or.inl rfl)]
          change φ (pt (0 : Fin (M + 2)).castSucc j) = _; rw [hPt0]
        have hL1 := (hTouchLeft (pt 0 j).2 (hPtIn 0 j).2).1
        have hL2 := (hTouchLeft (pt 0 j).2 (hPtIn 0 j).2).2
        have hLo : discDt ht_g (fun a b => W_left_sub (pt a b)) 0 j ≤ discDt ht_g u 0 j := by
          unfold discDt; apply div_le_div_of_nonneg_right _ hhtPos.le
          dsimp only; rw [hU0, hPt0, hL1]; linarith only [hU_ge_left (0 : Fin (M + 2)).succ j]
        have hHi : discDt ht_g u 0 j ≤ discDt ht_g (fun a b => W_left_sup (pt a b)) 0 j := by
          unfold discDt; apply div_le_div_of_nonneg_right _ hhtPos.le
          dsimp only; rw [hU0, hPt0, hL2]; linarith only [hU_le_left (0 : Fin (M + 2)).succ j]
        have hS1 := abs_le.mp (hDtOfSlope (hSubSpec W_left_sub (Or.inr (Or.inr (Or.inl rfl)))).1
          (fun p hp => (hLeftSlope p hp).1) 0 j)
        have hS2 := abs_le.mp (hDtOfSlope (hSupSpec W_left_sup (Or.inr (Or.inr (Or.inl rfl)))).1
          (fun p hp => (hLeftSlope p hp).2) 0 j)
        exact abs_le.mpr ⟨hS1.1.trans hLo, hHi.trans hS2.2⟩
      · -- `i = Fin.last (M + 1)` (right edge `t = t₂`):
        have hi : i = Fin.last (M + 1) := Fin.ext hiL; subst hi
        have hLast : (Fin.last (M + 1)).succ = Fin.last (M + 2) := by ext; simp
        have hPt2 : pt (Fin.last (M + 1)).succ j = (t₂, (pt 0 j).2) := by
          ext
          · simp only [hLast, pt, Fin.val_last, ht_g]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
          · simp [pt]
        have hU2 : u (Fin.last (M + 1)).succ j = φ (t₂, (pt 0 j).2) := by
          rw [hLast, huAdm.1 (Fin.last (M + 2)) j (Or.inr (Or.inl rfl))]
          change φ (pt (Fin.last (M + 2)) j) = _; rw [← hLast, hPt2]
        have hR1 := (hTouchRight (pt 0 j).2 (hPtIn 0 j).2).1
        have hR2 := (hTouchRight (pt 0 j).2 (hPtIn 0 j).2).2
        have hLo : discDt ht_g (fun a b => W_right_sup (pt a b)) (Fin.last (M + 1)) j ≤
            discDt ht_g u (Fin.last (M + 1)) j := by
          unfold discDt; apply div_le_div_of_nonneg_right _ hhtPos.le
          dsimp only; rw [hU2, hPt2, hR2]; linarith only [hU_le_right (Fin.last (M + 1)).castSucc j]
        have hHi : discDt ht_g u (Fin.last (M + 1)) j ≤
            discDt ht_g (fun a b => W_right_sub (pt a b)) (Fin.last (M + 1)) j := by
          unfold discDt; apply div_le_div_of_nonneg_right _ hhtPos.le
          dsimp only; rw [hU2, hPt2, hR1]; linarith only [hU_ge_right (Fin.last (M + 1)).castSucc j]
        have hS1 := abs_le.mp (hDtOfSlope (hSupSpec W_right_sup (Or.inr (Or.inr (Or.inr rfl)))).1
          (fun p hp => (hRightSlope p hp).2) (Fin.last (M + 1)) j)
        have hS2 := abs_le.mp (hDtOfSlope (hSubSpec W_right_sub (Or.inr (Or.inr (Or.inr rfl)))).1
          (fun p hp => (hRightSlope p hp).1) (Fin.last (M + 1)) j)
        exact abs_le.mpr ⟨hS1.1.trans hLo, hHi.trans hS2.2⟩
      · -- `j = 0` (`y = y₁`):
        have hj : j = 0 := Fin.ext hj0; subst hj
        unfold discDt
        rw [huAdm.1 i.succ 0 (Or.inr (Or.inr (Or.inl rfl))), huAdm.1 i.castSucc 0 (Or.inr (Or.inr (Or.inl rfl)))]
        have hH := hφHoriz y₁ (Or.inl rfl) _ (hPtIn i.castSucc 0).1 _ (hPtIn i.succ 0).1
          (by dsimp only [pt]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; linarith only [hhtPos])
        have hDiffT : (pt i.succ 0).1 - (pt i.castSucc 0).1 = ht_g := by
          dsimp only [pt]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; ring
        have hY0 : (pt i.castSucc 0).2 = y₁ := by dsimp only [pt]; simp
        have hY1 : (pt i.succ 0).2 = y₁ := by dsimp only [pt]; simp
        rw [hDiffT] at hH
        change |(φ_g i.succ 0 - φ_g i.castSucc 0) / ht_g| ≤ M_t
        have hEq0 : φ_g i.castSucc 0 = φ ((pt i.castSucc 0).1, y₁) := by dsimp only [φ_g]; rw [← hY0]
        have hEq1 : φ_g i.succ 0 = φ ((pt i.succ 0).1, y₁) := by dsimp only [φ_g]; rw [← hY1]
        rw [hEq0, hEq1, abs_div, abs_of_pos hhtPos]
        exact (div_le_iff₀ hhtPos).mpr hH
      · -- `j = Fin.last (N + 2)` (`y = y₂`):
        have hj : j = Fin.last (N + 2) := Fin.ext hjL; subst hj
        unfold discDt
        rw [huAdm.1 i.succ (Fin.last (N + 2)) (Or.inr (Or.inr (Or.inr rfl))),
          huAdm.1 i.castSucc (Fin.last (N + 2)) (Or.inr (Or.inr (Or.inr rfl)))]
        have hH := hφHoriz y₂ (Or.inr rfl) _ (hPtIn i.castSucc (Fin.last (N + 2))).1 _ (hPtIn i.succ (Fin.last (N + 2))).1
          (by dsimp only [pt]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; linarith only [hhtPos])
        have hDiffT : (pt i.succ (Fin.last (N + 2))).1 - (pt i.castSucc (Fin.last (N + 2))).1 = ht_g := by
          dsimp only [pt]; simp only [Fin.coe_castSucc, Fin.val_succ]; push_cast; ring
        have hY2 : (pt i.castSucc (Fin.last (N + 2))).2 = y₂ := by
          simp only [pt, hy_g, Fin.val_last]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
        have hY2' : (pt i.succ (Fin.last (N + 2))).2 = y₂ := by
          simp only [pt, hy_g, Fin.val_last]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
        rw [hDiffT] at hH
        change |(φ_g i.succ (Fin.last (N + 2)) - φ_g i.castSucc (Fin.last (N + 2))) / ht_g| ≤ M_t
        have hEq0 : φ_g i.castSucc (Fin.last (N + 2)) = φ ((pt i.castSucc (Fin.last (N + 2))).1, y₂) := by
          dsimp only [φ_g]; rw [← hY2]
        have hEq1 : φ_g i.succ (Fin.last (N + 2)) = φ ((pt i.succ (Fin.last (N + 2))).1, y₂) := by
          dsimp only [φ_g]; rw [← hY2']
        rw [hEq0, hEq1, abs_div, abs_of_pos hhtPos]
        exact (div_le_iff₀ hhtPos).mpr hH

/-! ### Part 2: Weak Divergence-Form Equations from `C²`, Interior `C^{2, α}`, and `C²` Difference Bound -/

/-- Exact 2D integration by parts on `Metric.ball p₀ r` for a `C¹` function `f` on `Ω ⊇ closedBall p₀ r`
against any smooth compactly supported test function `ψ ∈ C^∞_c(ball p₀ r)`. -/
lemma ibp_ball_dir {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {p₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hClosSub : Metric.closedBall p₀ r ⊆ Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ)
    (hSub : tsupport ψ ⊆ Metric.ball p₀ r) :
    ((∫ p : ℝ × ℝ, fderiv ℝ f p (1, 0) * ψ p) = -(∫ p : ℝ × ℝ, f p * fderiv ℝ ψ p (1, 0))) ∧
    ((∫ p : ℝ × ℝ, fderiv ℝ f p (0, 1) * ψ p) = -(∫ p : ℝ × ℝ, f p * fderiv ℝ ψ p (0, 1))) := by
  let B : Set (ℝ × ℝ) := Metric.closedBall p₀ r
  have hBEq : B = Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Icc (p₀.2 - r) (p₀.2 + r) := by
    ext q; simp only [B, Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le, Set.mem_prod, Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hBComp : IsCompact B := isCompact_closedBall p₀ r
  have hftC : ContinuousOn (fun p => fderiv ℝ f p (1, 0)) Ω :=
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hfyC : ContinuousOn (fun p => fderiv ℝ f p (0, 1)) Ω :=
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hψtC : Continuous (fun p => fderiv ℝ ψ p (1, 0)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψyC : Continuous (fun p => fderiv ℝ ψ p (0, 1)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hEndZero {q : ℝ × ℝ} (hq : q ∉ Metric.ball p₀ r) : ψ q = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hq (hSub h)
  have hOutZero (g : ℝ × ℝ → ℝ) {v : ℝ × ℝ} :
      (∫ p : ℝ × ℝ, g p * ψ p) = ∫ p in B, g p * ψ p :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [hEndZero fun h => hp (Metric.ball_subset_closedBall h), mul_zero]).symm
  have hOutZeroD (g : ℝ × ℝ → ℝ) (v : ℝ × ℝ) :
      (∫ p : ℝ × ℝ, g p * fderiv ℝ ψ p v) = ∫ p in B, g p * fderiv ℝ ψ p v :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hp (Metric.ball_subset_closedBall (hSub (tsupport_fderiv_subset ℝ h)))
      rw [h0]; simp).symm
  have hBdryT (y : ℝ) : ψ (p₀.1 + r, y) = 0 ∧ ψ (p₀.1 - r, y) = 0 := by
    constructor <;> apply hEndZero <;> rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, not_lt]
    · exact le_trans (by rw [show p₀.1 + r - p₀.1 = r by ring, abs_of_pos hr]) (le_max_left _ _)
    · exact le_trans (by rw [show p₀.1 - r - p₀.1 = -r by ring, abs_neg, abs_of_pos hr]) (le_max_left _ _)
  have hBdryY (t : ℝ) : ψ (t, p₀.2 + r) = 0 ∧ ψ (t, p₀.2 - r) = 0 := by
    constructor <;> apply hEndZero <;> rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, not_lt]
    · exact le_trans (by rw [show p₀.2 + r - p₀.2 = r by ring, abs_of_pos hr]) (le_max_right _ _)
    · exact le_trans (by rw [show p₀.2 - r - p₀.2 = -r by ring, abs_neg, abs_of_pos hr]) (le_max_right _ _)
  have hProd (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F B) :
      (∫ p in B, F p) = ∫ y in (p₀.2 - r)..(p₀.2 + r), ∫ t in (p₀.1 - r)..(p₀.1 + r), F (t, y) := by
    rw [hBEq] at hF ⊢
    unfold IntegrableOn at hF
    change (∫ p, F p ∂(volume.restrict (Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Icc (p₀.2 - r) (p₀.2 + r)))) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hF ⊢
    rw [MeasureTheory.integral_prod_symm F hF]
    rw [intervalIntegral.integral_of_le (by linarith only [hr]), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [intervalIntegral.integral_of_le (by linarith only [hr]), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hProdY (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F B) :
      (∫ p in B, F p) = ∫ t in (p₀.1 - r)..(p₀.1 + r), ∫ y in (p₀.2 - r)..(p₀.2 + r), F (t, y) := by
    rw [hBEq] at hF ⊢
    unfold IntegrableOn at hF
    change (∫ p, F p ∂(volume.restrict (Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Icc (p₀.2 - r) (p₀.2 + r)))) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hF ⊢
    rw [MeasureTheory.integral_prod F hF]
    rw [intervalIntegral.integral_of_le (by linarith only [hr]), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [intervalIntegral.integral_of_le (by linarith only [hr]), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hMemB {t y : ℝ} (ht : t ∈ Icc (p₀.1 - r) (p₀.1 + r)) (hy : y ∈ Icc (p₀.2 - r) (p₀.2 + r)) :
      (t, y) ∈ Metric.closedBall p₀ r := by
    change (t, y) ∈ B; rw [hBEq]; exact ⟨ht, hy⟩
  constructor
  · rw [hOutZero _ (v := (1, 0)), hOutZeroD _ (1, 0)]
    have hI1 : IntegrableOn (fun p => fderiv ℝ f p (1, 0) * ψ p) B :=
      ((hftC.mono hClosSub).mul hψ.continuous.continuousOn).integrableOn_compact hBComp
    have hI2 : IntegrableOn (fun p => f p * fderiv ℝ ψ p (1, 0)) B :=
      ((hf.continuousOn.mono hClosSub).mul hψtC.continuousOn).integrableOn_compact hBComp
    rw [hProd _ hI1, hProd _ hI2, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith only [hr])] at hy
    have hLine (t : ℝ) (ht : t ∈ Set.uIcc (p₀.1 - r) (p₀.1 + r)) :
        HasDerivAt (fun s => f (s, y) * ψ (s, y))
          (fderiv ℝ f (t, y) (1, 0) * ψ (t, y) + f (t, y) * fderiv ℝ ψ (t, y) (1, 0)) t := by
      rw [Set.uIcc_of_le (by linarith only [hr])] at ht
      have hp : (t, y) ∈ Ω := hClosSub (hMemB ht hy)
      have h1 := (((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
      have h2 := ((hψ.differentiable (by simp) (t, y)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
      exact h1.mul h2
    have hC1 : IntervalIntegrable (fun t => fderiv ℝ f (t, y) (1, 0) * ψ (t, y)) volume (p₀.1 - r) (p₀.1 + r) :=
      (((hftC.mono hClosSub).mul hψ.continuous.continuousOn).comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht => hMemB ht hy).intervalIntegrable_of_Icc (by linarith only [hr])
    have hC2 : IntervalIntegrable (fun t => f (t, y) * fderiv ℝ ψ (t, y) (1, 0)) volume (p₀.1 - r) (p₀.1 + r) :=
      (((hf.continuousOn.mono hClosSub).mul hψtC.continuousOn).comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht => hMemB ht hy).intervalIntegrable_of_Icc (by linarith only [hr])
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hLine (hC1.add hC2)
    rw [intervalIntegral.integral_add hC1 hC2, (hBdryT y).1, (hBdryT y).2] at hFTC
    linarith only [hFTC]
  · rw [hOutZero _ (v := (0, 1)), hOutZeroD _ (0, 1)]
    have hI1 : IntegrableOn (fun p => fderiv ℝ f p (0, 1) * ψ p) B :=
      ((hfyC.mono hClosSub).mul hψ.continuous.continuousOn).integrableOn_compact hBComp
    have hI2 : IntegrableOn (fun p => f p * fderiv ℝ ψ p (0, 1)) B :=
      ((hf.continuousOn.mono hClosSub).mul hψyC.continuousOn).integrableOn_compact hBComp
    rw [hProdY _ hI1, hProdY _ hI2, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith only [hr])] at ht
    have hLine (y : ℝ) (hy : y ∈ Set.uIcc (p₀.2 - r) (p₀.2 + r)) :
        HasDerivAt (fun s => f (t, s) * ψ (t, s))
          (fderiv ℝ f (t, y) (0, 1) * ψ (t, y) + f (t, y) * fderiv ℝ ψ (t, y) (0, 1)) y := by
      rw [Set.uIcc_of_le (by linarith only [hr])] at hy
      have hp : (t, y) ∈ Ω := hClosSub (hMemB ht hy)
      have h1 := (((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt y
        ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))
      have h2 := ((hψ.differentiable (by simp) (t, y)).hasFDerivAt).comp_hasDerivAt y
        ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))
      exact h1.mul h2
    have hC1 : IntervalIntegrable (fun y => fderiv ℝ f (t, y) (0, 1) * ψ (t, y)) volume (p₀.2 - r) (p₀.2 + r) :=
      (((hfyC.mono hClosSub).mul hψ.continuous.continuousOn).comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy => hMemB ht hy).intervalIntegrable_of_Icc (by linarith only [hr])
    have hC2 : IntervalIntegrable (fun y => f (t, y) * fderiv ℝ ψ (t, y) (0, 1)) volume (p₀.2 - r) (p₀.2 + r) :=
      (((hf.continuousOn.mono hClosSub).mul hψyC.continuousOn).comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy => hMemB ht hy).intervalIntegrable_of_Icc (by linarith only [hr])
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hLine (hC1.add hC2)
    rw [intervalIntegral.integral_add hC1 hC2, (hBdryY t).1, (hBdryY t).2] at hFTC
    linarith only [hFTC]

set_option maxHeartbeats 800000 in
/-- Any `C²` classical solution `F` of `SatisfiesInverseHeightEquation` with `F_y < 0` on
`Ω ⊇ closedBall p₀ r` satisfies the weak Euler–Lagrange equation on `Metric.ball p₀ r`. -/
theorem inverseHeight_weakEL_of_C2 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {p₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hClosSub : Metric.closedBall p₀ r ⊆ Ω)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    (hPDE : ∀ p ∈ Ω, SatisfiesInverseHeightEquation F p)
    (hFyNeg : ∀ p ∈ Ω, inverseHeightPartialY F p < 0)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ)
    (hSub : tsupport ψ ⊆ Metric.ball p₀ r) :
    (∫ p : ℝ × ℝ, (fderiv ℝ F p (1, 0) * fderiv ℝ ψ p (1, 0) +
      inverseHeightFlux (fderiv ℝ F p (0, 1)) * fderiv ℝ ψ p (0, 1))) = 0 := by
  have hFtCD1 : ContDiffOn ℝ 1 (fun p => fderiv ℝ F p (1, 0)) Ω :=
    (hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hFyCD1 : ContDiffOn ℝ 1 (fun p => fderiv ℝ F p (0, 1)) Ω :=
    (hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hFyEq (p : ℝ × ℝ) (hp : p ∈ Ω) : fderiv ℝ F p (0, 1) = inverseHeightPartialY F p :=
    (inverseHeightPartialY_eq_fderiv ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num))).symm
  have hFluxCD1 : ContDiffOn ℝ 1 (fun p => inverseHeightFlux (fderiv ℝ F p (0, 1))) Ω := by
    intro p hp
    have hNe : fderiv ℝ F p (0, 1) ≠ 0 := by rw [hFyEq p hp]; exact (hFyNeg p hp).ne
    have h1 : ContDiffAt ℝ 1 inverseHeightFlux (fderiv ℝ F p (0, 1)) := by
      have hEq : inverseHeightFlux = fun x : ℝ => -(Real.pi ^ 2 / 3) * (x⁻¹ ^ 3) := funext fun x => by
        unfold inverseHeightFlux; rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, inv_pow]
      rw [hEq]
      exact contDiffAt_const.mul ((contDiffAt_id.inv hNe).pow 3)
    exact (h1.comp p (hFyCD1.contDiffAt (hΩ.mem_nhds hp))).contDiffWithinAt
  have hIBP1 := (ibp_ball_dir hΩ hr hClosSub hFtCD1 hψ hComp hSub).1
  have hIBP2 := (ibp_ball_dir hΩ hr hClosSub hFluxCD1 hψ hComp hSub).2
  have hIntOfComp {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω) {φ : ℝ × ℝ → ℝ}
      (hφC : Continuous φ) (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ Metric.ball p₀ r) :
      Integrable (fun p : ℝ × ℝ => g p * φ p) volume := by
    have hOn : IntegrableOn (fun p => g p * φ p) (tsupport φ) :=
      ((hg.mono (hφSub.trans (Metric.ball_subset_closedBall.trans hClosSub))).mul hφC.continuousOn).integrableOn_compact
        hφComp.isCompact
    refine ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport φ
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  have hψtC : Continuous (fun p => fderiv ℝ ψ p (1, 0)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψyC : Continuous (fun p => fderiv ℝ ψ p (0, 1)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI1 := hIntOfComp hFtCD1.continuousOn hψtC
    ((hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (1, 0)).map_zero)
    ((tsupport_fderiv_subset ℝ).trans' (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0]) (isClosed_tsupport _)) |>.trans hSub)
  have hI2 := hIntOfComp hFluxCD1.continuousOn hψyC
    ((hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (0, 1)).map_zero)
    ((tsupport_fderiv_subset ℝ).trans' (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0]) (isClosed_tsupport _)) |>.trans hSub)
  have hJ1 := hIntOfComp (((hFtCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))))
    hψ.continuous hComp hSub
  have hJ2 := hIntOfComp (((hFluxCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))))
    hψ.continuous hComp hSub
  rw [integral_add hI1 hI2]
  have hSumZero : (∫ p : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p (1, 0) * ψ p) +
      (∫ p : ℝ × ℝ, fderiv ℝ (fun q => inverseHeightFlux (fderiv ℝ F q (0, 1))) p (0, 1) * ψ p) = 0 := by
    rw [← integral_add hJ1 hJ2]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ Metric.ball p₀ r
    · have hpΩ : p ∈ Ω := hClosSub (Metric.ball_subset_closedBall hp)
      have hSecT : fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p (1, 0) = inverseHeightSecondT F p := by
        have hNear : deriv (fun s => F (s, p.2)) =ᶠ[𝓝 p.1] fun t => fderiv ℝ F (t, p.2) (1, 0) := by
          filter_upwards [(hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hpΩ] with t ht'
          exact ((((hF.contDiffAt (hΩ.mem_nhds ht')).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t p.2))).deriv
        unfold inverseHeightSecondT; rw [hNear.deriv_eq]
        exact ((((hFtCD1.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv.symm
      have hSecY : fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (0, 1) = inverseHeightSecondY F p := by
        have hNear : deriv (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun y => fderiv ℝ F (p.1, y) (0, 1) := by
          filter_upwards [(hΩ.preimage (continuous_const.prodMk continuous_id)).mem_nhds hpΩ] with y hy'
          exact ((((hF.contDiffAt (hΩ.mem_nhds hy')).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt y
            ((hasDerivAt_const y p.1).prodMk (hasDerivAt_id y))).deriv
        unfold inverseHeightSecondY; rw [hNear.deriv_eq]
        exact ((((hFyCD1.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm
      have hFluxD : fderiv ℝ (fun q => inverseHeightFlux (fderiv ℝ F q (0, 1))) p (0, 1) =
          Real.pi ^ 2 * (inverseHeightPartialY F p)⁻¹ ^ 4 * inverseHeightSecondY F p := by
        have hNe : fderiv ℝ F p (0, 1) ≠ 0 := by rw [hFyEq p hpΩ]; exact (hFyNeg p hpΩ).ne
        have h1 := hasDerivAt_inverseHeightFlux hNe
        have h2 := ((hFyCD1.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt one_ne_zero).hasFDerivAt
        have h3 := (h1.hasFDerivAt.comp p h2).fderiv
        change fderiv ℝ (inverseHeightFlux ∘ fun q => fderiv ℝ F q (0, 1)) p (0, 1) = _
        rw [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm, hFyEq p hpΩ, hSecY]
      dsimp only
      rw [hSecT, hFluxD, ← add_mul, hPDE p hpΩ, zero_mul]; rfl
    · have h0 : ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hSub h)
      simp [h0]
  linarith only [hIBP1, hIBP2, hSumZero]

set_option maxHeartbeats 800000 in
/-- Weak divergence-form elliptic equations for `F_y`, `F_t`, and `F - G` derived directly from
`ContDiffOn ℝ 2` classical solutions (using Schwarz symmetry; no `C³` regularity required!). -/
theorem inverseHeight_weakDivElliptic_of_C2 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {p₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hClosSub : Metric.closedBall p₀ r ⊆ Ω)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    (hPDE : ∀ p ∈ Ω, SatisfiesInverseHeightEquation F p)
    (hFyNeg : ∀ p ∈ Ω, inverseHeightPartialY F p < 0) :
    let F_t : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (1, 0)
    let F_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (0, 1)
    let a : ℝ × ℝ → ℝ := fun p => Real.pi ^ 2 / (F_y p) ^ 4
    IsWeakDivEllipticRHS (Metric.ball p₀ r) a (fun _ => 0) (fun _ => 0) F_y
      (fun p => fderiv ℝ F_y p (1, 0)) (fun p => fderiv ℝ F_y p (0, 1)) ∧
    IsWeakDivEllipticRHS (Metric.ball p₀ r) a (fun _ => 0) (fun _ => 0) F_t
      (fun p => fderiv ℝ F_t p (1, 0)) (fun p => fderiv ℝ F_t p (0, 1)) := by
  intro F_t F_y a
  have hFtCD1 : ContDiffOn ℝ 1 F_t Ω := (hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hFyCD1 : ContDiffOn ℝ 1 F_y Ω := (hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hFyEq (p : ℝ × ℝ) (hp : p ∈ Ω) : F_y p = inverseHeightPartialY F p :=
    (inverseHeightPartialY_eq_fderiv ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num))).symm
  have hFluxCD1 : ContDiffOn ℝ 1 (fun p => inverseHeightFlux (F_y p)) Ω := by
    intro p hp
    have hNe : F_y p ≠ 0 := by rw [hFyEq p hp]; exact (hFyNeg p hp).ne
    have h1 : ContDiffAt ℝ 1 inverseHeightFlux (F_y p) := by
      have hEq : inverseHeightFlux = fun x : ℝ => -(Real.pi ^ 2 / 3) * (x⁻¹ ^ 3) := funext fun x => by
        unfold inverseHeightFlux; rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, inv_pow]
      rw [hEq]
      exact contDiffAt_const.mul ((contDiffAt_id.inv hNe).pow 3)
    exact (h1.comp p (hFyCD1.contDiffAt (hΩ.mem_nhds hp))).contDiffWithinAt
  -- Schwarz symmetry: `∂_y (F_t) = ∂_t (F_y)` everywhere on `Ω`!
  have hSchwarz (p : ℝ × ℝ) (hp : p ∈ Ω) : fderiv ℝ F_t p (0, 1) = fderiv ℝ F_y p (1, 0) := by
    have hSymm := (hF.contDiffAt (hΩ.mem_nhds hp)).isSymmSndFDerivAt (by norm_num)
    have hFD (v w : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ F q v) p w = fderiv ℝ (fderiv ℝ F) p w v := by
      have h1 := ((hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero
      have h2 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p h1.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ F) p w = _
      rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    dsimp only [F_t, F_y]
    rw [hFD (1, 0) (0, 1), hFD (0, 1) (1, 0)]
    exact hSymm (0, 1) (1, 0)
  have hFluxDeriv (p : ℝ × ℝ) (hp : p ∈ Ω) (v : ℝ × ℝ) :
      fderiv ℝ (fun q => inverseHeightFlux (F_y q)) p v = a p * fderiv ℝ F_y p v := by
    have hNe : F_y p ≠ 0 := by rw [hFyEq p hp]; exact (hFyNeg p hp).ne
    have h1 := hasDerivAt_inverseHeightFlux hNe
    have h2 := ((hFyCD1.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    have h3 := (h1.hasFDerivAt.comp p h2).fderiv
    change fderiv ℝ (inverseHeightFlux ∘ F_y) p v = _
    rw [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    dsimp only [a]; rw [inv_pow, div_eq_mul_inv]
  have hMemLpOfCont {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
      (hKSub : K ⊆ Metric.ball p₀ r) : MemLp g 2 (volume.restrict K) := by
    have hSubΩ : K ⊆ Ω := hKSub.trans (Metric.ball_subset_closedBall.trans hClosSub)
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hg.mono hSubΩ).norm).bddAbove
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine MemLp.of_bound ((hg.mono hSubΩ).aestronglyMeasurable hK.measurableSet) (max M 0) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
    exact (hM ⟨q, hq, rfl⟩).trans (le_max_left M 0)
  have hIntOfComp {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω) {φ : ℝ × ℝ → ℝ}
      (hφC : Continuous φ) (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ Metric.ball p₀ r) :
      Integrable (fun p : ℝ × ℝ => g p * φ p) volume := by
    have hOn : IntegrableOn (fun p => g p * φ p) (tsupport φ) :=
      ((hg.mono (hφSub.trans (Metric.ball_subset_closedBall.trans hClosSub))).mul hφC.continuousOn).integrableOn_compact
        hφComp.isCompact
    refine ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport φ
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  have hTestDeriv {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ)
      (hSub : tsupport ψ ⊆ Metric.ball p₀ r) (v : ℝ × ℝ) :
      ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ ψ p v) ∧
      HasCompactSupport (fun p => fderiv ℝ ψ p v) ∧
      tsupport (fun p => fderiv ℝ ψ p v) ⊆ Metric.ball p₀ r := by
    refine ⟨(hψ.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))).clm_apply contDiff_const,
      (hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ v).map_zero, ?_⟩
    exact (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0])
      (isClosed_tsupport _)).trans ((tsupport_fderiv_subset ℝ).trans hSub)
  have hTestSymm {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (p : ℝ × ℝ) (v w : ℝ × ℝ) :
      fderiv ℝ (fun q => fderiv ℝ ψ q v) p w = fderiv ℝ (fun q => fderiv ℝ ψ q w) p v := by
    have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hSymm := (hψ2.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num)
    have hFD (u₁ u₂ : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ ψ q u₁) p u₂ = fderiv ℝ (fderiv ℝ ψ) p u₂ u₁ := by
      have h1 := ((hψ2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable one_ne_zero p).hasFDerivAt
      have h2 := ((ContinuousLinearMap.apply ℝ ℝ u₁).hasFDerivAt.comp p h1).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ u₁) ∘ fderiv ℝ ψ) p u₂ = _
      rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [hFD v w, hFD w v]; exact hSymm w v
  have haCont : ContinuousOn a Ω := by
    have hDen : ContinuousOn (fun p => F_y p ^ 4) Ω := hFyCD1.continuousOn.pow 4
    have hNe (p : ℝ × ℝ) (hp : p ∈ Ω) : F_y p ≠ 0 := by
      rw [hFyEq p hp]
      exact (hFyNeg p hp).ne
    have hDenNe : ∀ p ∈ Ω, F_y p ^ (4:ℕ) ≠ 0 :=
      fun p hp => pow_ne_zero 4 (hNe p hp)
    have h := (continuousOn_const (c := Real.pi^2)).div hDen hDenNe
    exact h
  have hFytC : ContinuousOn (fun p => fderiv ℝ F_y p (1, 0)) Ω :=
    ((hFyCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
  have hFyyC : ContinuousOn (fun p => fderiv ℝ F_y p (0, 1)) Ω :=
    ((hFyCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
  have hFttC : ContinuousOn (fun p => fderiv ℝ F_t p (1, 0)) Ω :=
    ((hFtCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
  have hFtyC : ContinuousOn (fun p => fderiv ℝ F_t p (0, 1)) Ω :=
    ((hFtCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
  constructor
  · -- `F_y`: test weak EL against `ψ_y` and integrate by parts in `y`!
    exact {
      w_memLp := hMemLpOfCont hFyCD1.continuousOn
      gt_memLp := hMemLpOfCont hFytC
      gy_memLp := hMemLpOfCont hFyyC
      weak_dt := fun ψ hψ hComp hSub => (ibp_ball_dir hΩ hr hClosSub hFyCD1 hψ hComp hSub).1
      weak_dy := fun ψ hψ hComp hSub => (ibp_ball_dir hΩ hr hClosSub hFyCD1 hψ hComp hSub).2
      weak_pde := fun ψ hψ hComp hSub => by
        obtain ⟨hψyCD, hψyComp, hψySub⟩ := hTestDeriv hψ hComp hSub (0, 1)
        obtain ⟨hψtCD, hψtComp, hψtSub⟩ := hTestDeriv hψ hComp hSub (1, 0)
        have hEL := inverseHeight_weakEL_of_C2 hΩ hr hClosSub hF hPDE hFyNeg hψyCD hψyComp hψySub
        obtain ⟨hψytCD, hψytComp, hψytSub⟩ := hTestDeriv hψyCD hψyComp hψySub (1, 0)
        obtain ⟨hψyyCD, hψyyComp, hψyySub⟩ := hTestDeriv hψyCD hψyComp hψySub (0, 1)
        have hI1 := hIntOfComp hFtCD1.continuousOn hψytCD.continuous hψytComp hψytSub
        have hI2 := hIntOfComp hFluxCD1.continuousOn hψyyCD.continuous hψyyComp hψyySub
        rw [integral_add hI1 hI2] at hEL
        have hIBP1 := (ibp_ball_dir hΩ hr hClosSub hFtCD1 hψtCD hψtComp hψtSub).2
        have hIBP2 := (ibp_ball_dir hΩ hr hClosSub hFluxCD1 hψyCD hψyComp hψySub).2
        have hSwap1 : (∫ p : ℝ × ℝ, F_t p * fderiv ℝ (fun q => fderiv ℝ ψ q (0, 1)) p (1, 0)) =
            ∫ p : ℝ × ℝ, F_t p * fderiv ℝ (fun q => fderiv ℝ ψ q (1, 0)) p (0, 1) :=
          congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [hTestSymm hψ p (0, 1) (1, 0)])
        have hSwap2 : (∫ p : ℝ × ℝ, fderiv ℝ F_t p (0, 1) * fderiv ℝ ψ p (1, 0)) =
            ∫ p : ℝ × ℝ, fderiv ℝ F_y p (1, 0) * fderiv ℝ ψ p (1, 0) :=
          congr_arg (MeasureTheory.integral volume) (funext fun p => by
            by_cases hp : p ∈ Metric.ball p₀ r
            · rw [hSchwarz p (hClosSub (Metric.ball_subset_closedBall hp))]
            · have h0 : fderiv ℝ ψ p (1, 0) = 0 :=
                image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (1, 0)) fun h => hp (hψtSub h)
              simp [h0])
        have hSwap3 : (∫ p : ℝ × ℝ, fderiv ℝ (fun q => inverseHeightFlux (F_y q)) p (0, 1) * fderiv ℝ ψ p (0, 1)) =
            ∫ p : ℝ × ℝ, a p * fderiv ℝ F_y p (0, 1) * fderiv ℝ ψ p (0, 1) :=
          congr_arg (MeasureTheory.integral volume) (funext fun p => by
            by_cases hp : p ∈ Metric.ball p₀ r
            · rw [hFluxDeriv p (hClosSub (Metric.ball_subset_closedBall hp)) (0, 1)]
            · have h0 : fderiv ℝ ψ p (0, 1) = 0 :=
                image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun h => hp (hψySub h)
              simp [h0])
        have hJ1 := hIntOfComp hFytC hψtCD.continuous hψtComp hψtSub
        have hJ2 := hIntOfComp (haCont.mul hFyyC) hψyCD.continuous hψyComp hψySub
        change Integrable (fun p => a p * fderiv ℝ F_y p (0, 1) * fderiv ℝ ψ p (0, 1)) volume at hJ2
        simp only [zero_mul, add_zero, integral_zero]
        rw [integral_add hJ1 hJ2]
        rw [hSwap1] at hEL; rw [hSwap2] at hIBP1; rw [hSwap3] at hIBP2
        linarith only [hEL, hIBP1, hIBP2]
    }
  · -- `F_t`: test weak EL against `ψ_t` and integrate by parts in `t`!
    exact {
      w_memLp := hMemLpOfCont hFtCD1.continuousOn
      gt_memLp := hMemLpOfCont hFttC
      gy_memLp := hMemLpOfCont hFtyC
      weak_dt := fun ψ hψ hComp hSub => (ibp_ball_dir hΩ hr hClosSub hFtCD1 hψ hComp hSub).1
      weak_dy := fun ψ hψ hComp hSub => (ibp_ball_dir hΩ hr hClosSub hFtCD1 hψ hComp hSub).2
      weak_pde := fun ψ hψ hComp hSub => by
        obtain ⟨hψtCD, hψtComp, hψtSub⟩ := hTestDeriv hψ hComp hSub (1, 0)
        obtain ⟨hψyCD, hψyComp, hψySub⟩ := hTestDeriv hψ hComp hSub (0, 1)
        have hEL := inverseHeight_weakEL_of_C2 hΩ hr hClosSub hF hPDE hFyNeg hψtCD hψtComp hψtSub
        obtain ⟨hψttCD, hψttComp, hψttSub⟩ := hTestDeriv hψtCD hψtComp hψtSub (1, 0)
        obtain ⟨hψtyCD, hψtyComp, hψtySub⟩ := hTestDeriv hψtCD hψtComp hψtSub (0, 1)
        have hI1 := hIntOfComp hFtCD1.continuousOn hψttCD.continuous hψttComp hψttSub
        have hI2 := hIntOfComp hFluxCD1.continuousOn hψtyCD.continuous hψtyComp hψtySub
        rw [integral_add hI1 hI2] at hEL
        have hIBP1 := (ibp_ball_dir hΩ hr hClosSub hFtCD1 hψtCD hψtComp hψtSub).1
        have hIBP2 := (ibp_ball_dir hΩ hr hClosSub hFluxCD1 hψyCD hψyComp hψySub).1
        have hSwap1 : (∫ p : ℝ × ℝ, inverseHeightFlux (F_y p) * fderiv ℝ (fun q => fderiv ℝ ψ q (1, 0)) p (0, 1)) =
            ∫ p : ℝ × ℝ, inverseHeightFlux (F_y p) * fderiv ℝ (fun q => fderiv ℝ ψ q (0, 1)) p (1, 0) :=
          congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [hTestSymm hψ p (1, 0) (0, 1)])
        have hSwap3 : (∫ p : ℝ × ℝ, fderiv ℝ (fun q => inverseHeightFlux (F_y q)) p (1, 0) * fderiv ℝ ψ p (0, 1)) =
            ∫ p : ℝ × ℝ, a p * fderiv ℝ F_t p (0, 1) * fderiv ℝ ψ p (0, 1) :=
          congr_arg (MeasureTheory.integral volume) (funext fun p => by
            by_cases hp : p ∈ Metric.ball p₀ r
            · have hpΩ := hClosSub (Metric.ball_subset_closedBall hp)
              rw [hFluxDeriv p hpΩ (1, 0), hSchwarz p hpΩ]
            · have h0 : fderiv ℝ ψ p (0, 1) = 0 :=
                image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun h => hp (hψySub h)
              simp [h0])
        have hJ1 := hIntOfComp hFttC hψtCD.continuous hψtComp hψtSub
        have hJ2 := hIntOfComp (haCont.mul hFtyC) hψyCD.continuous hψyComp hψySub
        change Integrable (fun p => a p * fderiv ℝ F_t p (0, 1) * fderiv ℝ ψ p (0, 1)) volume at hJ2
        simp only [zero_mul, add_zero, integral_zero]
        rw [integral_add hJ1 hJ2]
        rw [hSwap1] at hEL; rw [hSwap3] at hIBP2
        linarith only [hEL, hIBP1, hIBP2]
    }

set_option maxHeartbeats 800000 in
/-- The difference `U = F - G` of two `C²` inverse-height solutions satisfies the exact homogeneous
divergence-form elliptic equation with secant coefficient `inverseHeightSecant F_y G_y`. -/
theorem inverseHeight_weakDivElliptic_sub_of_C2 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hClosSub : Metric.closedBall p₀ r ⊆ Ω)
    {F G : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ω) (hG : ContDiffOn ℝ 2 G Ω)
    (hFPDE : ∀ p ∈ Ω, SatisfiesInverseHeightEquation F p)
    (hGPDE : ∀ p ∈ Ω, SatisfiesInverseHeightEquation G p)
    (hFyNeg : ∀ p ∈ Ω, inverseHeightPartialY F p < 0)
    (hGyNeg : ∀ p ∈ Ω, inverseHeightPartialY G p < 0) :
    let U : ℝ × ℝ → ℝ := fun p => F p - G p
    let a_sec : ℝ × ℝ → ℝ := fun p => inverseHeightSecant (fderiv ℝ F p (0, 1)) (fderiv ℝ G p (0, 1))
    IsWeakDivEllipticRHS (Metric.ball p₀ r) a_sec (fun _ => 0) (fun _ => 0) U
      (fun p => fderiv ℝ U p (1, 0)) (fun p => fderiv ℝ U p (0, 1)) := by
  intro U a_sec
  have hUCD1 : ContDiffOn ℝ 1 U Ω := (hF.sub hG).of_le (by norm_num)
  have hUtC : ContinuousOn (fun p => fderiv ℝ U p (1, 0)) Ω :=
    (hUCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hUyC : ContinuousOn (fun p => fderiv ℝ U p (0, 1)) Ω :=
    (hUCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hMemLpOfCont {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
      (hKSub : K ⊆ Metric.ball p₀ r) : MemLp g 2 (volume.restrict K) := by
    have hSubΩ : K ⊆ Ω := hKSub.trans (Metric.ball_subset_closedBall.trans hClosSub)
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hg.mono hSubΩ).norm).bddAbove
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine MemLp.of_bound ((hg.mono hSubΩ).aestronglyMeasurable hK.measurableSet) (max M 0) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
    exact (hM ⟨q, hq, rfl⟩).trans (le_max_left M 0)
  have hIntOfComp {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω) {φ : ℝ × ℝ → ℝ}
      (hφC : Continuous φ) (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ Metric.ball p₀ r) :
      Integrable (fun p : ℝ × ℝ => g p * φ p) volume := by
    have hOn : IntegrableOn (fun p => g p * φ p) (tsupport φ) :=
      ((hg.mono (hφSub.trans (Metric.ball_subset_closedBall.trans hClosSub))).mul hφC.continuousOn).integrableOn_compact
        hφComp.isCompact
    refine ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport φ
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  have hFyEq (p : ℝ × ℝ) (hp : p ∈ Ω) : fderiv ℝ F p (0, 1) = inverseHeightPartialY F p :=
    (inverseHeightPartialY_eq_fderiv ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num))).symm
  have hGyEq (p : ℝ × ℝ) (hp : p ∈ Ω) : fderiv ℝ G p (0, 1) = inverseHeightPartialY G p :=
    (inverseHeightPartialY_eq_fderiv ((hG.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num))).symm
  have hUFderiv (p : ℝ × ℝ) (hp : p ∈ Ω) (v : ℝ × ℝ) :
      fderiv ℝ U p v = fderiv ℝ F p v - fderiv ℝ G p v := by
    have h1 := ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 := ((hG.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
    have hEq : U = F - G := rfl
    rw [hEq, (h1.sub h2).fderiv, ContinuousLinearMap.sub_apply]
  exact {
    w_memLp := hMemLpOfCont hUCD1.continuousOn
    gt_memLp := hMemLpOfCont hUtC
    gy_memLp := hMemLpOfCont hUyC
    weak_dt := fun ψ hψ hComp hSub => (ibp_ball_dir hΩ hr hClosSub hUCD1 hψ hComp hSub).1
    weak_dy := fun ψ hψ hComp hSub => (ibp_ball_dir hΩ hr hClosSub hUCD1 hψ hComp hSub).2
    weak_pde := fun ψ hψ hComp hSub => by
      have hEL1 := inverseHeight_weakEL_of_C2 hΩ hr hClosSub hF hFPDE hFyNeg hψ hComp hSub
      have hEL2 := inverseHeight_weakEL_of_C2 hΩ hr hClosSub hG hGPDE hGyNeg hψ hComp hSub
      have hψtC : Continuous (fun p => fderiv ℝ ψ p (1, 0)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψyC : Continuous (fun p => fderiv ℝ ψ p (0, 1)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψtComp : HasCompactSupport (fun p => fderiv ℝ ψ p (1, 0)) :=
        (hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (1, 0)).map_zero
      have hψyComp : HasCompactSupport (fun p => fderiv ℝ ψ p (0, 1)) :=
        (hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (0, 1)).map_zero
      have hψtSub : tsupport (fun p => fderiv ℝ ψ p (1, 0)) ⊆ Metric.ball p₀ r :=
        (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0]) (isClosed_tsupport _)).trans
          ((tsupport_fderiv_subset ℝ).trans hSub)
      have hψySub : tsupport (fun p => fderiv ℝ ψ p (0, 1)) ⊆ Metric.ball p₀ r :=
        (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0]) (isClosed_tsupport _)).trans
          ((tsupport_fderiv_subset ℝ).trans hSub)
      have hFtC : ContinuousOn (fun p => fderiv ℝ F p (1, 0)) Ω :=
        (hF.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply continuousOn_const
      have hGtC : ContinuousOn (fun p => fderiv ℝ G p (1, 0)) Ω :=
        (hG.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply continuousOn_const
      have hFyC : ContinuousOn (fun p => fderiv ℝ F p (0, 1)) Ω :=
        (hF.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply continuousOn_const
      have hGyC : ContinuousOn (fun p => fderiv ℝ G p (0, 1)) Ω :=
        (hG.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply continuousOn_const
      have hFlFC : ContinuousOn (fun p => inverseHeightFlux (fderiv ℝ F p (0, 1))) Ω := by
        have hPow : ContinuousOn (fun p => fderiv ℝ F p (0, 1) ^ (-3 : ℤ)) Ω :=
          hFyC.zpow₀ _ fun p hp => Or.inl (by rw [hFyEq p hp]; exact (hFyNeg p hp).ne)
        exact continuousOn_const.mul hPow
      have hFlGC : ContinuousOn (fun p => inverseHeightFlux (fderiv ℝ G p (0, 1))) Ω := by
        have hPow : ContinuousOn (fun p => fderiv ℝ G p (0, 1) ^ (-3 : ℤ)) Ω :=
          hGyC.zpow₀ _ fun p hp => Or.inl (by rw [hGyEq p hp]; exact (hGyNeg p hp).ne)
        exact continuousOn_const.mul hPow
      have hI1 : Integrable (fun p => fderiv ℝ F p (1, 0) * fderiv ℝ ψ p (1, 0) +
          inverseHeightFlux (fderiv ℝ F p (0, 1)) * fderiv ℝ ψ p (0, 1)) volume :=
        (hIntOfComp hFtC hψtC hψtComp hψtSub).add (hIntOfComp hFlFC hψyC hψyComp hψySub)
      have hI2 : Integrable (fun p => fderiv ℝ G p (1, 0) * fderiv ℝ ψ p (1, 0) +
          inverseHeightFlux (fderiv ℝ G p (0, 1)) * fderiv ℝ ψ p (0, 1)) volume :=
        (hIntOfComp hGtC hψtC hψtComp hψtSub).add (hIntOfComp hFlGC hψyC hψyComp hψySub)
      simp only [zero_mul, add_zero, integral_zero]
      have hDiff : (∫ p : ℝ × ℝ, (fderiv ℝ U p (1, 0) * fderiv ℝ ψ p (1, 0) +
          a_sec p * fderiv ℝ U p (0, 1) * fderiv ℝ ψ p (0, 1))) =
          (∫ p : ℝ × ℝ, (fderiv ℝ F p (1, 0) * fderiv ℝ ψ p (1, 0) +
            inverseHeightFlux (fderiv ℝ F p (0, 1)) * fderiv ℝ ψ p (0, 1))) -
          (∫ p : ℝ × ℝ, (fderiv ℝ G p (1, 0) * fderiv ℝ ψ p (1, 0) +
            inverseHeightFlux (fderiv ℝ G p (0, 1)) * fderiv ℝ ψ p (0, 1))) := by
        rw [← integral_sub hI1 hI2]
        refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
        by_cases hp : p ∈ Metric.ball p₀ r
        · have hpΩ := hClosSub (Metric.ball_subset_closedBall hp)
          rw [hUFderiv p hpΩ (1, 0), hUFderiv p hpΩ (0, 1)]
          have hF0 : fderiv ℝ F p (0, 1) ≠ 0 := by rw [hFyEq p hpΩ]; exact (hFyNeg p hpΩ).ne
          have hG0 : fderiv ℝ G p (0, 1) ≠ 0 := by rw [hGyEq p hpΩ]; exact (hGyNeg p hpΩ).ne
          dsimp only [a_sec]
          rw [← inverseHeightFlux_sub_eq_secant hF0 hG0]; ring
        · have h1 : fderiv ℝ ψ p (1, 0) = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (1, 0)) fun h => hp (hψtSub h)
          have h2 : fderiv ℝ ψ p (0, 1) = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun h => hp (hψySub h)
          simp [h1, h2]
      rw [hDiff, hEL1, hEL2, sub_self]
  }

/-- Quantitative `C^{1, α₀/2}` interior bound on `F_y` on `Metric.ball 0 (13/16)` for any `C²`
inverse-height solution `F` on `Ω ⊇ closedBall 0 1` with `c_lo ≤ -F_y ≤ c_hi`, depending ONLY
on `(c_lo, c_hi)` (completely independent of `‖F‖`, `‖F_t‖`, `‖D²F‖`)! -/
theorem inverseHeight_unitBall_Fy_C1_holder_bound {c_lo c_hi : ℝ}
    (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) :
    let lam : ℝ := Real.pi ^ 2 / c_hi ^ 4
    let Lam : ℝ := Real.pi ^ 2 / c_lo ^ 4
    let α₀ : ℝ := widmanExp lam Lam
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set (ℝ × ℝ)}, IsOpen Ω → Metric.closedBall (0 : ℝ × ℝ) 1 ⊆ Ω →
      ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 F Ω →
        (∀ p ∈ Ω, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ Ω, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
        let F_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (0, 1)
        (∀ p ∈ Metric.ball (0 : ℝ × ℝ) (13 / 16), |F_y p| ≤ c_hi ∧
          |fderiv ℝ F_y p (1, 0)| ≤ C ∧ |fderiv ℝ F_y p (0, 1)| ≤ C) ∧
        (∀ p ∈ Metric.ball (0 : ℝ × ℝ) (13 / 16), ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (13 / 16),
          |F_y p - F_y q| ≤ C * dist p q ^ α₀ ∧
          |fderiv ℝ F_y p (1, 0) - fderiv ℝ F_y q (1, 0)| ≤ C * dist p q ^ (α₀ / 2) ∧
          |fderiv ℝ F_y p (0, 1) - fderiv ℝ F_y q (0, 1)| ≤ C * dist p q ^ (α₀ / 2)) := by
  intro lam Lam α₀
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  have hlamPos : 0 < lam := by dsimp only [lam]; positivity
  have hLamGe : lam ≤ Lam := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hclo.le hchi 4)
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlamPos
  -- Explicit constants along concentric balls `1 → 15/16 → 7/8 → 13/16`:
  let E₁ : ℝ := (80 * max 1 Lam / min 1 lam) / (1 / 32 : ℝ) ^ 2 * (4 * (1 / 16 : ℝ) ^ 2 * c_hi ^ 2)
  have hE₁NN : 0 ≤ E₁ := by
    have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
    dsimp only [E₁]; positivity
  let H_y : ℝ := max (widmanConst lam Lam * Real.sqrt E₁ * (1 / 32 : ℝ) ^ (-α₀))
    (2 * c_hi / (1 / 64 : ℝ) ^ α₀)
  let L_a : ℝ := 4 * Real.pi ^ 2 * c_hi ^ 3 / c_lo ^ 8
  let H_a : ℝ := L_a * H_y
  let C_sch : ℝ := schauderConst lam Lam α₀ H_a 0 (1 / 32) E₁
  let C : ℝ := max (max H_y C_sch) 1
  have hCPos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hCPos, fun {Ω} hΩ hClosSub {F} hF hPDE hFyB => ?_⟩
  intro F_y
  have hFyNeg : ∀ p ∈ Ω, inverseHeightPartialY F p < 0 := fun p hp => by linarith only [(hFyB p hp).1, hclo]
  have hFyEq (p : ℝ × ℝ) (hp : p ∈ Ω) : F_y p = inverseHeightPartialY F p :=
    (inverseHeightPartialY_eq_fderiv ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num))).symm
  have hFyAbs (p : ℝ × ℝ) (hp : p ∈ Ω) : |F_y p| ≤ c_hi := by
    rw [hFyEq p hp, abs_of_neg (hFyNeg p hp)]; exact (hFyB p hp).2
  let a : ℝ × ℝ → ℝ := fun p => Real.pi ^ 2 / (F_y p) ^ 4
  have haGe (p : ℝ × ℝ) (hp : p ∈ Ω) : lam ≤ a p := by
    dsimp only [lam, a]; rw [show (F_y p) ^ 4 = (-F_y p) ^ 4 by ring, hFyEq p hp]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (hclo.trans_le (hFyB p hp).1) 4)
      (pow_le_pow_left₀ (hclo.trans_le (hFyB p hp).1).le (hFyB p hp).2 4)
  have haLe (p : ℝ × ℝ) (hp : p ∈ Ω) : a p ≤ Lam := by
    dsimp only [Lam, a]; rw [show (F_y p) ^ 4 = (-F_y p) ^ 4 by ring, hFyEq p hp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hclo.le (hFyB p hp).1 4)
  have hFyCD1 : ContDiffOn ℝ 1 F_y Ω := (hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have haCont : ContinuousOn a Ω := by
    have hDen : ContinuousOn (fun p => F_y p ^ 4) Ω := hFyCD1.continuousOn.pow 4
    have hNe (p : ℝ × ℝ) (hp : p ∈ Ω) : F_y p ≠ 0 := by
      rw [hFyEq p hp]
      exact (hFyNeg p hp).ne
    have hDenNe : ∀ p ∈ Ω, F_y p ^ (4:ℕ) ≠ 0 :=
      fun p hp => pow_ne_zero 4 (hNe p hp)
    have h := (continuousOn_const (c := Real.pi^2)).div hDen hDenNe
    exact h
  have hPDE_Fy := (inverseHeight_weakDivElliptic_of_C2 hΩ zero_lt_one hClosSub hF hPDE hFyNeg).1
  -- Step 1: Caccioppoli on `ball p (1/32) ⊂ ball p (1/16)` for every `p ∈ ball 0 (15/16)`:
  have hBallSubΩ : Metric.ball (0 : ℝ × ℝ) 1 ⊆ Ω := Metric.ball_subset_closedBall.trans hClosSub
  have hEnergy1 (p : ℝ × ℝ) (hp : p ∈ Metric.ball (0 : ℝ × ℝ) (15 / 16)) :
      (∫ q in Metric.ball p (1 / 32), ((fderiv ℝ F_y q (1, 0)) ^ 2 + (fderiv ℝ F_y q (0, 1)) ^ 2)) ≤ E₁ := by
    have hSub : Metric.closedBall p (1 / 16) ⊆ Metric.ball (0 : ℝ × ℝ) 1 := fun q hq => by
      rw [Metric.mem_ball] at hp ⊢; rw [Metric.mem_closedBall] at hq
      calc dist q 0 ≤ dist q p + dist p 0 := dist_triangle _ _ _
        _ < 1 / 16 + 15 / 16 := add_lt_add_of_le_of_lt hq hp
        _ = 1 := by norm_num
    have hCacc := continuum_caccioppoli_ball Metric.isOpen_ball (by norm_num : (0 : ℝ) < 1 / 32)
      (by norm_num : (1 / 32 : ℝ) < 1 / 16) hlamPos hLamGe hSub
      (haCont.mono hBallSubΩ) continuousOn_const continuousOn_const
      (fun q hq => haGe q (hBallSubΩ hq)) (fun q hq => haLe q (hBallSubΩ hq))
      (hFyCD1.mono hBallSubΩ) (fun _ _ => rfl) (fun _ _ => rfl) hPDE_Fy 0
    have hF0 : (∫ q in Metric.ball p (1 / 16), ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) = 0 := by simp
    rw [hF0, mul_zero, add_zero, show (1 / 16 : ℝ) - 1 / 32 = 1 / 32 by norm_num] at hCacc
    have hIntAnn : (∫ q in Metric.ball p (1 / 16) \ Metric.ball p (1 / 32), (F_y q - 0) ^ 2) ≤
        4 * (1 / 16 : ℝ) ^ 2 * c_hi ^ 2 := by
      have hI : IntegrableOn (fun q => (F_y q - 0) ^ 2) (Metric.ball p (1 / 16)) :=
        (((hFyCD1.continuousOn.mono (hSub.trans hBallSubΩ)).sub continuousOn_const).pow 2 |>.integrableOn_compact
          (isCompact_closedBall p (1 / 16))).mono_set Metric.ball_subset_closedBall
      have h1 : (∫ q in Metric.ball p (1 / 16) \ Metric.ball p (1 / 32), (F_y q - 0) ^ 2) ≤
          ∫ q in Metric.ball p (1 / 16), (F_y q - 0) ^ 2 :=
        setIntegral_mono_set hI (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)
      have h2 : (∫ q in Metric.ball p (1 / 16), (F_y q - 0) ^ 2) ≤ ∫ _q in Metric.ball p (1 / 16), c_hi ^ 2 :=
        setIntegral_mono_on hI (integrableOn_const MeasureTheory.measure_ball_lt_top.ne) measurableSet_ball fun q hq => by
          rw [sub_zero, ← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (F_y q), hchiPos])
            (hFyAbs q (hBallSubΩ (hSub (Metric.ball_subset_closedBall hq))))
      rw [setIntegral_const, smul_eq_mul, volume_real_sqBall p (by norm_num)] at h2
      exact h1.trans h2
    exact hCacc.trans (mul_le_mul_of_nonneg_left hIntAnn (by
      have : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam); positivity))
  -- Step 2: Widman hole-filling on `ball 0 (7/8)` with `R_pad = 1/32`!
  have hPad2 : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) (7 / 8), Metric.closedBall p (1 / 32) ⊆ Metric.ball (0 : ℝ × ℝ) 1 :=
    fun p hp q hq => by
      rw [Metric.mem_ball] at hp ⊢; rw [Metric.mem_closedBall] at hq
      calc dist q 0 ≤ dist q p + dist p 0 := dist_triangle _ _ _
        _ < 1 / 32 + 7 / 8 := add_lt_add_of_le_of_lt hq hp
        _ < 1 := by norm_num
  have hWid := continuum_widman_holder Metric.isOpen_ball Metric.isOpen_ball
    hlamPos hLamGe (by norm_num : (0 : ℝ) < 1 / 32) hE₁NN hPad2
    (haCont.mono hBallSubΩ) (fun p hp => haGe p (hBallSubΩ hp)) (fun p hp => haLe p (hBallSubΩ hp))
    (hFyCD1.mono hBallSubΩ) hPDE_Fy
    (fun p hp => hEnergy1 p (Metric.ball_subset_ball (by norm_num) hp))
  have hα₀Pos : 0 < α₀ := hWid.1
  have hα₀Lt2 : α₀ < 2 := lt_of_le_of_lt hWid.2.1 (by norm_num)
  have hWCNN : 0 ≤ widmanConst lam Lam := hWid.2.2.1
  have hLocHold : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) (7 / 8), ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (7 / 8),
      dist p q ≤ 1 / 64 → |F_y p - F_y q| ≤
        (widmanConst lam Lam * Real.sqrt E₁ * (1 / 32 : ℝ) ^ (-α₀)) * dist p q ^ α₀ := by
    intro p hp q hq hD
    have h1 := hWid.2.2.2 p hp q hq (by simpa only [show (1 / 32 : ℝ) / 2 = 1 / 64 by norm_num] using hD)
    refine h1.trans_eq ?_
    rw [Real.div_rpow dist_nonneg (by norm_num), div_eq_mul_inv (dist p q ^ α₀),
      ← Real.rpow_neg (by norm_num)]; ring
  have hFyHold : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) (7 / 8), ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (7 / 8),
      |F_y p - F_y q| ≤ H_y * dist p q ^ α₀ :=
    holder_global_of_local_and_bound (by norm_num : (0 : ℝ) < 1 / 64) hα₀Pos
      (by positivity) hchiPos.le (fun p hp => hFyAbs p (hBallSubΩ (Metric.ball_subset_ball (by norm_num) hp))) hLocHold
  have hHyNN : 0 ≤ H_y := le_trans (by positivity) (le_max_left _ _)
  have hLaNN : 0 ≤ L_a := by dsimp only [L_a]; positivity
  have haHold : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) (7 / 8), ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (7 / 8),
      |a p - a q| ≤ H_a * dist p q ^ α₀ := fun p hp q hq => by
    have hpΩ := hBallSubΩ (Metric.ball_subset_ball (by norm_num) hp)
    have hqΩ := hBallSubΩ (Metric.ball_subset_ball (by norm_num) hq)
    have h1 : c_lo ≤ -F_y p := by rw [hFyEq p hpΩ]; exact (hFyB p hpΩ).1
    have h2 : -F_y p ≤ c_hi := by rw [hFyEq p hpΩ]; exact (hFyB p hpΩ).2
    have h3 : c_lo ≤ -F_y q := by rw [hFyEq q hqΩ]; exact (hFyB q hqΩ).1
    have h4 : -F_y q ≤ c_hi := by rw [hFyEq q hqΩ]; exact (hFyB q hqΩ).2
    have hLip := abs_piSq_div_pow4_sub_le hclo h1 h2 h3 h4
    refine hLip.trans ?_
    change L_a * |F_y p - F_y q| ≤ H_a * dist p q ^ α₀
    dsimp only [H_a]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hFyHold p hp q hq) hLaNN
  -- Step 3: Schauder `schauder_interior_holder_of_weakDivElliptic` on `ball 0 (13/16)` with `R_pad = 1/32`!
  have hPad3 : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) (13 / 16), Metric.closedBall p (1 / 32) ⊆ Metric.ball (0 : ℝ × ℝ) (7 / 8) :=
    fun p hp q hq => by
      rw [Metric.mem_ball] at hp ⊢; rw [Metric.mem_closedBall] at hq
      calc dist q 0 ≤ dist q p + dist p 0 := dist_triangle _ _ _
        _ < 1 / 32 + 13 / 16 := add_lt_add_of_le_of_lt hq hp
        _ < 7 / 8 := by norm_num
  have hSub78 : Metric.ball (0 : ℝ × ℝ) (7 / 8) ⊆ Metric.ball (0 : ℝ × ℝ) 1 := Metric.ball_subset_ball (by norm_num)
  have hPDE78 : IsWeakDivEllipticRHS (Metric.ball (0 : ℝ × ℝ) (7 / 8)) a (fun _ => 0) (fun _ => 0) F_y
      (fun p => fderiv ℝ F_y p (1, 0)) (fun p => fderiv ℝ F_y p (0, 1)) := {
    w_memLp := fun K hK hS => hPDE_Fy.w_memLp K hK (hS.trans hSub78)
    gt_memLp := fun K hK hS => hPDE_Fy.gt_memLp K hK (hS.trans hSub78)
    gy_memLp := fun K hK hS => hPDE_Fy.gy_memLp K hK (hS.trans hSub78)
    weak_dt := fun ψ h1 h2 h3 => hPDE_Fy.weak_dt ψ h1 h2 (h3.trans hSub78)
    weak_dy := fun ψ h1 h2 h3 => hPDE_Fy.weak_dy ψ h1 h2 (h3.trans hSub78)
    weak_pde := fun ψ h1 h2 h3 => hPDE_Fy.weak_pde ψ h1 h2 (h3.trans hSub78)
  }
  obtain ⟨_, _, _, _, hSupS, hHoldS⟩ := schauder_interior_holder_of_weakDivElliptic Metric.isOpen_ball
    hlamPos hLamGe hα₀Pos hα₀Lt2 (mul_nonneg hLaNN hHyNN) le_rfl (by norm_num : (0 : ℝ) < 1 / 32) hE₁NN
    hPad3 (fun p hp => haGe p (hBallSubΩ (hSub78 hp))) (fun p hp => haLe p (hBallSubΩ (hSub78 hp)))
    haHold (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    (hFyCD1.continuousOn.mono (hSub78.trans hBallSubΩ)) hPDE78
    (fun p hp => hEnergy1 p (Metric.ball_subset_ball (by norm_num) hp))
  have hHyLeC : H_y ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCschLeC : C_sch ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨fun p hp => ⟨hFyAbs p (hBallSubΩ (Metric.ball_subset_ball (by norm_num) hp)),
      (hSupS p hp).1.trans hCschLeC, (hSupS p hp).2.trans hCschLeC⟩,
    fun p hp q hq => ⟨(hFyHold p (Metric.ball_subset_ball (by norm_num) hp) q (Metric.ball_subset_ball (by norm_num) hq)).trans
        (mul_le_mul_of_nonneg_right hHyLeC (Real.rpow_nonneg dist_nonneg _)),
      (hHoldS p hp q hq).1.trans (mul_le_mul_of_nonneg_right hCschLeC (Real.rpow_nonneg dist_nonneg _)),
      (hHoldS p hp q hq).2.trans (mul_le_mul_of_nonneg_right hCschLeC (Real.rpow_nonneg dist_nonneg _))⟩⟩

set_option maxHeartbeats 800000 in
/-- **Pillar 1 Core Export #4 — Interior `C²` Linearized Difference Estimate**:
for any two `C²` classical solutions `F, G` of `SatisfiesInverseHeightEquation` on `Ω ⊇ closedBall p₀ r`
with `-F_y, -G_y ∈ [c_lo, c_hi]` and `|F - G| ≤ D` on `ball p₀ r`, all second partial derivatives of
`F - G` (in particular `inverseHeightSecondT (F - G)`) are bounded on `Metric.ball p₀ (r / 2)` by
`C(c_lo, c_hi) * r⁻² * D`, with `C(c_lo, c_hi)` depending ONLY on `(c_lo, c_hi)`. -/
theorem inverseHeight_difference_secondDeriv_bound {c_lo c_hi : ℝ}
    (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set (ℝ × ℝ)}, IsOpen Ω →
      ∀ {p₀ : ℝ × ℝ} {r D : ℝ}, 0 < r → 0 ≤ D → Metric.closedBall p₀ r ⊆ Ω →
      ∀ {F G : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 F Ω → ContDiffOn ℝ 2 G Ω →
        (∀ p ∈ Ω, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ Ω, SatisfiesInverseHeightEquation G p) →
        (∀ p ∈ Ω, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
        (∀ p ∈ Ω, c_lo ≤ -inverseHeightPartialY G p ∧ -inverseHeightPartialY G p ≤ c_hi) →
        (∀ p ∈ Metric.ball p₀ r, |F p - G p| ≤ D) →
        ∀ p ∈ Metric.ball p₀ (r / 2),
          |inverseHeightSecondT (fun q => F q - G q) p| ≤ C * r⁻¹ ^ 2 * D ∧
          |inverseHeightSecondY (fun q => F q - G q) p| ≤ C * r⁻¹ ^ 2 * D := by
  let lam : ℝ := Real.pi ^ 2 / c_hi ^ 4
  let Lam : ℝ := Real.pi ^ 2 / c_lo ^ 4
  let α₀ : ℝ := widmanExp lam Lam
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  have hlamPos : 0 < lam := by dsimp only [lam]; positivity
  have hLamGe : lam ≤ Lam := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hclo.le hchi 4)
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlamPos
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  obtain ⟨C_y, hCyPos, hFyUnit⟩ := inverseHeight_unitBall_Fy_C1_holder_bound hclo hchi
  -- Explicit `C^{1, α₀/2}` bounds for `a_sec(u, v) = (π²/3) (u² + uv + v²) / (u³ v³)` on `[-c_hi, -c_lo]²`:
  -- Write `a_sec(u, v) = (π²/3) * (u⁻¹ v⁻³ + u⁻² v⁻² + u⁻³ v⁻¹)`.
  -- Partial derivatives:
  --   `∂_u a_sec(u, v) = -(π²/3) * (u⁻² v⁻³ + 2 u⁻³ v⁻² + 3 u⁻⁴ v⁻¹)`
  --   `∂_v a_sec(u, v) = -(π²/3) * (3 u⁻¹ v⁻⁴ + 2 u⁻² v⁻³ + u⁻³ v⁻²)`
  -- Both satisfy `|∂ a_sec| ≤ 2 π² / c_lo⁵` and Lipschitz constant `≤ 30 π² / c_lo⁶`!
  let B_d1 : ℝ := 2 * Real.pi ^ 2 / c_lo ^ 5
  let L_a0 : ℝ := 3 * Real.pi ^ 2 / c_lo ^ 5
  let L_d1 : ℝ := 8 * Real.pi ^ 2 / c_lo ^ 6
  let M_a : ℝ := 2 * B_d1 * C_y
  let H_a0 : ℝ := 2 * L_a0 * C_y * (2 : ℝ) ^ (α₀ / 2)
  let H_a0' : ℝ := H_a0 * (2 : ℝ) ^ (α₀ / 4)
  let H_a : ℝ := 2 * (B_d1 * C_y + 2 * L_d1 * C_y ^ 2 * (2 : ℝ) ^ (α₀ / 2)) * (2 : ℝ) ^ (α₀ / 4)
  let E_V : ℝ := (80 * max 1 Lam / min 1 lam) / (1 / 32 : ℝ) ^ 2 * (4 * (1 / 16 : ℝ) ^ 2)
  let C_V1 : ℝ := schauderConst lam Lam (α₀ / 2) H_a0 0 (1 / 32) E_V
  let H_rhs : ℝ := 0 + M_a * C_V1 + H_a * C_V1
  let E_dq : ℝ := (80 * max 1 Lam / min 1 lam) * 16 * C_V1 ^ 2 +
    (4 * (1 + lam⁻¹) / min 1 lam) * ((1 / 4 : ℝ) * (1 / 8 : ℝ) ^ 2 * (0 ^ 2 + (0 + M_a * C_V1) ^ 2))
  let C_diff : ℝ := max (schauderConst lam Lam (α₀ / 4) H_a0' H_rhs ((1 / 8 : ℝ) / 8) E_dq) 1
  have hCdiffPos : 0 < C_diff := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Elementary Lipschitz lemma for `x⁻¹^k` and monomials `u⁻¹^a * v⁻¹^b`:
  have hInvLip {x y : ℝ} (hx : c_lo ≤ -x) (hy : c_lo ≤ -y) : |x⁻¹ - y⁻¹| ≤ c_lo⁻¹ ^ 2 * |x - y| := by
    have hxNeg : x < 0 := by linarith only [hx, hclo]
    have hyNeg : y < 0 := by linarith only [hy, hclo]
    have hEq : x⁻¹ - y⁻¹ = (y - x) / (x * y) := inv_sub_inv hxNeg.ne hyNeg.ne
    rw [hEq, abs_div, abs_sub_comm y x, abs_mul, abs_of_neg hxNeg, abs_of_neg hyNeg, inv_pow, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith only [hx, hy, hclo])
  have hPowLip (k : ℕ) (hk : 1 ≤ k) {x y : ℝ} (hx : c_lo ≤ -x) (hy : c_lo ≤ -y) :
      |x⁻¹ ^ k - y⁻¹ ^ k| ≤ (k : ℝ) * c_lo⁻¹ ^ (k + 1) * |x - y| := by
    have hxI : |x⁻¹| ≤ c_lo⁻¹ := by rw [abs_inv, abs_of_neg (by linarith only [hx, hclo])]; exact inv_anti₀ hclo hx
    have hyI : |y⁻¹| ≤ c_lo⁻¹ := by rw [abs_inv, abs_of_neg (by linarith only [hy, hclo])]; exact inv_anti₀ hclo hy
    have hGeom : x⁻¹ ^ k - y⁻¹ ^ k = (x⁻¹ - y⁻¹) * ∑ i ∈ Finset.range k, x⁻¹ ^ i * y⁻¹ ^ (k - 1 - i) := by
      rw [mul_comm]; exact (geom_sum₂_mul x⁻¹ y⁻¹ k).symm
    rw [hGeom, abs_mul]
    have hSumBd : |∑ i ∈ Finset.range k, x⁻¹ ^ i * y⁻¹ ^ (k - 1 - i)| ≤ (k : ℝ) * c_lo⁻¹ ^ (k - 1) := by
      calc |∑ i ∈ Finset.range k, x⁻¹ ^ i * y⁻¹ ^ (k - 1 - i)|
          ≤ ∑ i ∈ Finset.range k, |x⁻¹ ^ i * y⁻¹ ^ (k - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range k, c_lo⁻¹ ^ (k - 1) := Finset.sum_le_sum fun i hi => by
            rw [Finset.mem_range] at hi; rw [abs_mul, abs_pow, abs_pow]
            calc |x⁻¹| ^ i * |y⁻¹| ^ (k - 1 - i)
                ≤ c_lo⁻¹ ^ i * c_lo⁻¹ ^ (k - 1 - i) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxI _)
                  (pow_le_pow_left₀ (abs_nonneg _) hyI _) (by positivity) (by positivity)
              _ = c_lo⁻¹ ^ (k - 1) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        _ = (k : ℝ) * c_lo⁻¹ ^ (k - 1) := by simp
    calc |x⁻¹ - y⁻¹| * |∑ i ∈ Finset.range k, x⁻¹ ^ i * y⁻¹ ^ (k - 1 - i)|
        ≤ (c_lo⁻¹ ^ 2 * |x - y|) * ((k : ℝ) * c_lo⁻¹ ^ (k - 1)) :=
          mul_le_mul (hInvLip hx hy) hSumBd (abs_nonneg _) (by positivity)
      _ = (k : ℝ) * c_lo⁻¹ ^ (k + 1) * |x - y| := by
          rw [show c_lo⁻¹ ^ (k + 1) = c_lo⁻¹ ^ 2 * c_lo⁻¹ ^ (k - 1) by rw [← pow_add]; congr 1; omega]; ring
  have hMonLip (a b d : ℕ) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a + b = d) {u₁ v₁ u₂ v₂ : ℝ}
      (hu₁Lo : c_lo ≤ -u₁) (hv₁Lo : c_lo ≤ -v₁) (hu₂Lo : c_lo ≤ -u₂) (hv₂Lo : c_lo ≤ -v₂) :
      |u₁⁻¹ ^ a * v₁⁻¹ ^ b - u₂⁻¹ ^ a * v₂⁻¹ ^ b| ≤ ((d - 1 : ℕ) : ℝ) * c_lo⁻¹ ^ (d + 1) * (|u₁ - u₂| + |v₁ - v₂|) := by
    have hu₂I : |u₂⁻¹| ≤ c_lo⁻¹ := by rw [abs_inv, abs_of_neg (by linarith only [hu₂Lo, hclo])]; exact inv_anti₀ hclo hu₂Lo
    have hv₁I : |v₁⁻¹| ≤ c_lo⁻¹ := by rw [abs_inv, abs_of_neg (by linarith only [hv₁Lo, hclo])]; exact inv_anti₀ hclo hv₁Lo
    have haLe : (a : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show a ≤ d - 1 by omega)
    have hbLe : (b : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show b ≤ d - 1 by omega)
    rw [show u₁⁻¹ ^ a * v₁⁻¹ ^ b - u₂⁻¹ ^ a * v₂⁻¹ ^ b =
        (u₁⁻¹ ^ a - u₂⁻¹ ^ a) * v₁⁻¹ ^ b + u₂⁻¹ ^ a * (v₁⁻¹ ^ b - v₂⁻¹ ^ b) by ring]
    have h1 : |(u₁⁻¹ ^ a - u₂⁻¹ ^ a) * v₁⁻¹ ^ b| ≤ ((d - 1 : ℕ) : ℝ) * c_lo⁻¹ ^ (d + 1) * |u₁ - u₂| := by
      rw [abs_mul, abs_pow]
      calc |u₁⁻¹ ^ a - u₂⁻¹ ^ a| * |v₁⁻¹| ^ b
          ≤ ((a : ℝ) * c_lo⁻¹ ^ (a + 1) * |u₁ - u₂|) * c_lo⁻¹ ^ b :=
            mul_le_mul (hPowLip a ha1 hu₁Lo hu₂Lo) (pow_le_pow_left₀ (abs_nonneg _) hv₁I b) (by positivity) (by positivity)
        _ = (a : ℝ) * c_lo⁻¹ ^ (d + 1) * |u₁ - u₂| := by
            rw [show c_lo⁻¹ ^ (d + 1) = c_lo⁻¹ ^ (a + 1) * c_lo⁻¹ ^ b by rw [← pow_add]; congr 1; omega]; ring
        _ ≤ ((d - 1 : ℕ) : ℝ) * c_lo⁻¹ ^ (d + 1) * |u₁ - u₂| := by gcongr
    have h2 : |u₂⁻¹ ^ a * (v₁⁻¹ ^ b - v₂⁻¹ ^ b)| ≤ ((d - 1 : ℕ) : ℝ) * c_lo⁻¹ ^ (d + 1) * |v₁ - v₂| := by
      rw [abs_mul, abs_pow]
      calc |u₂⁻¹| ^ a * |v₁⁻¹ ^ b - v₂⁻¹ ^ b|
          ≤ c_lo⁻¹ ^ a * ((b : ℝ) * c_lo⁻¹ ^ (b + 1) * |v₁ - v₂|) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu₂I a) (hPowLip b hb1 hv₁Lo hv₂Lo) (by positivity) (by positivity)
        _ = (b : ℝ) * c_lo⁻¹ ^ (d + 1) * |v₁ - v₂| := by
            rw [show c_lo⁻¹ ^ (d + 1) = c_lo⁻¹ ^ a * c_lo⁻¹ ^ (b + 1) by rw [← pow_add]; congr 1; omega]; ring
        _ ≤ ((d - 1 : ℕ) : ℝ) * c_lo⁻¹ ^ (d + 1) * |v₁ - v₂| := by gcongr
    have hTri := abs_add_le ((u₁⁻¹ ^ a - u₂⁻¹ ^ a) * v₁⁻¹ ^ b) (u₂⁻¹ ^ a * (v₁⁻¹ ^ b - v₂⁻¹ ^ b))
    linarith only [hTri, h1, h2]
  have hSecLip {u₁ v₁ u₂ v₂ : ℝ} (hu₁Lo : c_lo ≤ -u₁) (hv₁Lo : c_lo ≤ -v₁)
      (hu₂Lo : c_lo ≤ -u₂) (hv₂Lo : c_lo ≤ -v₂) :
      |inverseHeightSecant u₁ v₁ - inverseHeightSecant u₂ v₂| ≤ L_a0 * (|u₁ - u₂| + |v₁ - v₂|) := by
    have hEq (u v : ℝ) (hu : c_lo ≤ -u) (hv : c_lo ≤ -v) :
        inverseHeightSecant u v = (Real.pi ^ 2 / 3) * (u⁻¹ ^ 1 * v⁻¹ ^ 3 + u⁻¹ ^ 2 * v⁻¹ ^ 2 + u⁻¹ ^ 3 * v⁻¹ ^ 1) := by
      have hu0 : u ≠ 0 := by linarith only [hu, hclo]
      have hv0 : v ≠ 0 := by linarith only [hv, hclo]
      unfold inverseHeightSecant; field_simp [hu0, hv0]
    rw [hEq u₁ v₁ hu₁Lo hv₁Lo, hEq u₂ v₂ hu₂Lo hv₂Lo, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 3)]
    have hm1 := hMonLip 1 3 4 (by norm_num) (by norm_num) rfl hu₁Lo hv₁Lo hu₂Lo hv₂Lo
    have hm2 := hMonLip 2 2 4 (by norm_num) (by norm_num) rfl hu₁Lo hv₁Lo hu₂Lo hv₂Lo
    have hm3 := hMonLip 3 1 4 (by norm_num) (by norm_num) rfl hu₁Lo hv₁Lo hu₂Lo hv₂Lo
    norm_num only at hm1 hm2 hm3
    rw [show (u₁⁻¹ ^ 1 * v₁⁻¹ ^ 3 + u₁⁻¹ ^ 2 * v₁⁻¹ ^ 2 + u₁⁻¹ ^ 3 * v₁⁻¹ ^ 1) -
        (u₂⁻¹ ^ 1 * v₂⁻¹ ^ 3 + u₂⁻¹ ^ 2 * v₂⁻¹ ^ 2 + u₂⁻¹ ^ 3 * v₂⁻¹ ^ 1) =
        (u₁⁻¹ ^ 1 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 1 * v₂⁻¹ ^ 3) +
        (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 2) +
        (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 1 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 1) by ring]
    have hT1 := abs_add_le ((u₁⁻¹ ^ 1 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 1 * v₂⁻¹ ^ 3) + (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 2))
      (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 1 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 1)
    have hT2 := abs_add_le (u₁⁻¹ ^ 1 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 1 * v₂⁻¹ ^ 3) (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 2)
    have hSum : |(u₁⁻¹ ^ 1 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 1 * v₂⁻¹ ^ 3) + (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 2) +
        (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 1 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 1)| ≤ 9 * c_lo⁻¹ ^ 5 * (|u₁ - u₂| + |v₁ - v₂|) := by
      linarith only [hT1, hT2, hm1, hm2, hm3]
    calc (Real.pi ^ 2 / 3) * |(u₁⁻¹ ^ 1 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 1 * v₂⁻¹ ^ 3) +
          (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 2) + (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 1 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 1)|
        ≤ (Real.pi ^ 2 / 3) * (9 * c_lo⁻¹ ^ 5 * (|u₁ - u₂| + |v₁ - v₂|)) :=
          mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = L_a0 * (|u₁ - u₂| + |v₁ - v₂|) := by dsimp only [L_a0]; rw [inv_pow, div_eq_mul_inv]; ring
  -- Helper calculus for `a_sec(u, v) = inverseHeightSecant u v`:
  have hSecDeriv (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
      HasFDerivAt (fun x : ℝ × ℝ => inverseHeightSecant x.1 x.2)
        ((-(Real.pi ^ 2 / 3) * (u⁻¹ ^ 2 * v⁻¹ ^ 3 + 2 * u⁻¹ ^ 3 * v⁻¹ ^ 2 + 3 * u⁻¹ ^ 4 * v⁻¹)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-(Real.pi ^ 2 / 3) * (3 * u⁻¹ * v⁻¹ ^ 4 + 2 * u⁻¹ ^ 2 * v⁻¹ ^ 3 + u⁻¹ ^ 3 * v⁻¹ ^ 2)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
    have hEqLoc : (fun x : ℝ × ℝ => inverseHeightSecant x.1 x.2) =ᶠ[𝓝 (u, v)]
        fun x => (Real.pi ^ 2 / 3) * (x.1⁻¹ ^ 1 * x.2⁻¹ ^ 3 + x.1⁻¹ ^ 2 * x.2⁻¹ ^ 2 + x.1⁻¹ ^ 3 * x.2⁻¹ ^ 1) := by
      filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hu,
        (isOpen_ne.preimage continuous_snd).mem_nhds hv] with x hx1 hx2
      unfold inverseHeightSecant; field_simp [hx1, hx2]
    have hInvPow (k : ℕ) (hk : 1 ≤ k) (a : ℝ) (ha : a ≠ 0) :
        HasDerivAt (fun t : ℝ => t⁻¹ ^ k) (-(k : ℝ) * a⁻¹ ^ (k + 1)) a := by
      have h1 := (hasDerivAt_inv ha).pow k
      convert h1 using 1
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        have hsq : a⁻¹ ^ (k' + 1 + 1) = a⁻¹ ^ k' * (a ^ 2)⁻¹ := by
          rw [show k' + 1 + 1 = k' + 2 by omega, pow_add, pow_two, pow_two, mul_inv]
        rw [hsq]; ring
    have hFst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := hasFDerivAt_fst
    have hSnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := hasFDerivAt_snd
    have h1 := ((hInvPow 1 (by norm_num) u hu).comp_hasFDerivAt (u, v) hFst).mul
      ((hInvPow 3 (by norm_num) v hv).comp_hasFDerivAt (u, v) hSnd)
    have h2 := ((hInvPow 2 (by norm_num) u hu).comp_hasFDerivAt (u, v) hFst).mul
      ((hInvPow 2 (by norm_num) v hv).comp_hasFDerivAt (u, v) hSnd)
    have h3 := ((hInvPow 3 (by norm_num) u hu).comp_hasFDerivAt (u, v) hFst).mul
      ((hInvPow 1 (by norm_num) v hv).comp_hasFDerivAt (u, v) hSnd)
    have hAll := ((h1.add h2).add h3).const_mul (Real.pi ^ 2 / 3)
    refine (hAll.congr_of_eventuallyEq hEqLoc).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hSecPartialBd {u v : ℝ} (huLo : c_lo ≤ -u) (hvLo : c_lo ≤ -v) :
      |-(Real.pi ^ 2 / 3) * (u⁻¹ ^ 2 * v⁻¹ ^ 3 + 2 * u⁻¹ ^ 3 * v⁻¹ ^ 2 + 3 * u⁻¹ ^ 4 * v⁻¹)| ≤ B_d1 ∧
      |-(Real.pi ^ 2 / 3) * (3 * u⁻¹ * v⁻¹ ^ 4 + 2 * u⁻¹ ^ 2 * v⁻¹ ^ 3 + u⁻¹ ^ 3 * v⁻¹ ^ 2)| ≤ B_d1 := by
    have huInv : |u⁻¹| ≤ c_lo⁻¹ := by
      rw [abs_inv, abs_of_neg (by linarith only [huLo, hclo])]; exact inv_anti₀ hclo huLo
    have hvInv : |v⁻¹| ≤ c_lo⁻¹ := by
      rw [abs_inv, abs_of_neg (by linarith only [hvLo, hclo])]; exact inv_anti₀ hclo hvLo
    have hMon (a b : ℕ) (hab : a + b = 5) : |u⁻¹ ^ a * v⁻¹ ^ b| ≤ c_lo⁻¹ ^ 5 := by
      rw [abs_mul, abs_pow, abs_pow, ← hab, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) huInv a) (pow_le_pow_left₀ (abs_nonneg _) hvInv b)
        (by positivity) (by positivity)
    have h1 := hMon 2 3 rfl; have h2 := hMon 3 2 rfl; have h3 := hMon 4 1 rfl; have h4 := hMon 1 4 rfl
    norm_num only [pow_one] at h3 h4
    constructor
    · rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 3)]
      have hTri1 := abs_add_le (u⁻¹ ^ 2 * v⁻¹ ^ 3 + 2 * u⁻¹ ^ 3 * v⁻¹ ^ 2) (3 * u⁻¹ ^ 4 * v⁻¹)
      have hTri2 := abs_add_le (u⁻¹ ^ 2 * v⁻¹ ^ 3) (2 * u⁻¹ ^ 3 * v⁻¹ ^ 2)
      have hA2 : |2 * u⁻¹ ^ 3 * v⁻¹ ^ 2| = 2 * |u⁻¹ ^ 3 * v⁻¹ ^ 2| := by
        rw [mul_assoc, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have hA3 : |3 * u⁻¹ ^ 4 * v⁻¹| = 3 * |u⁻¹ ^ 4 * v⁻¹| := by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hSum : |u⁻¹ ^ 2 * v⁻¹ ^ 3 + 2 * u⁻¹ ^ 3 * v⁻¹ ^ 2 + 3 * u⁻¹ ^ 4 * v⁻¹| ≤ 6 * c_lo⁻¹ ^ 5 := by
        linarith only [hTri1, hTri2, hA2, hA3, h1, h2, h3]
      calc (Real.pi ^ 2 / 3) * |u⁻¹ ^ 2 * v⁻¹ ^ 3 + 2 * u⁻¹ ^ 3 * v⁻¹ ^ 2 + 3 * u⁻¹ ^ 4 * v⁻¹|
          ≤ (Real.pi ^ 2 / 3) * (6 * c_lo⁻¹ ^ 5) := mul_le_mul_of_nonneg_left hSum (by positivity)
        _ = B_d1 := by dsimp only [B_d1]; rw [inv_pow, div_eq_mul_inv]; ring
    · rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 3)]
      have hTri1 := abs_add_le (3 * u⁻¹ * v⁻¹ ^ 4 + 2 * u⁻¹ ^ 2 * v⁻¹ ^ 3) (u⁻¹ ^ 3 * v⁻¹ ^ 2)
      have hTri2 := abs_add_le (3 * u⁻¹ * v⁻¹ ^ 4) (2 * u⁻¹ ^ 2 * v⁻¹ ^ 3)
      have hA3 : |3 * u⁻¹ * v⁻¹ ^ 4| = 3 * |u⁻¹ * v⁻¹ ^ 4| := by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hA2 : |2 * u⁻¹ ^ 2 * v⁻¹ ^ 3| = 2 * |u⁻¹ ^ 2 * v⁻¹ ^ 3| := by
        rw [mul_assoc, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have hSum : |3 * u⁻¹ * v⁻¹ ^ 4 + 2 * u⁻¹ ^ 2 * v⁻¹ ^ 3 + u⁻¹ ^ 3 * v⁻¹ ^ 2| ≤ 6 * c_lo⁻¹ ^ 5 := by
        linarith only [hTri1, hTri2, hA3, hA2, h4, h1, h2]
      calc (Real.pi ^ 2 / 3) * |3 * u⁻¹ * v⁻¹ ^ 4 + 2 * u⁻¹ ^ 2 * v⁻¹ ^ 3 + u⁻¹ ^ 3 * v⁻¹ ^ 2|
          ≤ (Real.pi ^ 2 / 3) * (6 * c_lo⁻¹ ^ 5) := mul_le_mul_of_nonneg_left hSum (by positivity)
        _ = B_d1 := by dsimp only [B_d1]; rw [inv_pow, div_eq_mul_inv]; ring
  have hSecPartialLip {u₁ v₁ u₂ v₂ : ℝ}
      (hu₁Lo : c_lo ≤ -u₁) (hv₁Lo : c_lo ≤ -v₁) (hu₂Lo : c_lo ≤ -u₂) (hv₂Lo : c_lo ≤ -v₂) :
      |(-(Real.pi ^ 2 / 3) * (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 + 2 * u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2 + 3 * u₁⁻¹ ^ 4 * v₁⁻¹)) -
       (-(Real.pi ^ 2 / 3) * (u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3 + 2 * u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2 + 3 * u₂⁻¹ ^ 4 * v₂⁻¹))| ≤
        L_d1 * (|u₁ - u₂| + |v₁ - v₂|) ∧
      |(-(Real.pi ^ 2 / 3) * (3 * u₁⁻¹ * v₁⁻¹ ^ 4 + 2 * u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 + u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2)) -
       (-(Real.pi ^ 2 / 3) * (3 * u₂⁻¹ * v₂⁻¹ ^ 4 + 2 * u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3 + u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2))| ≤
        L_d1 * (|u₁ - u₂| + |v₁ - v₂|) := by
    have hm23 := hMonLip 2 3 5 (by norm_num) (by norm_num) rfl hu₁Lo hv₁Lo hu₂Lo hv₂Lo
    have hm32 := hMonLip 3 2 5 (by norm_num) (by norm_num) rfl hu₁Lo hv₁Lo hu₂Lo hv₂Lo
    have hm41 := hMonLip 4 1 5 (by norm_num) (by norm_num) rfl hu₁Lo hv₁Lo hu₂Lo hv₂Lo
    have hm14 := hMonLip 1 4 5 (by norm_num) (by norm_num) rfl hu₁Lo hv₁Lo hu₂Lo hv₂Lo
    norm_num only [pow_one] at hm23 hm32 hm41 hm14
    constructor
    · rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 3)]
      rw [show (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 + 2 * u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2 + 3 * u₁⁻¹ ^ 4 * v₁⁻¹) -
          (u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3 + 2 * u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2 + 3 * u₂⁻¹ ^ 4 * v₂⁻¹) =
          (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3) +
          2 * (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2) +
          3 * (u₁⁻¹ ^ 4 * v₁⁻¹ - u₂⁻¹ ^ 4 * v₂⁻¹) by ring]
      have hT1 := abs_add_le ((u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3) + 2 * (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2))
        (3 * (u₁⁻¹ ^ 4 * v₁⁻¹ - u₂⁻¹ ^ 4 * v₂⁻¹))
      have hT2 := abs_add_le (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3) (2 * (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hT1
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hT2
      have hSum : |(u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3) + 2 * (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2) +
          3 * (u₁⁻¹ ^ 4 * v₁⁻¹ - u₂⁻¹ ^ 4 * v₂⁻¹)| ≤ 24 * c_lo⁻¹ ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by
        linarith only [hT1, hT2, hm23, hm32, hm41]
      calc (Real.pi ^ 2 / 3) * |(u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3) +
            2 * (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2) + 3 * (u₁⁻¹ ^ 4 * v₁⁻¹ - u₂⁻¹ ^ 4 * v₂⁻¹)|
          ≤ (Real.pi ^ 2 / 3) * (24 * c_lo⁻¹ ^ 6 * (|u₁ - u₂| + |v₁ - v₂|)) :=
            mul_le_mul_of_nonneg_left hSum (by positivity)
        _ = L_d1 * (|u₁ - u₂| + |v₁ - v₂|) := by dsimp only [L_d1]; rw [inv_pow, div_eq_mul_inv]; ring
    · rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 3)]
      rw [show (3 * u₁⁻¹ * v₁⁻¹ ^ 4 + 2 * u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 + u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2) -
          (3 * u₂⁻¹ * v₂⁻¹ ^ 4 + 2 * u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3 + u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2) =
          3 * (u₁⁻¹ * v₁⁻¹ ^ 4 - u₂⁻¹ * v₂⁻¹ ^ 4) +
          2 * (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3) +
          (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2) by ring]
      have hT1 := abs_add_le (3 * (u₁⁻¹ * v₁⁻¹ ^ 4 - u₂⁻¹ * v₂⁻¹ ^ 4) + 2 * (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3))
        (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2)
      have hT2 := abs_add_le (3 * (u₁⁻¹ * v₁⁻¹ ^ 4 - u₂⁻¹ * v₂⁻¹ ^ 4)) (2 * (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hT2
      have hSum : |3 * (u₁⁻¹ * v₁⁻¹ ^ 4 - u₂⁻¹ * v₂⁻¹ ^ 4) + 2 * (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3) +
          (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2)| ≤ 24 * c_lo⁻¹ ^ 6 * (|u₁ - u₂| + |v₁ - v₂|) := by
        linarith only [hT1, hT2, hm14, hm23, hm32]
      calc (Real.pi ^ 2 / 3) * |3 * (u₁⁻¹ * v₁⁻¹ ^ 4 - u₂⁻¹ * v₂⁻¹ ^ 4) +
            2 * (u₁⁻¹ ^ 2 * v₁⁻¹ ^ 3 - u₂⁻¹ ^ 2 * v₂⁻¹ ^ 3) + (u₁⁻¹ ^ 3 * v₁⁻¹ ^ 2 - u₂⁻¹ ^ 3 * v₂⁻¹ ^ 2)|
          ≤ (Real.pi ^ 2 / 3) * (24 * c_lo⁻¹ ^ 6 * (|u₁ - u₂| + |v₁ - v₂|)) :=
            mul_le_mul_of_nonneg_left hSum (by positivity)
        _ = L_d1 * (|u₁ - u₂| + |v₁ - v₂|) := by dsimp only [L_d1]; rw [inv_pow, div_eq_mul_inv]; ring
  refine ⟨C_diff, hCdiffPos, fun {Ω} hΩ {p₀ r D} hr hD hClosSub {F G} hF hG hFPDE hGPDE hFyB hGyB hDiffBd p hp => ?_⟩
  -- Handle trivial case `D = 0`:
  rcases hD.eq_or_lt with rfl | hDPos
  · have hZero : ∀ q ∈ Metric.ball p₀ r, F q - G q = 0 := fun q hq => by
      have h := hDiffBd q hq; exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    have hpB : p ∈ Metric.ball p₀ r := Metric.ball_subset_ball (by linarith only [hr]) hp
    have hEqT : (fun t => F (t, p.2) - G (t, p.2)) =ᶠ[𝓝 p.1] fun _ => (0 : ℝ) := by
      filter_upwards [(Metric.isOpen_ball.preimage (continuous_id.prodMk continuous_const)).mem_nhds
        (show p.1 ∈ (fun t => (t, p.2)) ⁻¹' Metric.ball p₀ r from hpB)] with t ht
      exact hZero (t, p.2) ht
    have hEqY : (fun y => F (p.1, y) - G (p.1, y)) =ᶠ[𝓝 p.2] fun _ => (0 : ℝ) := by
      filter_upwards [(Metric.isOpen_ball.preimage (continuous_const.prodMk continuous_id)).mem_nhds
        (show p.2 ∈ (fun y => (p.1, y)) ⁻¹' Metric.ball p₀ r from hpB)] with y hy
      exact hZero (p.1, y) hy
    unfold inverseHeightSecondT inverseHeightSecondY
    rw [hEqT.deriv.deriv_eq, hEqY.deriv.deriv_eq]
    simp
  -- Non-trivial case `D > 0`: rescale `F_s(x) = r⁻¹ F(p₀ + r • x)` and `G_s(x) = r⁻¹ G(p₀ + r • x)` on `Ω_s`!
  let Φ (x : ℝ × ℝ) : ℝ × ℝ := p₀ + r • x
  let Ω_s : Set (ℝ × ℝ) := Φ ⁻¹' Ω
  have hΦCont : Continuous Φ := by unfold Φ; fun_prop
  have hΩ_sOpen : IsOpen Ω_s := hΩ.preimage hΦCont
  have hClos_s : Metric.closedBall (0 : ℝ × ℝ) 1 ⊆ Ω_s := fun x hx => by
    refine hClosSub ?_
    rw [Metric.mem_closedBall, dist_eq_norm, show Φ x - p₀ = r • x by dsimp only [Φ]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    nlinarith only [hx, hr]
  let F_s (x : ℝ × ℝ) : ℝ := r⁻¹ * F (Φ x)
  let G_s (x : ℝ × ℝ) : ℝ := r⁻¹ * G (Φ x)
  have hΦCD : ContDiff ℝ 2 Φ := by unfold Φ; fun_prop
  have hF_sCD : ContDiffOn ℝ 2 F_s Ω_s := contDiffOn_const.mul (hF.comp hΦCD.contDiffOn fun _ hx => hx)
  have hG_sCD : ContDiffOn ℝ 2 G_s Ω_s := contDiffOn_const.mul (hG.comp hΦCD.contDiffOn fun _ hx => hx)
  have hRescaleDeriv {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 2 H Ω) :
      let H_s (x : ℝ × ℝ) : ℝ := r⁻¹ * H (Φ x)
      (∀ x ∈ Ω_s, fderiv ℝ H_s x = fderiv ℝ H (Φ x)) ∧
      (∀ x ∈ Ω_s, inverseHeightPartialY H_s x = inverseHeightPartialY H (Φ x)) ∧
      (∀ x ∈ Ω_s, inverseHeightSecondT H_s x = r * inverseHeightSecondT H (Φ x)) ∧
      (∀ x ∈ Ω_s, inverseHeightSecondY H_s x = r * inverseHeightSecondY H (Φ x)) := by
    intro H_s
    have hFD (x : ℝ × ℝ) (hx : x ∈ Ω_s) : fderiv ℝ H_s x = fderiv ℝ H (Φ x) := by
      have h1 := ((hH.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
      have h2 : HasFDerivAt Φ (r • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := by
        have hAdd := (hasFDerivAt_const (𝕜 := ℝ) p₀ x).add ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
        rw [zero_add] at hAdd
        exact hAdd
      have h3 := ((h1.comp x h2).const_mul r⁻¹).fderiv
      change fderiv ℝ (fun y => r⁻¹ * (H ∘ Φ) y) x = _
      rw [h3]; apply ContinuousLinearMap.ext; intro v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.map_smul, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    have hH_sCD : ContDiffOn ℝ 2 H_s Ω_s := contDiffOn_const.mul (hH.comp hΦCD.contDiffOn fun _ h => h)
    have hPy (x : ℝ × ℝ) (hx : x ∈ Ω_s) : inverseHeightPartialY H_s x = inverseHeightPartialY H (Φ x) := by
      rw [inverseHeightPartialY_eq_fderiv ((hH_sCD.contDiffAt (hΩ_sOpen.mem_nhds hx)).differentiableAt (by norm_num)),
        inverseHeightPartialY_eq_fderiv ((hH.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)), hFD x hx]
    have hH_s1 : ContDiffOn ℝ 1 (fun x => fderiv ℝ H_s x (1, 0)) Ω_s :=
      (hH_sCD.fderiv_of_isOpen hΩ_sOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    have hH_s2 : ContDiffOn ℝ 1 (fun x => fderiv ℝ H_s x (0, 1)) Ω_s :=
      (hH_sCD.fderiv_of_isOpen hΩ_sOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    have hH1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ H y (1, 0)) Ω :=
      (hH.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    have hH2 : ContDiffOn ℝ 1 (fun y => fderiv ℝ H y (0, 1)) Ω :=
      (hH.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    have hSecT (x : ℝ × ℝ) (hx : x ∈ Ω_s) : inverseHeightSecondT H_s x = r * inverseHeightSecondT H (Φ x) := by
      have hNear1 : deriv (fun s => H_s (s, x.2)) =ᶠ[𝓝 x.1] fun t => fderiv ℝ H (Φ (t, x.2)) (1, 0) := by
        filter_upwards [(hΩ_sOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hx] with t ht'
        have hd := ((hH_sCD.contDiffAt (hΩ_sOpen.mem_nhds ht')).differentiableAt (by norm_num)).hasFDerivAt
        exact ((hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x.2))).deriv).trans
          (by rw [hFD _ ht'])
      have hNear2 : deriv (fun s => H (s, (Φ x).2)) =ᶠ[𝓝 (Φ x).1] fun t => fderiv ℝ H (t, (Φ x).2) (1, 0) := by
        filter_upwards [(hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hx] with t ht'
        have hd := ((hH.contDiffAt (hΩ.mem_nhds ht')).differentiableAt (by norm_num)).hasFDerivAt
        exact (hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (Φ x).2))).deriv
      unfold inverseHeightSecondT
      rw [hNear1.deriv_eq, hNear2.deriv_eq]
      have hd1 := ((hH1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
      have hd2 : HasDerivAt (fun s : ℝ => Φ (s, x.2)) (r • ((1 : ℝ), (0 : ℝ))) x.1 := by
        have h : (fun s : ℝ => Φ (s, x.2)) = fun s => (p₀.1 + r * s, p₀.2 + r * x.2) := funext fun s => by
          dsimp only [Φ]; ext <;> simp
        rw [h]
        have hd1' : HasDerivAt (fun s : ℝ => p₀.1 + r * s) r x.1 := by
          simpa using ((hasDerivAt_id x.1).const_mul r).const_add p₀.1
        have hd := hd1'.prodMk (hasDerivAt_const x.1 (p₀.2 + r * x.2))
        convert hd using 1; ext <;> simp
      have hL := (hd1.comp_hasDerivAt x.1 hd2).deriv
      rw [ContinuousLinearMap.map_smul, smul_eq_mul] at hL
      have hR := (hd1.comp_hasDerivAt (Φ x).1 ((hasDerivAt_id (Φ x).1).prodMk (hasDerivAt_const (Φ x).1 (Φ x).2))).deriv
      exact hL.trans (congr_arg (r * ·) hR.symm)
    have hSecY (x : ℝ × ℝ) (hx : x ∈ Ω_s) : inverseHeightSecondY H_s x = r * inverseHeightSecondY H (Φ x) := by
      have hNear1 : deriv (fun s => H_s (x.1, s)) =ᶠ[𝓝 x.2] fun y => fderiv ℝ H (Φ (x.1, y)) (0, 1) := by
        filter_upwards [(hΩ_sOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hx] with y hy'
        have hd := ((hH_sCD.contDiffAt (hΩ_sOpen.mem_nhds hy')).differentiableAt (by norm_num)).hasFDerivAt
        exact ((hd.comp_hasDerivAt y ((hasDerivAt_const y x.1).prodMk (hasDerivAt_id y))).deriv).trans
          (by rw [hFD _ hy']; rfl)
      have hNear2 : deriv (fun s => H ((Φ x).1, s)) =ᶠ[𝓝 (Φ x).2] fun y => fderiv ℝ H ((Φ x).1, y) (0, 1) := by
        filter_upwards [(hΩ.preimage (continuous_const.prodMk continuous_id)).mem_nhds hx] with y hy'
        have hd := ((hH.contDiffAt (hΩ.mem_nhds hy')).differentiableAt (by norm_num)).hasFDerivAt
        exact (hd.comp_hasDerivAt y ((hasDerivAt_const y (Φ x).1).prodMk (hasDerivAt_id y))).deriv
      unfold inverseHeightSecondY
      rw [hNear1.deriv_eq, hNear2.deriv_eq]
      have hd1 := ((hH2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
      have hd2 : HasDerivAt (fun s : ℝ => Φ (x.1, s)) (r • ((0 : ℝ), (1 : ℝ))) x.2 := by
        have h : (fun s : ℝ => Φ (x.1, s)) = fun s => (p₀.1 + r * x.1, p₀.2 + r * s) := funext fun s => by
          dsimp only [Φ]; ext <;> simp
        rw [h]
        have hd2' : HasDerivAt (fun s : ℝ => p₀.2 + r * s) r x.2 := by
          simpa using ((hasDerivAt_id x.2).const_mul r).const_add p₀.2
        have hd := (hasDerivAt_const x.2 (p₀.1 + r * x.1)).prodMk hd2'
        convert hd using 1; ext <;> simp
      have hL := (hd1.comp_hasDerivAt x.2 hd2).deriv
      rw [ContinuousLinearMap.map_smul, smul_eq_mul] at hL
      have hR := (hd1.comp_hasDerivAt (Φ x).2 ((hasDerivAt_const (Φ x).2 (Φ x).1).prodMk (hasDerivAt_id (Φ x).2))).deriv
      exact hL.trans (congr_arg (r * ·) hR.symm)
    exact ⟨hFD, hPy, hSecT, hSecY⟩
  obtain ⟨hF_sFD, hF_sPy, hF_sSecT, hF_sSecY⟩ := hRescaleDeriv hF
  obtain ⟨hG_sFD, hG_sPy, hG_sSecT, hG_sSecY⟩ := hRescaleDeriv hG
  have hF_sPDE (x : ℝ × ℝ) (hx : x ∈ Ω_s) : SatisfiesInverseHeightEquation F_s x := by
    unfold SatisfiesInverseHeightEquation
    rw [hF_sSecT x hx, hF_sPy x hx, hF_sSecY x hx, ← mul_assoc, mul_comm (Real.pi ^ 2 * _), mul_assoc, ← mul_add,
      hFPDE (Φ x) hx, mul_zero]
  have hG_sPDE (x : ℝ × ℝ) (hx : x ∈ Ω_s) : SatisfiesInverseHeightEquation G_s x := by
    unfold SatisfiesInverseHeightEquation
    rw [hG_sSecT x hx, hG_sPy x hx, hG_sSecY x hx, ← mul_assoc, mul_comm (Real.pi ^ 2 * _), mul_assoc, ← mul_add,
      hGPDE (Φ x) hx, mul_zero]
  have hF_syB (x : ℝ × ℝ) (hx : x ∈ Ω_s) : c_lo ≤ -inverseHeightPartialY F_s x ∧ -inverseHeightPartialY F_s x ≤ c_hi := by
    rw [hF_sPy x hx]; exact hFyB (Φ x) hx
  have hG_syB (x : ℝ × ℝ) (hx : x ∈ Ω_s) : c_lo ≤ -inverseHeightPartialY G_s x ∧ -inverseHeightPartialY G_s x ≤ c_hi := by
    rw [hG_sPy x hx]; exact hGyB (Φ x) hx
  -- Uniform `C^{1, α₀/2}` bounds on `F_s_y` and `G_s_y` on `ball 0 (13/16)`:
  obtain ⟨hF_sySup, hF_syHold⟩ := hFyUnit hΩ_sOpen hClos_s hF_sCD hF_sPDE hF_syB
  obtain ⟨hG_sySup, hG_syHold⟩ := hFyUnit hΩ_sOpen hClos_s hG_sCD hG_sPDE hG_syB
  -- Widman exponent bounds `0 < α₀ ≤ 1 / 2` directly from `widmanExp`:
  have hα₀Bounds : 0 < α₀ ∧ α₀ ≤ 1 / 2 := by
    dsimp only [α₀, widmanExp]
    let K_c : ℝ := (80 * max 1 Lam / min 1 lam) * 6400
    let θ : ℝ := K_c / (1 + K_c)
    have hMinLe1 : min 1 lam ≤ 1 := min_le_left 1 lam
    have hMaxGe1 : 1 ≤ max 1 Lam := le_max_left 1 Lam
    have hKcGe1 : 1 ≤ K_c := by
      dsimp only [K_c]
      have h1 : (80 : ℝ) ≤ 80 * max 1 Lam / min 1 lam := by rw [le_div_iff₀ hMinPos]; nlinarith only [hMaxGe1, hMinLe1]
      linarith only [h1]
    have hKcPos : 0 < K_c := zero_lt_one.trans_le hKcGe1
    have hθPos : 0 < θ := div_pos hKcPos (by linarith only [hKcPos])
    have hθLt1 : θ < 1 := (div_lt_one (by linarith only [hKcPos])).mpr (by linarith only [hKcPos])
    have hθGeHalf : 1 / 2 ≤ θ := by
      dsimp only [θ]; rw [div_le_div_iff₀ two_pos (by linarith only [hKcPos])]; linarith only [hKcGe1]
    have hθInvGt1 : 1 < θ⁻¹ := one_lt_inv_iff₀.mpr ⟨hθPos, hθLt1⟩
    have hθInvLe2 : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθPos two_pos]; norm_num; exact hθGeHalf
    have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨div_pos (Real.log_pos hθInvGt1) (by positivity), ?_⟩
    have hL : Real.log θ⁻¹ ≤ Real.log 2 := Real.log_le_log (inv_pos.mpr hθPos) hθInvLe2
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith only [hL]
  have hα₀Pos : 0 < α₀ := hα₀Bounds.1
  have hα₀HalfPos : 0 < α₀ / 2 := half_pos hα₀Pos
  have hα₀QuarterPos : 0 < α₀ / 4 := by positivity
  have hα₀HalfLt2 : α₀ / 2 < 2 := by linarith only [hα₀Bounds.2]
  have hα₀QuarterLt2 : α₀ / 4 < 2 := by linarith only [hα₀Bounds.2]
  -- Set up normalized difference `V(x) = D⁻¹ * (F (Φ x) - G (Φ x)) = (r / D) * (F_s x - G_s x)` on `ball 0 (13/16)`!
  let B13 : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) (13 / 16)
  let B11 : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) (11 / 16)
  have hB13Sub1 : B13 ⊆ Metric.ball (0 : ℝ × ℝ) 1 := Metric.ball_subset_ball (by norm_num)
  have hB11Sub13 : B11 ⊆ B13 := Metric.ball_subset_ball (by norm_num)
  have hB1SubΩ_s : Metric.ball (0 : ℝ × ℝ) 1 ⊆ Ω_s := Metric.ball_subset_closedBall.trans hClos_s
  let F_s_y : ℝ × ℝ → ℝ := fun x => fderiv ℝ F_s x (0, 1)
  let G_s_y : ℝ × ℝ → ℝ := fun x => fderiv ℝ G_s x (0, 1)
  let a_sec : ℝ × ℝ → ℝ := fun x => inverseHeightSecant (F_s_y x) (G_s_y x)
  let V : ℝ × ℝ → ℝ := fun x => D⁻¹ * (F (Φ x) - G (Φ x))
  have hVEq (x : ℝ × ℝ) : V x = (r / D) * (F_s x - G_s x) := by
    dsimp only [V, F_s, G_s]; field_simp [hr.ne', hDPos.ne']
  have hF_syEq (x : ℝ × ℝ) (hx : x ∈ Ω_s) : F_s_y x = inverseHeightPartialY F_s x :=
    (inverseHeightPartialY_eq_fderiv ((hF_sCD.contDiffAt (hΩ_sOpen.mem_nhds hx)).differentiableAt (by norm_num))).symm
  have hG_syEq (x : ℝ × ℝ) (hx : x ∈ Ω_s) : G_s_y x = inverseHeightPartialY G_s x :=
    (inverseHeightPartialY_eq_fderiv ((hG_sCD.contDiffAt (hΩ_sOpen.mem_nhds hx)).differentiableAt (by norm_num))).symm
  have hF_syCD1 : ContDiffOn ℝ 1 F_s_y Ω_s :=
    (hF_sCD.fderiv_of_isOpen hΩ_sOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hG_syCD1 : ContDiffOn ℝ 1 G_s_y Ω_s :=
    (hG_sCD.fderiv_of_isOpen hΩ_sOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  -- Ellipticity, `C¹` smoothness, and `C^{1, α₀/4}` bounds of `a_sec` on `B13`:
  have haGe (x : ℝ × ℝ) (hx : x ∈ Ω_s) : lam ≤ a_sec x :=
    (inverseHeightSecant_bounds hclo (by rw [hF_syEq x hx]; exact (hF_syB x hx).1)
      (by rw [hF_syEq x hx]; exact (hF_syB x hx).2)
      (by rw [hG_syEq x hx]; exact (hG_syB x hx).1)
      (by rw [hG_syEq x hx]; exact (hG_syB x hx).2)).1
  have haLe (x : ℝ × ℝ) (hx : x ∈ Ω_s) : a_sec x ≤ Lam :=
    (inverseHeightSecant_bounds (C := c_hi) hclo (by rw [hF_syEq x hx]; exact (hF_syB x hx).1)
      (by rw [hF_syEq x hx]; exact (hF_syB x hx).2)
      (by rw [hG_syEq x hx]; exact (hG_syB x hx).1)
      (by rw [hG_syEq x hx]; exact (hG_syB x hx).2)).2
  have haCD1 : ContDiffOn ℝ 1 a_sec Ω_s := by
    intro x hx
    have huNe : F_s_y x ≠ 0 := by rw [hF_syEq x hx]; linarith only [(hF_syB x hx).1, hclo]
    have hvNe : G_s_y x ≠ 0 := by rw [hG_syEq x hx]; linarith only [(hG_syB x hx).1, hclo]
    have hNum : ContDiffAt ℝ 1 (fun q => (Real.pi ^ 2 / 3) * (F_s_y q ^ 2 + F_s_y q * G_s_y q + G_s_y q ^ 2)) x :=
      contDiffAt_const.mul (((hF_syCD1.contDiffAt (hΩ_sOpen.mem_nhds hx)).pow 2).add
        ((hF_syCD1.contDiffAt (hΩ_sOpen.mem_nhds hx)).mul (hG_syCD1.contDiffAt (hΩ_sOpen.mem_nhds hx))) |>.add
        ((hG_syCD1.contDiffAt (hΩ_sOpen.mem_nhds hx)).pow 2))
    have hDen : ContDiffAt ℝ 1 (fun q => F_s_y q ^ 3 * G_s_y q ^ 3) x :=
      ((hF_syCD1.contDiffAt (hΩ_sOpen.mem_nhds hx)).pow 3).mul ((hG_syCD1.contDiffAt (hΩ_sOpen.mem_nhds hx)).pow 3)
    exact (hNum.div hDen (mul_ne_zero (pow_ne_zero 3 huNe) (pow_ne_zero 3 hvNe))).contDiffWithinAt
  -- Exact chain rule for `fderiv ℝ a_sec x v` on `Ω_s`:
  let g₁ (u v : ℝ) : ℝ := -(Real.pi ^ 2 / 3) * (u⁻¹ ^ 2 * v⁻¹ ^ 3 + 2 * u⁻¹ ^ 3 * v⁻¹ ^ 2 + 3 * u⁻¹ ^ 4 * v⁻¹)
  let g₂ (u v : ℝ) : ℝ := -(Real.pi ^ 2 / 3) * (3 * u⁻¹ * v⁻¹ ^ 4 + 2 * u⁻¹ ^ 2 * v⁻¹ ^ 3 + u⁻¹ ^ 3 * v⁻¹ ^ 2)
  have haFderiv (x : ℝ × ℝ) (hx : x ∈ Ω_s) (v : ℝ × ℝ) :
      fderiv ℝ a_sec x v = g₁ (F_s_y x) (G_s_y x) * fderiv ℝ F_s_y x v + g₂ (F_s_y x) (G_s_y x) * fderiv ℝ G_s_y x v := by
    have huNe : F_s_y x ≠ 0 := by rw [hF_syEq x hx]; linarith only [(hF_syB x hx).1, hclo]
    have hvNe : G_s_y x ≠ 0 := by rw [hG_syEq x hx]; linarith only [(hG_syB x hx).1, hclo]
    have h1 := hSecDeriv (F_s_y x) (G_s_y x) huNe hvNe
    have hComp := (h1.comp x (((hF_syCD1.contDiffAt (hΩ_sOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.prodMk
      ((hG_syCD1.contDiffAt (hΩ_sOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt)).fderiv
    change fderiv ℝ ((fun z : ℝ × ℝ => inverseHeightSecant z.1 z.2) ∘ fun q => (F_s_y q, G_s_y q)) x v = _
    rw [hComp]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, smul_eq_mul, g₁, g₂]
  -- Distance bound `dist x y ≤ 2` on `B13`, giving exponent monotonicity `d^γ₂ ≤ 2^(γ₂-γ₁) d^γ₁`:
  have hDistLe2 {x y : ℝ × ℝ} (hx : x ∈ B13) (hy : y ∈ B13) : dist x y ≤ 2 := by
    rw [Metric.mem_ball] at hx hy
    have hTri := dist_triangle_right x y 0
    linarith only [hTri, hx, hy]
  have hPowDown {d γ₁ γ₂ : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
      d ^ γ₂ ≤ (2 : ℝ) ^ (γ₂ - γ₁) * d ^ γ₁ := by
    rcases hd0.eq_or_lt with rfl | hdPos
    · rw [Real.zero_rpow (hγ₁.trans_le hγ).ne', Real.zero_rpow hγ₁.ne', mul_zero]
    · have hSplit : d ^ γ₂ = d ^ (γ₂ - γ₁) * d ^ γ₁ := by rw [← Real.rpow_add hdPos, sub_add_cancel]
      rw [hSplit]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd0 hd2 (sub_nonneg.mpr hγ)) (Real.rpow_nonneg hd0 _)
  have hHa0Hold (x : ℝ × ℝ) (hx : x ∈ B13) (y : ℝ × ℝ) (hy : y ∈ B13) :
      |a_sec x - a_sec y| ≤ H_a0 * dist x y ^ (α₀ / 2) := by
    have hxΩ := hB1SubΩ_s (hB13Sub1 hx); have hyΩ := hB1SubΩ_s (hB13Sub1 hy)
    have h1 := hSecLip (u₁ := F_s_y x) (v₁ := G_s_y x) (u₂ := F_s_y y) (v₂ := G_s_y y)
      (by rw [hF_syEq x hxΩ]; exact (hF_syB x hxΩ).1) (by rw [hG_syEq x hxΩ]; exact (hG_syB x hxΩ).1)
      (by rw [hF_syEq y hyΩ]; exact (hF_syB y hyΩ).1) (by rw [hG_syEq y hyΩ]; exact (hG_syB y hyΩ).1)
    have h2 := (hF_syHold x hx y hy).1
    have h3 := (hG_syHold x hx y hy).1
    have h4 := hPowDown dist_nonneg (hDistLe2 hx hy) hα₀HalfPos (by linarith only [hα₀Pos] : α₀ / 2 ≤ α₀)
    rw [show α₀ - α₀ / 2 = α₀ / 2 by ring] at h4
    have hLa0NN : 0 ≤ L_a0 := by dsimp only [L_a0]; positivity
    calc |a_sec x - a_sec y| ≤ L_a0 * (|F_s_y x - F_s_y y| + |G_s_y x - G_s_y y|) := h1
      _ ≤ L_a0 * (C_y * dist x y ^ α₀ + C_y * dist x y ^ α₀) := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hLa0NN
      _ = 2 * L_a0 * C_y * dist x y ^ α₀ := by ring
      _ ≤ 2 * L_a0 * C_y * ((2 : ℝ) ^ (α₀ / 2) * dist x y ^ (α₀ / 2)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = H_a0 * dist x y ^ (α₀ / 2) := by dsimp only [H_a0]; ring
  have hHa0'Hold (x : ℝ × ℝ) (hx : x ∈ B13) (y : ℝ × ℝ) (hy : y ∈ B13) :
      |a_sec x - a_sec y| ≤ H_a0' * dist x y ^ (α₀ / 4) := by
    have h1 := hHa0Hold x hx y hy
    have h2 := hPowDown dist_nonneg (hDistLe2 hx hy) hα₀QuarterPos (by linarith only [hα₀Pos] : α₀ / 4 ≤ α₀ / 2)
    rw [show α₀ / 2 - α₀ / 4 = α₀ / 4 by ring] at h2
    have hHa0NN : 0 ≤ H_a0 := by dsimp only [H_a0, L_a0]; positivity
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hHa0NN).trans_eq (by dsimp only [H_a0']; ring))
  have haDerBd (x : ℝ × ℝ) (hx : x ∈ B13) :
      |fderiv ℝ a_sec x (1, 0)| ≤ M_a ∧ |fderiv ℝ a_sec x (0, 1)| ≤ M_a := by
    have hxΩ := hB1SubΩ_s (hB13Sub1 hx)
    have hG := hSecPartialBd (u := F_s_y x) (v := G_s_y x)
      (by rw [hF_syEq x hxΩ]; exact (hF_syB x hxΩ).1) (by rw [hG_syEq x hxΩ]; exact (hG_syB x hxΩ).1)
    have hBd1NN : 0 ≤ B_d1 := by dsimp only [B_d1]; positivity
    have hDir {v : ℝ × ℝ} (hFv : |fderiv ℝ F_s_y x v| ≤ C_y) (hGv : |fderiv ℝ G_s_y x v| ≤ C_y) :
        |fderiv ℝ a_sec x v| ≤ M_a := by
      rw [haFderiv x hxΩ v]
      have hT := abs_add_le (g₁ (F_s_y x) (G_s_y x) * fderiv ℝ F_s_y x v) (g₂ (F_s_y x) (G_s_y x) * fderiv ℝ G_s_y x v)
      rw [abs_mul (g₁ _ _), abs_mul (g₂ _ _)] at hT
      have h1 : |g₁ (F_s_y x) (G_s_y x)| * |fderiv ℝ F_s_y x v| ≤ B_d1 * C_y := mul_le_mul hG.1 hFv (abs_nonneg _) hBd1NN
      have h2 : |g₂ (F_s_y x) (G_s_y x)| * |fderiv ℝ G_s_y x v| ≤ B_d1 * C_y := mul_le_mul hG.2 hGv (abs_nonneg _) hBd1NN
      dsimp only [M_a]; linarith only [hT, h1, h2]
    exact ⟨hDir (hF_sySup x hx).2.1 (hG_sySup x hx).2.1, hDir (hF_sySup x hx).2.2 (hG_sySup x hx).2.2⟩
  have haDerHold (x : ℝ × ℝ) (hx : x ∈ B13) (y : ℝ × ℝ) (hy : y ∈ B13) :
      |fderiv ℝ a_sec x (1, 0) - fderiv ℝ a_sec y (1, 0)| ≤ H_a * dist x y ^ (α₀ / 4) ∧
      |fderiv ℝ a_sec x (0, 1) - fderiv ℝ a_sec y (0, 1)| ≤ H_a * dist x y ^ (α₀ / 4) := by
    have hxΩ := hB1SubΩ_s (hB13Sub1 hx); have hyΩ := hB1SubΩ_s (hB13Sub1 hy)
    have hGx := hSecPartialBd (u := F_s_y x) (v := G_s_y x)
      (by rw [hF_syEq x hxΩ]; exact (hF_syB x hxΩ).1) (by rw [hG_syEq x hxΩ]; exact (hG_syB x hxΩ).1)
    have hGL := hSecPartialLip (u₁ := F_s_y x) (v₁ := G_s_y x) (u₂ := F_s_y y) (v₂ := G_s_y y)
      (by rw [hF_syEq x hxΩ]; exact (hF_syB x hxΩ).1) (by rw [hG_syEq x hxΩ]; exact (hG_syB x hxΩ).1)
      (by rw [hF_syEq y hyΩ]; exact (hF_syB y hyΩ).1) (by rw [hG_syEq y hyΩ]; exact (hG_syB y hyΩ).1)
    have hBd1NN : 0 ≤ B_d1 := by dsimp only [B_d1]; positivity
    have hLd1NN : 0 ≤ L_d1 := by dsimp only [L_d1]; positivity
    have hD1 := hPowDown dist_nonneg (hDistLe2 hx hy) hα₀HalfPos (by linarith only [hα₀Pos] : α₀ / 2 ≤ α₀)
    rw [show α₀ - α₀ / 2 = α₀ / 2 by ring] at hD1
    have hD2 := hPowDown dist_nonneg (hDistLe2 hx hy) hα₀QuarterPos (by linarith only [hα₀Pos] : α₀ / 4 ≤ α₀ / 2)
    rw [show α₀ / 2 - α₀ / 4 = α₀ / 4 by ring] at hD2
    have hDir {v : ℝ × ℝ} (hFvy : |fderiv ℝ F_s_y y v| ≤ C_y) (hGvy : |fderiv ℝ G_s_y y v| ≤ C_y)
        (hFH : |fderiv ℝ F_s_y x v - fderiv ℝ F_s_y y v| ≤ C_y * dist x y ^ (α₀ / 2))
        (hGH : |fderiv ℝ G_s_y x v - fderiv ℝ G_s_y y v| ≤ C_y * dist x y ^ (α₀ / 2)) :
        |fderiv ℝ a_sec x v - fderiv ℝ a_sec y v| ≤ H_a * dist x y ^ (α₀ / 4) := by
      rw [haFderiv x hxΩ v, haFderiv y hyΩ v]
      rw [show g₁ (F_s_y x) (G_s_y x) * fderiv ℝ F_s_y x v + g₂ (F_s_y x) (G_s_y x) * fderiv ℝ G_s_y x v -
          (g₁ (F_s_y y) (G_s_y y) * fderiv ℝ F_s_y y v + g₂ (F_s_y y) (G_s_y y) * fderiv ℝ G_s_y y v) =
          (g₁ (F_s_y x) (G_s_y x) * (fderiv ℝ F_s_y x v - fderiv ℝ F_s_y y v) +
            (g₁ (F_s_y x) (G_s_y x) - g₁ (F_s_y y) (G_s_y y)) * fderiv ℝ F_s_y y v) +
          (g₂ (F_s_y x) (G_s_y x) * (fderiv ℝ G_s_y x v - fderiv ℝ G_s_y y v) +
            (g₂ (F_s_y x) (G_s_y x) - g₂ (F_s_y y) (G_s_y y)) * fderiv ℝ G_s_y y v) by ring]
      have hG1Lip : |g₁ (F_s_y x) (G_s_y x) - g₁ (F_s_y y) (G_s_y y)| ≤ 2 * L_d1 * C_y * (2 : ℝ) ^ (α₀ / 2) * dist x y ^ (α₀ / 2) := by
        calc |g₁ (F_s_y x) (G_s_y x) - g₁ (F_s_y y) (G_s_y y)|
            ≤ L_d1 * (|F_s_y x - F_s_y y| + |G_s_y x - G_s_y y|) := hGL.1
          _ ≤ L_d1 * (C_y * dist x y ^ α₀ + C_y * dist x y ^ α₀) :=
              mul_le_mul_of_nonneg_left (add_le_add (hF_syHold x hx y hy).1 (hG_syHold x hx y hy).1) hLd1NN
          _ = 2 * L_d1 * C_y * dist x y ^ α₀ := by ring
          _ ≤ 2 * L_d1 * C_y * ((2 : ℝ) ^ (α₀ / 2) * dist x y ^ (α₀ / 2)) := mul_le_mul_of_nonneg_left hD1 (by positivity)
          _ = 2 * L_d1 * C_y * (2 : ℝ) ^ (α₀ / 2) * dist x y ^ (α₀ / 2) := by ring
      have hG2Lip : |g₂ (F_s_y x) (G_s_y x) - g₂ (F_s_y y) (G_s_y y)| ≤ 2 * L_d1 * C_y * (2 : ℝ) ^ (α₀ / 2) * dist x y ^ (α₀ / 2) := by
        calc |g₂ (F_s_y x) (G_s_y x) - g₂ (F_s_y y) (G_s_y y)|
            ≤ L_d1 * (|F_s_y x - F_s_y y| + |G_s_y x - G_s_y y|) := hGL.2
          _ ≤ L_d1 * (C_y * dist x y ^ α₀ + C_y * dist x y ^ α₀) :=
              mul_le_mul_of_nonneg_left (add_le_add (hF_syHold x hx y hy).1 (hG_syHold x hx y hy).1) hLd1NN
          _ = 2 * L_d1 * C_y * dist x y ^ α₀ := by ring
          _ ≤ 2 * L_d1 * C_y * ((2 : ℝ) ^ (α₀ / 2) * dist x y ^ (α₀ / 2)) := mul_le_mul_of_nonneg_left hD1 (by positivity)
          _ = 2 * L_d1 * C_y * (2 : ℝ) ^ (α₀ / 2) * dist x y ^ (α₀ / 2) := by ring
      have hA1 : |g₁ (F_s_y x) (G_s_y x) * (fderiv ℝ F_s_y x v - fderiv ℝ F_s_y y v)| ≤ B_d1 * C_y * dist x y ^ (α₀ / 2) := by
        rw [abs_mul]; exact (mul_le_mul hGx.1 hFH (abs_nonneg _) hBd1NN).trans_eq (by ring)
      have hA2 : |(g₁ (F_s_y x) (G_s_y x) - g₁ (F_s_y y) (G_s_y y)) * fderiv ℝ F_s_y y v| ≤
          2 * L_d1 * C_y ^ 2 * (2 : ℝ) ^ (α₀ / 2) * dist x y ^ (α₀ / 2) := by
        rw [abs_mul]; exact (mul_le_mul hG1Lip hFvy (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hB1 : |g₂ (F_s_y x) (G_s_y x) * (fderiv ℝ G_s_y x v - fderiv ℝ G_s_y y v)| ≤ B_d1 * C_y * dist x y ^ (α₀ / 2) := by
        rw [abs_mul]; exact (mul_le_mul hGx.2 hGH (abs_nonneg _) hBd1NN).trans_eq (by ring)
      have hB2 : |(g₂ (F_s_y x) (G_s_y x) - g₂ (F_s_y y) (G_s_y y)) * fderiv ℝ G_s_y y v| ≤
          2 * L_d1 * C_y ^ 2 * (2 : ℝ) ^ (α₀ / 2) * dist x y ^ (α₀ / 2) := by
        rw [abs_mul]; exact (mul_le_mul hG2Lip hGvy (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hT1 := abs_add_le
        (g₁ (F_s_y x) (G_s_y x) * (fderiv ℝ F_s_y x v - fderiv ℝ F_s_y y v) + (g₁ (F_s_y x) (G_s_y x) - g₁ (F_s_y y) (G_s_y y)) * fderiv ℝ F_s_y y v)
        (g₂ (F_s_y x) (G_s_y x) * (fderiv ℝ G_s_y x v - fderiv ℝ G_s_y y v) + (g₂ (F_s_y x) (G_s_y x) - g₂ (F_s_y y) (G_s_y y)) * fderiv ℝ G_s_y y v)
      have hT2 := abs_add_le (g₁ (F_s_y x) (G_s_y x) * (fderiv ℝ F_s_y x v - fderiv ℝ F_s_y y v))
        ((g₁ (F_s_y x) (G_s_y x) - g₁ (F_s_y y) (G_s_y y)) * fderiv ℝ F_s_y y v)
      have hT3 := abs_add_le (g₂ (F_s_y x) (G_s_y x) * (fderiv ℝ G_s_y x v - fderiv ℝ G_s_y y v))
        ((g₂ (F_s_y x) (G_s_y x) - g₂ (F_s_y y) (G_s_y y)) * fderiv ℝ G_s_y y v)
      have hHalf : |g₁ (F_s_y x) (G_s_y x) * (fderiv ℝ F_s_y x v - fderiv ℝ F_s_y y v) +
          (g₁ (F_s_y x) (G_s_y x) - g₁ (F_s_y y) (G_s_y y)) * fderiv ℝ F_s_y y v +
          (g₂ (F_s_y x) (G_s_y x) * (fderiv ℝ G_s_y x v - fderiv ℝ G_s_y y v) +
          (g₂ (F_s_y x) (G_s_y x) - g₂ (F_s_y y) (G_s_y y)) * fderiv ℝ G_s_y y v)| ≤
          2 * (B_d1 * C_y + 2 * L_d1 * C_y ^ 2 * (2 : ℝ) ^ (α₀ / 2)) * dist x y ^ (α₀ / 2) := by
        linarith only [hT1, hT2, hT3, hA1, hA2, hB1, hB2]
      exact hHalf.trans ((mul_le_mul_of_nonneg_left hD2 (by positivity)).trans_eq (by dsimp only [H_a]; ring))
    exact ⟨hDir (hF_sySup y hy).2.1 (hG_sySup y hy).2.1 (hF_syHold x hx y hy).2.1 (hG_syHold x hx y hy).2.1,
      hDir (hF_sySup y hy).2.2 (hG_sySup y hy).2.2 (hF_syHold x hx y hy).2.2 (hG_syHold x hx y hy).2.2⟩
  -- Weak PDE for `V = (r / D) * (F_s - G_s)` on `ball 0 1` (and restricted to `B13`, `B11`):
  have hVCD2 : ContDiffOn ℝ 2 V Ω_s := (contDiffOn_const.mul (hF_sCD.sub hG_sCD)).congr fun x _ => hVEq x
  have hVCD1 : ContDiffOn ℝ 1 V Ω_s := hVCD2.of_le (by norm_num)
  have hPDE_U := inverseHeight_weakDivElliptic_sub_of_C2 hΩ_sOpen zero_lt_one hClos_s hF_sCD hG_sCD hF_sPDE hG_sPDE
    (fun x hx => by linarith only [(hF_syB x hx).1, hclo]) (fun x hx => by linarith only [(hG_syB x hx).1, hclo])
  have hVFD (x : ℝ × ℝ) (hx : x ∈ Ω_s) (v : ℝ × ℝ) :
      fderiv ℝ V x v = (r / D) * fderiv ℝ (fun q => F_s q - G_s q) x v := by
    have hEqV : V = fun q => (r / D) * (F_s q - G_s q) := funext hVEq
    rw [hEqV]
    have hd := (((hF_sCD.sub hG_sCD).contDiffAt (hΩ_sOpen.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    rw [(hd.const_mul (r / D)).fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hPDE_V : IsWeakDivEllipticRHS (Metric.ball (0 : ℝ × ℝ) 1) a_sec (fun _ => 0) (fun _ => 0) V
      (fun x => fderiv ℝ V x (1, 0)) (fun x => fderiv ℝ V x (0, 1)) := {
    w_memLp := fun K hK hS => ((hPDE_U.w_memLp K hK hS).const_mul (r / D)).ae_eq (Eventually.of_forall fun x => (hVEq x).symm)
    gt_memLp := fun K hK hS => ((hPDE_U.gt_memLp K hK hS).const_mul (r / D)).ae_eq
      (ae_restrict_of_forall_mem hK.measurableSet fun x hx => (hVFD x (hB1SubΩ_s (hS hx)) (1, 0)).symm)
    gy_memLp := fun K hK hS => ((hPDE_U.gy_memLp K hK hS).const_mul (r / D)).ae_eq
      (ae_restrict_of_forall_mem hK.measurableSet fun x hx => (hVFD x (hB1SubΩ_s (hS hx)) (0, 1)).symm)
    weak_dt := fun ψ hψ hC hS => by
      have h := hPDE_U.weak_dt ψ hψ hC hS
      have hL : (∫ x, fderiv ℝ V x (1, 0) * ψ x) = (r / D) * ∫ x, fderiv ℝ (fun q => F_s q - G_s q) x (1, 0) * ψ x := by
        rw [← integral_const_mul]; refine congr_arg (MeasureTheory.integral volume) (funext fun x => ?_)
        by_cases hx : x ∈ Metric.ball (0 : ℝ × ℝ) 1
        · rw [hVFD x (hB1SubΩ_s hx) (1, 0)]; ring
        · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hS h')
          simp [h0]
      have hR : (∫ x, V x * fderiv ℝ ψ x (1, 0)) = (r / D) * ∫ x, (F_s x - G_s x) * fderiv ℝ ψ x (1, 0) := by
        rw [← integral_const_mul]; refine congr_arg (MeasureTheory.integral volume) (funext fun x => ?_)
        rw [hVEq x]; ring
      rw [hL, hR, h]; ring
    weak_dy := fun ψ hψ hC hS => by
      have h := hPDE_U.weak_dy ψ hψ hC hS
      have hL : (∫ x, fderiv ℝ V x (0, 1) * ψ x) = (r / D) * ∫ x, fderiv ℝ (fun q => F_s q - G_s q) x (0, 1) * ψ x := by
        rw [← integral_const_mul]; refine congr_arg (MeasureTheory.integral volume) (funext fun x => ?_)
        by_cases hx : x ∈ Metric.ball (0 : ℝ × ℝ) 1
        · rw [hVFD x (hB1SubΩ_s hx) (0, 1)]; ring
        · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hS h')
          simp [h0]
      have hR : (∫ x, V x * fderiv ℝ ψ x (0, 1)) = (r / D) * ∫ x, (F_s x - G_s x) * fderiv ℝ ψ x (0, 1) := by
        rw [← integral_const_mul]; refine congr_arg (MeasureTheory.integral volume) (funext fun x => ?_)
        rw [hVEq x]; ring
      rw [hL, hR, h]; ring
    weak_pde := fun ψ hψ hC hS => by
      have h := hPDE_U.weak_pde ψ hψ hC hS
      simp only [zero_mul, add_zero, integral_zero] at h ⊢
      have hL : (∫ x, (fderiv ℝ V x (1, 0) * fderiv ℝ ψ x (1, 0) + a_sec x * fderiv ℝ V x (0, 1) * fderiv ℝ ψ x (0, 1))) =
          (r / D) * ∫ x, (fderiv ℝ (fun q => F_s q - G_s q) x (1, 0) * fderiv ℝ ψ x (1, 0) +
            a_sec x * fderiv ℝ (fun q => F_s q - G_s q) x (0, 1) * fderiv ℝ ψ x (0, 1)) := by
        rw [← integral_const_mul]; refine congr_arg (MeasureTheory.integral volume) (funext fun x => ?_)
        by_cases hx : x ∈ Metric.ball (0 : ℝ × ℝ) 1
        · rw [hVFD x (hB1SubΩ_s hx) (1, 0), hVFD x (hB1SubΩ_s hx) (0, 1)]; ring
        · have h0 : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hS (tsupport_fderiv_subset ℝ h'))
          simp [h0]
      rw [hL, h, mul_zero]
  }
  have hVBd (x : ℝ × ℝ) (hx : x ∈ Metric.ball (0 : ℝ × ℝ) 1) : |V x| ≤ 1 := by
    have hΦx : Φ x ∈ Metric.ball p₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, show Φ x - p₀ = r • x by dsimp only [Φ]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      rw [Metric.mem_ball, dist_zero_right] at hx; nlinarith only [hx, hr]
    dsimp only [V]; rw [abs_mul, abs_inv, abs_of_pos hDPos, inv_mul_le_iff₀ hDPos, mul_one]
    exact hDiffBd (Φ x) hΦx
  -- Step 1 on `V`: Caccioppoli on `ball x (1/32) ⊂ ball x (1/16)` for every `x ∈ B11`:
  have hEVNN : 0 ≤ E_V := by dsimp only [E_V]; positivity
  have hEnergyV (x : ℝ × ℝ) (hx : x ∈ B11) :
      (∫ y in Metric.ball x (1 / 32), ((fderiv ℝ V y (1, 0)) ^ 2 + (fderiv ℝ V y (0, 1)) ^ 2)) ≤ E_V := by
    have hSub : Metric.closedBall x (1 / 16) ⊆ Metric.ball (0 : ℝ × ℝ) 1 := fun y hy => by
      rw [Metric.mem_ball] at hx ⊢; rw [Metric.mem_closedBall] at hy
      calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
        _ < 1 / 16 + 11 / 16 := add_lt_add_of_le_of_lt hy hx
        _ < 1 := by norm_num
    have hCacc := continuum_caccioppoli_ball Metric.isOpen_ball (by norm_num : (0 : ℝ) < 1 / 32)
      (by norm_num : (1 / 32 : ℝ) < 1 / 16) hlamPos hLamGe hSub
      (haCD1.continuousOn.mono hB1SubΩ_s) continuousOn_const continuousOn_const
      (fun y hy => haGe y (hB1SubΩ_s hy)) (fun y hy => haLe y (hB1SubΩ_s hy))
      (hVCD1.mono hB1SubΩ_s) (fun _ _ => rfl) (fun _ _ => rfl) hPDE_V 0
    have hF0 : (∫ y in Metric.ball x (1 / 16), ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) = 0 := by simp
    rw [hF0, mul_zero, add_zero, show (1 / 16 : ℝ) - 1 / 32 = 1 / 32 by norm_num] at hCacc
    have hIntAnn : (∫ y in Metric.ball x (1 / 16) \ Metric.ball x (1 / 32), (V y - 0) ^ 2) ≤ 4 * (1 / 16 : ℝ) ^ 2 := by
      have hI : IntegrableOn (fun y => (V y - 0) ^ 2) (Metric.ball x (1 / 16)) :=
        (((hVCD1.continuousOn.mono (hSub.trans hB1SubΩ_s)).sub continuousOn_const).pow 2 |>.integrableOn_compact
          (isCompact_closedBall x (1 / 16))).mono_set Metric.ball_subset_closedBall
      have h1 : (∫ y in Metric.ball x (1 / 16) \ Metric.ball x (1 / 32), (V y - 0) ^ 2) ≤
          ∫ y in Metric.ball x (1 / 16), (V y - 0) ^ 2 :=
        setIntegral_mono_set hI (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)
      have h2 : (∫ y in Metric.ball x (1 / 16), (V y - 0) ^ 2) ≤ ∫ _y in Metric.ball x (1 / 16), (1 : ℝ) :=
        setIntegral_mono_on hI (integrableOn_const MeasureTheory.measure_ball_lt_top.ne) measurableSet_ball fun y hy => by
          rw [sub_zero, ← sq_abs]; nlinarith only [hVBd y (hSub (Metric.ball_subset_closedBall hy)), abs_nonneg (V y)]
      rw [setIntegral_const, smul_eq_mul, mul_one, volume_real_sqBall x (by norm_num)] at h2
      exact h1.trans h2
    exact hCacc.trans (mul_le_mul_of_nonneg_left hIntAnn (by positivity))
  -- Step 2 on `V`: Schauder `C^{1, α₀/4}` bound on `B11` (from `B13`, `R_pad = 1/32`)!
  have hPadV : ∀ x ∈ B11, Metric.closedBall x (1 / 32) ⊆ B13 := fun x hx y hy => by
    rw [Metric.mem_ball] at hx ⊢; rw [Metric.mem_closedBall] at hy
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ < 1 / 32 + 11 / 16 := add_lt_add_of_le_of_lt hy hx
      _ < 13 / 16 := by norm_num
  have hPDE_V13 : IsWeakDivEllipticRHS B13 a_sec (fun _ => 0) (fun _ => 0) V
      (fun x => fderiv ℝ V x (1, 0)) (fun x => fderiv ℝ V x (0, 1)) := {
    w_memLp := fun K hK hS => hPDE_V.w_memLp K hK (hS.trans hB13Sub1)
    gt_memLp := fun K hK hS => hPDE_V.gt_memLp K hK (hS.trans hB13Sub1)
    gy_memLp := fun K hK hS => hPDE_V.gy_memLp K hK (hS.trans hB13Sub1)
    weak_dt := fun ψ h1 h2 h3 => hPDE_V.weak_dt ψ h1 h2 (h3.trans hB13Sub1)
    weak_dy := fun ψ h1 h2 h3 => hPDE_V.weak_dy ψ h1 h2 (h3.trans hB13Sub1)
    weak_pde := fun ψ h1 h2 h3 => hPDE_V.weak_pde ψ h1 h2 (h3.trans hB13Sub1)
  }
  have hHa0NN : 0 ≤ H_a0 := by dsimp only [H_a0, L_a0]; positivity
  obtain ⟨hCV1NN, _, _, _, hVSup, hVHold⟩ := schauder_interior_holder_of_weakDivElliptic Metric.isOpen_ball
    hlamPos hLamGe hα₀HalfPos hα₀HalfLt2 hHa0NN le_rfl (by norm_num : (0 : ℝ) < 1 / 32) hEVNN
    hPadV (fun x hx => haGe x (hB1SubΩ_s (hB13Sub1 hx))) (fun x hx => haLe x (hB1SubΩ_s (hB13Sub1 hx)))
    hHa0Hold (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    (hVCD1.continuousOn.mono (hB13Sub1.trans hB1SubΩ_s)) hPDE_V13 hEnergyV
  -- Step 3 on `V`: `schauder_diffQuotient_C2_step` centered at `q := r⁻¹ • (p - p₀) ∈ ball 0 (1/2)` with `R = 1/8`!
  let q : ℝ × ℝ := r⁻¹ • (p - p₀)
  have hqHalf : q ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    rw [Metric.mem_ball, dist_eq_norm] at hp
    rw [inv_mul_lt_iff₀ hr]; linarith only [hp]
  have hClosQ : Metric.closedBall q (1 / 8) ⊆ B11 := fun x hx => by
    rw [Metric.mem_ball] at hqHalf ⊢; rw [Metric.mem_closedBall] at hx
    calc dist x 0 ≤ dist x q + dist q 0 := dist_triangle _ _ _
      _ < 1 / 8 + 1 / 2 := add_lt_add_of_le_of_lt hx hqHalf
      _ < 11 / 16 := by norm_num
  have hPDE_V11 : IsWeakDivEllipticRHS B11 a_sec (fun _ => 0) (fun _ => 0) V
      (fun x => fderiv ℝ V x (1, 0)) (fun x => fderiv ℝ V x (0, 1)) := {
    w_memLp := fun K hK hS => hPDE_V13.w_memLp K hK (hS.trans hB11Sub13)
    gt_memLp := fun K hK hS => hPDE_V13.gt_memLp K hK (hS.trans hB11Sub13)
    gy_memLp := fun K hK hS => hPDE_V13.gy_memLp K hK (hS.trans hB11Sub13)
    weak_dt := fun ψ h1 h2 h3 => hPDE_V13.weak_dt ψ h1 h2 (h3.trans hB11Sub13)
    weak_dy := fun ψ h1 h2 h3 => hPDE_V13.weak_dy ψ h1 h2 (h3.trans hB11Sub13)
    weak_pde := fun ψ h1 h2 h3 => hPDE_V13.weak_pde ψ h1 h2 (h3.trans hB11Sub13)
  }
  have hStep := schauder_diffQuotient_C2_step Metric.isOpen_ball
    (p₀ := q) (R := 1 / 8) (lam := lam) (Lam := Lam) (α := α₀ / 4)
    (M_a := M_a) (H_a0 := H_a0') (H_a := H_a) (M_f := 0) (H_f := 0) (M_w := C_V1) (H_w := C_V1)
    (by norm_num) hlamPos hLamGe hα₀QuarterPos hα₀QuarterLt2
    (by dsimp only [M_a, B_d1]; positivity) (by dsimp only [H_a0']; positivity)
    (by dsimp only [H_a, B_d1, L_d1]; positivity) le_rfl le_rfl hCV1NN hCV1NN hClosQ
    (haCD1.mono (hB11Sub13.trans (hB13Sub1.trans hB1SubΩ_s))) contDiffOn_const contDiffOn_const
    (hVCD1.mono (hB11Sub13.trans (hB13Sub1.trans hB1SubΩ_s)))
    (fun x hx => haGe x (hB1SubΩ_s (hB13Sub1 (hB11Sub13 hx))))
    (fun x hx => haLe x (hB1SubΩ_s (hB13Sub1 (hB11Sub13 hx))))
    (fun x hx y hy => hHa0'Hold x (hB11Sub13 hx) y (hB11Sub13 hy))
    (fun x hx => haDerBd x (hB11Sub13 hx))
    (fun x hx y hy => haDerHold x (hB11Sub13 hx) y (hB11Sub13 hy))
    (fun _ _ => by simp) (fun _ _ _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ _ _ => by simp)
    hVSup (fun x hx y hy => by
      have h := hVHold x hx y hy
      simpa only [show α₀ / 2 / 2 = α₀ / 4 by ring] using h) hPDE_V11
  have hQIn : q ∈ Metric.ball q ((1 / 8 : ℝ) / 2) := Metric.mem_ball_self (by norm_num)
  have hQBd := hStep.2.2.2.2.1 q hQIn
  have hLeCdiff : schauderConst lam Lam (α₀ / 4) H_a0' H_rhs ((1 / 8 : ℝ) / 8) E_dq ≤ C_diff := le_max_left _ _
  have hVttBd : |fderiv ℝ (fun x => fderiv ℝ V x (1, 0)) q (1, 0)| ≤ C_diff := hQBd.1.trans hLeCdiff
  have hVyyBd : |fderiv ℝ (fun x => fderiv ℝ V x (0, 1)) q (0, 1)| ≤ C_diff := hQBd.2.2.2.trans hLeCdiff
  -- Relate `inverseHeightSecondT (F - G) p` and `inverseHeightSecondY (F - G) p` to `fderiv ℝ V_t q (1, 0)` and `fderiv ℝ V_y q (0, 1)`!
  have hΦq : Φ q = p := by
    dsimp only [Φ, q]; rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hqΩ_s : q ∈ Ω_s := hB1SubΩ_s (hB13Sub1 (hB11Sub13 (hClosQ (Metric.mem_closedBall_self (by norm_num)))))
  have hSecondV : fderiv ℝ (fun x => fderiv ℝ V x (1, 0)) q (1, 0) =
      D⁻¹ * r ^ 2 * inverseHeightSecondT (fun x => F x - G x) p ∧
      fderiv ℝ (fun x => fderiv ℝ V x (0, 1)) q (0, 1) =
      D⁻¹ * r ^ 2 * inverseHeightSecondY (fun x => F x - G x) p := by
    have hEqV : V = fun x => (r / D) * (F_s x - G_s x) := funext hVEq
    have hF_sG_s : ContDiffOn ℝ 2 (fun x => F_s x - G_s x) Ω_s := hF_sCD.sub hG_sCD
    have hV1t : ContDiffOn ℝ 1 (fun x => fderiv ℝ V x (1, 0)) Ω_s :=
      (hVCD2.fderiv_of_isOpen hΩ_sOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    have hV1y : ContDiffOn ℝ 1 (fun x => fderiv ℝ V x (0, 1)) Ω_s :=
      (hVCD2.fderiv_of_isOpen hΩ_sOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    have hSecT_V : fderiv ℝ (fun x => fderiv ℝ V x (1, 0)) q (1, 0) = inverseHeightSecondT V q := by
      have hNear : deriv (fun s => V (s, q.2)) =ᶠ[𝓝 q.1] fun t => fderiv ℝ V (t, q.2) (1, 0) := by
        filter_upwards [(hΩ_sOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hqΩ_s] with t ht'
        exact ((((hVCD2.contDiffAt (hΩ_sOpen.mem_nhds ht')).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t q.2))).deriv
      unfold inverseHeightSecondT; rw [hNear.deriv_eq]
      exact ((((hV1t.contDiffAt (hΩ_sOpen.mem_nhds hqΩ_s)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv.symm
    have hSecY_V : fderiv ℝ (fun x => fderiv ℝ V x (0, 1)) q (0, 1) = inverseHeightSecondY V q := by
      have hNear : deriv (fun s => V (q.1, s)) =ᶠ[𝓝 q.2] fun y => fderiv ℝ V (q.1, y) (0, 1) := by
        filter_upwards [(hΩ_sOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hqΩ_s] with y hy'
        exact ((((hVCD2.contDiffAt (hΩ_sOpen.mem_nhds hy')).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt y
          ((hasDerivAt_const y q.1).prodMk (hasDerivAt_id y))).deriv
      unfold inverseHeightSecondY; rw [hNear.deriv_eq]
      exact ((((hV1y.contDiffAt (hΩ_sOpen.mem_nhds hqΩ_s)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv.symm
    have hConstSecT : inverseHeightSecondT V q = (r / D) * inverseHeightSecondT (fun x => F_s x - G_s x) q := by
      unfold inverseHeightSecondT
      have h1 : (fun t => V (t, q.2)) = fun t => (r / D) * (F_s (t, q.2) - G_s (t, q.2)) := funext fun t => hVEq (t, q.2)
      rw [h1]
      have hD1 : deriv (fun t => (r / D) * (F_s (t, q.2) - G_s (t, q.2))) = fun t => (r / D) * deriv (fun s => F_s (s, q.2) - G_s (s, q.2)) t :=
        funext fun t => deriv_const_mul_field (r / D)
      rw [hD1, deriv_const_mul_field (r / D)]
    have hConstSecY : inverseHeightSecondY V q = (r / D) * inverseHeightSecondY (fun x => F_s x - G_s x) q := by
      unfold inverseHeightSecondY
      have h1 : (fun y => V (q.1, y)) = fun y => (r / D) * (F_s (q.1, y) - G_s (q.1, y)) := funext fun y => hVEq (q.1, y)
      rw [h1]
      have hD1 : deriv (fun y => (r / D) * (F_s (q.1, y) - G_s (q.1, y))) = fun y => (r / D) * deriv (fun s => F_s (q.1, s) - G_s (q.1, s)) y :=
        funext fun y => deriv_const_mul_field (r / D)
      rw [hD1, deriv_const_mul_field (r / D)]
    have hpΩ : p ∈ Ω := hΦq ▸ hqΩ_s
    constructor
    · rw [hSecT_V, hConstSecT, inverseHeightSecondT_sub (hF_sCD.contDiffAt (hΩ_sOpen.mem_nhds hqΩ_s))
        (hG_sCD.contDiffAt (hΩ_sOpen.mem_nhds hqΩ_s)), hF_sSecT q hqΩ_s, hG_sSecT q hqΩ_s, hΦq,
        inverseHeightSecondT_sub (hF.contDiffAt (hΩ.mem_nhds hpΩ)) (hG.contDiffAt (hΩ.mem_nhds hpΩ))]
      ring
    · rw [hSecY_V, hConstSecY, inverseHeightSecondY_sub (hF_sCD.contDiffAt (hΩ_sOpen.mem_nhds hqΩ_s))
        (hG_sCD.contDiffAt (hΩ_sOpen.mem_nhds hqΩ_s)), hF_sSecY q hqΩ_s, hG_sSecY q hqΩ_s, hΦq,
        inverseHeightSecondY_sub (hF.contDiffAt (hΩ.mem_nhds hpΩ)) (hG.contDiffAt (hΩ.mem_nhds hpΩ))]
      ring
  rw [hSecondV.1, abs_mul, abs_mul, abs_inv, abs_of_pos hDPos, abs_of_pos (sq_pos_of_pos hr)] at hVttBd
  rw [hSecondV.2, abs_mul, abs_mul, abs_inv, abs_of_pos hDPos, abs_of_pos (sq_pos_of_pos hr)] at hVyyBd
  have hUnscale {x : ℝ} (hx : D⁻¹ * r ^ 2 * x ≤ C_diff) : x ≤ C_diff * r⁻¹ ^ 2 * D := by
    have h1 := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ r⁻¹ ^ 2 * D)
    refine le_trans ?_ (h1.trans_eq (by ring))
    have hEq : D⁻¹ * r ^ 2 * x * (r⁻¹ ^ 2 * D) = x := by field_simp [hDPos.ne', hr.ne']
    rw [hEq]
  exact ⟨hUnscale hVttBd, hUnscale hVyyBd⟩

end

end AggarwalHuang
