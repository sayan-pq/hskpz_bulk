import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Discrete variational solver and maximum principle for the inverse-height PDE

This module builds the foundation of Pillar 1 (shared uniformly elliptic PDE
engine for both Milestone 3 Target 2 and Target 3):
1. Discrete forward/backward differences and the strictly convex coercive energy
   `E_h(u) = (ht * hy) * (1/2 ∑ (D_t^+ u)² + (π²/6) ∑ (-D_y^+ u)⁻²)` on a
   finite rectangular grid `Fin (M + 2) × Fin (N + 2)`.
2. Existence of a strictly decreasing discrete minimizer via compactness of
   sublevel sets (`IsCompact.exists_isMinOn`) and exact discrete Euler–Lagrange
   equation `D_t^- D_t^+ u + D_y^- (-(π²/3) (D_y^+ u)⁻³) = 0`.
3. Strong discrete comparison / maximum principle for subsolutions and
   supersolutions, yielding uniqueness of discrete solutions and uniform
   gradient/comparison bounds from discrete barriers.
-/

namespace AggarwalHuang

open Set Finset
open scoped BigOperators Topology

noncomputable section

/-- Grid function on a rectangle with `M` interior time columns and `N` interior
rank rows (`M + 2` by `N + 2` total grid points). -/
abbrev GridFn (M N : ℕ) := Fin (M + 2) → Fin (N + 2) → ℝ

/-- Whether a grid node `(i, j)` lies on the boundary of `Fin (M + 2) × Fin (N + 2)`. -/
def isGridBoundary {M N : ℕ} (i : Fin (M + 2)) (j : Fin (N + 2)) : Prop :=
  i.val = 0 ∨ i.val = M + 1 ∨ j.val = 0 ∨ j.val = N + 1

/-- Whether a grid node `(i, j)` lies strictly in the interior. -/
def isGridInterior {M N : ℕ} (i : Fin (M + 2)) (j : Fin (N + 2)) : Prop :=
  0 < i.val ∧ i.val < M + 1 ∧ 0 < j.val ∧ j.val < N + 1

theorem isGridInterior_iff_not_boundary {M N : ℕ} (i : Fin (M + 2)) (j : Fin (N + 2)) :
    isGridInterior i j ↔ ¬ isGridBoundary i j := by
  unfold isGridInterior isGridBoundary
  omega

/-- Forward time difference `D_t^+ u (i, j) = (u (i+1) j - u i j) / ht`. -/
def discDt {M N : ℕ} (ht : ℝ) (u : GridFn M N) (i : Fin (M + 1)) (j : Fin (N + 2)) : ℝ :=
  (u i.succ j - u i.castSucc j) / ht

/-- Forward vertical (rank) difference `D_y^+ u (i, j) = (u i (j+1) - u i j) / hy`. -/
def discDy {M N : ℕ} (hy : ℝ) (u : GridFn M N) (i : Fin (M + 2)) (j : Fin (N + 1)) : ℝ :=
  (u i j.succ - u i j.castSucc) / hy

/-- The nonlinear vertical flux `Φ(p) = -(π²/3) p⁻³`, strictly increasing on `(-∞, 0)`. -/
def inverseHeightFlux (p : ℝ) : ℝ := -(Real.pi ^ 2 / 3) * p ^ (-(3 : ℤ))

theorem inverseHeightFlux_strictMonoOn :
    StrictMonoOn inverseHeightFlux (Iio 0) := by
  intro a ha b hb hab
  unfold inverseHeightFlux
  have haNeg : 0 < -a := neg_pos.mpr ha
  have hbNeg : 0 < -b := neg_pos.mpr hb
  have hba : -b < -a := neg_lt_neg hab
  have hPow : (-b) ^ 3 < (-a) ^ 3 := pow_lt_pow_left₀ hba hbNeg.le (by decide)
  have hInv : ((-a) ^ 3)⁻¹ < ((-b) ^ 3)⁻¹ := inv_strictAnti₀ (pow_pos hbNeg 3) hPow
  have hSign (x : ℝ) : -x ^ (-(3 : ℤ)) = ((-x) ^ 3)⁻¹ := by
    rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, neg_pow,
      show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul, inv_neg]
  have hEqA : -(Real.pi ^ 2 / 3) * a ^ (-(3 : ℤ)) = (Real.pi ^ 2 / 3) * ((-a) ^ 3)⁻¹ := by
    rw [← hSign a]; ring
  have hEqB : -(Real.pi ^ 2 / 3) * b ^ (-(3 : ℤ)) = (Real.pi ^ 2 / 3) * ((-b) ^ 3)⁻¹ := by
    rw [← hSign b]; ring
  rw [hEqA, hEqB]
  exact mul_lt_mul_of_pos_left hInv (by positivity)

theorem inverseHeightFlux_monoOn :
    MonotoneOn inverseHeightFlux (Iio 0) :=
  inverseHeightFlux_strictMonoOn.monotoneOn

/-- Discrete Euler–Lagrange operator `D_t^- D_t^+ u + D_y^- (Φ(D_y^+ u))` at an
interior node `(i, j)` (indexed by `i : Fin M`, `j : Fin N`, corresponding to
grid coordinates `(i + 1, j + 1)`). -/
def discEL {M N : ℕ} (ht hy : ℝ) (u : GridFn M N) (i : Fin M) (j : Fin N) : ℝ :=
  (discDt ht u i.succ j.succ.castSucc - discDt ht u i.castSucc j.succ.castSucc) / ht +
  (inverseHeightFlux (discDy hy u i.succ.castSucc j.succ) -
    inverseHeightFlux (discDy hy u i.succ.castSucc j.castSucc)) / hy

/-- Strictly convex discrete energy functional for the inverse-height PDE. -/
def discEnergy {M N : ℕ} (ht hy : ℝ) (u : GridFn M N) : ℝ :=
  (ht * hy) *
    ((1 / 2 : ℝ) * (∑ i : Fin (M + 1), ∑ j : Fin (N + 2), (discDt ht u i j) ^ 2) +
     (Real.pi ^ 2 / 6) * (∑ i : Fin (M + 2), ∑ j : Fin (N + 1), (-discDy hy u i j) ^ (-(2 : ℤ))))

/-- Grid functions matching boundary values `φ` and strictly decreasing in `j`. -/
def DiscAdmissible {M N : ℕ} (hy : ℝ) (φ : GridFn M N) : Set (GridFn M N) :=
  {u | (∀ i j, isGridBoundary i j → u i j = φ i j) ∧
       (∀ (i : Fin (M + 2)) (j : Fin (N + 1)), discDy hy u i j < 0)}

/-- Strong discrete comparison / maximum principle: if `u, v` are strictly
decreasing in `j`, `u ≤ v` on the boundary, `discEL u ≥ 0` (subsolution) and
`discEL v ≤ 0` (supersolution) at every interior node, then `u ≤ v` everywhere. -/
theorem discEL_comparison {M N : ℕ} {ht hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    {u v : GridFn M N}
    (huDec : ∀ i j, discDy hy u i j < 0)
    (hvDec : ∀ i j, discDy hy v i j < 0)
    (hBdry : ∀ i j, isGridBoundary i j → u i j ≤ v i j)
    (hSub : ∀ i j, 0 ≤ discEL ht hy u i j)
    (hSup : ∀ i j, discEL ht hy v i j ≤ 0) :
    ∀ i j, u i j ≤ v i j := by
  -- Proof by maximizing `u i j - v i j` and propagating equality to the boundary.
  let P : Finset (Fin (M + 2) × Fin (N + 2)) := Finset.univ
  have hPne : P.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let diff (p : Fin (M + 2) × Fin (N + 2)) : ℝ := u p.1 p.2 - v p.1 p.2
  obtain ⟨p₀, _, hp₀Max⟩ := Finset.exists_max_image P diff hPne
  let m := diff p₀
  have hLeMax (i : Fin (M + 2)) (j : Fin (N + 2)) : u i j - v i j ≤ m :=
    hp₀Max (i, j) (Finset.mem_univ _)
  suffices hm : m ≤ 0 by
    intro i j
    have h := (hLeMax i j).trans hm
    linarith only [h]
  by_contra! hmPos
  -- If `m > 0`, every maximizer `(i, j)` is interior, and its left neighbor `(i - 1, j)` is also a maximizer!
  have hMaxProp : ∀ (i : Fin (M + 2)) (j : Fin (N + 2)), u i j - v i j = m →
      isGridInterior i j ∧
      ∀ (i' : Fin (M + 2)) (hi' : i'.val + 1 = i.val), u i' j - v i' j = m := by
    intro i j hij
    have hInt : isGridInterior i j := by
      rw [isGridInterior_iff_not_boundary]
      intro hB
      have h1 := hBdry i j hB
      linarith only [h1, hij, hmPos]
    refine ⟨hInt, fun i' hi' => ?_⟩
    let i₀ : Fin M := ⟨i.val - 1, by have := hInt.1; have := hInt.2.1; omega⟩
    let j₀ : Fin N := ⟨j.val - 1, by have := hInt.2.2.1; have := hInt.2.2.2; omega⟩
    have hiEq : i₀.succ.castSucc = i := by ext; simp [i₀]; have := hInt.1; omega
    have hjEq : j₀.succ.castSucc = j := by ext; simp [j₀]; have := hInt.2.2.1; omega
    have hiPred : i₀.castSucc.castSucc = i' := by ext; simp [i₀]; omega
    -- At the interior maximizer `(i₀, j₀)`, all 4 differences satisfy inequalities:
    have hDtR : discDt ht u i₀.succ j₀.succ.castSucc ≤ discDt ht v i₀.succ j₀.succ.castSucc := by
      unfold discDt
      apply div_le_div_of_nonneg_right _ hht.le
      have h1 := hLeMax i₀.succ.succ j₀.succ.castSucc
      have h2 : u i₀.succ.castSucc j₀.succ.castSucc - v i₀.succ.castSucc j₀.succ.castSucc = m := by
        rw [hiEq, hjEq]; exact hij
      linarith only [h1, h2]
    have hDtL : discDt ht v i₀.castSucc j₀.succ.castSucc ≤ discDt ht u i₀.castSucc j₀.succ.castSucc := by
      unfold discDt
      apply div_le_div_of_nonneg_right _ hht.le
      have h1 := hLeMax i₀.castSucc.castSucc j₀.succ.castSucc
      have h2 : u i₀.castSucc.succ j₀.succ.castSucc - v i₀.castSucc.succ j₀.succ.castSucc = m := by
        have hEqS : i₀.castSucc.succ = i := by ext; simp [i₀]; have := hInt.1; omega
        rw [hEqS, hjEq]; exact hij
      linarith only [h1, h2]
    have hDyU : discDy hy u i₀.succ.castSucc j₀.succ ≤ discDy hy v i₀.succ.castSucc j₀.succ := by
      unfold discDy
      apply div_le_div_of_nonneg_right _ hhy.le
      have h1 := hLeMax i₀.succ.castSucc j₀.succ.succ
      have h2 : u i₀.succ.castSucc j₀.succ.castSucc - v i₀.succ.castSucc j₀.succ.castSucc = m := by
        rw [hiEq, hjEq]; exact hij
      linarith only [h1, h2]
    have hDyD : discDy hy v i₀.succ.castSucc j₀.castSucc ≤ discDy hy u i₀.succ.castSucc j₀.castSucc := by
      unfold discDy
      apply div_le_div_of_nonneg_right _ hhy.le
      have h1 := hLeMax i₀.succ.castSucc j₀.castSucc.castSucc
      have h2 : u i₀.succ.castSucc j₀.castSucc.succ - v i₀.succ.castSucc j₀.castSucc.succ = m := by
        have hEqS : j₀.castSucc.succ = j := by ext; simp [j₀]; have := hInt.2.2.1; omega
        rw [hiEq, hEqS]; exact hij
      linarith only [h1, h2]
    have hFluxU : inverseHeightFlux (discDy hy u i₀.succ.castSucc j₀.succ) ≤
        inverseHeightFlux (discDy hy v i₀.succ.castSucc j₀.succ) :=
      inverseHeightFlux_monoOn (huDec _ _) (hvDec _ _) hDyU
    have hFluxD : inverseHeightFlux (discDy hy v i₀.succ.castSucc j₀.castSucc) ≤
        inverseHeightFlux (discDy hy u i₀.succ.castSucc j₀.castSucc) :=
      inverseHeightFlux_monoOn (hvDec _ _) (huDec _ _) hDyD
    have hELu := hSub i₀ j₀
    have hELv := hSup i₀ j₀
    unfold discEL at hELu hELv
    have hDiffT : (discDt ht u i₀.succ j₀.succ.castSucc - discDt ht u i₀.castSucc j₀.succ.castSucc) / ht ≤
        (discDt ht v i₀.succ j₀.succ.castSucc - discDt ht v i₀.castSucc j₀.succ.castSucc) / ht :=
      div_le_div_of_nonneg_right (by linarith only [hDtR, hDtL]) hht.le
    have hDiffY : (inverseHeightFlux (discDy hy u i₀.succ.castSucc j₀.succ) -
          inverseHeightFlux (discDy hy u i₀.succ.castSucc j₀.castSucc)) / hy ≤
        (inverseHeightFlux (discDy hy v i₀.succ.castSucc j₀.succ) -
          inverseHeightFlux (discDy hy v i₀.succ.castSucc j₀.castSucc)) / hy :=
      div_le_div_of_nonneg_right (by linarith only [hFluxU, hFluxD]) hhy.le
    have hEqT : (discDt ht u i₀.succ j₀.succ.castSucc - discDt ht u i₀.castSucc j₀.succ.castSucc) / ht =
        (discDt ht v i₀.succ j₀.succ.castSucc - discDt ht v i₀.castSucc j₀.succ.castSucc) / ht := by
      linarith only [hELu, hELv, hDiffT, hDiffY]
    have hEqDtL : discDt ht u i₀.castSucc j₀.succ.castSucc = discDt ht v i₀.castSucc j₀.succ.castSucc := by
      have hMul := congrArg (· * ht) hEqT
      try dsimp only at hMul
      rw [div_mul_cancel₀ _ hht.ne', div_mul_cancel₀ _ hht.ne'] at hMul
      linarith only [hDtR, hDtL, hMul]
    unfold discDt at hEqDtL
    have hMul2 := congrArg (· * ht) hEqDtL
    try dsimp only at hMul2
    rw [div_mul_cancel₀ _ hht.ne', div_mul_cancel₀ _ hht.ne'] at hMul2
    have hEqS : i₀.castSucc.succ = i := by ext; simp [i₀]; have := hInt.1; omega
    rw [hEqS, hjEq, hiPred] at hMul2
    linarith only [hMul2, hij]
  -- Induct downward on `i.val` from `p₀.1.val` to `0` to reach the boundary `i = 0`.
  have hStep : ∀ k : ℕ, k ≤ p₀.1.val →
      u ⟨p₀.1.val - k, by omega⟩ p₀.2 - v ⟨p₀.1.val - k, by omega⟩ p₀.2 = m := by
    intro k hk
    induction k with
    | zero => simpa only [Nat.sub_zero] using (show diff p₀ = m from rfl)
    | succ k ih =>
      have hkLe : k ≤ p₀.1.val := Nat.le_of_succ_le hk
      have hPrev := ih hkLe
      exact (hMaxProp ⟨p₀.1.val - k, by omega⟩ p₀.2 hPrev).2 ⟨p₀.1.val - (k + 1), by omega⟩
        (by show p₀.1.val - (k + 1) + 1 = p₀.1.val - k; omega)
  have hZero := hStep p₀.1.val le_rfl
  simp only [Nat.sub_self] at hZero
  have hBdry0 : isGridBoundary (⟨0, by omega⟩ : Fin (M + 2)) p₀.2 := Or.inl rfl
  have hLe0 := hBdry ⟨0, by omega⟩ p₀.2 hBdry0
  linarith only [hZero, hLe0, hmPos]

/-- Uniqueness of discrete solutions with identical boundary values. -/
theorem discEL_unique {M N : ℕ} {ht hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    {u v : GridFn M N}
    (huDec : ∀ i j, discDy hy u i j < 0)
    (hvDec : ∀ i j, discDy hy v i j < 0)
    (hBdry : ∀ i j, isGridBoundary i j → u i j = v i j)
    (huEL : ∀ i j, discEL ht hy u i j = 0)
    (hvEL : ∀ i j, discEL ht hy v i j = 0) :
    u = v := by
  have h1 := discEL_comparison hht hhy huDec hvDec (fun i j h => (hBdry i j h).le)
    (fun i j => (huEL i j).ge) (fun i j => (hvEL i j).le)
  have h2 := discEL_comparison hht hhy hvDec huDec (fun i j h => (hBdry i j h).ge)
    (fun i j => (hvEL i j).ge) (fun i j => (huEL i j).le)
  funext i j
  exact le_antisymm (h1 i j) (h2 i j)

private theorem hasDerivAt_neg_zpow_neg_two {p : ℝ} (hp : p < 0) :
    HasDerivAt (fun x : ℝ => (Real.pi ^ 2 / 6) * (-x) ^ (-(2 : ℤ))) (inverseHeightFlux p) p := by
  have hNeg : -p ≠ 0 := (neg_pos.mpr hp).ne'
  have hNegFun : HasDerivAt (fun x : ℝ => -x) (-1) p := (hasDerivAt_id p).neg
  have hPow : HasDerivAt (fun y : ℝ => y ^ (-(2 : ℤ))) (((-(2 : ℤ) : ℤ) : ℝ) * (-p) ^ (-(2 : ℤ) - 1)) (-p) :=
    hasDerivAt_zpow (-2 : ℤ) (-p) (Or.inl hNeg)
  have hComp := (hPow.comp p hNegFun).const_mul (Real.pi ^ 2 / 6)
  convert hComp using 1
  · rfl
  unfold inverseHeightFlux
  have hExp : (-(2 : ℤ) - 1 : ℤ) = -(3 : ℤ) := by norm_num
  rw [hExp]
  have hSign : (-p) ^ (-(3 : ℤ)) = -(p ^ (-(3 : ℤ))) := by
    rw [zpow_neg, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast,
      neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul, inv_neg]
  rw [hSign]
  norm_num
  ring

/-- Stationarity of a discrete energy minimizer gives the exact discrete
Euler–Lagrange equation at every interior node. -/
theorem discEL_eq_zero_of_isMinOn {M N : ℕ} {ht hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    {φ u : GridFn M N} (hu : u ∈ DiscAdmissible hy φ)
    (hMin : IsMinOn (discEnergy ht hy) (DiscAdmissible hy φ) u) :
    ∀ (i : Fin M) (j : Fin N), discEL ht hy u i j = 0 := by
  intro i₀ j₀
  let pI : Fin (M + 2) := i₀.succ.castSucc
  let pJ : Fin (N + 2) := j₀.succ.castSucc
  have hpInt : isGridInterior pI pJ := ⟨by simp [pI], by simp [pI], by simp [pJ], by simp [pJ]⟩
  let bump (s : ℝ) : GridFn M N := fun i j => u i j + if i = pI ∧ j = pJ then s else 0
  have hBumpAdm : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), bump s ∈ DiscAdmissible hy φ := by
    let δ₁ := -(discDy hy u pI j₀.succ) * hy
    let δ₂ := -(discDy hy u pI j₀.castSucc) * hy
    have hδ₁ : 0 < δ₁ := mul_pos (neg_pos.mpr (hu.2 pI j₀.succ)) hhy
    have hδ₂ : 0 < δ₂ := mul_pos (neg_pos.mpr (hu.2 pI j₀.castSucc)) hhy
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hs1 : |s| < δ₁ := hs.trans_le (min_le_left _ _)
    have hs2 : |s| < δ₂ := hs.trans_le (min_le_right _ _)
    refine ⟨fun i j hB => ?_, fun i j => ?_⟩
    · have hNotInt : ¬ (i = pI ∧ j = pJ) := by
        rintro ⟨rfl, rfl⟩
        exact (isGridInterior_iff_not_boundary pI pJ).mp hpInt hB
      simp [bump, hNotInt, hu.1 i j hB]
    · by_cases hi : i = pI
      · subst hi
        by_cases hj1 : j = j₀.succ
        · subst hj1
          unfold discDy
          have hNe : j₀.succ.succ ≠ pJ := by intro h; have := congrArg Fin.val h; simp [pJ] at this
          have hEq : j₀.succ.castSucc = pJ := rfl
          simp only [bump, true_and, if_neg hNe, if_pos hEq, add_zero]
          apply div_neg_of_neg_of_pos _ hhy
          have h1 : u pI j₀.succ.succ - u pI pJ = -δ₁ := by
            dsimp only [δ₁, discDy]; field_simp [hhy.ne']; ring
          have h2 := (abs_lt.mp hs1).1
          linarith only [h1, h2]
        · by_cases hj2 : j = j₀.castSucc
          · subst hj2
            unfold discDy
            have hEq : j₀.castSucc.succ = pJ := by ext; simp [pJ]
            have hNe : j₀.castSucc.castSucc ≠ pJ := by intro h; have := congrArg Fin.val h; simp [pJ] at this
            simp only [bump, true_and, if_pos hEq, if_neg hNe, add_zero]
            apply div_neg_of_neg_of_pos _ hhy
            have h1 : u pI pJ - u pI j₀.castSucc.castSucc = -δ₂ := by
              dsimp only [δ₂, discDy]; rw [hEq]; field_simp [hhy.ne']
            have h2 := (abs_lt.mp hs2).2
            rw [hEq]
            linarith only [h1, h2]
          · have hNe1 : j.succ ≠ pJ := by
              intro h; apply hj2; ext
              have := congrArg Fin.val h
              simp only [pJ, Fin.val_succ, Fin.coe_castSucc] at this ⊢; omega
            have hNe2 : j.castSucc ≠ pJ := by
              intro h; apply hj1; ext
              have := congrArg Fin.val h
              simp only [pJ, Fin.val_succ, Fin.coe_castSucc] at this ⊢; omega
            have hSame : discDy hy (bump s) pI j = discDy hy u pI j := by
              unfold discDy; simp [bump, hNe1, hNe2]
            rw [hSame]; exact hu.2 pI j
      · have hSame : discDy hy (bump s) i j = discDy hy u i j := by
          unfold discDy; simp [bump, hi]
        rw [hSame]; exact hu.2 i j
  have hLocMin : IsLocalMin (fun s : ℝ => discEnergy ht hy (bump s)) 0 := by
    filter_upwards [hBumpAdm] with s hs
    have h0 : bump 0 = u := by funext i j; simp [bump]
    rw [h0]
    exact hMin hs
  -- Compute the derivative of `s ↦ discEnergy ht hy (bump s)` at `s = 0`.
  have hDerivDt (i : Fin (M + 1)) (j : Fin (N + 2)) :
      HasDerivAt (fun s : ℝ => (discDt ht (bump s) i j) ^ 2)
        (2 * discDt ht u i j *
          ((if i.succ = pI ∧ j = pJ then (1 : ℝ) else 0) -
           (if i.castSucc = pI ∧ j = pJ then (1 : ℝ) else 0)) / ht) 0 := by
    let c₁ : ℝ := if i.succ = pI ∧ j = pJ then 1 else 0
    let c₂ : ℝ := if i.castSucc = pI ∧ j = pJ then 1 else 0
    have hLin : ∀ s : ℝ, discDt ht (bump s) i j = discDt ht u i j + s * ((c₁ - c₂) / ht) := by
      intro s
      unfold discDt bump
      dsimp only [c₁, c₂]
      split_ifs <;> ring
    simp_rw [hLin]
    have hd : HasDerivAt (fun s : ℝ => discDt ht u i j + s * ((c₁ - c₂) / ht)) ((c₁ - c₂) / ht) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ((c₁ - c₂) / ht) |>.const_add (discDt ht u i j)
    have hSq := hd.pow 2
    convert hSq using 1
    simp only [zero_mul, add_zero, Nat.cast_ofNat]
    ring
  have hDerivDy (i : Fin (M + 2)) (j : Fin (N + 1)) :
      HasDerivAt (fun s : ℝ => (Real.pi ^ 2 / 6) * (-discDy hy (bump s) i j) ^ (-(2 : ℤ)))
        (inverseHeightFlux (discDy hy u i j) *
          (((if i = pI ∧ j.succ = pJ then (1 : ℝ) else 0) -
            (if i = pI ∧ j.castSucc = pJ then (1 : ℝ) else 0)) / hy)) 0 := by
    let c₁ : ℝ := if i = pI ∧ j.succ = pJ then 1 else 0
    let c₂ : ℝ := if i = pI ∧ j.castSucc = pJ then 1 else 0
    have hLin : ∀ s : ℝ, discDy hy (bump s) i j = discDy hy u i j + s * ((c₁ - c₂) / hy) := by
      intro s
      unfold discDy bump
      dsimp only [c₁, c₂]
      split_ifs <;> ring
    simp_rw [hLin]
    have hd : HasDerivAt (fun s : ℝ => discDy hy u i j + s * ((c₁ - c₂) / hy)) ((c₁ - c₂) / hy) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ((c₁ - c₂) / hy) |>.const_add (discDy hy u i j)
    have hOuter' : HasDerivAt (fun x : ℝ => (Real.pi ^ 2 / 6) * (-x) ^ (-(2 : ℤ)))
        (inverseHeightFlux (discDy hy u i j)) (discDy hy u i j + 0 * ((c₁ - c₂) / hy)) := by
      rw [zero_mul, add_zero]
      exact hasDerivAt_neg_zpow_neg_two (hu.2 i j)
    have hComp := hOuter'.comp (0 : ℝ) hd
    exact hComp
  have hDerivSumT : HasDerivAt
      (fun s : ℝ => (1 / 2 : ℝ) * ∑ i : Fin (M + 1), ∑ j : Fin (N + 2), (discDt ht (bump s) i j) ^ 2)
      (-(discDt ht u i₀.succ pJ - discDt ht u i₀.castSucc pJ) / ht) 0 := by
    have hS := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hDerivDt i j).const_mul (1 / 2)
    convert hS using 1
    -- Collapse the double sum over Kronecker deltas
    have hCollapse :
        (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          2 * discDt ht u i j *
            ((if i.succ = pI ∧ j = pJ then (1 : ℝ) else 0) -
             (if i.castSucc = pI ∧ j = pJ then (1 : ℝ) else 0)) / ht) =
        2 * (discDt ht u i₀.castSucc pJ - discDt ht u i₀.succ pJ) / ht := by
      have hSplit (i : Fin (M + 1)) (j : Fin (N + 2)) :
          2 * discDt ht u i j *
            ((if i.succ = pI ∧ j = pJ then (1 : ℝ) else 0) -
             (if i.castSucc = pI ∧ j = pJ then (1 : ℝ) else 0)) / ht =
          (if i = i₀.castSucc ∧ j = pJ then 2 * discDt ht u i j / ht else 0) -
          (if i = i₀.succ ∧ j = pJ then 2 * discDt ht u i j / ht else 0) := by
        have h1 : (i.succ = pI) ↔ (i = i₀.castSucc) := by
          simp only [Fin.ext_iff, Fin.val_succ, Fin.coe_castSucc, pI]; omega
        have h2 : (i.castSucc = pI) ↔ (i = i₀.succ) := by
          simp only [Fin.ext_iff, Fin.val_succ, Fin.coe_castSucc, pI]
        simp only [h1, h2]
        split_ifs <;> ring
      simp_rw [hSplit, Finset.sum_sub_distrib]
      have hA : (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          if i = i₀.castSucc ∧ j = pJ then 2 * discDt ht u i j / ht else 0) =
          2 * discDt ht u i₀.castSucc pJ / ht := by
        rw [Finset.sum_eq_single i₀.castSucc]
        · rw [Finset.sum_eq_single pJ]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hB : (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          if i = i₀.succ ∧ j = pJ then 2 * discDt ht u i j / ht else 0) =
          2 * discDt ht u i₀.succ pJ / ht := by
        rw [Finset.sum_eq_single i₀.succ]
        · rw [Finset.sum_eq_single pJ]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hA, hB]; ring
    rw [hCollapse]; ring
  have hDerivSumY : HasDerivAt
      (fun s : ℝ => (Real.pi ^ 2 / 6) * ∑ i : Fin (M + 2), ∑ j : Fin (N + 1), (-discDy hy (bump s) i j) ^ (-(2 : ℤ)))
      (-(inverseHeightFlux (discDy hy u pI j₀.succ) - inverseHeightFlux (discDy hy u pI j₀.castSucc)) / hy) 0 := by
    have hPull : (fun s : ℝ => (Real.pi ^ 2 / 6) * ∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        (-discDy hy (bump s) i j) ^ (-(2 : ℤ))) =
        fun s : ℝ => ∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
          (Real.pi ^ 2 / 6) * (-discDy hy (bump s) i j) ^ (-(2 : ℤ)) := by
      funext s; simp only [Finset.mul_sum]
    rw [hPull]
    have hS := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hDerivDy i j
    convert hS using 1
    have hSplit (i : Fin (M + 2)) (j : Fin (N + 1)) :
        inverseHeightFlux (discDy hy u i j) *
          (((if i = pI ∧ j.succ = pJ then (1 : ℝ) else 0) -
            (if i = pI ∧ j.castSucc = pJ then (1 : ℝ) else 0)) / hy) =
        (if i = pI ∧ j = j₀.castSucc then inverseHeightFlux (discDy hy u i j) / hy else 0) -
        (if i = pI ∧ j = j₀.succ then inverseHeightFlux (discDy hy u i j) / hy else 0) := by
      have h1 : (j.succ = pJ) ↔ (j = j₀.castSucc) := by
        simp only [Fin.ext_iff, Fin.val_succ, Fin.coe_castSucc, pJ]; omega
      have h2 : (j.castSucc = pJ) ↔ (j = j₀.succ) := by
        simp only [Fin.ext_iff, Fin.val_succ, Fin.coe_castSucc, pJ]
      simp only [h1, h2]
      split_ifs <;> ring
    simp_rw [hSplit, Finset.sum_sub_distrib]
    have hA : (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if i = pI ∧ j = j₀.castSucc then inverseHeightFlux (discDy hy u i j) / hy else 0) =
        inverseHeightFlux (discDy hy u pI j₀.castSucc) / hy := by
      rw [Finset.sum_eq_single pI]
      · rw [Finset.sum_eq_single j₀.castSucc]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB : (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if i = pI ∧ j = j₀.succ then inverseHeightFlux (discDy hy u i j) / hy else 0) =
        inverseHeightFlux (discDy hy u pI j₀.succ) / hy := by
      rw [Finset.sum_eq_single pI]
      · rw [Finset.sum_eq_single j₀.succ]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA, hB]; ring
  have hDerivTotal : HasDerivAt (fun s : ℝ => discEnergy ht hy (bump s))
      (-(ht * hy) * discEL ht hy u i₀ j₀) 0 := by
    have h := (hDerivSumT.add hDerivSumY).const_mul (ht * hy)
    convert h using 1
    · rfl
    unfold discEL
    dsimp only [pI, pJ]
    ring
  have hZero := hLocMin.hasDerivAt_eq_zero hDerivTotal
  have hhthy : -(ht * hy) ≠ 0 := neg_ne_zero.mpr (mul_pos hht hhy).ne'
  exact (mul_eq_zero.mp hZero).resolve_left hhthy

/-- Existence and uniqueness of a discrete inverse-height PDE solution matching
boundary data `φ` whenever at least one strictly decreasing admissible grid
function exists. -/
theorem existsUnique_discEL_solution {M N : ℕ} {ht hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    {φ u₀ : GridFn M N} (hu₀ : u₀ ∈ DiscAdmissible hy φ) :
    ∃! u : GridFn M N, u ∈ DiscAdmissible hy φ ∧ ∀ i j, discEL ht hy u i j = 0 := by
  let E₀ := discEnergy ht hy u₀
  have hE₀Pos : 0 < E₀ := by
    unfold E₀ discEnergy
    apply mul_pos (mul_pos hht hhy)
    have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin (M + 1), ∑ j : Fin (N + 2), (discDt ht u₀ i j) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : 0 < ∑ i : Fin (M + 2), ∑ j : Fin (N + 1), (-discDy hy u₀ i j) ^ (-(2 : ℤ)) := by
      refine Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty)
        Finset.univ_nonempty
      have hNeg : 0 < -discDy hy u₀ i j := neg_pos.mpr (hu₀.2 i j)
      exact zpow_pos hNeg _
    have h3 : 0 < (Real.pi ^ 2 / 6) * ∑ i : Fin (M + 2), ∑ j : Fin (N + 1), (-discDy hy u₀ i j) ^ (-(2 : ℤ)) :=
      mul_pos (by positivity) h2
    linarith only [h1, h3]
  -- Explicit positive lower bound `c_min` on `-discDy hy u` and upper bound `M_max` on `|u|` on `{E ≤ E₀}`.
  let c_min : ℝ := Real.sqrt (Real.pi ^ 2 * ht * hy / (6 * E₀))
  have hcMinPos : 0 < c_min := Real.sqrt_pos.mpr (by positivity)
  let D_max : ℝ := Real.sqrt (2 * E₀ / (ht * hy))
  have hDMax0 : 0 ≤ D_max := Real.sqrt_nonneg _
  let B_phi : ℝ := ∑ j : Fin (N + 2), |φ 0 j|
  have hBphi0 : 0 ≤ B_phi := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let U_max : ℝ := B_phi + ((M + 1 : ℕ) : ℝ) * ht * D_max
  let K : Set (GridFn M N) :=
    {u | (∀ i j, isGridBoundary i j → u i j = φ i j) ∧
         (∀ i j, c_min ≤ -discDy hy u i j) ∧
         (∀ i j, |u i j| ≤ U_max) ∧
         discEnergy ht hy u ≤ E₀}
  have hSubAdm (u : GridFn M N) (hu : u ∈ DiscAdmissible hy φ) (hE : discEnergy ht hy u ≤ E₀) : u ∈ K := by
    refine ⟨hu.1, fun i j => ?_, fun i j => ?_, hE⟩
    · -- From `(ht * hy) * (π² / 6) * (-discDy u i j)⁻² ≤ E₀`, get `c_min ≤ -discDy u i j`.
      have hSingle : (ht * hy) * ((Real.pi ^ 2 / 6) * (-discDy hy u i j) ^ (-(2 : ℤ))) ≤ E₀ := by
        refine le_trans ?_ hE
        unfold discEnergy
        apply mul_le_mul_of_nonneg_left _ (mul_pos hht hhy).le
        have hT : 0 ≤ (1 / 2 : ℝ) * ∑ i' : Fin (M + 1), ∑ j' : Fin (N + 2), (discDt ht u i' j') ^ 2 :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hTermLe : (-discDy hy u i j) ^ (-(2 : ℤ)) ≤
            ∑ i' : Fin (M + 2), ∑ j' : Fin (N + 1), (-discDy hy u i' j') ^ (-(2 : ℤ)) := by
          have hIn : (-discDy hy u i j) ^ (-(2 : ℤ)) ≤ ∑ j' : Fin (N + 1), (-discDy hy u i j') ^ (-(2 : ℤ)) :=
            Finset.single_le_sum (fun j' _ => zpow_nonneg (neg_pos.mpr (hu.2 i j')).le _) (Finset.mem_univ j)
          exact hIn.trans (Finset.single_le_sum
            (fun i' _ => Finset.sum_nonneg fun j' _ => zpow_nonneg (neg_pos.mpr (hu.2 i' j')).le _)
            (Finset.mem_univ i))
        have hY := mul_le_mul_of_nonneg_left hTermLe (show 0 ≤ Real.pi ^ 2 / 6 by positivity)
        linarith only [hT, hY]
      have hNegPos : 0 < -discDy hy u i j := neg_pos.mpr (hu.2 i j)
      have hSqLe : Real.pi ^ 2 * ht * hy / (6 * E₀) ≤ (-discDy hy u i j) ^ 2 := by
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast] at hSingle
        rw [div_le_iff₀ (by positivity)]
        have h1 := mul_le_mul_of_nonneg_right hSingle (sq_nonneg (-discDy hy u i j))
        have hNe0 : discDy hy u i j ≠ 0 := by linarith only [hNegPos]
        have hL : ht * hy * (Real.pi ^ 2 / 6 * ((-discDy hy u i j) ^ 2)⁻¹) * (-discDy hy u i j) ^ 2 =
            Real.pi ^ 2 * ht * hy / 6 := by field_simp [hNe0]
        rw [hL] at h1
        linarith only [h1]
      rw [← Real.sqrt_sq hNegPos.le]
      exact Real.sqrt_le_sqrt hSqLe
    · -- Bound `|u i j|` by telescoping from `u 0 j = φ 0 j` using `|discDt u i' j| ≤ D_max`.
      have hDtBound (i' : Fin (M + 1)) : |discDt ht u i' j| ≤ D_max := by
        have hSingle : (ht * hy) * ((1 / 2 : ℝ) * (discDt ht u i' j) ^ 2) ≤ E₀ := by
          refine le_trans ?_ hE
          unfold discEnergy
          apply mul_le_mul_of_nonneg_left _ (mul_pos hht hhy).le
          have hY : 0 ≤ (Real.pi ^ 2 / 6) * ∑ a : Fin (M + 2), ∑ b : Fin (N + 1), (-discDy hy u a b) ^ (-(2 : ℤ)) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
              zpow_nonneg (neg_pos.mpr (hu.2 a b)).le _)
          have hTermLe : (discDt ht u i' j) ^ 2 ≤
              ∑ a : Fin (M + 1), ∑ b : Fin (N + 2), (discDt ht u a b) ^ 2 := by
            have hIn : (discDt ht u i' j) ^ 2 ≤ ∑ b : Fin (N + 2), (discDt ht u i' b) ^ 2 :=
              Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ j)
            exact hIn.trans (Finset.single_le_sum
              (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i'))
          have hT := mul_le_mul_of_nonneg_left hTermLe (by norm_num : (0 : ℝ) ≤ 1 / 2)
          linarith only [hT, hY]
        have hSq : (discDt ht u i' j) ^ 2 ≤ 2 * E₀ / (ht * hy) := by
          rw [le_div_iff₀ (mul_pos hht hhy)]
          linarith only [hSingle]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hSq
      have hTele : ∀ k : ℕ, (hk : k < M + 2) → |u ⟨k, hk⟩ j| ≤ |φ 0 j| + (k : ℝ) * ht * D_max := by
        intro k hk
        induction k with
        | zero =>
          have h0 : u 0 j = φ 0 j := hu.1 0 j (Or.inl rfl)
          simpa only [Fin.mk_zero, h0, Nat.cast_zero, zero_mul, add_zero] using le_rfl
        | succ k ih =>
          have hPrev := ih (Nat.lt_of_succ_lt hk)
          let idx : Fin (M + 1) := ⟨k, by omega⟩
          have hStep : |u ⟨k + 1, hk⟩ j - u ⟨k, Nat.lt_of_succ_lt hk⟩ j| ≤ ht * D_max := by
            have h1 := hDtBound idx
            unfold discDt at h1
            rw [abs_div, abs_of_pos hht, div_le_iff₀ hht] at h1
            simpa only [idx, Fin.succ_mk, Fin.castSucc_mk, mul_comm ht] using h1
          have hTri : |u ⟨k + 1, hk⟩ j| ≤ |u ⟨k, Nat.lt_of_succ_lt hk⟩ j| +
              |u ⟨k + 1, hk⟩ j - u ⟨k, Nat.lt_of_succ_lt hk⟩ j| := by
            simpa only [add_sub_cancel] using
              abs_add_le (u ⟨k, Nat.lt_of_succ_lt hk⟩ j) (u ⟨k + 1, hk⟩ j - u ⟨k, Nat.lt_of_succ_lt hk⟩ j)
          push_cast
          linarith only [hTri, hPrev, hStep]
      have h1 := hTele i.val i.isLt
      have hPhi : |φ 0 j| ≤ B_phi := by
        dsimp only [B_phi]
        exact Finset.single_le_sum (fun j' _ => abs_nonneg (φ 0 j')) (Finset.mem_univ j)
      have hiLe : (i.val : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hMul : (i.val : ℝ) * ht * D_max ≤ ((M + 1 : ℕ) : ℝ) * ht * D_max :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hiLe hht.le) hDMax0
      dsimp only [U_max]
      linarith only [h1, hPhi, hMul]
  have hKSubAdm : K ⊆ DiscAdmissible hy φ := fun u hu =>
    ⟨hu.1, fun i j => by have := hu.2.1 i j; linarith only [this, hcMinPos]⟩
  have hu₀K : u₀ ∈ K := hSubAdm u₀ hu₀ le_rfl
  have hContOn : ContinuousOn (discEnergy ht hy) K := by
    unfold discEnergy
    have hConst (r : ℝ) : ContinuousOn (fun _ : GridFn M N => r) K := continuousOn_const
    refine (hConst (ht * hy)).mul (((hConst (1 / 2)).mul ?_).add ((hConst (Real.pi ^ 2 / 6)).mul ?_))
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      have hCont : Continuous (fun u : GridFn M N => (discDt ht u i j) ^ 2) := by
        unfold discDt; fun_prop
      exact hCont.continuousOn
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      refine ContinuousOn.zpow₀ ?_ (-2 : ℤ) fun u hu => Or.inl ?_
      · have hCont : Continuous (fun u : GridFn M N => -discDy hy u i j) := by
          unfold discDy; fun_prop
        exact hCont.continuousOn
      · have := hu.2.1 i j; linarith only [this, hcMinPos]
  have hKClosed : IsClosed K := by
    let K₀ : Set (GridFn M N) :=
      {u | (∀ i j, isGridBoundary i j → u i j = φ i j) ∧
           (∀ i j, c_min ≤ -discDy hy u i j) ∧
           (∀ i j, |u i j| ≤ U_max)}
    have hK₀Closed : IsClosed K₀ := by
      have hEq : K₀ =
          (⋂ i, ⋂ j, ⋂ (_ : isGridBoundary i j), {u : GridFn M N | u i j = φ i j}) ∩
          (⋂ i, ⋂ j, {u : GridFn M N | c_min ≤ -discDy hy u i j}) ∩
          (⋂ i, ⋂ j, {u : GridFn M N | |u i j| ≤ U_max}) := by
        ext u; simp only [K₀, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]; tauto
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const).inter
        (isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le continuous_const (by unfold discDy; fun_prop))).inter
        (isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le ((continuous_apply j).comp (continuous_apply i)).abs continuous_const)
    have hContK₀ : ContinuousOn (discEnergy ht hy) K₀ := by
      unfold discEnergy
      have hConst (r : ℝ) : ContinuousOn (fun _ : GridFn M N => r) K₀ := continuousOn_const
      refine (hConst (ht * hy)).mul (((hConst (1 / 2)).mul ?_).add ((hConst (Real.pi ^ 2 / 6)).mul ?_))
      · refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
          (show Continuous (fun u : GridFn M N => (discDt ht u i j) ^ 2) by unfold discDt; fun_prop).continuousOn
      · refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
          ContinuousOn.zpow₀
            (show Continuous (fun u : GridFn M N => -discDy hy u i j) by unfold discDy; fun_prop).continuousOn
            (-2 : ℤ) fun u hu => Or.inl (by have := hu.2.1 i j; linarith only [this, hcMinPos])
    have hKEq : K = K₀ ∩ (discEnergy ht hy) ⁻¹' (Iic E₀) := by
      ext u; simp only [K, K₀, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq]; tauto
    rw [hKEq]
    exact hContK₀.preimage_isClosed_of_isClosed hK₀Closed isClosed_Iic
  have hKBdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : GridFn M N)]
    refine ⟨max U_max 0, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg (le_max_right U_max 0)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (le_max_right U_max 0)]
    intro j
    rw [Real.norm_eq_abs]
    exact (hu.2.2.1 i j).trans (le_max_left U_max 0)
  have hKCompact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKClosed hKBdd
  obtain ⟨uStar, huStarK, huStarMin⟩ := hKCompact.exists_isMinOn ⟨u₀, hu₀K⟩ hContOn
  have huStarAdm : uStar ∈ DiscAdmissible hy φ := hKSubAdm huStarK
  have huStarMinAll : IsMinOn (discEnergy ht hy) (DiscAdmissible hy φ) uStar := by
    intro v hv
    by_cases hE : discEnergy ht hy v ≤ E₀
    · exact huStarMin (hSubAdm v hv hE)
    · exact huStarK.2.2.2.trans (le_of_not_ge hE)
  refine ⟨uStar, ⟨huStarAdm, discEL_eq_zero_of_isMinOn hht hhy huStarAdm huStarMinAll⟩, ?_⟩
  rintro v ⟨hvAdm, hvEL⟩
  exact discEL_unique hht hhy hvAdm.2 huStarAdm.2
    (fun i j hB => (hvAdm.1 i j hB).trans (huStarAdm.1 i j hB).symm) hvEL
    (discEL_eq_zero_of_isMinOn hht hhy huStarAdm huStarMinAll)

/-! ### Exact secant linearization and discrete gradient maximum principles -/

/-- Secant ellipticity coefficient `(π²/3) (p² + pq + q²) / (p³ q³)` for the
difference of two nonlinear vertical fluxes. -/
def inverseHeightSecant (p q : ℝ) : ℝ :=
  (Real.pi ^ 2 / 3) * (p ^ 2 + p * q + q ^ 2) / (p ^ 3 * q ^ 3)

theorem inverseHeightFlux_sub_eq_secant {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    inverseHeightFlux p - inverseHeightFlux q = inverseHeightSecant p q * (p - q) := by
  unfold inverseHeightFlux inverseHeightSecant
  rw [zpow_neg, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
  have hp3 : p ^ 3 ≠ 0 := pow_ne_zero 3 hp
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq
  field_simp [hp3, hq3]
  ring

theorem inverseHeightSecant_bounds {p q c C : ℝ} (hc : 0 < c)
    (hpLo : c ≤ -p) (hpHi : -p ≤ C) (hqLo : c ≤ -q) (hqHi : -q ≤ C) :
    Real.pi ^ 2 / C ^ 4 ≤ inverseHeightSecant p q ∧
    inverseHeightSecant p q ≤ Real.pi ^ 2 / c ^ 4 := by
  have hP : 0 < -p := hc.trans_le hpLo
  have hQ : 0 < -q := hc.trans_le hqLo
  have hC : 0 < C := hP.trans_le hpHi
  have hEq : inverseHeightSecant p q =
      (Real.pi ^ 2 / 3) * (((-p) * (-q) ^ 3)⁻¹ + ((-p) ^ 2 * (-q) ^ 2)⁻¹ + ((-p) ^ 3 * (-q))⁻¹) := by
    unfold inverseHeightSecant
    have hp0 : p ≠ 0 := by linarith only [hP]
    have hq0 : q ≠ 0 := by linarith only [hQ]
    field_simp [hp0, hq0]
  rw [hEq]
  have h1Lo : c ^ 4 ≤ (-p) * (-q) ^ 3 := by
    have hq3 : c ^ 3 ≤ (-q) ^ 3 := pow_le_pow_left₀ hc.le hqLo 3
    calc c ^ 4 = c * c ^ 3 := by ring
      _ ≤ (-p) * (-q) ^ 3 := mul_le_mul hpLo hq3 (by positivity) hP.le
  have h1Hi : (-p) * (-q) ^ 3 ≤ C ^ 4 := by
    have hq3 : (-q) ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ hQ.le hqHi 3
    calc (-p) * (-q) ^ 3 ≤ C * C ^ 3 := mul_le_mul hpHi hq3 (by positivity) hC.le
      _ = C ^ 4 := by ring
  have h2Lo : c ^ 4 ≤ (-p) ^ 2 * (-q) ^ 2 := by
    have hp2 : c ^ 2 ≤ (-p) ^ 2 := pow_le_pow_left₀ hc.le hpLo 2
    have hq2 : c ^ 2 ≤ (-q) ^ 2 := pow_le_pow_left₀ hc.le hqLo 2
    calc c ^ 4 = c ^ 2 * c ^ 2 := by ring
      _ ≤ (-p) ^ 2 * (-q) ^ 2 := mul_le_mul hp2 hq2 (by positivity) (sq_nonneg _)
  have h2Hi : (-p) ^ 2 * (-q) ^ 2 ≤ C ^ 4 := by
    have hp2 : (-p) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hP.le hpHi 2
    have hq2 : (-q) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hQ.le hqHi 2
    calc (-p) ^ 2 * (-q) ^ 2 ≤ C ^ 2 * C ^ 2 := mul_le_mul hp2 hq2 (by positivity) (sq_nonneg _)
      _ = C ^ 4 := by ring
  have h3Lo : c ^ 4 ≤ (-p) ^ 3 * (-q) := by
    have hp3 : c ^ 3 ≤ (-p) ^ 3 := pow_le_pow_left₀ hc.le hpLo 3
    calc c ^ 4 = c ^ 3 * c := by ring
      _ ≤ (-p) ^ 3 * (-q) := mul_le_mul hp3 hqLo hc.le (by positivity)
  have h3Hi : (-p) ^ 3 * (-q) ≤ C ^ 4 := by
    have hp3 : (-p) ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ hP.le hpHi 3
    calc (-p) ^ 3 * (-q) ≤ C ^ 3 * C := mul_le_mul hp3 hqHi hQ.le (by positivity)
      _ = C ^ 4 := by ring
  have hi1Lo := inv_anti₀ (by positivity : 0 < (-p) * (-q) ^ 3) h1Hi
  have hi1Hi := inv_anti₀ (by positivity : 0 < c ^ 4) h1Lo
  have hi2Lo := inv_anti₀ (by positivity : 0 < (-p) ^ 2 * (-q) ^ 2) h2Hi
  have hi2Hi := inv_anti₀ (by positivity : 0 < c ^ 4) h2Lo
  have hi3Lo := inv_anti₀ (by positivity : 0 < (-p) ^ 3 * (-q)) h3Hi
  have hi3Hi := inv_anti₀ (by positivity : 0 < c ^ 4) h3Lo
  have hPi : (0 : ℝ) ≤ Real.pi ^ 2 / 3 := by positivity
  constructor
  · have hSum : 3 * (C ^ 4)⁻¹ ≤ ((-p) * (-q) ^ 3)⁻¹ + ((-p) ^ 2 * (-q) ^ 2)⁻¹ + ((-p) ^ 3 * (-q))⁻¹ := by
      linarith only [hi1Lo, hi2Lo, hi3Lo]
    have hMul := mul_le_mul_of_nonneg_left hSum hPi
    refine le_trans ?_ hMul
    rw [div_eq_mul_inv]; ring_nf; exact le_rfl
  · have hSum : ((-p) * (-q) ^ 3)⁻¹ + ((-p) ^ 2 * (-q) ^ 2)⁻¹ + ((-p) ^ 3 * (-q))⁻¹ ≤ 3 * (c ^ 4)⁻¹ := by
      linarith only [hi1Hi, hi2Hi, hi3Hi]
    have hMul := mul_le_mul_of_nonneg_left hSum hPi
    refine hMul.trans ?_
    rw [div_eq_mul_inv]; ring_nf; exact le_rfl

/-- Linear discrete divergence-form elliptic operator with positive vertical
weights `a i j > 0`: `D_t^- D_t^+ w + D_y^- (a D_y^+ w)`. -/
def discLinElliptic {M N : ℕ} (ht hy : ℝ)
    (a : Fin (M + 2) → Fin (N + 1) → ℝ) (w : GridFn M N)
    (i : Fin M) (j : Fin N) : ℝ :=
  (discDt ht w i.succ j.succ.castSucc - discDt ht w i.castSucc j.succ.castSucc) / ht +
  (a i.succ.castSucc j.succ * discDy hy w i.succ.castSucc j.succ -
   a i.succ.castSucc j.castSucc * discDy hy w i.succ.castSucc j.castSucc) / hy

/-- Discrete maximum principle for `discLinElliptic`: if `a > 0`, `discLinElliptic ≥ 0`
in the interior, and `w ≤ B` on the boundary, then `w ≤ B` everywhere. -/
theorem discLinElliptic_le_of_boundary {M N : ℕ} {ht hy B : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    {a : Fin (M + 2) → Fin (N + 1) → ℝ} (ha : ∀ i j, 0 < a i j)
    {w : GridFn M N}
    (hBdry : ∀ i j, isGridBoundary i j → w i j ≤ B)
    (hSub : ∀ i j, 0 ≤ discLinElliptic ht hy a w i j) :
    ∀ i j, w i j ≤ B := by
  let P : Finset (Fin (M + 2) × Fin (N + 2)) := Finset.univ
  obtain ⟨p₀, _, hp₀Max⟩ := Finset.exists_max_image P (fun p => w p.1 p.2) ⟨(0, 0), Finset.mem_univ _⟩
  let m := w p₀.1 p₀.2
  have hLeMax (i : Fin (M + 2)) (j : Fin (N + 2)) : w i j ≤ m := hp₀Max (i, j) (Finset.mem_univ _)
  suffices hm : m ≤ B from fun i j => (hLeMax i j).trans hm
  by_contra! hmGt
  have hMaxProp : ∀ (i : Fin (M + 2)) (j : Fin (N + 2)), w i j = m →
      isGridInterior i j ∧
      ∀ (i' : Fin (M + 2)) (hi' : i'.val + 1 = i.val), w i' j = m := by
    intro i j hij
    have hInt : isGridInterior i j := by
      rw [isGridInterior_iff_not_boundary]
      intro hB; linarith only [hBdry i j hB, hij, hmGt]
    refine ⟨hInt, fun i' hi' => ?_⟩
    let i₀ : Fin M := ⟨i.val - 1, by have := hInt.1; have := hInt.2.1; omega⟩
    let j₀ : Fin N := ⟨j.val - 1, by have := hInt.2.2.1; have := hInt.2.2.2; omega⟩
    have hiEq : i₀.succ.castSucc = i := by ext; simp [i₀]; have := hInt.1; omega
    have hjEq : j₀.succ.castSucc = j := by ext; simp [j₀]; have := hInt.2.2.1; omega
    have hiPred : i₀.castSucc.castSucc = i' := by ext; simp [i₀]; omega
    have hiSucc : i₀.castSucc.succ = i := by ext; simp [i₀]; have := hInt.1; omega
    have hjSucc : j₀.castSucc.succ = j := by ext; simp [j₀]; have := hInt.2.2.1; omega
    have hDtR : discDt ht w i₀.succ j₀.succ.castSucc ≤ 0 := by
      unfold discDt; apply div_nonpos_of_nonpos_of_nonneg _ hht.le
      rw [hiEq, hjEq, hij]; linarith only [hLeMax i₀.succ.succ j]
    have hDtL : 0 ≤ discDt ht w i₀.castSucc j₀.succ.castSucc := by
      unfold discDt; apply div_nonneg _ hht.le
      rw [hiSucc, hjEq, hij]; linarith only [hLeMax i₀.castSucc.castSucc j]
    have hDyU : discDy hy w i₀.succ.castSucc j₀.succ ≤ 0 := by
      unfold discDy; apply div_nonpos_of_nonpos_of_nonneg _ hhy.le
      rw [hiEq, hjEq, hij]; linarith only [hLeMax i j₀.succ.succ]
    have hDyD : 0 ≤ discDy hy w i₀.succ.castSucc j₀.castSucc := by
      unfold discDy; apply div_nonneg _ hhy.le
      rw [hiEq, hjSucc, hij]; linarith only [hLeMax i j₀.castSucc.castSucc]
    have hTermY : (a i₀.succ.castSucc j₀.succ * discDy hy w i₀.succ.castSucc j₀.succ -
        a i₀.succ.castSucc j₀.castSucc * discDy hy w i₀.succ.castSucc j₀.castSucc) / hy ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hhy.le
      have h1 : a i₀.succ.castSucc j₀.succ * discDy hy w i₀.succ.castSucc j₀.succ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (ha _ _).le hDyU
      have h2 : 0 ≤ a i₀.succ.castSucc j₀.castSucc * discDy hy w i₀.succ.castSucc j₀.castSucc :=
        mul_nonneg (ha _ _).le hDyD
      linarith only [h1, h2]
    have hEL := hSub i₀ j₀
    unfold discLinElliptic at hEL
    have hTermT : 0 ≤ (discDt ht w i₀.succ j₀.succ.castSucc - discDt ht w i₀.castSucc j₀.succ.castSucc) / ht := by
      linarith only [hEL, hTermY]
    have hDtLe : discDt ht w i₀.castSucc j₀.succ.castSucc ≤ 0 := by
      have h1 := (div_nonneg_iff.mp hTermT).resolve_right (fun h => hht.not_ge h.2)
      linarith only [h1.1, hDtR]
    have hDtZero : discDt ht w i₀.castSucc j₀.succ.castSucc = 0 := le_antisymm hDtLe hDtL
    unfold discDt at hDtZero
    have hNum : w i₀.castSucc.succ j₀.succ.castSucc - w i₀.castSucc.castSucc j₀.succ.castSucc = 0 :=
      (div_eq_zero_iff.mp hDtZero).resolve_right hht.ne'
    rw [hiSucc, hjEq, hiPred, hij] at hNum
    linarith only [hNum]
  have hStep : ∀ k : ℕ, k ≤ p₀.1.val → w ⟨p₀.1.val - k, by omega⟩ p₀.2 = m := by
    intro k hk
    induction k with
    | zero => simp only [Nat.sub_zero, Fin.eta, m]
    | succ k ih =>
      exact (hMaxProp ⟨p₀.1.val - k, by omega⟩ p₀.2 (ih (Nat.le_of_succ_le hk))).2
        ⟨p₀.1.val - (k + 1), by omega⟩ (by show p₀.1.val - (k + 1) + 1 = p₀.1.val - k; omega)
  have h0 := hStep p₀.1.val le_rfl
  simp only [Nat.sub_self] at h0
  linarith only [h0, hBdry ⟨0, by omega⟩ p₀.2 (Or.inl rfl), hmGt]

/-- Discrete minimum principle for `discLinElliptic`. -/
theorem discLinElliptic_ge_of_boundary {M N : ℕ} {ht hy B : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    {a : Fin (M + 2) → Fin (N + 1) → ℝ} (ha : ∀ i j, 0 < a i j)
    {w : GridFn M N}
    (hBdry : ∀ i j, isGridBoundary i j → B ≤ w i j)
    (hSup : ∀ i j, discLinElliptic ht hy a w i j ≤ 0) :
    ∀ i j, B ≤ w i j := by
  have hNeg := discLinElliptic_le_of_boundary (B := -B) (w := fun i j => -w i j) hht hhy ha
    (fun i j h => neg_le_neg (hBdry i j h)) fun i j => by
      have h1 : discLinElliptic ht hy a (fun i j => -w i j) i j = -discLinElliptic ht hy a w i j := by
        unfold discLinElliptic discDt discDy; ring
      rw [h1]; exact neg_nonneg.mpr (hSup i j)
  intro i j
  linarith only [hNeg i j]

/-- The difference `u - v` of any two discrete inverse-height solutions satisfies
`discLinElliptic ht hy a (u - v) = 0` with explicit secant weights. -/
theorem discEL_sub_solves_linElliptic {M N : ℕ} {ht hy : ℝ}
    {u v : GridFn M N}
    (huDec : ∀ i j, discDy hy u i j < 0)
    (hvDec : ∀ i j, discDy hy v i j < 0)
    (huEL : ∀ i j, discEL ht hy u i j = 0)
    (hvEL : ∀ i j, discEL ht hy v i j = 0) :
    let a : Fin (M + 2) → Fin (N + 1) → ℝ :=
      fun i j => inverseHeightSecant (discDy hy u i j) (discDy hy v i j)
    ∀ i j, discLinElliptic ht hy a (fun p q => u p q - v p q) i j = 0 := by
  intro a i j
  have hSub : discEL ht hy u i j - discEL ht hy v i j = 0 := by
    rw [huEL i j, hvEL i j, sub_self]
  rw [← hSub]
  unfold discLinElliptic discEL
  have hDt1 : discDt ht (fun p q => u p q - v p q) i.succ j.succ.castSucc =
      discDt ht u i.succ j.succ.castSucc - discDt ht v i.succ j.succ.castSucc := by
    unfold discDt; ring
  have hDt2 : discDt ht (fun p q => u p q - v p q) i.castSucc j.succ.castSucc =
      discDt ht u i.castSucc j.succ.castSucc - discDt ht v i.castSucc j.succ.castSucc := by
    unfold discDt; ring
  have hDy1 : discDy hy (fun p q => u p q - v p q) i.succ.castSucc j.succ =
      discDy hy u i.succ.castSucc j.succ - discDy hy v i.succ.castSucc j.succ := by
    unfold discDy; ring
  have hDy2 : discDy hy (fun p q => u p q - v p q) i.succ.castSucc j.castSucc =
      discDy hy u i.succ.castSucc j.castSucc - discDy hy v i.succ.castSucc j.castSucc := by
    unfold discDy; ring
  have hF1 := inverseHeightFlux_sub_eq_secant (huDec i.succ.castSucc j.succ).ne (hvDec i.succ.castSucc j.succ).ne
  have hF2 := inverseHeightFlux_sub_eq_secant (huDec i.succ.castSucc j.castSucc).ne (hvDec i.succ.castSucc j.castSucc).ne
  rw [hDt1, hDt2, hDy1, hDy2]
  dsimp only [a]
  rw [← hF1, ← hF2]
  ring

end

end AggarwalHuang
