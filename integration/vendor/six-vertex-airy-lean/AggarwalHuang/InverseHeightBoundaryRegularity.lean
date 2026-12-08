import AggarwalHuang.EllipticSplitPlaneRegularity
import AggarwalHuang.EllipticBoundaryJets
import AggarwalHuang.InverseHeightHigherRegularity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flat Vertical Boundary Regularity (`C^K` Up to `t = t₁, t₂`) for the Inverse-Height PDE

This module completes **Pillar 1 Export #3** (`inverseHeight_flat_vertical_regularity` and
`inverseHeight_vertical_strip_regularity`):
every `C²` classical solution `F` of `SatisfiesInverseHeightEquation` on a rectangle
`(t₁, t₂) × (y₁, y₂)` with `-F_y ∈ [c_lo, c_hi]`, `|F_t| ≤ M_t`, and smooth vertical boundary data
`F(t₁, ·) = g_-`, `F(t₂, ·) = g_+ ∈ C^{K+4}((y₁, y₂))` extends to a `ContDiffOn ℝ K` function on
every interior horizontal strip `[t₁, t₂] × [y₁ + δ, y₂ - δ]` with scale-invariant bounds
`‖iteratedFDerivWithin ℝ k F _ p‖ ≤ C(c_lo, c_hi, M_t, B, K) * (min (t₂ - t₁) δ) ^ (1 - k)`
for all `1 ≤ k ≤ K`.

## Architecture
1. **Odd/Even Reflections & Half-Plane Weak PDE Lifting** (`weakDivElliptic_oddRefl_of_halfPlane`):
   Using `Real.smoothTransition (n * t - 1)` cutoffs and Dominated Convergence, lifts any
   half-plane weak solution `w` vanishing at `t = 0` with locally finite Dirichlet energy to a
   two-sided `IsWeakDivEllipticRHS` solution `oddRefl w` across `{t = 0}`.
2. **Base `C^{2, α₀/2}` Up to `{t = 0}`**:
   Subtract `P₁(t, y) := g(y) + (1/2) t² h₂(y)` (`h₂ = -π² (g')⁻⁴ g''`) so `U = F - P₁` vanishes at
   `t = 0` and its `y`-difference quotients `w_h` satisfy a divergence-form PDE with `h`-uniform
   bounded RHS `R_h` vanishing at `t = 0` in the limit `h → 0`. `splitPlane_caccioppoli_ball` +
   `splitPlane_inhomogeneous_widman_holder` give uniform `C^{0, α₀}` bounds; sending `h → 0` and
   applying `schauder_interior_holder_of_weakDivElliptic` gives `U_y ∈ C^{1, α₀/2}` across `t = 0`.
3. **Pure Tangential `y`-Bootstrap (`IsTangentialJet`)**:
   Iterates `tangential_diffQuotient_schauder_step` + `weakDivElliptic_tangential_deriv`
   (differentiating ONLY in `y`, never differentiating `a_even` in `t`!) to obtain `C^{0, α_K}`
   regularity up to `t = 0` for all `∂_y^j F` and `∂_t ∂_y^j F` (`j ≤ K`).
4. **Algebraic `t`-Induction & Closed-Box `ContDiffOn` Extension**:
   Uses the pointwise PDE `∂_t² F = -π² F_y⁻⁴ F_{yy}` to bootstrap all mixed partials of order `≤ K`
   by induction on the number of `t`-derivatives, then extends continuously from the open box to the
   closed convex box `Icc ×ˢ Icc` to obtain `ContDiffOn ℝ K` and `iteratedFDerivWithin` bounds.
5. **Rescaling, Right Edge Reflection, and Global Vertical Strip Regularity**.
-/

namespace AggarwalHuang

open Set MeasureTheory Filter Finset
open scoped BigOperators Topology Real ENNReal

noncomputable section

private theorem isOpen_fst_pos : IsOpen {p : ℝ × ℝ | 0 < p.1} :=
  isOpen_lt continuous_const continuous_fst

private theorem isOpen_fst_neg : IsOpen {p : ℝ × ℝ | p.1 < 0} :=
  isOpen_lt continuous_fst continuous_const

/-! ### Part 1: Odd/Even Reflections Across `{t = 0}` and Half-Plane Weak PDE Lifting -/

/-- Odd reflection of `f : ℝ × ℝ → ℝ` across the vertical line `{t = 0}`. -/
def oddRefl (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 then f p else -f (-p.1, p.2)

/-- Even reflection of `f : ℝ × ℝ → ℝ` across the vertical line `{t = 0}`. -/
def evenRefl (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 then f p else f (-p.1, p.2)

lemma oddRefl_of_nonneg (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    oddRefl f p = f p := if_pos hp

lemma oddRefl_of_neg (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p.1 < 0) :
    oddRefl f p = -f (-p.1, p.2) := if_neg (not_le.mpr hp)

lemma evenRefl_of_nonneg (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    evenRefl f p = f p := if_pos hp

lemma evenRefl_of_neg (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p.1 < 0) :
    evenRefl f p = f (-p.1, p.2) := if_neg (not_le.mpr hp)

lemma oddRefl_neg_fst (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    oddRefl f (-p.1, p.2) = -oddRefl f p := by
  rcases lt_or_gt_of_ne hp with hNeg | hPos
  · rw [oddRefl_of_nonneg f (by linarith only [hNeg]), oddRefl_of_neg f hNeg, neg_neg]
  · rw [oddRefl_of_neg f (by linarith only [hPos]), oddRefl_of_nonneg f hPos.le, neg_neg]

lemma evenRefl_neg_fst (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    evenRefl f (-p.1, p.2) = evenRefl f p := by
  rcases lt_trichotomy p.1 0 with hNeg | h0 | hPos
  · rw [evenRefl_of_nonneg f (by linarith only [hNeg]), evenRefl_of_neg f hNeg]
  · have hp0 : p = (0, p.2) := by ext <;> simp [h0]
    rw [hp0, neg_zero]
  · rw [evenRefl_of_neg f (by linarith only [hPos]), evenRefl_of_nonneg f hPos.le, neg_neg]

/-- Continuity of `evenRefl f` on a `t`-symmetric open set `Ω`. -/
lemma evenRefl_continuousOn {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hSymm : ∀ p ∈ Ω, (-p.1, p.2) ∈ Ω)
    (hf : ContinuousOn f {p ∈ Ω | 0 ≤ p.1}) :
    ContinuousOn (evenRefl f) Ω := by
  have hEq : Set.EqOn (evenRefl f) (fun p => f (|p.1|, p.2)) Ω := fun p _ => by
    unfold evenRefl
    dsimp only
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
  refine (hf.comp ((continuous_abs.comp continuous_fst).prodMk continuous_snd).continuousOn ?_).congr hEq
  intro p hp
  refine ⟨?_, abs_nonneg _⟩
  dsimp only [Function.comp_apply]
  rcases le_total 0 p.1 with h | h
  · rw [abs_of_nonneg h]; exact hp
  · rw [abs_of_nonpos h]; exact hSymm p hp

/-- Continuity of `oddRefl f` on a `t`-symmetric set `Ω` when `f (0, y) = 0`. -/
lemma oddRefl_continuousOn {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hSymm : ∀ p ∈ Ω, (-p.1, p.2) ∈ Ω)
    (hf : ContinuousOn f {p ∈ Ω | 0 ≤ p.1})
    (hf0 : ∀ y : ℝ, (0, y) ∈ Ω → f (0, y) = 0) :
    ContinuousOn (oddRefl f) Ω := by
  let S_pos : Set (ℝ × ℝ) := {p ∈ Ω | 0 ≤ p.1}
  let S_neg : Set (ℝ × ℝ) := {p ∈ Ω | p.1 ≤ 0}
  have hPos : ContinuousOn (oddRefl f) S_pos :=
    hf.congr fun p hp => oddRefl_of_nonneg f hp.2
  have hNeg : ContinuousOn (oddRefl f) S_neg := by
    have hMap : ContinuousOn (fun p : ℝ × ℝ => -f (-p.1, p.2)) S_neg :=
      (hf.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p (hp : p ∈ S_neg) => ⟨hSymm p hp.1, by dsimp only [Function.comp_apply]; linarith only [hp.2]⟩).neg
    refine hMap.congr fun p hp => ?_
    rcases lt_or_eq_of_le hp.2 with hLt | h0
    · exact oddRefl_of_neg f hLt
    · have hp0 : p = (0, p.2) := by ext <;> simp [h0]
      have hfzero := hf0 p.2 (hp0 ▸ hp.1)
      rw [hp0, oddRefl_of_nonneg f le_rfl]
      change f (0, p.2) = -f (-(0 : ℝ), p.2)
      simp only [neg_zero, hfzero]
  intro p hp
  have hClosedPos : IsClosed {q : ℝ × ℝ | 0 ≤ q.1} := isClosed_le continuous_const continuous_fst
  have hClosedNeg : IsClosed {q : ℝ × ℝ | q.1 ≤ 0} := isClosed_le continuous_fst continuous_const
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases lt_trichotomy p.1 0 with hLt | h0 | hGt
  · obtain ⟨δ₁, hδ₁, hB1⟩ := Metric.continuousWithinAt_iff.mp (hNeg p ⟨hp, hLt.le⟩) ε hε
    refine ⟨min δ₁ (-p.1), lt_min hδ₁ (by linarith only [hLt]), fun q hq hDist => ?_⟩
    have hqNeg : q.1 ≤ 0 := by
      have hd : |q.1 - p.1| < -p.1 :=
        (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using lt_of_lt_of_le hDist (min_le_right _ _))
      linarith only [(abs_lt.mp hd).2]
    exact hB1 ⟨hq, hqNeg⟩ (lt_of_lt_of_le hDist (min_le_left _ _))
  · obtain ⟨δ₁, hδ₁, hB1⟩ := Metric.continuousWithinAt_iff.mp (hPos p ⟨hp, le_of_eq h0.symm⟩) ε hε
    obtain ⟨δ₂, hδ₂, hB2⟩ := Metric.continuousWithinAt_iff.mp (hNeg p ⟨hp, le_of_eq h0⟩) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hDist => ?_⟩
    rcases le_total 0 q.1 with hqP | hqN
    · exact hB1 ⟨hq, hqP⟩ (lt_of_lt_of_le hDist (min_le_left _ _))
    · exact hB2 ⟨hq, hqN⟩ (lt_of_lt_of_le hDist (min_le_right _ _))
  · obtain ⟨δ₁, hδ₁, hB1⟩ := Metric.continuousWithinAt_iff.mp (hPos p ⟨hp, hGt.le⟩) ε hε
    refine ⟨min δ₁ p.1, lt_min hδ₁ hGt, fun q hq hDist => ?_⟩
    have hqPos : 0 ≤ q.1 := by
      have hd : |q.1 - p.1| < p.1 :=
        (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using lt_of_lt_of_le hDist (min_le_right _ _))
      linarith only [(abs_lt.mp hd).1]
    exact hB1 ⟨hq, hqPos⟩ (lt_of_lt_of_le hDist (min_le_left _ _))

/-- `C¹` regularity and derivative formulas for `oddRefl f` on `Ω \ {t = 0}`. -/
lemma oddRefl_contDiffOn_split {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hSymm : ∀ p ∈ Ω, (-p.1, p.2) ∈ Ω)
    {f : ℝ × ℝ → ℝ} (hfCD1 : ContDiffOn ℝ 1 f {p ∈ Ω | 0 < p.1}) :
    ContDiffOn ℝ 1 (oddRefl f) (Ω \ {p : ℝ × ℝ | p.1 = 0}) ∧
    (∀ p ∈ Ω, 0 < p.1 →
      fderiv ℝ (oddRefl f) p (1, 0) = fderiv ℝ f p (1, 0) ∧
      fderiv ℝ (oddRefl f) p (0, 1) = fderiv ℝ f p (0, 1)) ∧
    (∀ p ∈ Ω, p.1 < 0 →
      fderiv ℝ (oddRefl f) p (1, 0) = fderiv ℝ f (-p.1, p.2) (1, 0) ∧
      fderiv ℝ (oddRefl f) p (0, 1) = -fderiv ℝ f (-p.1, p.2) (0, 1)) := by
  have hPosOpen : IsOpen {p ∈ Ω | 0 < p.1} := hΩ.inter (isOpen_fst_pos)
  have hNegOpen : IsOpen {p ∈ Ω | p.1 < 0} := hΩ.inter (isOpen_fst_neg)
  have hEqPos (p : ℝ × ℝ) (hp : 0 < p.1) : oddRefl f =ᶠ[𝓝 p] f :=
    Filter.eventually_of_mem ((isOpen_fst_pos).mem_nhds hp)
      fun q hq => oddRefl_of_nonneg f hq.le
  have hEqNeg (p : ℝ × ℝ) (hp : p.1 < 0) : oddRefl f =ᶠ[𝓝 p] fun q => -f (-q.1, q.2) :=
    Filter.eventually_of_mem ((isOpen_fst_neg).mem_nhds hp)
      fun q hq => oddRefl_of_neg f hq
  have hNegCD (p : ℝ × ℝ) (hp : p ∈ Ω) (hpN : p.1 < 0) :
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => -f (-q.1, q.2)) p := by
    have h1 : ContDiffAt ℝ 1 f (-p.1, p.2) := hfCD1.contDiffAt (hPosOpen.mem_nhds ⟨hSymm p hp, by linarith only [hpN]⟩)
    have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (-q.1, q.2)) p :=
      (contDiffAt_fst.neg).prodMk contDiffAt_snd
    exact (h1.comp p h2).neg
  refine ⟨fun p ⟨hp, hp0⟩ => ?_, fun p _ hpP => ?_, fun p hp hpN => ?_⟩
  · rcases lt_or_gt_of_ne hp0 with hN | hP
    · exact ((hNegCD p hp hN).congr_of_eventuallyEq (hEqNeg p hN)).contDiffWithinAt
    · exact ((hfCD1.contDiffAt (hPosOpen.mem_nhds ⟨hp, hP⟩)).congr_of_eventuallyEq (hEqPos p hP)).contDiffWithinAt
  · rw [(hEqPos p hpP).fderiv_eq]; exact ⟨rfl, rfl⟩
  · rw [(hEqNeg p hpN).fderiv_eq]
    have h1 := ((hfCD1.contDiffAt (hPosOpen.mem_nhds ⟨hSymm p hp, by linarith only [hpN]⟩)).differentiableAt one_ne_zero).hasFDerivAt
    have hReflD : HasFDerivAt (fun q : ℝ × ℝ => (-q.1, q.2))
        ((-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).neg.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    have hComp := (h1.comp p hReflD).neg.fderiv
    change fderiv ℝ (-(f ∘ fun x => (-x.1, x.2))) p (1, 0) = _ ∧
      fderiv ℝ (-(f ∘ fun x => (-x.1, x.2))) p (0, 1) = _
    rw [hComp]
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_zero]
    have hNeg1 : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hNeg1, map_neg, neg_neg]
    exact ⟨rfl, trivial⟩

/-- `evenRefl` preserves global `C^{0, α}` Hölder bounds with the SAME constant `H`! -/
lemma evenRefl_holder {Ω : Set (ℝ × ℝ)} {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hSymm : ∀ p ∈ Ω, (-p.1, p.2) ∈ Ω)
    {f : ℝ × ℝ → ℝ}
    (hfHold : ∀ p ∈ Ω, 0 ≤ p.1 → ∀ q ∈ Ω, 0 ≤ q.1 → |f p - f q| ≤ H * dist p q ^ α) :
    ∀ p ∈ Ω, ∀ q ∈ Ω, |evenRefl f p - evenRefl f q| ≤ H * dist p q ^ α := by
  intro p hp q hq
  have hp' : (|p.1|, p.2) ∈ Ω ∧ 0 ≤ (|p.1|, p.2).1 :=
    ⟨by rcases le_total 0 p.1 with h | h <;> [simpa [abs_of_nonneg h] using hp; simpa [abs_of_nonpos h] using hSymm p hp],
     abs_nonneg p.1⟩
  have hq' : (|q.1|, q.2) ∈ Ω ∧ 0 ≤ (|q.1|, q.2).1 :=
    ⟨by rcases le_total 0 q.1 with h | h <;> [simpa [abs_of_nonneg h] using hq; simpa [abs_of_nonpos h] using hSymm q hq],
     abs_nonneg q.1⟩
  have hEp : evenRefl f p = f (|p.1|, p.2) := by
    unfold evenRefl; split_ifs with h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg (lt_of_not_ge h)]]
  have hEq : evenRefl f q = f (|q.1|, q.2) := by
    unfold evenRefl; split_ifs with h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg (lt_of_not_ge h)]]
  rw [hEp, hEq]
  have hDist : dist (|p.1|, p.2) (|q.1|, q.2) ≤ dist p q := by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_le_max (abs_abs_sub_abs_le_abs_sub p.1 q.1) le_rfl
  exact (hfHold _ hp'.1 hp'.2 _ hq'.1 hq'.2).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDist hα) hH)

/-- `oddRefl` preserves `C^{0, α}` Hölder bounds up to a factor `2` when `f (0, y) = 0`! -/
lemma oddRefl_holder {Ω : Set (ℝ × ℝ)} {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hSymm : ∀ p ∈ Ω, (-p.1, p.2) ∈ Ω)
    (hZeroIn : ∀ p ∈ Ω, (0, p.2) ∈ Ω)
    {f : ℝ × ℝ → ℝ}
    (hf0 : ∀ y : ℝ, (0, y) ∈ Ω → f (0, y) = 0)
    (hfHold : ∀ p ∈ Ω, 0 ≤ p.1 → ∀ q ∈ Ω, 0 ≤ q.1 → |f p - f q| ≤ H * dist p q ^ α) :
    ∀ p ∈ Ω, ∀ q ∈ Ω, |oddRefl f p - oddRefl f q| ≤ (2 * H) * dist p q ^ α := by
  intro p hp q hq
  rcases le_total 0 p.1 with hpP | hpN
  · rcases le_total 0 q.1 with hqP | hqN
    · rw [oddRefl_of_nonneg f hpP, oddRefl_of_nonneg f hqP]
      have h1 := hfHold p hp hpP q hq hqP
      nlinarith only [h1, mul_nonneg hH (Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) α)]
    · have hEqQ : oddRefl f q = -f (-q.1, q.2) := by
        rcases lt_or_eq_of_le hqN with hLt | h0
        · exact oddRefl_of_neg f hLt
        · have hq0 : q = (0, q.2) := by ext <;> simp [h0]
          rw [hq0, oddRefl_of_nonneg f le_rfl, neg_zero, hf0 q.2 (hq0 ▸ hq), neg_zero]
      rw [oddRefl_of_nonneg f hpP, hEqQ, sub_neg_eq_add]
      have h1 : |f p| ≤ H * dist p (0, p.2) ^ α := by
        simpa [hf0 p.2 (hZeroIn p hp)] using hfHold p hp hpP (0, p.2) (hZeroIn p hp) le_rfl
      have h2 : |f (-q.1, q.2)| ≤ H * dist (-q.1, q.2) (0, q.2) ^ α := by
        simpa [hf0 q.2 (hZeroIn q hq)] using
          hfHold (-q.1, q.2) (hSymm q hq) (by linarith only [hqN]) (0, q.2) (hZeroIn q hq) le_rfl
      have hd1 : dist p (0, p.2) ≤ dist p q := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
          sub_zero, sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg hpP]
        exact (show p.1 ≤ |p.1 - q.1| by rw [abs_of_nonneg (by linarith only [hpP, hqN])]; linarith only [hqN]).trans
          (le_max_left _ _)
      have hd2 : dist (-q.1, q.2) (0, q.2) ≤ dist p q := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
          sub_zero, sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg (by linarith only [hqN])]
        exact (show -q.1 ≤ |p.1 - q.1| by rw [abs_of_nonneg (by linarith only [hpP, hqN])]; linarith only [hpP]).trans
          (le_max_left _ _)
      have hT := abs_add_le (f p) (f (-q.1, q.2))
      have hA := h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd1 hα) hH)
      have hB := h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd2 hα) hH)
      linarith only [hT, hA, hB]
  · rcases le_total 0 q.1 with hqP | hqN
    · rw [abs_sub_comm, dist_comm]
      have hEqP : oddRefl f p = -f (-p.1, p.2) := by
        rcases lt_or_eq_of_le hpN with hLt | h0
        · exact oddRefl_of_neg f hLt
        · have hp0 : p = (0, p.2) := by ext <;> simp [h0]
          rw [hp0, oddRefl_of_nonneg f le_rfl, neg_zero, hf0 p.2 (hp0 ▸ hp), neg_zero]
      rw [oddRefl_of_nonneg f hqP, hEqP, sub_neg_eq_add]
      have h1 : |f q| ≤ H * dist q (0, q.2) ^ α := by
        simpa [hf0 q.2 (hZeroIn q hq)] using hfHold q hq hqP (0, q.2) (hZeroIn q hq) le_rfl
      have h2 : |f (-p.1, p.2)| ≤ H * dist (-p.1, p.2) (0, p.2) ^ α := by
        simpa [hf0 p.2 (hZeroIn p hp)] using
          hfHold (-p.1, p.2) (hSymm p hp) (by linarith only [hpN]) (0, p.2) (hZeroIn p hp) le_rfl
      have hd1 : dist q (0, q.2) ≤ dist q p := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
          sub_zero, sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg hqP]
        exact (show q.1 ≤ |q.1 - p.1| by rw [abs_of_nonneg (by linarith only [hqP, hpN])]; linarith only [hpN]).trans
          (le_max_left _ _)
      have hd2 : dist (-p.1, p.2) (0, p.2) ≤ dist q p := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
          sub_zero, sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg (by linarith only [hpN])]
        exact (show -p.1 ≤ |q.1 - p.1| by rw [abs_of_nonneg (by linarith only [hqP, hpN])]; linarith only [hqP]).trans
          (le_max_left _ _)
      have hT := abs_add_le (f q) (f (-p.1, p.2))
      have hA := h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd1 hα) hH)
      have hB := h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd2 hα) hH)
      linarith only [hT, hA, hB]
    · have hEqP : oddRefl f p = -f (-p.1, p.2) := by
        rcases lt_or_eq_of_le hpN with hLt | h0
        · exact oddRefl_of_neg f hLt
        · have hp0 : p = (0, p.2) := by ext <;> simp [h0]
          rw [hp0, oddRefl_of_nonneg f le_rfl, neg_zero, hf0 p.2 (hp0 ▸ hp), neg_zero]
      have hEqQ : oddRefl f q = -f (-q.1, q.2) := by
        rcases lt_or_eq_of_le hqN with hLt | h0
        · exact oddRefl_of_neg f hLt
        · have hq0 : q = (0, q.2) := by ext <;> simp [h0]
          rw [hq0, oddRefl_of_nonneg f le_rfl, neg_zero, hf0 q.2 (hq0 ▸ hq), neg_zero]
      rw [hEqP, hEqQ, show -f (-p.1, p.2) - -f (-q.1, q.2) = -(f (-p.1, p.2) - f (-q.1, q.2)) by ring, abs_neg]
      have hD : dist (-p.1, p.2) (-q.1, q.2) = dist p q := by
        simp only [Prod.dist_eq, Real.dist_eq, show -p.1 - -q.1 = -(p.1 - q.1) by ring, abs_neg]
      have h1 := hfHold (-p.1, p.2) (hSymm p hp) (by linarith only [hpN]) (-q.1, q.2) (hSymm q hq) (by linarith only [hqN])
      rw [hD] at h1
      nlinarith only [h1, mul_nonneg hH (Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) α)]

/-- Measure-preserving invariance of `volume` on `ℝ × ℝ` under horizontal reflection `(t, y) ↦ (-t, y)`. -/
lemma measurePreserving_neg_fst :
    MeasurePreserving (fun p : ℝ × ℝ => (-p.1, p.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)

lemma integral_neg_fst_eq_self (f : ℝ × ℝ → ℝ) :
    (∫ p : ℝ × ℝ, f (-p.1, p.2)) = ∫ p : ℝ × ℝ, f p := by
  have hMP := measurePreserving_neg_fst
  have hMeas : MeasurableEmbedding (fun p : ℝ × ℝ => (-p.1, p.2)) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl ℝ)).measurableEmbedding
  simpa using hMP.integral_comp hMeas f

/-- The integral over `ℝ × ℝ` of an a.e. `t`-odd integrable function is `0`. -/
lemma integral_eq_zero_of_odd_fst {f : ℝ × ℝ → ℝ}
    (hOdd : ∀ p : ℝ × ℝ, p.1 ≠ 0 → f (-p.1, p.2) = -f p) :
    (∫ p : ℝ × ℝ, f p) = 0 := by
  have h1 : (∫ p : ℝ × ℝ, f (-p.1, p.2)) = -(∫ p : ℝ × ℝ, f p) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_fst_ne_zero] with p hp0
    exact hOdd p hp0
  rw [integral_neg_fst_eq_self] at h1
  linarith only [h1]

/-- The integral over `ℝ × ℝ` of an integrable `t`-even function equals twice its integral over `{t > 0}`. -/
lemma integral_eq_two_mul_pos_of_even_fst {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    (hEven : ∀ p : ℝ × ℝ, p.1 ≠ 0 → f (-p.1, p.2) = f p) :
    (∫ p : ℝ × ℝ, f p) = 2 * ∫ p in {q : ℝ × ℝ | 0 < q.1}, f p := by
  let P : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1}
  let N : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 < 0}
  have hPMeas : MeasurableSet P := (isOpen_fst_pos).measurableSet
  have hNMeas : MeasurableSet N := (isOpen_fst_neg).measurableSet
  have hAE : (Set.univ : Set (ℝ × ℝ)) =ᵐ[volume] ((P ∪ N : Set (ℝ × ℝ))) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun p hp => ?_) volume_verticalLine_zero, by simp⟩
    by_contra h0
    rcases lt_or_gt_of_ne h0 with hN | hP
    · exact hp.2 (Or.inr hN)
    · exact hp.2 (Or.inl hP)
  have hDisj : Disjoint P N := Set.disjoint_left.mpr fun p h1 h2 => by
    have hP : 0 < p.1 := h1
    have hN : p.1 < 0 := h2
    linarith only [hP, hN]
  have hSplit : (∫ p : ℝ × ℝ, f p) = (∫ p in P, f p) + (∫ p in N, f p) := by
    rw [← setIntegral_univ, setIntegral_congr_set hAE,
      setIntegral_union hDisj hNMeas hf.integrableOn hf.integrableOn]
  have hNegEq : (∫ p in N, f p) = ∫ p in P, f p := by
    let g : ℝ × ℝ → ℝ := N.indicator f
    have h1 : (∫ p in N, f p) = ∫ p : ℝ × ℝ, g p := (integral_indicator hNMeas).symm
    have h2 : (∫ p in P, f p) = ∫ p : ℝ × ℝ, P.indicator f p := (integral_indicator hPMeas).symm
    rw [h1, h2, ← integral_neg_fst_eq_self g]
    refine integral_congr_ae ?_
    filter_upwards [ae_fst_ne_zero] with p hp0
    dsimp only [g]
    rcases lt_or_gt_of_ne hp0 with hLt | hGt
    · rw [Set.indicator_of_notMem (by simp only [N, Set.mem_setOf_eq]; linarith only [hLt]),
        Set.indicator_of_notMem (by simp only [P, Set.mem_setOf_eq]; linarith only [hLt])]
    · rw [Set.indicator_of_mem (by simp only [N, Set.mem_setOf_eq]; linarith only [hGt]),
        Set.indicator_of_mem (by simp only [P, Set.mem_setOf_eq]; exact hGt), hEven p hp0]
  linarith only [hSplit, hNegEq]

set_option maxHeartbeats 400000 in
/-- 1D vertical (`y`-direction) integration by parts on `ℝ × ℝ` for ANY function `g` continuous on open `U`
with continuous tangential `y`-derivative `g_y` on `U` (NO `t`-differentiability required!), against `φ ∈ C^∞_c(U)`. -/
lemma ibp_open_y_of_hasDerivAt {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g g_y : ℝ × ℝ → ℝ}
    (hgC : ContinuousOn g U) (hgyC : ContinuousOn g_y U)
    (hgDY : ∀ p ∈ U, HasDerivAt (fun s => g (p.1, s)) (g_y p) p.2)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ U) :
    (∫ p : ℝ × ℝ, g_y p * φ p) = -(∫ p : ℝ × ℝ, g p * fderiv ℝ φ p (0, 1)) := by
  obtain ⟨L₀, hL₀⟩ := hφComp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let L : ℝ := max L₀ 0 + 1
  have hLPos : 0 < L := by dsimp only [L]; linarith only [le_max_right L₀ 0]
  have hBox : tsupport φ ⊆ Ioo (-L) L ×ˢ Ioo (-L) L := fun p hp => by
    have h1 : dist p 0 ≤ L₀ := hL₀ hp
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero] at h1
    have hA : |p.1| ≤ L₀ := (le_max_left _ _).trans h1
    have hB : |p.2| ≤ L₀ := (le_max_right _ _).trans h1
    have hLt : L₀ < L := by dsimp only [L]; linarith only [le_max_left L₀ 0]
    exact ⟨⟨by linarith only [(abs_le.mp hA).1, hLt], by linarith only [(abs_le.mp hA).2, hLt]⟩,
      ⟨by linarith only [(abs_le.mp hB).1, hLt], by linarith only [(abs_le.mp hB).2, hLt]⟩⟩
  let B : Set (ℝ × ℝ) := Icc (-L) L ×ˢ Icc (-L) L
  have hBSub : tsupport φ ⊆ B := hBox.trans (prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hIntComp {f ψ' : ℝ × ℝ → ℝ} (hf : ContinuousOn f U) (hψ'C : Continuous ψ')
      (hψ'Comp : HasCompactSupport ψ') (hψ'Sub : tsupport ψ' ⊆ U) : Integrable (fun p => f p * ψ' p) volume := by
    have hOn : IntegrableOn (fun p => f p * ψ' p) (tsupport ψ') volume :=
      ((hf.mono hψ'Sub).mul hψ'C.continuousOn).integrableOn_compact hψ'Comp.isCompact
    refine ((integrable_indicator_iff (isClosed_tsupport ψ').measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport ψ'
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  have hφyC : Continuous (fun p => fderiv ℝ φ p (0, 1)) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφyComp : HasCompactSupport (fun p => fderiv ℝ φ p (0, 1)) :=
    (hφComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (0, 1)).map_zero
  have hφySub : tsupport (fun p => fderiv ℝ φ p (0, 1)) ⊆ tsupport φ :=
    (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; dsimp only; rw [h0]; simp) (isClosed_tsupport _)).trans
      (tsupport_fderiv_subset ℝ)
  have hI1 := hIntComp hgyC hφ.continuous hφComp hφSub
  have hI2 := hIntComp hgC hφyC hφyComp (hφySub.trans hφSub)
  have hContSum : Continuous (fun p : ℝ × ℝ => g_y p * φ p + g p * fderiv ℝ φ p (0, 1)) := by
    rw [continuous_iff_continuousAt]; intro p
    by_cases hp : p ∈ tsupport φ
    · exact ((hgyC.continuousAt (hU.mem_nhds (hφSub hp))).mul hφ.continuous.continuousAt).add
        ((hgC.continuousAt (hU.mem_nhds (hφSub hp))).mul hφyC.continuousAt)
    · refine (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hp) fun q hq => ?_)
      dsimp only
      have h0 : φ q = 0 := image_eq_zero_of_notMem_tsupport hq
      have h1 : fderiv ℝ φ q (0, 1) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x (0, 1))
        fun hM => hq (hφySub hM)
      rw [h0, h1, mul_zero, mul_zero, add_zero]
  have hDerivY (x y : ℝ) :
      HasDerivAt (fun s => g (x, s) * φ (x, s)) (g_y (x, y) * φ (x, y) + g (x, y) * fderiv ℝ φ (x, y) (0, 1)) y := by
    by_cases hxy : (x, y) ∈ tsupport φ
    · have hφD : HasFDerivAt φ (fderiv ℝ φ (x, y)) (x, y) := (hφ.differentiable (by simp) (x, y)).hasFDerivAt
      have h2 : HasDerivAt (fun s => φ (x, s)) (fderiv ℝ φ (x, y) (0, 1)) y :=
        hφD.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
      exact (hgDY (x, y) (hφSub hxy)).mul h2
    · have h0 : φ (x, y) = 0 := image_eq_zero_of_notMem_tsupport hxy
      have h1 : fderiv ℝ φ (x, y) (0, 1) = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ φ z (0, 1))
        fun hM => hxy (hφySub hM)
      rw [h0, h1, mul_zero, mul_zero, add_zero]
      have hOpen : IsOpen ((fun s : ℝ => (x, s)) ⁻¹' (tsupport φ)ᶜ) :=
        (isClosed_tsupport φ).isOpen_compl.preimage (continuous_const.prodMk continuous_id)
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hOpen.mem_nhds hxy) fun s hs => by
          dsimp only; rw [image_eq_zero_of_notMem_tsupport hs, mul_zero])
  have hSum : (∫ p : ℝ × ℝ, (g_y p * φ p + g p * fderiv ℝ φ p (0, 1))) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) fun p hp => by
      have hNot : p ∉ tsupport φ := fun hT => hp (hBSub hT)
      have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport hNot
      have h1 : fderiv ℝ φ p (0, 1) = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ φ z (0, 1))
        fun hM => hNot (hφySub hM)
      rw [h0, h1, mul_zero, mul_zero, add_zero]]
    have hIntB : IntegrableOn (fun p => g_y p * φ p + g p * fderiv ℝ φ p (0, 1)) B := (hI1.add hI2).integrableOn
    dsimp only [B] at hIntB ⊢; unfold IntegrableOn at hIntB
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hIntB ⊢
    rw [MeasureTheory.integral_prod _ hIntB]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith only [hLPos])]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -L) (b := L)
      (fun y _ => hDerivY x y)
      ((hContSum.comp (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable_of_Icc (by linarith only [hLPos]))
    have hZA : φ (x, -L) = 0 := image_eq_zero_of_notMem_tsupport fun hT => lt_irrefl (-L) (hBox hT).2.1
    have hZB : φ (x, L) = 0 := image_eq_zero_of_notMem_tsupport fun hT => lt_irrefl L (hBox hT).2.2
    rw [hFTC, hZA, hZB, mul_zero, mul_zero, sub_self]
  rw [integral_add hI1 hI2] at hSum
  linarith only [hSum]

/-- 2D integration by parts on `ℝ × ℝ` along `(1, 0)` or `(0, 1)` for a function `u` that is `C¹`
on an open set `U` containing the compact support of `ψ ∈ C^∞_c(U)`. -/
lemma ibp_open_dir {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ U) :
    (∫ p : ℝ × ℝ, fderiv ℝ u p (1, 0) * ψ p) = -(∫ p : ℝ × ℝ, u p * fderiv ℝ ψ p (1, 0)) ∧
    (∫ p : ℝ × ℝ, fderiv ℝ u p (0, 1) * ψ p) = -(∫ p : ℝ × ℝ, u p * fderiv ℝ ψ p (0, 1)) := by
  have hutC : ContinuousOn (fun p => fderiv ℝ u p (1, 0)) U :=
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have huyC : ContinuousOn (fun p => fderiv ℝ u p (0, 1)) U :=
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  constructor
  · let U' : Set (ℝ × ℝ) := Prod.swap ⁻¹' U
    have hU' : IsOpen U' := hU.preimage continuous_swap
    have hSwapMP : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
      rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    have hSwapEmb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
    have hSwapInt (F : ℝ × ℝ → ℝ) : (∫ p : ℝ × ℝ, F (Prod.swap p)) = ∫ p : ℝ × ℝ, F p := by
      simpa using hSwapMP.integral_comp hSwapEmb F
    have hψSwapCD : ContDiff ℝ (⊤ : ℕ∞) (ψ ∘ Prod.swap) := hψ.comp (contDiff_snd.prodMk contDiff_fst)
    have hψSwapComp : HasCompactSupport (ψ ∘ Prod.swap) :=
      hComp.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
    have hψSwapSub : tsupport (ψ ∘ Prod.swap) ⊆ U' := by
      have h1 : tsupport (ψ ∘ Prod.swap) ⊆ Prod.swap ⁻¹' tsupport ψ :=
        closure_minimal (fun p hp => subset_tsupport ψ hp) ((isClosed_tsupport ψ).preimage continuous_swap)
      exact h1.trans (Set.preimage_mono hSub)
    have hFDψSwap (p : ℝ × ℝ) : fderiv ℝ (ψ ∘ Prod.swap) p (0, 1) = fderiv ℝ ψ (Prod.swap p) (1, 0) := by
      have h1 := (hψ.differentiable (by simp) (Prod.swap p)).hasFDerivAt
      have h2 : HasFDerivAt (Prod.swap : ℝ × ℝ → ℝ × ℝ) (ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).prodMk (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
      rw [(h1.comp p h2).fderiv]; simp
    have hIBPy := ibp_open_y_of_hasDerivAt hU' (hu.continuousOn.comp continuous_swap.continuousOn fun _ h => h)
      (hutC.comp continuous_swap.continuousOn fun _ h => h)
      (fun p hp => by
        have hd : HasFDerivAt u (fderiv ℝ u (Prod.swap p)) (Prod.swap p) :=
          ((hu.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
        exact hd.comp_hasDerivAt p.2 ((hasDerivAt_id p.2).prodMk (hasDerivAt_const p.2 p.1)))
      hψSwapCD hψSwapComp hψSwapSub
    simp_rw [Function.comp_apply, hFDψSwap] at hIBPy
    rwa [hSwapInt (fun q => fderiv ℝ u q (1, 0) * ψ q), hSwapInt (fun q => u q * fderiv ℝ ψ q (1, 0))] at hIBPy
  · exact ibp_open_y_of_hasDerivAt hU hu.continuousOn huyC
      (fun p hp => by
        have hd : HasFDerivAt u (fderiv ℝ u p) p :=
          ((hu.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
        exact hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)))
      hψ hComp hSub

/-- Uniform bound on `|deriv Real.smoothTransition s|` over all `s : ℝ`. -/
lemma exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M := by
  have hC : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image_of_continuousOn hC.continuousOn.norm |>.bddAbove
  refine ⟨max M₀ 0 + 1, by linarith only [le_max_right M₀ 0], fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · have h1 : |deriv Real.smoothTransition s| ≤ M₀ := hM₀ ⟨s, hs, rfl⟩
    linarith only [h1, le_max_left M₀ 0]
  · have hZero : deriv Real.smoothTransition s = 0 := by
      rcases lt_or_ge s 0 with hNeg | hGe0
      · have hEv : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hNeg) fun u hu => Real.smoothTransition.zero_of_nonpos hu.le
        rw [hEv.deriv_eq]; simp
      · have hGt1 : 1 < s := lt_of_not_ge fun hLe1 => hs ⟨hGe0, hLe1⟩
        have hEv : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hGt1) fun u hu => Real.smoothTransition.one_of_one_le hu.le
        rw [hEv.deriv_eq]; simp
    rw [hZero, abs_zero]; linarith only [le_max_right M₀ 0]

private def halfPlaneCutoff (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (((n + 1 : ℕ) : ℝ) * p.1 - 1)

private lemma halfPlaneCutoff_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (halfPlaneCutoff n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)

private lemma halfPlaneCutoff_zero (n : ℕ) {p : ℝ × ℝ} (hp : p.1 ≤ 1 / ((n + 1 : ℕ) : ℝ)) :
    halfPlaneCutoff n p = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hP : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 := (le_div_iff₀ hP).mp hp
  linarith only [h1]

private lemma halfPlaneCutoff_one (n : ℕ) {p : ℝ × ℝ} (hp : 2 / ((n + 1 : ℕ) : ℝ) ≤ p.1) :
    halfPlaneCutoff n p = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hP : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 := (div_le_iff₀ hP).mp hp
  linarith only [h1]

private lemma halfPlaneCutoff_bounds (n : ℕ) (p : ℝ × ℝ) :
    0 ≤ halfPlaneCutoff n p ∧ halfPlaneCutoff n p ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma halfPlaneCutoff_fderiv (n : ℕ) (p : ℝ × ℝ) :
    fderiv ℝ (halfPlaneCutoff n) p (1, 0) =
      ((n + 1 : ℕ) : ℝ) * deriv Real.smoothTransition (((n + 1 : ℕ) : ℝ) * p.1 - 1) ∧
    fderiv ℝ (halfPlaneCutoff n) p (0, 1) = 0 := by
  have h1 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    (((n + 1 : ℕ) : ℝ) * p.1 - 1)).hasDerivAt
  have hLin : HasFDerivAt (fun q : ℝ × ℝ => ((n + 1 : ℕ) : ℝ) * q.1 - 1)
      (((n + 1 : ℕ) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (((n + 1 : ℕ) : ℝ))).sub (hasFDerivAt_const (1 : ℝ) p)
    simp only [sub_zero] at h
    exact h
  have hC := (h1.comp_hasFDerivAt p hLin).fderiv
  change fderiv ℝ (Real.smoothTransition ∘ fun q : ℝ × ℝ => ((n + 1 : ℕ) : ℝ) * q.1 - 1) p (1, 0) = _ ∧
    fderiv ℝ (Real.smoothTransition ∘ fun q : ℝ × ℝ => ((n + 1 : ℕ) : ℝ) * q.1 - 1) p (0, 1) = _
  rw [hC]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one, mul_zero]
  exact ⟨mul_comm _ _, trivial⟩

private lemma halfPlaneCutoff_deriv_zero (n : ℕ) {p : ℝ × ℝ}
    (hp : p.1 < 1 / ((n + 1 : ℕ) : ℝ) ∨ 2 / ((n + 1 : ℕ) : ℝ) < p.1) :
    fderiv ℝ (halfPlaneCutoff n) p (1, 0) = 0 := by
  rw [(halfPlaneCutoff_fderiv n p).1]
  have hP : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rcases hp with hLo | hHi
  · have hu : ((n + 1 : ℕ) : ℝ) * p.1 - 1 < 0 := by
      have := (lt_div_iff₀ hP).mp hLo; linarith only [this]
    have hEv : Real.smoothTransition =ᶠ[𝓝 (((n + 1 : ℕ) : ℝ) * p.1 - 1)] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
    rw [hEv.deriv_eq]; simp
  · have hu : 1 < ((n + 1 : ℕ) : ℝ) * p.1 - 1 := by
      have := (div_lt_iff₀ hP).mp hHi; linarith only [this]
    have hEv : Real.smoothTransition =ᶠ[𝓝 (((n + 1 : ℕ) : ℝ) * p.1 - 1)] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu) fun s hs => Real.smoothTransition.one_of_one_le hs.le
    rw [hEv.deriv_eq]; simp

private lemma halfPlaneCutoff_tendsto (p : ℝ × ℝ) (hp : 0 < p.1) :
    Tendsto (fun n => halfPlaneCutoff n p) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / p.1)
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => halfPlaneCutoff_one n ?_
  have hP : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hP]
  have hLt : 2 / p.1 < ((n + 1 : ℕ) : ℝ) := hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
  have := (div_lt_iff₀ hp).mp hLt
  linarith only [this]

private lemma halfPlaneCutoff_prod_support {Ω : Set (ℝ × ℝ)} (n : ℕ) {φ : ℝ × ℝ → ℝ}
    (hComp : HasCompactSupport φ) (hSub : tsupport φ ⊆ Ω) :
    HasCompactSupport (fun p => halfPlaneCutoff n p * φ p) ∧
    tsupport (fun p => halfPlaneCutoff n p * φ p) ⊆ {p ∈ Ω | 0 < p.1} := by
  have hSubφ : tsupport (fun p => halfPlaneCutoff n p * φ p) ⊆
      tsupport φ ∩ {p : ℝ × ℝ | 1 / ((n + 1 : ℕ) : ℝ) ≤ p.1} := by
    refine closure_minimal (fun p hp => ?_)
      ((isClosed_tsupport φ).inter (isClosed_le continuous_const continuous_fst))
    refine ⟨subset_tsupport φ fun h0 => hp (by dsimp only; rw [h0, mul_zero]), ?_⟩
    by_contra hNot
    exact hp (by dsimp only; rw [halfPlaneCutoff_zero n (lt_of_not_ge hNot).le, zero_mul])
  refine ⟨hComp.isCompact.of_isClosed_subset (isClosed_tsupport _) (hSubφ.trans Set.inter_subset_left),
    fun p hp => ⟨hSub (hSubφ hp).1, lt_of_lt_of_le (by positivity) (hSubφ hp).2⟩⟩

private def testEven (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (ψ p + ψ (-p.1, p.2)) / 2
private def testOdd (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (ψ p - ψ (-p.1, p.2)) / 2

private lemma split_test_even_odd {Ω : Set (ℝ × ℝ)} (hSymm : ∀ p ∈ Ω, (-p.1, p.2) ∈ Ω)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (testEven ψ) ∧ HasCompactSupport (testEven ψ) ∧ tsupport (testEven ψ) ⊆ Ω ∧
    ContDiff ℝ (⊤ : ℕ∞) (testOdd ψ) ∧ HasCompactSupport (testOdd ψ) ∧ tsupport (testOdd ψ) ⊆ Ω ∧
    (∀ p, testEven ψ (-p.1, p.2) = testEven ψ p) ∧ (∀ p, testOdd ψ (-p.1, p.2) = -testOdd ψ p) ∧
    (∀ p, fderiv ℝ (testEven ψ) (-p.1, p.2) (1, 0) = -fderiv ℝ (testEven ψ) p (1, 0)) ∧
    (∀ p, fderiv ℝ (testEven ψ) (-p.1, p.2) (0, 1) = fderiv ℝ (testEven ψ) p (0, 1)) ∧
    (∀ p, fderiv ℝ (testOdd ψ) (-p.1, p.2) (1, 0) = fderiv ℝ (testOdd ψ) p (1, 0)) ∧
    (∀ p, fderiv ℝ (testOdd ψ) (-p.1, p.2) (0, 1) = -fderiv ℝ (testOdd ψ) p (0, 1)) := by
  have hReflCD : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ψ (-p.1, p.2)) :=
    hψ.comp ((contDiff_fst.neg).prodMk contDiff_snd)
  have hK' : IsCompact (tsupport ψ ∪ (fun p : ℝ × ℝ => (-p.1, p.2)) '' tsupport ψ) :=
    hComp.isCompact.union (hComp.isCompact.image ((continuous_neg.comp continuous_fst).prodMk continuous_snd))
  have hK'Sub : tsupport ψ ∪ (fun p : ℝ × ℝ => (-p.1, p.2)) '' tsupport ψ ⊆ Ω :=
    Set.union_subset hSub (by rintro _ ⟨p, hp, rfl⟩; exact hSymm p (hSub hp))
  have hSuppSub (s : ℝ) : tsupport (fun p => (ψ p + s * ψ (-p.1, p.2)) / 2) ⊆
      tsupport ψ ∪ (fun p : ℝ × ℝ => (-p.1, p.2)) '' tsupport ψ := by
    refine closure_minimal (fun p hp => ?_) hK'.isClosed
    by_contra hNot
    simp only [Set.mem_union, not_or] at hNot
    have h1 : ψ p = 0 := image_eq_zero_of_notMem_tsupport hNot.1
    have h2 : ψ (-p.1, p.2) = 0 := image_eq_zero_of_notMem_tsupport fun hM =>
      hNot.2 ⟨(-p.1, p.2), hM, by simp⟩
    exact hp (by dsimp only; rw [h1, h2]; ring)
  have hSuppE : tsupport (testEven ψ) ⊆ tsupport ψ ∪ (fun p : ℝ × ℝ => (-p.1, p.2)) '' tsupport ψ := by
    convert hSuppSub 1 using 2; funext p; dsimp only [testEven]; ring
  have hSuppO : tsupport (testOdd ψ) ⊆ tsupport ψ ∪ (fun p : ℝ × ℝ => (-p.1, p.2)) '' tsupport ψ := by
    convert hSuppSub (-1) using 2; funext p; dsimp only [testOdd]; ring
  have hReflFD {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (c : ℝ) (hSym : ∀ p, φ (-p.1, p.2) = c * φ p) (p : ℝ × ℝ) :
      fderiv ℝ φ (-p.1, p.2) (1, 0) = -c * fderiv ℝ φ p (1, 0) ∧
      fderiv ℝ φ (-p.1, p.2) (0, 1) = c * fderiv ℝ φ p (0, 1) := by
    have h1 := (hφ.differentiable (by simp) (-p.1, p.2)).hasFDerivAt
    have hReflD : HasFDerivAt (fun q : ℝ × ℝ => (-q.1, q.2))
        ((-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).neg.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    have hL := (h1.comp p hReflD).fderiv
    have hR := ((hφ.differentiable (by simp) p).hasFDerivAt.const_mul c).fderiv
    have hEqFun : (φ ∘ fun q : ℝ × ℝ => (-q.1, q.2)) = fun q => c * φ q := funext hSym
    rw [hEqFun] at hL
    have hEqFD := hL.symm.trans hR
    constructor
    · have hA := congr_arg (fun T => T (1, 0)) hEqFD
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.smul_apply, smul_eq_mul] at hA
      have hNeg1 : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [hNeg1, map_neg] at hA; linarith only [hA]
    · have hA := congr_arg (fun T => T (0, 1)) hEqFD
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.smul_apply, smul_eq_mul, neg_zero] at hA
      exact hA
  have hE_CD : ContDiff ℝ (⊤ : ℕ∞) (testEven ψ) := (hψ.add hReflCD).div_const 2
  have hO_CD : ContDiff ℝ (⊤ : ℕ∞) (testOdd ψ) := (hψ.sub hReflCD).div_const 2
  have hE_sym : ∀ p, testEven ψ (-p.1, p.2) = testEven ψ p := fun p => by dsimp only [testEven]; rw [neg_neg, add_comm]
  have hO_sym : ∀ p, testOdd ψ (-p.1, p.2) = -testOdd ψ p := fun p => by dsimp only [testOdd]; rw [neg_neg]; ring
  exact ⟨hE_CD, hK'.of_isClosed_subset (isClosed_tsupport _) hSuppE, hSuppE.trans hK'Sub,
    hO_CD, hK'.of_isClosed_subset (isClosed_tsupport _) hSuppO, hSuppO.trans hK'Sub,
    hE_sym, hO_sym,
    fun p => by simpa using (hReflFD hE_CD 1 (by simpa using hE_sym) p).1,
    fun p => by simpa using (hReflFD hE_CD 1 (by simpa using hE_sym) p).2,
    fun p => by simpa using (hReflFD hO_CD (-1) (by simpa using hO_sym) p).1,
    fun p => by simpa using (hReflFD hO_CD (-1) (by simpa using hO_sym) p).2⟩

private lemma memLp_refl_of_pos {Ω : Set (ℝ × ℝ)} (hSymm : ∀ p ∈ Ω, (-p.1, p.2) ∈ Ω)
    (g : ℝ × ℝ → ℝ) (s : ℝ)
    (hgMem : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp g 2 (volume.restrict (K ∩ {p : ℝ × ℝ | 0 < p.1})))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKSub : K ⊆ Ω) :
    MemLp (fun p => if 0 ≤ p.1 then g p else s * g (-p.1, p.2)) 2 (volume.restrict K) := by
  let P : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1}
  let N : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 0}
  have hPMeas : MeasurableSet P := (isOpen_fst_pos).measurableSet
  have hNMeas : MeasurableSet N := (isOpen_fst_neg).measurableSet
  let K' : Set (ℝ × ℝ) := K ∪ (fun p : ℝ × ℝ => (-p.1, p.2)) '' K
  have hK'Comp : IsCompact K' := hK.union (hK.image ((continuous_neg.comp continuous_fst).prodMk continuous_snd))
  have hK'Sub : K' ⊆ Ω := Set.union_subset hKSub (by rintro _ ⟨p, hp, rfl⟩; exact hSymm p (hKSub hp))
  have hPosLp : MemLp g 2 (volume.restrict (K' ∩ P)) := hgMem K' hK'Comp hK'Sub
  have hAE_K : (K : Set (ℝ × ℝ)) =ᵐ[volume] (((K ∩ P) ∪ (K ∩ N) : Set (ℝ × ℝ))) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun p hp => ?_) volume_verticalLine_zero,
      measure_mono_null (fun p hp => by rcases hp.1 with h | h <;> exact (hp.2 h.1).elim) measure_empty⟩
    by_contra h0
    rcases lt_or_gt_of_ne h0 with hN | hP
    · exact hp.2 (Or.inr ⟨hp.1, hN⟩)
    · exact hp.2 (Or.inl ⟨hp.1, hP⟩)
  rw [Measure.restrict_congr_set hAE_K]
  have hPos : MemLp (fun p => if 0 ≤ p.1 then g p else s * g (-p.1, p.2)) 2 (volume.restrict (K ∩ P)) := by
    refine (hPosLp.mono_measure (Measure.restrict_mono (Set.inter_subset_inter_left P Set.subset_union_left) le_rfl)).ae_eq ?_
    filter_upwards [ae_restrict_mem (hK.measurableSet.inter hPMeas)] with p hp
    rw [if_pos hp.2.le]
  have hNeg : MemLp (fun p => if 0 ≤ p.1 then g p else s * g (-p.1, p.2)) 2 (volume.restrict (K ∩ N)) := by
    have hNegLp : MemLp (fun p : ℝ × ℝ => g (-p.1, p.2)) 2 (volume.restrict (K ∩ N)) := by
      have hMP := measurePreserving_neg_fst
      have hSub : (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' (K' ∩ P) ⊇ K ∩ N := fun p ⟨hpK, hpN⟩ =>
        ⟨Or.inr ⟨p, hpK, rfl⟩, by have hlt : p.1 < 0 := hpN; simp only [P, Set.mem_setOf_eq]; linarith only [hlt]⟩
      have hMP_res : MeasurePreserving (fun p : ℝ × ℝ => (-p.1, p.2))
          (volume.restrict ((fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' (K' ∩ P))) (volume.restrict (K' ∩ P)) :=
        hMP.restrict_preimage (hK'Comp.measurableSet.inter hPMeas)
      exact (hPosLp.comp_measurePreserving hMP_res).mono_measure (Measure.restrict_mono hSub le_rfl)
    refine (hNegLp.const_mul s).ae_eq ?_
    filter_upwards [ae_restrict_mem (hK.measurableSet.inter hNMeas)] with p hp
    rw [if_neg (not_le.mpr hp.2)]
  have hAESM : AEStronglyMeasurable (fun p => if 0 ≤ p.1 then g p else s * g (-p.1, p.2))
      (volume.restrict (K ∩ P ∪ K ∩ N)) :=
    (aestronglyMeasurable_add_measure_iff.mpr ⟨hPos.aestronglyMeasurable, hNeg.aestronglyMeasurable⟩).mono_measure
      (Measure.restrict_union_le (K ∩ P) (K ∩ N))
  exact (memLp_two_iff_integrable_sq hAESM).mpr (integrableOn_union.mpr ⟨hPos.integrable_sq, hNeg.integrable_sq⟩)

private lemma integrable_mul_of_memLp_compact {Ω : Set (ℝ × ℝ)} {F φ : ℝ × ℝ → ℝ}
    (hF : ∀ K, IsCompact K → K ⊆ Ω → MemLp F 2 (volume.restrict K))
    (hφC : Continuous φ) (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ Ω) :
    Integrable (fun p => F p * φ p) volume := by
  haveI : IsFiniteMeasure (volume.restrict (tsupport φ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hφComp.isCompact.measure_lt_top⟩
  obtain ⟨Mφ, hMφ⟩ := (hφComp.isCompact.image_of_continuousOn hφC.continuousOn.norm).bddAbove
  have hφLp : MemLp φ 2 (volume.restrict (tsupport φ)) :=
    MemLp.of_bound hφC.aestronglyMeasurable (max Mφ 0) (by
      filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet] with p hp
      exact (hMφ ⟨p, hp, rfl⟩).trans (le_max_left _ _))
  have hOn : IntegrableOn (fun p => F p * φ p) (tsupport φ) :=
    (hF (tsupport φ) hφComp.isCompact hφSub).integrable_mul hφLp
  refine ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ tsupport φ
  · rw [Set.indicator_of_mem hp]
  · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]

private lemma aestronglyMeasurable_refl_of_pos {Ω : Set (ℝ × ℝ)} (hSymm : ∀ p ∈ Ω, (-p.1, p.2) ∈ Ω)
    {g : ℝ × ℝ → ℝ} (hgCont : ContinuousOn g {p ∈ Ω | 0 < p.1})
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKSub : K ⊆ Ω) (s : ℝ) :
    AEStronglyMeasurable (fun p => if 0 ≤ p.1 then g p else s * g (-p.1, p.2)) (volume.restrict K) := by
  let P : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1}
  let N : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 0}
  have hPMeas : MeasurableSet P := (isOpen_fst_pos).measurableSet
  have hNMeas : MeasurableSet N := (isOpen_fst_neg).measurableSet
  have hAE_K : (K : Set (ℝ × ℝ)) =ᵐ[volume] (((K ∩ P) ∪ (K ∩ N) : Set (ℝ × ℝ))) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun p hp => ?_) volume_verticalLine_zero,
      measure_mono_null (fun p hp => by rcases hp.1 with h | h <;> exact (hp.2 h.1).elim) measure_empty⟩
    by_contra h0
    rcases lt_or_gt_of_ne h0 with hN | hP
    · exact hp.2 (Or.inr ⟨hp.1, hN⟩)
    · exact hp.2 (Or.inl ⟨hp.1, hP⟩)
  rw [Measure.restrict_congr_set hAE_K]
  have h1 : AEStronglyMeasurable (fun p => if 0 ≤ p.1 then g p else s * g (-p.1, p.2)) (volume.restrict (K ∩ P)) := by
    refine ((hgCont.mono fun p (hp : p ∈ K ∩ P) => ⟨hKSub hp.1, hp.2⟩).aestronglyMeasurable
      (hK.measurableSet.inter hPMeas)).congr ?_
    filter_upwards [ae_restrict_mem (hK.measurableSet.inter hPMeas)] with p hp
    rw [if_pos hp.2.le]
  have h2 : AEStronglyMeasurable (fun p => if 0 ≤ p.1 then g p else s * g (-p.1, p.2)) (volume.restrict (K ∩ N)) := by
    have hC : ContinuousOn (fun p : ℝ × ℝ => s * g (-p.1, p.2)) (K ∩ N) :=
      continuousOn_const.mul (hgCont.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨hSymm p (hKSub hp.1), by have hlt : p.1 < 0 := hp.2; dsimp only [Function.comp_apply]; linarith only [hlt]⟩)
    refine (hC.aestronglyMeasurable (hK.measurableSet.inter hNMeas)).congr ?_
    filter_upwards [ae_restrict_mem (hK.measurableSet.inter hNMeas)] with p hp
    rw [if_neg (not_le.mpr hp.2)]
  exact (aestronglyMeasurable_add_measure_iff.mpr ⟨h1, h2⟩).mono_measure (Measure.restrict_union_le (K ∩ P) (K ∩ N))

private lemma test_dir_props {Ω : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ Ω) (v : ℝ × ℝ) :
    Continuous (fun p => fderiv ℝ φ p v) ∧ HasCompactSupport (fun p => fderiv ℝ φ p v) ∧
    tsupport (fun p => fderiv ℝ φ p v) ⊆ Ω :=
  ⟨(hφ.continuous_fderiv (by simp)).clm_apply continuous_const,
   (hφComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ v).map_zero,
   ((closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; dsimp only; rw [h0]; simp)
     (isClosed_tsupport _)).trans (tsupport_fderiv_subset ℝ)).trans hφSub⟩

set_option maxHeartbeats 800000 in
/-- **Half-Plane Odd-Reflection Weak PDE Lifting (`weakDivElliptic_oddRefl_of_halfPlane`)**:
if `w` is continuous on `{p ∈ Ω | 0 ≤ p.1}` with `w (0, y) = 0`, `C¹` on `Ω_+ := {p ∈ Ω | 0 < p.1}`
with locally `L²` gradient up to `{t = 0}`, and satisfies the weak divergence-form PDE
`div(diag(1, a) ∇w) = ∂_y f₂` on `Ω_+` with bounded continuous `a, f₂`, then `oddRefl w` satisfies
the full two-sided weak PDE `IsWeakDivEllipticRHS Ω (evenRefl a) 0 (oddRefl f₂)` across `{t = 0}`! -/
theorem weakDivElliptic_oddRefl_of_halfPlane {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hSymm : ∀ p ∈ Ω, (-p.1, p.2) ∈ Ω)
    {a f₂ w : ℝ × ℝ → ℝ} {Lam M_f : ℝ} (hLam : 0 ≤ Lam) (hMf : 0 ≤ M_f)
    (haCont : ContinuousOn a {p ∈ Ω | 0 < p.1})
    (hf₂Cont : ContinuousOn f₂ {p ∈ Ω | 0 < p.1})
    (haBd : ∀ p ∈ Ω, 0 < p.1 → |a p| ≤ Lam)
    (hf₂Bd : ∀ p ∈ Ω, 0 < p.1 → |f₂ p| ≤ M_f)
    (hwCont : ContinuousOn w {p ∈ Ω | 0 ≤ p.1})
    (hw0 : ∀ y : ℝ, (0, y) ∈ Ω → w (0, y) = 0)
    (hwCD1 : ContDiffOn ℝ 1 w {p ∈ Ω | 0 < p.1})
    (hwtMemLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω →
      MemLp (fun p => fderiv ℝ w p (1, 0)) 2 (volume.restrict (K ∩ {p : ℝ × ℝ | 0 < p.1})))
    (hwyMemLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω →
      MemLp (fun p => fderiv ℝ w p (0, 1)) 2 (volume.restrict (K ∩ {p : ℝ × ℝ | 0 < p.1})))
    (hPDEPos : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ {p ∈ Ω | 0 < p.1} →
      (∫ p : ℝ × ℝ, (fderiv ℝ w p (1, 0) * fderiv ℝ ψ p (1, 0) +
        a p * fderiv ℝ w p (0, 1) * fderiv ℝ ψ p (0, 1))) =
      ∫ p : ℝ × ℝ, f₂ p * fderiv ℝ ψ p (0, 1)) :
    IsWeakDivEllipticRHS Ω (evenRefl a) (fun _ => 0) (oddRefl f₂) (oddRefl w)
      (evenRefl (fun p => fderiv ℝ w p (1, 0))) (oddRefl (fun p => fderiv ℝ w p (0, 1))) := by
  let Ωpos : Set (ℝ × ℝ) := {p ∈ Ω | 0 < p.1}
  let P : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1}
  have hΩposOpen : IsOpen Ωpos := hΩ.inter (isOpen_fst_pos)
  have hPMeas : MeasurableSet P := (isOpen_fst_pos).measurableSet
  let W := oddRefl w
  let G_t := evenRefl (fun p => fderiv ℝ w p (1, 0))
  let G_y := oddRefl (fun p => fderiv ℝ w p (0, 1))
  have hWCont : ContinuousOn W Ω := oddRefl_continuousOn hSymm hwCont hw0
  obtain ⟨M_st, hMstPos, hMstBd⟩ := exists_bound_deriv_smoothTransition
  have hχDerivBd (n : ℕ) (p : ℝ × ℝ) : |fderiv ℝ (halfPlaneCutoff n) p (1, 0)| ≤ ((n + 1 : ℕ) : ℝ) * M_st := by
    rw [(halfPlaneCutoff_fderiv n p).1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
    exact mul_le_mul_of_nonneg_left (hMstBd _) (by positivity)
  have hWLp : ∀ K, IsCompact K → K ⊆ Ω → MemLp W 2 (volume.restrict K) := fun K hK hKSub => by
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hWCont.mono hKSub).norm).bddAbove
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine MemLp.of_bound ((hWCont.mono hKSub).aestronglyMeasurable hK.measurableSet) (max M 0) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact (hM ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  have hGtLp : ∀ K, IsCompact K → K ⊆ Ω → MemLp G_t 2 (volume.restrict K) := fun K hK hKSub => by
    have h := memLp_refl_of_pos hSymm (fun p => fderiv ℝ w p (1, 0)) 1 hwtMemLp K hK hKSub
    exact h.ae_eq (Eventually.of_forall fun p => by dsimp only [G_t, evenRefl]; split_ifs <;> ring)
  have hGyLp : ∀ K, IsCompact K → K ⊆ Ω → MemLp G_y 2 (volume.restrict K) := fun K hK hKSub => by
    have h := memLp_refl_of_pos hSymm (fun p => fderiv ℝ w p (0, 1)) (-1) hwyMemLp K hK hKSub
    exact h.ae_eq (Eventually.of_forall fun p => by dsimp only [G_y, oddRefl]; split_ifs <;> ring)
  refine {
    w_memLp := hWLp
    gt_memLp := hGtLp
    gy_memLp := hGyLp
    weak_dt := fun ψ hψ hComp hSub => by
      obtain ⟨hE_CD, hE_Comp, hE_Sub, hO_CD, hO_Comp, hO_Sub, hE_sym, hO_sym,
        hEt_sym, _, hOt_sym, _⟩ := split_test_even_odd hSymm hψ hComp hSub
      have hψEq : ψ = fun p => testEven ψ p + testOdd ψ p := funext fun p => by dsimp only [testEven, testOdd]; ring
      have hψtEq (p : ℝ × ℝ) : fderiv ℝ ψ p (1, 0) = fderiv ℝ (testEven ψ) p (1, 0) + fderiv ℝ (testOdd ψ) p (1, 0) := by
        have h := ((hE_CD.differentiable (by simp) p).hasFDerivAt.add (hO_CD.differentiable (by simp) p).hasFDerivAt).fderiv
        conv_lhs => rw [hψEq]
        change fderiv ℝ (testEven ψ + testOdd ψ) p (1, 0) = _; rw [h]; simp
      obtain ⟨hψetC, hψetComp, hψetSub⟩ := test_dir_props hE_CD hE_Comp hE_Sub (1, 0)
      obtain ⟨hψotC, hψotComp, hψotSub⟩ := test_dir_props hO_CD hO_Comp hO_Sub (1, 0)
      have hOdd1 : (∫ p : ℝ × ℝ, G_t p * testOdd ψ p) = 0 :=
        integral_eq_zero_of_odd_fst fun p _ => by dsimp only [G_t]; rw [evenRefl_neg_fst, hO_sym]; ring
      have hOdd2 : (∫ p : ℝ × ℝ, W p * fderiv ℝ (testOdd ψ) p (1, 0)) = 0 :=
        integral_eq_zero_of_odd_fst fun p hp0 => by dsimp only [W]; rw [oddRefl_neg_fst _ hp0, hOt_sym]; ring
      have hEven1 := integral_eq_two_mul_pos_of_even_fst (integrable_mul_of_memLp_compact hGtLp hE_CD.continuous hE_Comp hE_Sub)
        fun p _ => by dsimp only [G_t]; rw [evenRefl_neg_fst, hE_sym]
      have hEven2 := integral_eq_two_mul_pos_of_even_fst (integrable_mul_of_memLp_compact hWLp hψetC hψetComp hψetSub)
        fun p hp0 => by dsimp only [W]; rw [oddRefl_neg_fst _ hp0, hEt_sym]; ring
      have hPosIBP : (∫ p in P, G_t p * testEven ψ p) = -(∫ p in P, W p * fderiv ℝ (testEven ψ) p (1, 0)) := by
        have hStep (n : ℕ) :
            (∫ p in P, halfPlaneCutoff n p * (G_t p * testEven ψ p)) =
            -(∫ p in P, halfPlaneCutoff n p * (W p * fderiv ℝ (testEven ψ) p (1, 0))) -
            (∫ p in P, w p * fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p) := by
          obtain ⟨hC_n, hS_n⟩ := halfPlaneCutoff_prod_support n hE_Comp hE_Sub
          have hIBP := (ibp_open_dir hΩposOpen hwCD1 ((halfPlaneCutoff_contDiff n).mul hE_CD) hC_n hS_n).1
          have hFDn (p : ℝ × ℝ) :
              fderiv ℝ (fun q => halfPlaneCutoff n q * testEven ψ q) p (1, 0) =
              fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p + halfPlaneCutoff n p * fderiv ℝ (testEven ψ) p (1, 0) := by
            have h1 := ((halfPlaneCutoff_contDiff n).differentiable (by simp) p).hasFDerivAt
            have h2 := (hE_CD.differentiable (by simp) p).hasFDerivAt
            change fderiv ℝ (halfPlaneCutoff n * testEven ψ) p (1, 0) = _
            rw [(h1.mul h2).fderiv]
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
          have hOutZero {F : ℝ × ℝ → ℝ} (hF : ∀ p ∉ P, F p = 0) : (∫ p, F p) = ∫ p in P, F p :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero hF).symm
          have hL : (∫ p, fderiv ℝ w p (1, 0) * (halfPlaneCutoff n p * testEven ψ p)) =
              ∫ p in P, halfPlaneCutoff n p * (G_t p * testEven ψ p) := by
            rw [hOutZero fun p hp => by
              have h0 : halfPlaneCutoff n p * testEven ψ p = 0 :=
                image_eq_zero_of_notMem_tsupport (f := fun q => halfPlaneCutoff n q * testEven ψ q) fun hT => hp (hS_n hT).2
              rw [h0, mul_zero]]
            refine setIntegral_congr_fun hPMeas fun p hp => ?_
            dsimp only [G_t]; rw [evenRefl_of_nonneg _ hp.le]; ring
          have hI_a : IntegrableOn (fun p => halfPlaneCutoff n p * (W p * fderiv ℝ (testEven ψ) p (1, 0))) P := by
            have hI := (integrable_mul_of_memLp_compact hWLp hψetC hψetComp hψetSub).integrableOn (s := P)
            refine hI.norm.mono' ((halfPlaneCutoff_contDiff n).continuous.aestronglyMeasurable.mul hI.aestronglyMeasurable) ?_
            filter_upwards with p
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfPlaneCutoff_bounds n p).1]
            exact (mul_le_mul_of_nonneg_right (halfPlaneCutoff_bounds n p).2 (abs_nonneg _)).trans_eq (one_mul _)
          have hI_b : IntegrableOn (fun p => w p * fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p) P := by
            have hCompB : HasCompactSupport (fun p => fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p) :=
              hE_Comp.mul_left
            have hSubB : tsupport (fun p => fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p) ⊆ Ωpos := by
              have h1 : tsupport (fun p => fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p) ⊆
                  tsupport (testEven ψ) ∩ {p : ℝ × ℝ | 1 / ((n + 1 : ℕ) : ℝ) ≤ p.1} := by
                refine closure_minimal (fun p hp => ?_)
                  ((isClosed_tsupport (testEven ψ)).inter (isClosed_le continuous_const continuous_fst))
                refine ⟨subset_tsupport (testEven ψ) fun h0 => hp (by dsimp only; rw [h0, mul_zero]), ?_⟩
                by_contra hNot
                exact hp (by dsimp only; rw [halfPlaneCutoff_deriv_zero n (Or.inl (lt_of_not_ge hNot)), zero_mul])
              exact fun p hp => ⟨hE_Sub (h1 hp).1, lt_of_lt_of_le (by positivity) (h1 hp).2⟩
            have hContB : Continuous (fun p => fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p) :=
              (((halfPlaneCutoff_contDiff n).continuous_fderiv (by simp)).clm_apply continuous_const).mul hE_CD.continuous
            have hOn : IntegrableOn (fun p => w p * (fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p))
                (tsupport (fun p => fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p)) volume :=
              ((hwCont.mono fun p hp => ⟨(hSubB hp).1, (hSubB hp).2.le⟩).mul hContB.continuousOn).integrableOn_compact
                hCompB.isCompact
            have hGlob : Integrable (fun p => w p * (fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p)) volume := by
              refine ((integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
              by_cases hp : p ∈ tsupport (fun q => fderiv ℝ (halfPlaneCutoff n) q (1, 0) * testEven ψ q)
              · rw [Set.indicator_of_mem hp]
              · rw [Set.indicator_of_notMem hp]; dsimp only
                have h0 : fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p = 0 :=
                  image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ (halfPlaneCutoff n) q (1, 0) * testEven ψ q) hp
                rw [h0, mul_zero]
            simpa [mul_assoc] using hGlob.integrableOn (s := P)
          have hR : (∫ p, w p * fderiv ℝ (fun q => halfPlaneCutoff n q * testEven ψ q) p (1, 0)) =
              (∫ p in P, halfPlaneCutoff n p * (W p * fderiv ℝ (testEven ψ) p (1, 0))) +
              (∫ p in P, w p * fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p) := by
            rw [hOutZero fun p hp => by
              have h0 : fderiv ℝ (fun q => halfPlaneCutoff n q * testEven ψ q) p = 0 :=
                image_eq_zero_of_notMem_tsupport fun hT => hp (hS_n (tsupport_fderiv_subset ℝ hT)).2
              rw [h0]; simp, ← integral_add hI_a hI_b]
            refine setIntegral_congr_fun hPMeas fun p hp => ?_
            rw [hFDn p]; dsimp only [W]; rw [oddRefl_of_nonneg _ hp.le]; ring
          rw [hL, hR] at hIBP
          linarith only [hIBP]
        have hLimL : Tendsto (fun n => ∫ p in P, halfPlaneCutoff n p * (G_t p * testEven ψ p)) atTop
            (𝓝 (∫ p in P, G_t p * testEven ψ p)) := by
          have hInt := (integrable_mul_of_memLp_compact hGtLp hE_CD.continuous hE_Comp hE_Sub).integrableOn (s := P)
          refine tendsto_integral_of_dominated_convergence (fun p => |G_t p * testEven ψ p|)
            (fun n => (halfPlaneCutoff_contDiff n).continuous.aestronglyMeasurable.mul hInt.aestronglyMeasurable)
            hInt.abs (fun n => Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfPlaneCutoff_bounds n p).1]
              exact (mul_le_mul_of_nonneg_right (halfPlaneCutoff_bounds n p).2 (abs_nonneg _)).trans_eq (one_mul _)) ?_
          filter_upwards [ae_restrict_mem hPMeas] with p hp
          simpa using (halfPlaneCutoff_tendsto p hp).mul_const (G_t p * testEven ψ p)
        have hLimR1 : Tendsto (fun n => -(∫ p in P, halfPlaneCutoff n p * (W p * fderiv ℝ (testEven ψ) p (1, 0)))) atTop
            (𝓝 (-(∫ p in P, W p * fderiv ℝ (testEven ψ) p (1, 0)))) := by
          refine Tendsto.neg ?_
          have hInt := (integrable_mul_of_memLp_compact hWLp hψetC hψetComp hψetSub).integrableOn (s := P)
          refine tendsto_integral_of_dominated_convergence (fun p => |W p * fderiv ℝ (testEven ψ) p (1, 0)|)
            (fun n => (halfPlaneCutoff_contDiff n).continuous.aestronglyMeasurable.mul hInt.aestronglyMeasurable)
            hInt.abs (fun n => Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfPlaneCutoff_bounds n p).1]
              exact (mul_le_mul_of_nonneg_right (halfPlaneCutoff_bounds n p).2 (abs_nonneg _)).trans_eq (one_mul _)) ?_
          filter_upwards [ae_restrict_mem hPMeas] with p hp
          simpa using (halfPlaneCutoff_tendsto p hp).mul_const (W p * fderiv ℝ (testEven ψ) p (1, 0))
        have hLimR2 : Tendsto (fun n => ∫ p in P, w p * fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨Mψe, hMψe⟩ := (hE_Comp.isCompact.image_of_continuousOn hE_CD.continuous.continuousOn.norm).bddAbove
          obtain ⟨L₀, hL₀⟩ := hE_Comp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
          let L : ℝ := max L₀ 0 + 1
          have hLPos : 0 < L := by dsimp only [L]; linarith only [le_max_right L₀ 0]
          let Bψe : ℝ := max Mψe 0
          let η_w : ℝ := ε / (2 * (2 * L * M_st * (Bψe + 1) + 1))
          have hηwPos : 0 < η_w := by dsimp only [η_w]; positivity
          have hSmall : ∃ δ > 0, ∀ p ∈ tsupport (testEven ψ), 0 ≤ p.1 → p.1 ≤ δ → |w p| ≤ η_w := by
            by_contra hNo
            push_neg at hNo
            choose p_k hpMem hpNN hpLe hpGt using fun k : ℕ => hNo (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
            obtain ⟨p_lim, hpLimMem, φ, hφMono, hφTend⟩ := hE_Comp.isCompact.tendsto_subseq hpMem
            have hFst0 : p_lim.1 = 0 := by
              have h1 : Tendsto (fun k => (p_k (φ k)).1) atTop (𝓝 p_lim.1) :=
                continuous_fst.continuousAt.tendsto.comp hφTend
              have hGe : 0 ≤ p_lim.1 := ge_of_tendsto' h1 fun k => hpNN (φ k)
              have hLe : p_lim.1 ≤ 0 := le_of_tendsto_of_tendsto' h1
                (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) |>.comp hφMono.tendsto_atTop)
                fun k => hpLe (φ k)
              linarith only [hGe, hLe]
            have hW0 : W p_lim = 0 := by
              have hEq : p_lim = (0, p_lim.2) := by ext <;> simp [hFst0]
              rw [hEq]; dsimp only [W]; rw [oddRefl_of_nonneg _ le_rfl]
              exact hw0 p_lim.2 (hEq ▸ hE_Sub hpLimMem)
            have hWTend : Tendsto (fun k => |W (p_k (φ k))|) atTop (𝓝 |W p_lim|) :=
              continuous_abs.continuousAt.tendsto.comp
                ((hWCont.continuousAt (hΩ.mem_nhds (hE_Sub hpLimMem))).tendsto.comp hφTend)
            rw [hW0, abs_zero] at hWTend
            have hGeη : η_w ≤ 0 := ge_of_tendsto' hWTend fun k => by
              dsimp only [W]; rw [oddRefl_of_nonneg _ (hpNN (φ k))]; exact (hpGt (φ k)).le
            linarith only [hηwPos, hGeη]
          obtain ⟨δ, hδPos, hδW⟩ := hSmall
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
          refine ⟨N, fun n hn => ?_⟩
          have h2nLe : 2 / ((n + 1 : ℕ) : ℝ) ≤ δ := by
            have hP : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            rw [div_le_iff₀ hP]
            have hLt : 2 / δ < ((n + 1 : ℕ) : ℝ) := hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
            linarith only [(div_lt_iff₀ hδPos).mp hLt]
          let S_n : Set (ℝ × ℝ) := Icc (1 / ((n + 1 : ℕ) : ℝ)) (2 / ((n + 1 : ℕ) : ℝ)) ×ˢ Icc (-L) L
          have hSnSubP : S_n ⊆ P := fun p hp => lt_of_lt_of_le (by positivity) hp.1.1
          have hZeroOut (p : ℝ × ℝ) (hp : p ∈ P) (hpOut : p ∉ S_n) :
              w p * fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p = 0 := by
            by_cases hpT : p ∈ tsupport (testEven ψ)
            · have hpY : p.2 ∈ Icc (-L) L := by
                have h1 : dist p 0 ≤ L₀ := hL₀ hpT
                rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero] at h1
                have hB : |p.2| ≤ L₀ := (le_max_right _ _).trans h1
                have hLt : L₀ < L := by dsimp only [L]; linarith only [le_max_left L₀ 0]
                exact ⟨by linarith only [(abs_le.mp hB).1, hLt], by linarith only [(abs_le.mp hB).2, hLt]⟩
              have hNotX : p.1 ∉ Icc (1 / ((n + 1 : ℕ) : ℝ)) (2 / ((n + 1 : ℕ) : ℝ)) := fun hx => hpOut ⟨hx, hpY⟩
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hNotX
              rw [halfPlaneCutoff_deriv_zero n hNotX, mul_zero, zero_mul]
            · rw [image_eq_zero_of_notMem_tsupport hpT, mul_zero]
          have hEqSn : (∫ p in P, w p * fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p) =
              ∫ p in S_n, w p * fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p := by
            rw [← MeasureTheory.integral_indicator hPMeas,
              ← MeasureTheory.integral_indicator (isClosed_Icc.prod isClosed_Icc).measurableSet]
            refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
            by_cases h1 : p ∈ S_n
            · rw [Set.indicator_of_mem (hSnSubP h1), Set.indicator_of_mem h1]
            · rw [Set.indicator_of_notMem h1]
              by_cases h2 : p ∈ P
              · rw [Set.indicator_of_mem h2, hZeroOut p h2 h1]
              · rw [Set.indicator_of_notMem h2]
          rw [Real.dist_eq, sub_zero, hEqSn, ← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans_lt ?_
          have hSnVol : volume.real S_n = (1 / ((n + 1 : ℕ) : ℝ)) * (2 * L) := by
            have hP : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
              ENNReal.toReal_mul, ENNReal.toReal_ofReal (by rw [show 2 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) by ring]; positivity),
              ENNReal.toReal_ofReal (by linarith only [hLPos])]
            ring
          have hIntSn : IntegrableOn (fun p => ‖w p * fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p‖) S_n volume := by
            have hCont : ContinuousOn (fun p => w p * fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p) S_n := fun p hp => by
              by_cases hpT : p ∈ tsupport (testEven ψ)
              · exact (((hwCont.continuousAt (Filter.mem_of_superset (hΩposOpen.mem_nhds ⟨hE_Sub hpT, hSnSubP hp⟩)
                    fun q hq => ⟨hq.1, hq.2.le⟩)).mul
                  ((((halfPlaneCutoff_contDiff n).continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt)).mul
                  hE_CD.continuous.continuousAt).continuousWithinAt
              · exact (continuousAt_const.congr (Filter.eventually_of_mem ((isClosed_tsupport (testEven ψ)).isOpen_compl.mem_nhds hpT)
                  fun q hq => by dsimp only; rw [image_eq_zero_of_notMem_tsupport hq, mul_zero])).continuousWithinAt
            exact hCont.norm.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
          have hMono := setIntegral_mono_on hIntSn
            (integrableOn_const (C := η_w * (((n + 1 : ℕ) : ℝ) * M_st) * Bψe)
              (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
            (isClosed_Icc.prod isClosed_Icc).measurableSet fun p hp => by
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              by_cases hpT : p ∈ tsupport (testEven ψ)
              · have h1 := hδW p hpT (hSnSubP hp).le (hp.1.2.trans h2nLe)
                have h2 := hχDerivBd n p
                have h3 : |testEven ψ p| ≤ Bψe := (hMψe ⟨p, hpT, rfl⟩).trans (le_max_left _ _)
                exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hηwPos.le) h3 (abs_nonneg _) (by positivity)
              · rw [image_eq_zero_of_notMem_tsupport hpT, abs_zero, mul_zero]; positivity
          rw [setIntegral_const, smul_eq_mul, hSnVol] at hMono
          have hCancel : (1 / ((n + 1 : ℕ) : ℝ)) * (2 * L) * (η_w * (((n + 1 : ℕ) : ℝ) * M_st) * Bψe) =
              (2 * L * M_st * Bψe) * η_w := by
            have hP : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
            field_simp [hP]
          rw [hCancel] at hMono
          have hLt : (2 * L * M_st * Bψe) * η_w < ε := by
            have hBNN : 0 ≤ Bψe := le_max_right _ _
            have h1 : 2 * L * M_st * Bψe ≤ 2 * L * M_st * (Bψe + 1) + 1 := by nlinarith only [hLPos, hMstPos, hBNN]
            have h2 := mul_le_mul_of_nonneg_right h1 hηwPos.le
            have h3 : (2 * L * M_st * (Bψe + 1) + 1) * η_w = ε / 2 := by
              dsimp only [η_w]; field_simp [(by positivity : (2 * L * M_st * (Bψe + 1) + 1) ≠ 0)]
            linarith only [h2, h3, hε]
          exact hMono.trans_lt hLt
        have hLimR : Tendsto (fun n => -(∫ p in P, halfPlaneCutoff n p * (W p * fderiv ℝ (testEven ψ) p (1, 0))) -
            (∫ p in P, w p * fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testEven ψ p)) atTop
            (𝓝 (-(∫ p in P, W p * fderiv ℝ (testEven ψ) p (1, 0)))) := by
          simpa using hLimR1.sub hLimR2
        simp_rw [hStep] at hLimL
        exact tendsto_nhds_unique hLimL hLimR
      have hSplitL : (∫ p : ℝ × ℝ, G_t p * ψ p) = (∫ p, G_t p * testEven ψ p) + (∫ p, G_t p * testOdd ψ p) := by
        rw [← integral_add (integrable_mul_of_memLp_compact hGtLp hE_CD.continuous hE_Comp hE_Sub)
          (integrable_mul_of_memLp_compact hGtLp hO_CD.continuous hO_Comp hO_Sub)]
        exact congr_arg (MeasureTheory.integral volume) (funext fun p => by (conv_lhs => rw [hψEq]); dsimp only; ring)
      have hSplitR : (∫ p : ℝ × ℝ, W p * fderiv ℝ ψ p (1, 0)) =
          (∫ p, W p * fderiv ℝ (testEven ψ) p (1, 0)) + (∫ p, W p * fderiv ℝ (testOdd ψ) p (1, 0)) := by
        rw [← integral_add (integrable_mul_of_memLp_compact hWLp hψetC hψetComp hψetSub)
          (integrable_mul_of_memLp_compact hWLp hψotC hψotComp hψotSub)]
        exact congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [hψtEq]; ring)
      rw [hSplitL, hSplitR, hOdd1, hOdd2, add_zero, add_zero, hEven1, hEven2, hPosIBP]; ring
    weak_dy := fun ψ hψ hComp hSub => by
      obtain ⟨hE_CD, hE_Comp, hE_Sub, hO_CD, hO_Comp, hO_Sub, hE_sym, hO_sym,
        _, hEy_sym, _, hOy_sym⟩ := split_test_even_odd hSymm hψ hComp hSub
      have hψEq : ψ = fun p => testEven ψ p + testOdd ψ p := funext fun p => by dsimp only [testEven, testOdd]; ring
      have hψyEq (p : ℝ × ℝ) : fderiv ℝ ψ p (0, 1) = fderiv ℝ (testEven ψ) p (0, 1) + fderiv ℝ (testOdd ψ) p (0, 1) := by
        have h := ((hE_CD.differentiable (by simp) p).hasFDerivAt.add (hO_CD.differentiable (by simp) p).hasFDerivAt).fderiv
        conv_lhs => rw [hψEq]
        change fderiv ℝ (testEven ψ + testOdd ψ) p (0, 1) = _; rw [h]; simp
      obtain ⟨hψeyC, hψeyComp, hψeySub⟩ := test_dir_props hE_CD hE_Comp hE_Sub (0, 1)
      obtain ⟨hψoyC, hψoyComp, hψoySub⟩ := test_dir_props hO_CD hO_Comp hO_Sub (0, 1)
      have hOdd1 : (∫ p : ℝ × ℝ, G_y p * testEven ψ p) = 0 :=
        integral_eq_zero_of_odd_fst fun p hp0 => by dsimp only [G_y]; rw [oddRefl_neg_fst _ hp0, hE_sym]; ring
      have hOdd2 : (∫ p : ℝ × ℝ, W p * fderiv ℝ (testEven ψ) p (0, 1)) = 0 :=
        integral_eq_zero_of_odd_fst fun p hp0 => by dsimp only [W]; rw [oddRefl_neg_fst _ hp0, hEy_sym]; ring
      have hEven1 := integral_eq_two_mul_pos_of_even_fst (integrable_mul_of_memLp_compact hGyLp hO_CD.continuous hO_Comp hO_Sub)
        fun p hp0 => by dsimp only [G_y]; rw [oddRefl_neg_fst _ hp0, hO_sym]; ring
      have hEven2 := integral_eq_two_mul_pos_of_even_fst (integrable_mul_of_memLp_compact hWLp hψoyC hψoyComp hψoySub)
        fun p hp0 => by dsimp only [W]; rw [oddRefl_neg_fst _ hp0, hOy_sym]; ring
      have hPosIBP : (∫ p in P, G_y p * testOdd ψ p) = -(∫ p in P, W p * fderiv ℝ (testOdd ψ) p (0, 1)) := by
        have hStep (n : ℕ) : (∫ p in P, halfPlaneCutoff n p * (G_y p * testOdd ψ p)) =
            -(∫ p in P, halfPlaneCutoff n p * (W p * fderiv ℝ (testOdd ψ) p (0, 1))) := by
          obtain ⟨hC_n, hS_n⟩ := halfPlaneCutoff_prod_support n hO_Comp hO_Sub
          have hIBP := (ibp_open_dir hΩposOpen hwCD1 ((halfPlaneCutoff_contDiff n).mul hO_CD) hC_n hS_n).2
          have hFDn (p : ℝ × ℝ) : fderiv ℝ (fun q => halfPlaneCutoff n q * testOdd ψ q) p (0, 1) =
              halfPlaneCutoff n p * fderiv ℝ (testOdd ψ) p (0, 1) := by
            have h1 := ((halfPlaneCutoff_contDiff n).differentiable (by simp) p).hasFDerivAt
            have h2 := (hO_CD.differentiable (by simp) p).hasFDerivAt
            change fderiv ℝ (halfPlaneCutoff n * testOdd ψ) p (0, 1) = _
            rw [(h1.mul h2).fderiv]
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
              (halfPlaneCutoff_fderiv n p).2, mul_zero, add_zero]
          have hOutZero {F : ℝ × ℝ → ℝ} (hF : ∀ p ∉ P, F p = 0) : (∫ p, F p) = ∫ p in P, F p :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero hF).symm
          have hL : (∫ p, fderiv ℝ w p (0, 1) * (halfPlaneCutoff n p * testOdd ψ p)) =
              ∫ p in P, halfPlaneCutoff n p * (G_y p * testOdd ψ p) := by
            rw [hOutZero fun p hp => by
              have h0 : halfPlaneCutoff n p * testOdd ψ p = 0 :=
                image_eq_zero_of_notMem_tsupport (f := fun q => halfPlaneCutoff n q * testOdd ψ q) fun hT => hp (hS_n hT).2
              rw [h0, mul_zero]]
            refine setIntegral_congr_fun hPMeas fun p hp => ?_
            dsimp only [G_y]; rw [oddRefl_of_nonneg _ hp.le]; ring
          have hR : (∫ p, w p * fderiv ℝ (fun q => halfPlaneCutoff n q * testOdd ψ q) p (0, 1)) =
              ∫ p in P, halfPlaneCutoff n p * (W p * fderiv ℝ (testOdd ψ) p (0, 1)) := by
            rw [hOutZero fun p hp => by
              have h0 : fderiv ℝ (fun q => halfPlaneCutoff n q * testOdd ψ q) p = 0 :=
                image_eq_zero_of_notMem_tsupport fun hT => hp (hS_n (tsupport_fderiv_subset ℝ hT)).2
              rw [h0]; simp]
            refine setIntegral_congr_fun hPMeas fun p hp => ?_
            rw [hFDn p]; dsimp only [W]; rw [oddRefl_of_nonneg _ hp.le]; ring
          rw [hL, hR] at hIBP; exact hIBP
        have hLimL : Tendsto (fun n => ∫ p in P, halfPlaneCutoff n p * (G_y p * testOdd ψ p)) atTop
            (𝓝 (∫ p in P, G_y p * testOdd ψ p)) := by
          have hInt := (integrable_mul_of_memLp_compact hGyLp hO_CD.continuous hO_Comp hO_Sub).integrableOn (s := P)
          refine tendsto_integral_of_dominated_convergence (fun p => |G_y p * testOdd ψ p|)
            (fun n => (halfPlaneCutoff_contDiff n).continuous.aestronglyMeasurable.mul hInt.aestronglyMeasurable)
            hInt.abs (fun n => Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfPlaneCutoff_bounds n p).1]
              exact (mul_le_mul_of_nonneg_right (halfPlaneCutoff_bounds n p).2 (abs_nonneg _)).trans_eq (one_mul _)) ?_
          filter_upwards [ae_restrict_mem hPMeas] with p hp
          simpa using (halfPlaneCutoff_tendsto p hp).mul_const (G_y p * testOdd ψ p)
        have hLimR : Tendsto (fun n => -(∫ p in P, halfPlaneCutoff n p * (W p * fderiv ℝ (testOdd ψ) p (0, 1)))) atTop
            (𝓝 (-(∫ p in P, W p * fderiv ℝ (testOdd ψ) p (0, 1)))) := by
          refine Tendsto.neg ?_
          have hInt := (integrable_mul_of_memLp_compact hWLp hψoyC hψoyComp hψoySub).integrableOn (s := P)
          refine tendsto_integral_of_dominated_convergence (fun p => |W p * fderiv ℝ (testOdd ψ) p (0, 1)|)
            (fun n => (halfPlaneCutoff_contDiff n).continuous.aestronglyMeasurable.mul hInt.aestronglyMeasurable)
            hInt.abs (fun n => Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfPlaneCutoff_bounds n p).1]
              exact (mul_le_mul_of_nonneg_right (halfPlaneCutoff_bounds n p).2 (abs_nonneg _)).trans_eq (one_mul _)) ?_
          filter_upwards [ae_restrict_mem hPMeas] with p hp
          simpa using (halfPlaneCutoff_tendsto p hp).mul_const (W p * fderiv ℝ (testOdd ψ) p (0, 1))
        simp_rw [hStep] at hLimL
        exact tendsto_nhds_unique hLimL hLimR
      have hSplitL : (∫ p : ℝ × ℝ, G_y p * ψ p) = (∫ p, G_y p * testEven ψ p) + (∫ p, G_y p * testOdd ψ p) := by
        rw [← integral_add (integrable_mul_of_memLp_compact hGyLp hE_CD.continuous hE_Comp hE_Sub)
          (integrable_mul_of_memLp_compact hGyLp hO_CD.continuous hO_Comp hO_Sub)]
        exact congr_arg (MeasureTheory.integral volume) (funext fun p => by (conv_lhs => rw [hψEq]); dsimp only; ring)
      have hSplitR : (∫ p : ℝ × ℝ, W p * fderiv ℝ ψ p (0, 1)) =
          (∫ p, W p * fderiv ℝ (testEven ψ) p (0, 1)) + (∫ p, W p * fderiv ℝ (testOdd ψ) p (0, 1)) := by
        rw [← integral_add (integrable_mul_of_memLp_compact hWLp hψeyC hψeyComp hψeySub)
          (integrable_mul_of_memLp_compact hWLp hψoyC hψoyComp hψoySub)]
        exact congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [hψyEq]; ring)
      rw [hSplitL, hSplitR, hOdd1, hOdd2, zero_add, zero_add, hEven1, hEven2, hPosIBP]; ring
    weak_pde := fun ψ hψ hComp hSub => by
      simp only [zero_mul, zero_add]
      obtain ⟨hE_CD, hE_Comp, hE_Sub, hO_CD, hO_Comp, hO_Sub, _, hO_sym,
        hEt_sym, hEy_sym, hOt_sym, hOy_sym⟩ := split_test_even_odd hSymm hψ hComp hSub
      have hψEq : ψ = fun p => testEven ψ p + testOdd ψ p := funext fun p => by dsimp only [testEven, testOdd]; ring
      have hψFD (p v : ℝ × ℝ) : fderiv ℝ ψ p v = fderiv ℝ (testEven ψ) p v + fderiv ℝ (testOdd ψ) p v := by
        have h := ((hE_CD.differentiable (by simp) p).hasFDerivAt.add (hO_CD.differentiable (by simp) p).hasFDerivAt).fderiv
        conv_lhs => rw [hψEq]
        change fderiv ℝ (testEven ψ + testOdd ψ) p v = _; rw [h]; simp
      have haLp : ∀ K, IsCompact K → K ⊆ Ω → MemLp (evenRefl a) 2 (volume.restrict K) := fun K hK hKSub => by
        haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
        have hM := aestronglyMeasurable_refl_of_pos hSymm haCont K hK hKSub 1
        have hM' : AEStronglyMeasurable (evenRefl a) (volume.restrict K) :=
          hM.congr (Eventually.of_forall fun p => by dsimp only [evenRefl]; split_ifs <;> ring)
        refine MemLp.of_bound hM' Lam ?_
        filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
        rw [Real.norm_eq_abs]
        rcases lt_or_gt_of_ne hp0 with hN | hP
        · rw [evenRefl_of_neg _ hN]; exact haBd (-p.1, p.2) (hSymm p (hKSub hp)) (by linarith only [hN])
        · rw [evenRefl_of_nonneg _ hP.le]; exact haBd p (hKSub hp) hP
      have haGyLp : ∀ K, IsCompact K → K ⊆ Ω → MemLp (fun p => evenRefl a p * G_y p) 2 (volume.restrict K) := fun K hK hKSub => by
        have hM := (haLp K hK hKSub).aestronglyMeasurable.mul (hGyLp K hK hKSub).aestronglyMeasurable
        refine (hGyLp K hK hKSub).norm.const_mul Lam |>.mono' hM ?_
        filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
        rw [Real.norm_eq_abs, abs_mul]
        have haB : |evenRefl a p| ≤ Lam := by
          rcases lt_or_gt_of_ne hp0 with hN | hP
          · rw [evenRefl_of_neg _ hN]; exact haBd (-p.1, p.2) (hSymm p (hKSub hp)) (by linarith only [hN])
          · rw [evenRefl_of_nonneg _ hP.le]; exact haBd p (hKSub hp) hP
        exact mul_le_mul_of_nonneg_right haB (abs_nonneg _)
      have hf₂Lp : ∀ K, IsCompact K → K ⊆ Ω → MemLp (oddRefl f₂) 2 (volume.restrict K) := fun K hK hKSub => by
        haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
        have hM := aestronglyMeasurable_refl_of_pos hSymm hf₂Cont K hK hKSub (-1)
        have hM' : AEStronglyMeasurable (oddRefl f₂) (volume.restrict K) :=
          hM.congr (Eventually.of_forall fun p => by dsimp only [oddRefl]; split_ifs <;> ring)
        refine MemLp.of_bound hM' M_f ?_
        filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
        rw [Real.norm_eq_abs]
        rcases lt_or_gt_of_ne hp0 with hN | hP
        · rw [oddRefl_of_neg _ hN, abs_neg]; exact hf₂Bd (-p.1, p.2) (hSymm p (hKSub hp)) (by linarith only [hN])
        · rw [oddRefl_of_nonneg _ hP.le]; exact hf₂Bd p (hKSub hp) hP
      obtain ⟨hEtC, hEtComp, hEtSub⟩ := test_dir_props hE_CD hE_Comp hE_Sub (1, 0)
      obtain ⟨hEyC, hEyComp, hEySub⟩ := test_dir_props hE_CD hE_Comp hE_Sub (0, 1)
      obtain ⟨hOtC, hOtComp, hOtSub⟩ := test_dir_props hO_CD hO_Comp hO_Sub (1, 0)
      obtain ⟨hOyC, hOyComp, hOySub⟩ := test_dir_props hO_CD hO_Comp hO_Sub (0, 1)
      have hOddL : (∫ p : ℝ × ℝ, (G_t p * fderiv ℝ (testEven ψ) p (1, 0) +
          evenRefl a p * G_y p * fderiv ℝ (testEven ψ) p (0, 1))) = 0 :=
        integral_eq_zero_of_odd_fst fun p hp0 => by
          dsimp only [G_t, G_y]; rw [evenRefl_neg_fst, evenRefl_neg_fst, oddRefl_neg_fst _ hp0, hEt_sym, hEy_sym]; ring
      have hOddR : (∫ p : ℝ × ℝ, oddRefl f₂ p * fderiv ℝ (testEven ψ) p (0, 1)) = 0 :=
        integral_eq_zero_of_odd_fst fun p hp0 => by rw [oddRefl_neg_fst _ hp0, hEy_sym]; ring
      have hI_Ot := integrable_mul_of_memLp_compact hGtLp hOtC hOtComp hOtSub
      have hI_Oy := integrable_mul_of_memLp_compact haGyLp hOyC hOyComp hOySub
      have hI_O : Integrable (fun p => G_t p * fderiv ℝ (testOdd ψ) p (1, 0) +
          evenRefl a p * G_y p * fderiv ℝ (testOdd ψ) p (0, 1)) volume := hI_Ot.add hI_Oy
      have hI_Of := integrable_mul_of_memLp_compact hf₂Lp hOyC hOyComp hOySub
      have hEvenL := integral_eq_two_mul_pos_of_even_fst hI_O
        fun p hp0 => by dsimp only [G_t, G_y]; rw [evenRefl_neg_fst, evenRefl_neg_fst, oddRefl_neg_fst _ hp0, hOt_sym, hOy_sym]; ring
      have hEvenR := integral_eq_two_mul_pos_of_even_fst hI_Of
        fun p hp0 => by rw [oddRefl_neg_fst _ hp0, hOy_sym]; ring
      have hPosPDE : (∫ p in P, (G_t p * fderiv ℝ (testOdd ψ) p (1, 0) +
          evenRefl a p * G_y p * fderiv ℝ (testOdd ψ) p (0, 1))) =
          ∫ p in P, oddRefl f₂ p * fderiv ℝ (testOdd ψ) p (0, 1) := by
        obtain ⟨L₀, hL₀⟩ := (hOtComp.isCompact.image_of_continuousOn hOtC.continuousOn.norm).bddAbove
        let L_ψ : ℝ := max L₀ 0
        have hLψNN : 0 ≤ L_ψ := le_max_right _ _
        have hψoLip (p : ℝ × ℝ) (hp : 0 < p.1) : |testOdd ψ p| ≤ L_ψ * p.1 := by
          have h0 : testOdd ψ (0, p.2) = 0 := by
            have h := hO_sym (0, p.2); rw [neg_zero] at h; linarith only [h]
          have hDerivX (s : ℝ) : HasDerivAt (fun x => testOdd ψ (x, p.2)) (fderiv ℝ (testOdd ψ) (s, p.2) (1, 0)) s := by
            have hd : HasFDerivAt (testOdd ψ) (fderiv ℝ (testOdd ψ) (s, p.2)) (s, p.2) :=
              (hO_CD.differentiable (by simp) (s, p.2)).hasFDerivAt
            exact hd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s p.2))
          have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := p.1)
            (fun s _ => hDerivX s)
            ((hOtC.comp (continuous_id.prodMk continuous_const)).continuousOn.intervalIntegrable_of_Icc hp.le)
          rw [h0, sub_zero] at hFTC
          rw [show p = (p.1, p.2) from rfl, ← hFTC]
          refine (intervalIntegral.abs_integral_le_integral_abs hp.le).trans ?_
          have hI : IntervalIntegrable (fun s => |fderiv ℝ (testOdd ψ) (s, p.2) (1, 0)|) volume 0 p.1 :=
            (hOtC.comp (continuous_id.prodMk continuous_const)).abs.continuousOn.intervalIntegrable_of_Icc hp.le
          have hM := intervalIntegral.integral_mono_on hp.le hI (intervalIntegrable_const (μ := volume) (c := L_ψ)) fun s _ => by
            by_cases hs : (s, p.2) ∈ tsupport (fun q => fderiv ℝ (testOdd ψ) q (1, 0))
            · exact (hL₀ ⟨(s, p.2), hs, rfl⟩).trans (le_max_left _ _)
            · rw [image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ (testOdd ψ) q (1, 0)) hs, abs_zero]; exact hLψNN
          simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hM
        have hStep (n : ℕ) :
            (∫ p in P, halfPlaneCutoff n p * (G_t p * fderiv ℝ (testOdd ψ) p (1, 0) +
              evenRefl a p * G_y p * fderiv ℝ (testOdd ψ) p (0, 1))) +
            (∫ p in P, G_t p * (fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testOdd ψ p)) =
            ∫ p in P, halfPlaneCutoff n p * (oddRefl f₂ p * fderiv ℝ (testOdd ψ) p (0, 1)) := by
          obtain ⟨hC_n, hS_n⟩ := halfPlaneCutoff_prod_support n hO_Comp hO_Sub
          have hP := hPDEPos (fun q => halfPlaneCutoff n q * testOdd ψ q) ((halfPlaneCutoff_contDiff n).mul hO_CD) hC_n hS_n
          have hFDt (p : ℝ × ℝ) :
              fderiv ℝ (fun q => halfPlaneCutoff n q * testOdd ψ q) p (1, 0) =
              fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testOdd ψ p + halfPlaneCutoff n p * fderiv ℝ (testOdd ψ) p (1, 0) := by
            have h1 := ((halfPlaneCutoff_contDiff n).differentiable (by simp) p).hasFDerivAt
            have h2 := (hO_CD.differentiable (by simp) p).hasFDerivAt
            change fderiv ℝ (halfPlaneCutoff n * testOdd ψ) p (1, 0) = _
            rw [(h1.mul h2).fderiv]; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
          have hFDy (p : ℝ × ℝ) :
              fderiv ℝ (fun q => halfPlaneCutoff n q * testOdd ψ q) p (0, 1) =
              halfPlaneCutoff n p * fderiv ℝ (testOdd ψ) p (0, 1) := by
            have h1 := ((halfPlaneCutoff_contDiff n).differentiable (by simp) p).hasFDerivAt
            have h2 := (hO_CD.differentiable (by simp) p).hasFDerivAt
            change fderiv ℝ (halfPlaneCutoff n * testOdd ψ) p (0, 1) = _
            rw [(h1.mul h2).fderiv]; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
              (halfPlaneCutoff_fderiv n p).2, mul_zero, add_zero]
          have hOutZero {F : ℝ × ℝ → ℝ} (hF : ∀ p ∉ P, F p = 0) : (∫ p, F p) = ∫ p in P, F p :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero hF).symm
          have hI1 : IntegrableOn (fun p => halfPlaneCutoff n p * (G_t p * fderiv ℝ (testOdd ψ) p (1, 0) +
              evenRefl a p * G_y p * fderiv ℝ (testOdd ψ) p (0, 1))) P := by
            have hI := (hI_Ot.add hI_Oy).integrableOn (s := P)
            refine hI.norm.mono' ((halfPlaneCutoff_contDiff n).continuous.aestronglyMeasurable.mul hI.aestronglyMeasurable) ?_
            filter_upwards with p
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfPlaneCutoff_bounds n p).1]
            exact (mul_le_mul_of_nonneg_right (halfPlaneCutoff_bounds n p).2 (abs_nonneg _)).trans_eq (one_mul _)
          have hI2 : IntegrableOn (fun p => G_t p * (fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testOdd ψ p)) P := by
            have hC : Continuous (fun p => fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testOdd ψ p) :=
              (((halfPlaneCutoff_contDiff n).continuous_fderiv (by simp)).clm_apply continuous_const).mul hO_CD.continuous
            have hSub2 : tsupport (fun p => fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testOdd ψ p) ⊆ Ω :=
              (tsupport_mul_subset_right (f := fun p => fderiv ℝ (halfPlaneCutoff n) p (1, 0)) (g := testOdd ψ)).trans hO_Sub
            exact (integrable_mul_of_memLp_compact hGtLp hC hO_Comp.mul_left hSub2).integrableOn (s := P)
          have hL : (∫ p, (fderiv ℝ w p (1, 0) * fderiv ℝ (fun q => halfPlaneCutoff n q * testOdd ψ q) p (1, 0) +
              a p * fderiv ℝ w p (0, 1) * fderiv ℝ (fun q => halfPlaneCutoff n q * testOdd ψ q) p (0, 1))) =
              (∫ p in P, halfPlaneCutoff n p * (G_t p * fderiv ℝ (testOdd ψ) p (1, 0) +
                evenRefl a p * G_y p * fderiv ℝ (testOdd ψ) p (0, 1))) +
              (∫ p in P, G_t p * (fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testOdd ψ p)) := by
            rw [hOutZero fun p hp => by
              have h0 : fderiv ℝ (fun q => halfPlaneCutoff n q * testOdd ψ q) p = 0 :=
                image_eq_zero_of_notMem_tsupport fun hT => hp (hS_n (tsupport_fderiv_subset ℝ hT)).2
              rw [h0]; simp, ← integral_add hI1 hI2]
            refine setIntegral_congr_fun hPMeas fun p hp => ?_
            rw [hFDt p, hFDy p]; dsimp only [G_t, G_y]
            rw [evenRefl_of_nonneg _ hp.le, evenRefl_of_nonneg _ hp.le, oddRefl_of_nonneg _ hp.le]; ring
          have hR : (∫ p, f₂ p * fderiv ℝ (fun q => halfPlaneCutoff n q * testOdd ψ q) p (0, 1)) =
              ∫ p in P, halfPlaneCutoff n p * (oddRefl f₂ p * fderiv ℝ (testOdd ψ) p (0, 1)) := by
            rw [hOutZero fun p hp => by
              have h0 : fderiv ℝ (fun q => halfPlaneCutoff n q * testOdd ψ q) p = 0 :=
                image_eq_zero_of_notMem_tsupport fun hT => hp (hS_n (tsupport_fderiv_subset ℝ hT)).2
              rw [h0]; simp]
            refine setIntegral_congr_fun hPMeas fun p hp => ?_
            rw [hFDy p, oddRefl_of_nonneg _ hp.le]; ring
          rw [hL, hR] at hP; exact hP
        have hLim1 : Tendsto (fun n => ∫ p in P, halfPlaneCutoff n p * (G_t p * fderiv ℝ (testOdd ψ) p (1, 0) +
            evenRefl a p * G_y p * fderiv ℝ (testOdd ψ) p (0, 1)))
            atTop (𝓝 (∫ p in P, (G_t p * fderiv ℝ (testOdd ψ) p (1, 0) +
              evenRefl a p * G_y p * fderiv ℝ (testOdd ψ) p (0, 1)))) := by
          have hInt := (hI_Ot.add hI_Oy).integrableOn (s := P)
          refine tendsto_integral_of_dominated_convergence
            (fun p => |G_t p * fderiv ℝ (testOdd ψ) p (1, 0) + evenRefl a p * G_y p * fderiv ℝ (testOdd ψ) p (0, 1)|)
            (fun n => (halfPlaneCutoff_contDiff n).continuous.aestronglyMeasurable.mul hInt.aestronglyMeasurable)
            hInt.abs (fun n => Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfPlaneCutoff_bounds n p).1]
              exact (mul_le_mul_of_nonneg_right (halfPlaneCutoff_bounds n p).2 (abs_nonneg _)).trans_eq (one_mul _)) ?_
          filter_upwards [ae_restrict_mem hPMeas] with p hp
          simpa using (halfPlaneCutoff_tendsto p hp).mul_const _
        have hLimErr : Tendsto (fun n => ∫ p in P, G_t p * (fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testOdd ψ p)) atTop (𝓝 0) := by
          have hDomInt : IntegrableOn (fun p => (2 * M_st * L_ψ) * (tsupport (testOdd ψ)).indicator (fun q => |G_t q|) p) P := by
            haveI : IsFiniteMeasure (volume.restrict (tsupport (testOdd ψ))) :=
              ⟨by rw [Measure.restrict_apply_univ]; exact hO_Comp.isCompact.measure_lt_top⟩
            have hOn : IntegrableOn (fun q => |G_t q|) (tsupport (testOdd ψ)) :=
              ((hGtLp (tsupport (testOdd ψ)) hO_Comp.isCompact hO_Sub).integrable one_le_two).abs
            have hGlob := (integrable_indicator_iff (isClosed_tsupport (testOdd ψ)).measurableSet).mpr hOn
            exact (hGlob.const_mul (2 * M_st * L_ψ)).integrableOn
          have h0 : (0 : ℝ) = ∫ _p in P, (0 : ℝ) := by simp
          rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _p in P, (0 : ℝ)) by rw [← h0]]
          refine tendsto_integral_of_dominated_convergence
            (fun p => (2 * M_st * L_ψ) * (tsupport (testOdd ψ)).indicator (fun q => |G_t q|) p)
            (fun n => by
              have hC : Continuous (fun p => fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testOdd ψ p) :=
                (((halfPlaneCutoff_contDiff n).continuous_fderiv (by simp)).clm_apply continuous_const).mul hO_CD.continuous
              have hSub2 : tsupport (fun p => fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testOdd ψ p) ⊆ Ω :=
                (tsupport_mul_subset_right (f := fun p => fderiv ℝ (halfPlaneCutoff n) p (1, 0)) (g := testOdd ψ)).trans hO_Sub
              exact (integrable_mul_of_memLp_compact hGtLp hC hO_Comp.mul_left hSub2).integrableOn (s := P) |>.aestronglyMeasurable)
            hDomInt (fun n => by
              filter_upwards [ae_restrict_mem hPMeas] with p hp
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              by_cases hpT : p ∈ tsupport (testOdd ψ)
              · rw [Set.indicator_of_mem hpT]
                by_cases hHi : 2 / ((n + 1 : ℕ) : ℝ) < p.1
                · rw [halfPlaneCutoff_deriv_zero n (Or.inr hHi), abs_zero, zero_mul, mul_zero]; positivity
                · have hpLe : p.1 ≤ 2 / ((n + 1 : ℕ) : ℝ) := le_of_not_gt hHi
                  have hProd : |fderiv ℝ (halfPlaneCutoff n) p (1, 0)| * |testOdd ψ p| ≤ 2 * M_st * L_ψ := by
                    have h1 := mul_le_mul (hχDerivBd n p) (hψoLip p hp) (abs_nonneg _) (by positivity)
                    have h2 : (((n + 1 : ℕ) : ℝ) * M_st) * (L_ψ * p.1) ≤ (((n + 1 : ℕ) : ℝ) * M_st) * (L_ψ * (2 / ((n + 1 : ℕ) : ℝ))) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpLe hLψNN) (by positivity)
                    have h3 : (((n + 1 : ℕ) : ℝ) * M_st) * (L_ψ * (2 / ((n + 1 : ℕ) : ℝ))) = 2 * M_st * L_ψ := by
                      have hNe : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
                      field_simp [hNe]
                    linarith only [h1, h2, h3]
                  rw [mul_comm (2 * M_st * L_ψ)]
                  exact mul_le_mul_of_nonneg_left hProd (abs_nonneg _)
              · rw [image_eq_zero_of_notMem_tsupport hpT, abs_zero, mul_zero, mul_zero, Set.indicator_of_notMem hpT, mul_zero]) ?_
          filter_upwards [ae_restrict_mem hPMeas] with p hp
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / p.1)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hHi : 2 / ((n + 1 : ℕ) : ℝ) < p.1 := by
            have hP : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            rw [div_lt_iff₀ hP]
            have hLt : 2 / p.1 < ((n + 1 : ℕ) : ℝ) := hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
            linarith only [(div_lt_iff₀ hp).mp hLt]
          rw [halfPlaneCutoff_deriv_zero n (Or.inr hHi), zero_mul, mul_zero]
        have hLimR : Tendsto (fun n => ∫ p in P, halfPlaneCutoff n p * (oddRefl f₂ p * fderiv ℝ (testOdd ψ) p (0, 1)))
            atTop (𝓝 (∫ p in P, oddRefl f₂ p * fderiv ℝ (testOdd ψ) p (0, 1))) := by
          have hInt := hI_Of.integrableOn (s := P)
          refine tendsto_integral_of_dominated_convergence (fun p => |oddRefl f₂ p * fderiv ℝ (testOdd ψ) p (0, 1)|)
            (fun n => (halfPlaneCutoff_contDiff n).continuous.aestronglyMeasurable.mul hInt.aestronglyMeasurable)
            hInt.abs (fun n => Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfPlaneCutoff_bounds n p).1]
              exact (mul_le_mul_of_nonneg_right (halfPlaneCutoff_bounds n p).2 (abs_nonneg _)).trans_eq (one_mul _)) ?_
          filter_upwards [ae_restrict_mem hPMeas] with p hp
          simpa using (halfPlaneCutoff_tendsto p hp).mul_const _
        have hLimL : Tendsto (fun n =>
            (∫ p in P, halfPlaneCutoff n p * (G_t p * fderiv ℝ (testOdd ψ) p (1, 0) +
              evenRefl a p * G_y p * fderiv ℝ (testOdd ψ) p (0, 1))) +
            (∫ p in P, G_t p * (fderiv ℝ (halfPlaneCutoff n) p (1, 0) * testOdd ψ p))) atTop
            (𝓝 (∫ p in P, (G_t p * fderiv ℝ (testOdd ψ) p (1, 0) +
              evenRefl a p * G_y p * fderiv ℝ (testOdd ψ) p (0, 1)))) := by
          simpa using hLim1.add hLimErr
        simp_rw [hStep] at hLimL
        exact tendsto_nhds_unique hLimL hLimR
      have hSplitL : (∫ p : ℝ × ℝ, (G_t p * fderiv ℝ ψ p (1, 0) + evenRefl a p * G_y p * fderiv ℝ ψ p (0, 1))) =
          (∫ p, (G_t p * fderiv ℝ (testEven ψ) p (1, 0) + evenRefl a p * G_y p * fderiv ℝ (testEven ψ) p (0, 1))) +
          (∫ p, (G_t p * fderiv ℝ (testOdd ψ) p (1, 0) + evenRefl a p * G_y p * fderiv ℝ (testOdd ψ) p (0, 1))) := by
        have hI_Et := integrable_mul_of_memLp_compact hGtLp hEtC hEtComp hEtSub
        have hI_Ey := integrable_mul_of_memLp_compact haGyLp hEyC hEyComp hEySub
        have hI_E : Integrable (fun p => G_t p * fderiv ℝ (testEven ψ) p (1, 0) +
            evenRefl a p * G_y p * fderiv ℝ (testEven ψ) p (0, 1)) volume := hI_Et.add hI_Ey
        rw [← integral_add hI_E hI_O]
        exact congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [hψFD p (1, 0), hψFD p (0, 1)]; ring)
      have hSplitR : (∫ p : ℝ × ℝ, oddRefl f₂ p * fderiv ℝ ψ p (0, 1)) =
          (∫ p, oddRefl f₂ p * fderiv ℝ (testEven ψ) p (0, 1)) + (∫ p, oddRefl f₂ p * fderiv ℝ (testOdd ψ) p (0, 1)) := by
        rw [← integral_add (integrable_mul_of_memLp_compact hf₂Lp hEyC hEyComp hEySub) hI_Of]
        exact congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [hψFD p (0, 1)]; ring)
      rw [hSplitL, hSplitR, hOddL, hOddR, zero_add, zero_add, hEvenL, hEvenR, hPosPDE]
  }

/-! ### Part 2: Differentiating a Weak Divergence-Form PDE Tangentially in `y` (Zero `t`-Derivatives of `a, f₂`!) -/

set_option maxHeartbeats 600000 in
/-- **Tangential `y`-Differentiation of Weak Divergence-Form PDEs**:
if `w ∈ C¹(U)`, `w_y := ∂_y w ∈ C¹(U)`, `a, f₂` are continuous on open `U` with continuous
tangential `y`-derivatives `a_y, f₂_y` (NO `t`-differentiability of `a` or `f₂` required!), and
`w` solves `div(diag(1, a) ∇w) = ∂_y f₂` on `U`, then `w_y` solves
`div(diag(1, a) ∇w_y) = ∂_y (f₂_y - a_y * w_y)` on `U`! -/
theorem weakDivElliptic_tangential_deriv {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a a_y f₂ f₂_y w : ℝ × ℝ → ℝ}
    (haCont : ContinuousOn a U) (hayCont : ContinuousOn a_y U)
    (hf₂Cont : ContinuousOn f₂ U) (hf₂yCont : ContinuousOn f₂_y U)
    (haDerivY : ∀ p ∈ U, HasDerivAt (fun s => a (p.1, s)) (a_y p) p.2)
    (hf₂DerivY : ∀ p ∈ U, HasDerivAt (fun s => f₂ (p.1, s)) (f₂_y p) p.2)
    (hwCD1 : ContDiffOn ℝ 1 w U)
    (hwyCD1 : ContDiffOn ℝ 1 (fun p => fderiv ℝ w p (0, 1)) U)
    (hPDE : IsWeakDivEllipticRHS U a (fun _ => 0) f₂ w
      (fun p => fderiv ℝ w p (1, 0)) (fun p => fderiv ℝ w p (0, 1))) :
    let w_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ w p (0, 1)
    let f₂' : ℝ × ℝ → ℝ := fun p => f₂_y p - a_y p * w_y p
    IsWeakDivEllipticRHS U a (fun _ => 0) f₂' w_y
      (fun p => fderiv ℝ w_y p (1, 0)) (fun p => fderiv ℝ w_y p (0, 1)) := by
  intro w_y f₂'
  have hMemLpOfCont {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g U) (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKSub : K ⊆ U) :
      MemLp g 2 (volume.restrict K) := by
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hg.mono hKSub).norm).bddAbove
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine MemLp.of_bound ((hg.mono hKSub).aestronglyMeasurable hK.measurableSet) (max M 0) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
    exact (hM ⟨q, hq, rfl⟩).trans (le_max_left M 0)
  have hwytC : ContinuousOn (fun p => fderiv ℝ w_y p (1, 0)) U :=
    (hwyCD1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have hwyyC : ContinuousOn (fun p => fderiv ℝ w_y p (0, 1)) U :=
    (hwyCD1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  have hwtC : ContinuousOn (fun p => fderiv ℝ w p (1, 0)) U :=
    (hwCD1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have hIntComp {g φ : ℝ × ℝ → ℝ} (hg : ContinuousOn g U) (hφC : Continuous φ)
      (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ U) : Integrable (fun p => g p * φ p) volume := by
    have hOn : IntegrableOn (fun p => g p * φ p) (tsupport φ) volume :=
      ((hg.mono hφSub).mul hφC.continuousOn).integrableOn_compact hφComp.isCompact
    refine ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport φ
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  have hIBPY {g g_y φ : ℝ × ℝ → ℝ} (hgC : ContinuousOn g U) (hgyC : ContinuousOn g_y U)
      (hgDY : ∀ p ∈ U, HasDerivAt (fun s => g (p.1, s)) (g_y p) p.2)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ U) :
      (∫ p : ℝ × ℝ, g_y p * φ p) = -(∫ p : ℝ × ℝ, g p * fderiv ℝ φ p (0, 1)) :=
    ibp_open_y_of_hasDerivAt hU hgC hgyC hgDY hφ hφComp hφSub
  have hTestDeriv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hComp : HasCompactSupport φ)
      (hSub : tsupport φ ⊆ U) (v : ℝ × ℝ) :
      ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ φ p v) ∧
      HasCompactSupport (fun p => fderiv ℝ φ p v) ∧
      tsupport (fun p => fderiv ℝ φ p v) ⊆ U :=
    ⟨(hφ.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))).clm_apply contDiff_const,
     (hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ v).map_zero,
     ((closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0])
       (isClosed_tsupport _)).trans (tsupport_fderiv_subset ℝ)).trans hSub⟩
  have hTestSymm {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (p : ℝ × ℝ) (u v : ℝ × ℝ) :
      fderiv ℝ (fun q => fderiv ℝ φ q u) p v = fderiv ℝ (fun q => fderiv ℝ φ q v) p u := by
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hSymm := (hφ2.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num)
    have hFD (v₁ v₂ : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ φ q v₁) p v₂ = fderiv ℝ (fderiv ℝ φ) p v₂ v₁ := by
      have h1 := ((hφ2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable one_ne_zero p).hasFDerivAt
      have h2 := ((ContinuousLinearMap.apply ℝ ℝ v₁).hasFDerivAt.comp p h1).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v₁) ∘ fderiv ℝ φ) p v₂ = _
      rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [hFD u v, hFD v u]; exact hSymm v u
  exact {
    w_memLp := hMemLpOfCont hwyCD1.continuousOn
    gt_memLp := hMemLpOfCont hwytC
    gy_memLp := hMemLpOfCont hwyyC
    weak_dt := fun ψ hψ hComp hSub => (ibp_open_dir hU hwyCD1 hψ hComp hSub).1
    weak_dy := fun ψ hψ hComp hSub => (ibp_open_dir hU hwyCD1 hψ hComp hSub).2
    weak_pde := fun ψ hψ hComp hSub => by
      simp only [zero_mul, zero_add]
      obtain ⟨hψyCD, hψyComp, hψySub⟩ := hTestDeriv hψ hComp hSub (0, 1)
      obtain ⟨hψtCD, hψtComp, hψtSub⟩ := hTestDeriv hψ hComp hSub (1, 0)
      obtain ⟨hψytCD, hψytComp, hψytSub⟩ := hTestDeriv hψyCD hψyComp hψySub (1, 0)
      obtain ⟨hψyyCD, hψyyComp, hψyySub⟩ := hTestDeriv hψyCD hψyComp hψySub (0, 1)
      obtain ⟨hψttCD, hψttComp, hψttSub⟩ := hTestDeriv hψtCD hψtComp hψtSub (1, 0)
      have hMain := hPDE.weak_pde (fun p => fderiv ℝ ψ p (0, 1)) hψyCD hψyComp hψySub
      simp only [zero_mul, zero_add] at hMain
      -- Term 1: `∫ w_t * (ψ_y)_t = -∫ (w_y)_t * ψ_t` (using Schwarz on `ψ ∈ C^∞` + `weak_dt`/`weak_dy` on `w` + `ibp_open_dir` on `w_y`!)
      have hT1 : (∫ p, fderiv ℝ w p (1, 0) * fderiv ℝ (fun q => fderiv ℝ ψ q (0, 1)) p (1, 0)) =
          -(∫ p, fderiv ℝ w_y p (1, 0) * fderiv ℝ ψ p (1, 0)) := by
        have h1 := hPDE.weak_dt _ hψytCD hψytComp hψytSub
        have hSym1 : (fun p => fderiv ℝ (fun q => fderiv ℝ (fun z => fderiv ℝ ψ z (0, 1)) q (1, 0)) p (1, 0)) =
            (fun p => fderiv ℝ (fun q => fderiv ℝ (fun z => fderiv ℝ ψ z (1, 0)) q (1, 0)) p (0, 1)) := by
          funext p
          have hA : (fun q => fderiv ℝ (fun z => fderiv ℝ ψ z (0, 1)) q (1, 0)) =
              (fun q => fderiv ℝ (fun z => fderiv ℝ ψ z (1, 0)) q (0, 1)) := funext fun q => hTestSymm hψ q (0, 1) (1, 0)
          rw [hA, hTestSymm hψtCD p (0, 1) (1, 0)]
        have h2 := hPDE.weak_dy _ hψttCD hψttComp hψttSub
        have h3 := (ibp_open_dir hU hwyCD1 hψtCD hψtComp hψtSub).1
        have hEqInt : (∫ p, w p * fderiv ℝ (fun q => fderiv ℝ (fun z => fderiv ℝ ψ z (0, 1)) q (1, 0)) p (1, 0)) =
            ∫ p, w p * fderiv ℝ (fun q => fderiv ℝ (fun z => fderiv ℝ ψ z (1, 0)) q (1, 0)) p (0, 1) :=
          congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [congr_fun hSym1 p])
        rw [h1, hEqInt, show (∫ p, w p * fderiv ℝ (fun q => fderiv ℝ (fun z => fderiv ℝ ψ z (1, 0)) q (1, 0)) p (0, 1)) =
          -(∫ p, w_y p * fderiv ℝ (fun z => fderiv ℝ ψ z (1, 0)) p (1, 0)) by linarith only [h2], neg_neg,
          show (∫ p, w_y p * fderiv ℝ (fun z => fderiv ℝ ψ z (1, 0)) p (1, 0)) =
            -(∫ p, fderiv ℝ w_y p (1, 0) * fderiv ℝ ψ p (1, 0)) by linarith only [h3]]
      -- Term 2: `∫ (a * w_y) * (ψ_y)_y = -∫ (a_y * w_y + a * (w_y)_y) * ψ_y` by 1D `y`-IBP (`hIBPY`)!
      have hT2 : (∫ p, a p * w_y p * fderiv ℝ (fun q => fderiv ℝ ψ q (0, 1)) p (0, 1)) =
          -(∫ p, (a_y p * w_y p + a p * fderiv ℝ w_y p (0, 1)) * fderiv ℝ ψ p (0, 1)) := by
        have hwyDY (p : ℝ × ℝ) (hp : p ∈ U) : HasDerivAt (fun s => w_y (p.1, s)) (fderiv ℝ w_y p (0, 1)) p.2 := by
          have hd : HasFDerivAt w_y (fderiv ℝ w_y p) p :=
            ((hwyCD1.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
          exact hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
        have h := hIBPY (haCont.mul hwyCD1.continuousOn) ((hayCont.mul hwyCD1.continuousOn).add (haCont.mul hwyyC))
          (fun p hp => (haDerivY p hp).mul (hwyDY p hp)) hψyCD hψyComp hψySub
        simp only [Pi.mul_apply, Pi.add_apply] at h
        linarith only [h]
      -- Term 3: `∫ f₂ * (ψ_y)_y = -∫ f₂_y * ψ_y` by 1D `y`-IBP (`hIBPY`)!
      have hT3 : (∫ p, f₂ p * fderiv ℝ (fun q => fderiv ℝ ψ q (0, 1)) p (0, 1)) =
          -(∫ p, f₂_y p * fderiv ℝ ψ p (0, 1)) := by
        have h := hIBPY hf₂Cont hf₂yCont hf₂DerivY hψyCD hψyComp hψySub
        linarith only [h]
      have hIt1 := hIntComp hwtC hψytCD.continuous hψytComp hψytSub
      have hIt2 := hIntComp (haCont.mul hwyCD1.continuousOn) hψyyCD.continuous hψyyComp hψyySub
      have hIa1 := hIntComp hwytC hψtCD.continuous hψtComp hψtSub
      have hIa2 := hIntComp (haCont.mul hwyyC) hψyCD.continuous hψyComp hψySub
      have hIb1 := hIntComp hf₂yCont hψyCD.continuous hψyComp hψySub
      have hIb2 := hIntComp (hayCont.mul hwyCD1.continuousOn) hψyCD.continuous hψyComp hψySub
      simp only [Pi.mul_apply] at hIt2 hIa2 hIb2
      rw [integral_add hIt1 hIt2, hT1, hT2, hT3] at hMain
      have hExpand : (∫ p, (a_y p * w_y p + a p * fderiv ℝ w_y p (0, 1)) * fderiv ℝ ψ p (0, 1)) =
          (∫ p, a_y p * w_y p * fderiv ℝ ψ p (0, 1)) + (∫ p, a p * fderiv ℝ w_y p (0, 1) * fderiv ℝ ψ p (0, 1)) := by
        rw [← integral_add hIb2 hIa2]
        exact congr_arg (MeasureTheory.integral volume) (funext fun p => by ring)
      rw [hExpand] at hMain
      rw [integral_add hIa1 hIa2, show (∫ p, f₂' p * fderiv ℝ ψ p (0, 1)) =
        (∫ p, f₂_y p * fderiv ℝ ψ p (0, 1)) - (∫ p, a_y p * w_y p * fderiv ℝ ψ p (0, 1)) by
        rw [← integral_sub hIb1 hIb2]; exact congr_arg (MeasureTheory.integral volume) (funext fun p => by dsimp only [f₂']; ring)]
      linarith only [hMain]
  }

/-! ### Part 3: Base `C^{2, α₀/2}` Boundary Regularity on the Unit Half-Box `H = (0, 1) × (-1, 1)` -/

/-- Deterministic recursive jet bound for `(g)⁻¹` of order `m` given lower bound `c ≤ |g|` and jet bound `C`. -/
def invJetBound : ℕ → ℝ → ℝ → ℝ
  | 0, c, C => max c⁻¹ (c⁻¹ ^ 2 * C)
  | k + 1, c, C =>
    let Ck := invJetBound k c C
    max (max c⁻¹ (c⁻¹ ^ 2 * C)) ((2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * Ck * Ck) * C)

lemma invJetBound_nonneg (m : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) : 0 ≤ invJetBound m c C := by
  cases m with
  | zero => exact le_max_of_le_left (inv_nonneg.mpr hc.le)
  | succ k => exact le_max_of_le_left (le_max_of_le_left (inv_nonneg.mpr hc.le))

/-- Deterministic `IsTangentialJet` inversion with explicit bound `invJetBound m c C` depending ONLY on `(m, c, C)`. -/
lemma tangentialJet_inv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) {g : ℝ × ℝ → ℝ}
    (h : IsTangentialJet U m α C g) (hLo : ∀ p ∈ U, c ≤ |g p|) :
    IsTangentialJet U m α (invJetBound m c C) (fun p => (g p)⁻¹) := by
  induction m with
  | zero =>
    refine ⟨fun j hj => by omega, fun j hj p hp => ?_, fun j hj p hp q hq => ?_⟩
    · have : j = 0 := by omega
      subst this; rw [iterY_zero, abs_inv]
      exact (inv_anti₀ hc (hLo p hp)).trans (le_max_left _ _)
    · have : j = 0 := by omega
      subst this; rw [iterY_zero]
      have hgp : g p ≠ 0 := abs_pos.mp (hc.trans_le (hLo p hp))
      have hgq : g q ≠ 0 := abs_pos.mp (hc.trans_le (hLo q hq))
      rw [inv_sub_inv hgp hgq, abs_div, abs_mul, abs_sub_comm]
      have hDen : c ^ 2 ≤ |g p| * |g q| := by rw [sq]; exact mul_le_mul (hLo p hp) (hLo q hq) hc.le (abs_nonneg _)
      have h1 : |g p - g q| / (|g p| * |g q|) ≤ (C * dist p q ^ α) / c ^ 2 :=
        div_le_div₀ (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)) (h.holder 0 le_rfl p hp q hq) (sq_pos_of_pos hc) hDen
      refine h1.trans ?_
      rw [div_eq_mul_inv, ← inv_pow, mul_comm (C * _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
  | succ k ih =>
    have hJetInvK := ih (h.mono_order (Nat.le_succ k))
    have hCkNN : 0 ≤ invJetBound k c C := invJetBound_nonneg k hc hC
    have hJetSq := hJetInvK.mul hU hCkNN hCkNN hJetInvK
    have hJetProd := (hJetSq.mul hU (by positivity) hC h.derivY).neg hU
    have hDeriv (p : ℝ × ℝ) (hp : p ∈ U) :
        HasDerivAt (fun s => (g (p.1, s))⁻¹) (-(((g p)⁻¹ * (g p)⁻¹) * iterY g 1 p)) p.2 := by
      have hNe : g p ≠ 0 := abs_pos.mp (hc.trans_le (hLo p hp))
      have h1 := (h.hasDeriv 0 (by omega) p hp).inv hNe
      simp only [iterY_zero] at h1
      convert h1 using 1; field_simp [hNe]
    let C₀ : ℝ := max c⁻¹ (c⁻¹ ^ 2 * C)
    exact IsTangentialJet.of_succ (C₀ := C₀) hDeriv
      (fun p hp => by rw [abs_inv]; exact (inv_anti₀ hc (hLo p hp)).trans (le_max_left _ _))
      (fun p hp q hq => by
        have hgp : g p ≠ 0 := abs_pos.mp (hc.trans_le (hLo p hp))
        have hgq : g q ≠ 0 := abs_pos.mp (hc.trans_le (hLo q hq))
        rw [inv_sub_inv hgp hgq, abs_div, abs_mul, abs_sub_comm]
        have hDen : c ^ 2 ≤ |g p| * |g q| := by rw [sq]; exact mul_le_mul (hLo p hp) (hLo q hq) hc.le (abs_nonneg _)
        have h1 : |g p - g q| / (|g p| * |g q|) ≤ (C * dist p q ^ α) / c ^ 2 :=
          div_le_div₀ (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)) (h.holder 0 (by omega) p hp q hq) (sq_pos_of_pos hc) hDen
        refine h1.trans ?_
        rw [div_eq_mul_inv, ← inv_pow, mul_comm (C * _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
      hU hJetProd

/-- Deterministic `IsPartialTJet` inversion with explicit bound `invJetBound K c C`. -/
lemma partialTJet_inv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K n : ℕ} {α C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) {f : ℝ × ℝ → ℝ}
    (h : IsPartialTJet U K n α C f) (hLo : ∀ p ∈ U, c ≤ |f p|) :
    IsPartialTJet U K n α (invJetBound K c C) (fun p => (f p)⁻¹) := by
  induction K generalizing n with
  | zero =>
    refine ⟨h.contDiff.inv fun p hp => abs_pos.mp (hc.trans_le (hLo p hp)),
      fun β hL _ p hp => ?_, fun β hL _ p hp q hq => ?_⟩
    · cases β with
      | nil => rw [iterPartial_nil, abs_inv]; exact (inv_anti₀ hc (hLo p hp)).trans (le_max_left _ _)
      | cons _ _ => simp at hL
    · cases β with
      | nil =>
        rw [iterPartial_nil]
        have hfp : f p ≠ 0 := abs_pos.mp (hc.trans_le (hLo p hp))
        have hfq : f q ≠ 0 := abs_pos.mp (hc.trans_le (hLo q hq))
        rw [inv_sub_inv hfp hfq, abs_div, abs_mul, abs_sub_comm]
        have hDen : c ^ 2 ≤ |f p| * |f q| := by rw [sq]; exact mul_le_mul (hLo p hp) (hLo q hq) hc.le (abs_nonneg _)
        have h1 : |f p - f q| / (|f p| * |f q|) ≤ (C * dist p q ^ α) / c ^ 2 :=
          div_le_div₀ (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)) (h.holder [] le_rfl (by simp) p hp q hq) (sq_pos_of_pos hc) hDen
        refine h1.trans ?_
        rw [div_eq_mul_inv, ← inv_pow, mul_comm (C * _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
      | cons _ _ => simp at hL
  | succ k ih =>
    have hJetInvK := ih (n := n) (h.mono_order (Nat.le_succ k))
    have hCkNN : 0 ≤ invJetBound k c C := invJetBound_nonneg k hc hC
    have hInvFD (v : ℝ × ℝ) : Set.EqOn (fun p => fderiv ℝ (fun q => (f q)⁻¹) p v)
        (fun p => -(((f p)⁻¹ * (f p)⁻¹) * fderiv ℝ f p v)) U := fun p hp => by
      have hNe : f p ≠ 0 := abs_pos.mp (hc.trans_le (hLo p hp))
      have hd := ((h.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      have hInv := ((hasDerivAt_inv hNe).hasFDerivAt.comp p hd).fderiv
      dsimp only
      change fderiv ℝ (Inv.inv ∘ f) p v = _
      rw [hInv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.one_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp [hNe]
    have hJetSq := hJetInvK.mul hU hCkNN hCkNN hJetInvK
    have hJetY := ((hJetSq.mul hU (by positivity) hC (h.partial_true hU)).neg hU).congr hU (hInvFD (0, 1))
    let C₀ : ℝ := max c⁻¹ (c⁻¹ ^ 2 * C)
    exact IsPartialTJet.of_succ hU (C₀ := C₀) (h.contDiff.inv fun p hp => abs_pos.mp (hc.trans_le (hLo p hp)))
      (fun p hp => by rw [abs_inv]; exact (inv_anti₀ hc (hLo p hp)).trans (le_max_left _ _))
      (fun p hp q hq => by
        have hfp : f p ≠ 0 := abs_pos.mp (hc.trans_le (hLo p hp))
        have hfq : f q ≠ 0 := abs_pos.mp (hc.trans_le (hLo q hq))
        rw [inv_sub_inv hfp hfq, abs_div, abs_mul, abs_sub_comm]
        have hDen : c ^ 2 ≤ |f p| * |f q| := by rw [sq]; exact mul_le_mul (hLo p hp) (hLo q hq) hc.le (abs_nonneg _)
        have h1 : |f p - f q| / (|f p| * |f q|) ≤ (C * dist p q ^ α) / c ^ 2 :=
          div_le_div₀ (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)) (h.holder [] (by simp) (by simp) p hp q hq) (sq_pos_of_pos hc) hDen
        refine h1.trans ?_
        rw [div_eq_mul_inv, ← inv_pow, mul_comm (C * _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
      hJetY
      (fun m hm => by
        subst hm
        have hJetInvM := hJetInvK.mono_n (Nat.le_succ m)
        have hJetSqM := hJetInvM.mul hU hCkNN hCkNN hJetInvM
        exact ((hJetSqM.mul hU (by positivity) hC (h.partial_false hU)).neg hU).congr hU (hInvFD (1, 0)))

/-- Open-set weak Euler–Lagrange identity for any `C²` classical solution of the inverse-height PDE. -/
lemma inverseHeight_weakEL_open {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    (hPDE : ∀ p ∈ Ω, SatisfiesInverseHeightEquation F p)
    (hFyNeg : ∀ p ∈ Ω, inverseHeightPartialY F p < 0)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Ω) :
    (∫ p : ℝ × ℝ, (fderiv ℝ F p (1, 0) * fderiv ℝ ψ p (1, 0) +
      inverseHeightFlux (fderiv ℝ F p (0, 1)) * fderiv ℝ ψ p (0, 1))) = 0 := by
  have hFtCD1 : ContDiffOn ℝ 1 (fun p => fderiv ℝ F p (1, 0)) Ω :=
    (hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hFyCD1 : ContDiffOn ℝ 1 (fun p => fderiv ℝ F p (0, 1)) Ω :=
    (hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hFyEq (p : ℝ × ℝ) (hp : p ∈ Ω) : fderiv ℝ F p (0, 1) = inverseHeightPartialY F p :=
    (inverseHeightPartialY_eq_fderiv ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num))).symm
  have hFluxCD1 : ContDiffOn ℝ 1 (fun p => inverseHeightFlux (fderiv ℝ F p (0, 1))) Ω := fun p hp => by
    have hNe : fderiv ℝ F p (0, 1) ≠ 0 := by rw [hFyEq p hp]; exact (hFyNeg p hp).ne
    have h1 : ContDiffAt ℝ 1 inverseHeightFlux (fderiv ℝ F p (0, 1)) := by
      have hEq : inverseHeightFlux = fun x : ℝ => -(Real.pi ^ 2 / 3) * (x⁻¹ ^ 3) := funext fun x => by
        unfold inverseHeightFlux; rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, inv_pow]
      rw [hEq]; exact contDiffAt_const.mul ((contDiffAt_id.inv hNe).pow 3)
    exact (h1.comp p (hFyCD1.contDiffAt (hΩ.mem_nhds hp))).contDiffWithinAt
  have hIBP1 := (ibp_open_dir hΩ hFtCD1 hψ hComp hSub).1
  have hIBP2 := (ibp_open_dir hΩ hFluxCD1 hψ hComp hSub).2
  have hIntOfComp {g φ : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω) (hφC : Continuous φ)
      (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ Ω) : Integrable (fun p => g p * φ p) volume := by
    have hOn : IntegrableOn (fun p => g p * φ p) (tsupport φ) volume :=
      ((hg.mono hφSub).mul hφC.continuousOn).integrableOn_compact hφComp.isCompact
    refine ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport φ
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  obtain ⟨hψtC, hψtComp, hψtSub⟩ := test_dir_props hψ hComp hSub (1, 0)
  obtain ⟨hψyC, hψyComp, hψySub⟩ := test_dir_props hψ hComp hSub (0, 1)
  have hI1 := hIntOfComp hFtCD1.continuousOn hψtC hψtComp hψtSub
  have hI2 := hIntOfComp hFluxCD1.continuousOn hψyC hψyComp hψySub
  have hJ1 := hIntOfComp ((hFtCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ)))))
    hψ.continuous hComp hSub
  have hJ2 := hIntOfComp ((hFluxCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ)))))
    hψ.continuous hComp hSub
  rw [integral_add hI1 hI2]
  have hSumZero : (∫ p : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p (1, 0) * ψ p) +
      (∫ p : ℝ × ℝ, fderiv ℝ (fun q => inverseHeightFlux (fderiv ℝ F q (0, 1))) p (0, 1) * ψ p) = 0 := by
    rw [← integral_add hJ1 hJ2]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ Ω
    · have hSecT : fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p (1, 0) = inverseHeightSecondT F p := by
        have hNear : deriv (fun s => F (s, p.2)) =ᶠ[𝓝 p.1] fun t => fderiv ℝ F (t, p.2) (1, 0) := by
          filter_upwards [(hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with t ht'
          have hd : HasFDerivAt F (fderiv ℝ F (t, p.2)) (t, p.2) :=
            ((hF.contDiffAt (hΩ.mem_nhds ht')).differentiableAt (by norm_num)).hasFDerivAt
          exact (hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p.2))).deriv
        unfold inverseHeightSecondT; rw [hNear.deriv_eq]
        have hd : HasFDerivAt (fun q => fderiv ℝ F q (1, 0)) (fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p) p :=
          ((hFtCD1.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
        exact (hd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv.symm
      have hSecY : fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (0, 1) = inverseHeightSecondY F p := by
        have hNear : deriv (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun y => fderiv ℝ F (p.1, y) (0, 1) := by
          filter_upwards [(hΩ.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp] with y hy'
          have hd : HasFDerivAt F (fderiv ℝ F (p.1, y)) (p.1, y) :=
            ((hF.contDiffAt (hΩ.mem_nhds hy')).differentiableAt (by norm_num)).hasFDerivAt
          exact (hd.comp_hasDerivAt y ((hasDerivAt_const y p.1).prodMk (hasDerivAt_id y))).deriv
        unfold inverseHeightSecondY; rw [hNear.deriv_eq]
        have hd : HasFDerivAt (fun q => fderiv ℝ F q (0, 1)) (fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p) p :=
          ((hFyCD1.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
        exact (hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm
      have hFluxD : fderiv ℝ (fun q => inverseHeightFlux (fderiv ℝ F q (0, 1))) p (0, 1) =
          Real.pi ^ 2 * (inverseHeightPartialY F p)⁻¹ ^ 4 * inverseHeightSecondY F p := by
        have hNe : fderiv ℝ F p (0, 1) ≠ 0 := by rw [hFyEq p hp]; exact (hFyNeg p hp).ne
        have h1 := hasDerivAt_inverseHeightFlux hNe
        have h2 := ((hFyCD1.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
        have h3 := (h1.hasFDerivAt.comp p h2).fderiv
        change fderiv ℝ (inverseHeightFlux ∘ fun q => fderiv ℝ F q (0, 1)) p (0, 1) = _
        rw [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_eq_mul, mul_comm, hFyEq p hp, hSecY]
      dsimp only; rw [hSecT, hFluxD, ← add_mul, hPDE p hp, zero_mul]; rfl
    · have h0 : ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hSub h)
      simp [h0]
  linarith only [hIBP1, hIBP2, hSumZero]

set_option maxHeartbeats 400000 in
/-- Open-set weak divergence-form PDE for `F_y` derived directly from `ContDiffOn ℝ 2 F Ω` (via Schwarz). -/
lemma inverseHeight_weakDivElliptic_Fy_open {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    (hPDE : ∀ p ∈ Ω, SatisfiesInverseHeightEquation F p)
    (hFyNeg : ∀ p ∈ Ω, inverseHeightPartialY F p < 0)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Ω) :
    let F_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (0, 1)
    let a : ℝ × ℝ → ℝ := fun p => Real.pi ^ 2 / (F_y p) ^ 4
    (∫ p : ℝ × ℝ, (fderiv ℝ F_y p (1, 0) * fderiv ℝ ψ p (1, 0) +
      a p * fderiv ℝ F_y p (0, 1) * fderiv ℝ ψ p (0, 1))) = 0 := by
  intro F_y a
  let F_t : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (1, 0)
  have hFtCD1 : ContDiffOn ℝ 1 F_t Ω := (hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hFyCD1 : ContDiffOn ℝ 1 F_y Ω := (hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hFyEq (p : ℝ × ℝ) (hp : p ∈ Ω) : F_y p = inverseHeightPartialY F p :=
    (inverseHeightPartialY_eq_fderiv ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num))).symm
  have hFluxCD1 : ContDiffOn ℝ 1 (fun p => inverseHeightFlux (F_y p)) Ω := fun p hp => by
    have hNe : F_y p ≠ 0 := by rw [hFyEq p hp]; exact (hFyNeg p hp).ne
    have h1 : ContDiffAt ℝ 1 inverseHeightFlux (F_y p) := by
      have hEq : inverseHeightFlux = fun x : ℝ => -(Real.pi ^ 2 / 3) * (x⁻¹ ^ 3) := funext fun x => by
        unfold inverseHeightFlux; rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, inv_pow]
      rw [hEq]; exact contDiffAt_const.mul ((contDiffAt_id.inv hNe).pow 3)
    exact (h1.comp p (hFyCD1.contDiffAt (hΩ.mem_nhds hp))).contDiffWithinAt
  have hSchwarz (p : ℝ × ℝ) (hp : p ∈ Ω) : fderiv ℝ F_t p (0, 1) = fderiv ℝ F_y p (1, 0) := by
    have hSymm := (hF.contDiffAt (hΩ.mem_nhds hp)).isSymmSndFDerivAt (by norm_num)
    have hFD (v w : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ F q v) p w = fderiv ℝ (fderiv ℝ F) p w v := by
      have h1 := ((hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero
      have h2 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p h1.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ F) p w = _
      rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    dsimp only [F_t, F_y]; rw [hFD (1, 0) (0, 1), hFD (0, 1) (1, 0)]; exact hSymm (0, 1) (1, 0)
  have hFluxDeriv (p : ℝ × ℝ) (hp : p ∈ Ω) :
      fderiv ℝ (fun q => inverseHeightFlux (F_y q)) p (0, 1) = a p * fderiv ℝ F_y p (0, 1) := by
    have hNe : F_y p ≠ 0 := by rw [hFyEq p hp]; exact (hFyNeg p hp).ne
    have h1 := hasDerivAt_inverseHeightFlux hNe
    have h2 := ((hFyCD1.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    have h3 := (h1.hasFDerivAt.comp p h2).fderiv
    change fderiv ℝ (inverseHeightFlux ∘ F_y) p (0, 1) = _
    rw [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm]
    dsimp only [a]; rw [inv_pow, div_eq_mul_inv]
  have hTestDeriv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ Ω) (v : ℝ × ℝ) :
      ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ φ p v) ∧ HasCompactSupport (fun p => fderiv ℝ φ p v) ∧
      tsupport (fun p => fderiv ℝ φ p v) ⊆ Ω :=
    ⟨(hφ.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))).clm_apply contDiff_const,
     (hφComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ v).map_zero,
     ((closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; dsimp only; rw [h0]; simp)
       (isClosed_tsupport _)).trans (tsupport_fderiv_subset ℝ)).trans hφSub⟩
  have hTestSymm (p : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ ψ q (0, 1)) p (1, 0) = fderiv ℝ (fun q => fderiv ℝ ψ q (1, 0)) p (0, 1) := by
    have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hSymm := (hψ2.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num)
    have hFD (u₁ u₂ : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ ψ q u₁) p u₂ = fderiv ℝ (fderiv ℝ ψ) p u₂ u₁ := by
      have h1 := ((hψ2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable one_ne_zero p).hasFDerivAt
      have h2 := ((ContinuousLinearMap.apply ℝ ℝ u₁).hasFDerivAt.comp p h1).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ u₁) ∘ fderiv ℝ ψ) p u₂ = _
      rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [hFD (0, 1) (1, 0), hFD (1, 0) (0, 1)]; exact hSymm (1, 0) (0, 1)
  have hIntOfComp {g φ : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω) (hφC : Continuous φ)
      (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ Ω) : Integrable (fun p => g p * φ p) volume := by
    have hOn : IntegrableOn (fun p => g p * φ p) (tsupport φ) volume :=
      ((hg.mono hφSub).mul hφC.continuousOn).integrableOn_compact hφComp.isCompact
    refine ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport φ
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  obtain ⟨hψyCD, hψyComp, hψySub⟩ := hTestDeriv hψ hComp hSub (0, 1)
  obtain ⟨hψtCD, hψtComp, hψtSub⟩ := hTestDeriv hψ hComp hSub (1, 0)
  obtain ⟨hψytCD, hψytComp, hψytSub⟩ := hTestDeriv hψyCD hψyComp hψySub (1, 0)
  obtain ⟨hψyyCD, hψyyComp, hψyySub⟩ := hTestDeriv hψyCD hψyComp hψySub (0, 1)
  have hEL := inverseHeight_weakEL_open hΩ hF hPDE hFyNeg hψyCD hψyComp hψySub
  have hI1 := hIntOfComp hFtCD1.continuousOn hψytCD.continuous hψytComp hψytSub
  have hI2 := hIntOfComp hFluxCD1.continuousOn hψyyCD.continuous hψyyComp hψyySub
  rw [integral_add hI1 hI2] at hEL
  have hIBP1 := (ibp_open_dir hΩ hFtCD1 hψtCD hψtComp hψtSub).2
  have hIBP2 := (ibp_open_dir hΩ hFluxCD1 hψyCD hψyComp hψySub).2
  have hSwap1 : (∫ p, F_t p * fderiv ℝ (fun q => fderiv ℝ ψ q (0, 1)) p (1, 0)) =
      ∫ p, F_t p * fderiv ℝ (fun q => fderiv ℝ ψ q (1, 0)) p (0, 1) :=
    congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [hTestSymm p])
  have hSwap2 : (∫ p, fderiv ℝ F_t p (0, 1) * fderiv ℝ ψ p (1, 0)) =
      ∫ p, fderiv ℝ F_y p (1, 0) * fderiv ℝ ψ p (1, 0) :=
    congr_arg (MeasureTheory.integral volume) (funext fun p => by
      by_cases hp : p ∈ Ω
      · rw [hSchwarz p hp]
      · have h0 : fderiv ℝ ψ p (1, 0) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (1, 0)) fun h => hp (hψtSub h)
        simp [h0])
  have hSwap3 : (∫ p, fderiv ℝ (fun q => inverseHeightFlux (F_y q)) p (0, 1) * fderiv ℝ ψ p (0, 1)) =
      ∫ p, a p * fderiv ℝ F_y p (0, 1) * fderiv ℝ ψ p (0, 1) :=
    congr_arg (MeasureTheory.integral volume) (funext fun p => by
      by_cases hp : p ∈ Ω
      · rw [hFluxDeriv p hp]
      · have h0 : fderiv ℝ ψ p (0, 1) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun h => hp (hψySub h)
        simp [h0])
  have haCont : ContinuousOn a Ω :=
    continuousOn_const.div (hFyCD1.continuousOn.pow 4) fun p hp => pow_ne_zero 4 (by change F_y p ≠ 0; rw [hFyEq p hp]; exact (hFyNeg p hp).ne)
  have hFytC : ContinuousOn (fun p => fderiv ℝ F_y p (1, 0)) Ω :=
    (hFyCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have hFyyC : ContinuousOn (fun p => fderiv ℝ F_y p (0, 1)) Ω :=
    (hFyCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  have hJ1 := hIntOfComp hFytC hψtCD.continuous hψtComp hψtSub
  have hJ2 := hIntOfComp (haCont.mul hFyyC) hψyCD.continuous hψyComp hψySub
  simp only [Pi.mul_apply] at hJ2
  rw [integral_add hJ1 hJ2]
  rw [hSwap1] at hEL; rw [hSwap2] at hIBP1; rw [hSwap3] at hIBP2
  linarith only [hEL, hIBP1, hIBP2]

/-- Boundary trace slope bounds: if `c_lo ≤ -F_y ≤ c_hi` on `(0, 1) × (-1, 1)` and `F(0, y) = g y`
with `F` continuous on `[0, 1) × (-1, 1)` and `g ∈ C¹((-1, 1))`, then `c_lo ≤ -deriv g y ≤ c_hi`. -/
lemma unitHalfBox_deriv_g_bounds {c_lo c_hi : ℝ} {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hFCont : ContinuousOn F (Ico (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1))
    (hFBdry : ∀ y ∈ Ioo (-1 : ℝ) 1, F (0, y) = g y)
    (hFCD2 : ContDiffOn ℝ 2 F (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1))
    (hFyB : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi)
    (hgCD : ContDiffOn ℝ 1 g (Ioo (-1 : ℝ) 1)) :
    ∀ y ∈ Ioo (-1 : ℝ) 1, c_lo ≤ -deriv g y ∧ -deriv g y ≤ c_hi := by
  let H : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  let H_cl : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hHOpen : IsOpen H := isOpen_Ioo.prod isOpen_Ioo
  have hFyCD1 : ContDiffOn ℝ 1 (fun p => fderiv ℝ F p (0, 1)) H :=
    (hFCD2.fderiv_of_isOpen hHOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hSecBd (y₁ y₂ : ℝ) (hy₁ : y₁ ∈ Ioo (-1 : ℝ) 1) (hy₂ : y₂ ∈ Ioo (-1 : ℝ) 1) (hlt : y₁ < y₂) :
      c_lo * (y₂ - y₁) ≤ g y₁ - g y₂ ∧ g y₁ - g y₂ ≤ c_hi * (y₂ - y₁) := by
    have hForT (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        c_lo * (y₂ - y₁) ≤ F (t, y₁) - F (t, y₂) ∧ F (t, y₁) - F (t, y₂) ≤ c_hi * (y₂ - y₁) := by
      have hSeg (s : ℝ) (hs : s ∈ Icc y₁ y₂) : (t, s) ∈ H :=
        ⟨ht, ⟨hy₁.1.trans_le hs.1, hs.2.trans_lt hy₂.2⟩⟩
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y₁) (b := y₂)
        (f := fun s => F (t, s)) (f' := fun s => fderiv ℝ F (t, s) (0, 1))
        (fun s hs => by
          rw [Set.uIcc_of_le hlt.le] at hs
          have hd : HasFDerivAt F (fderiv ℝ F (t, s)) (t, s) :=
            ((hFCD2.contDiffAt (hHOpen.mem_nhds (hSeg s hs))).differentiableAt (by norm_num)).hasFDerivAt
          exact hd.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s)))
        ((hFyCD1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hSeg).intervalIntegrable_of_Icc hlt.le)
      have hI : IntervalIntegrable (fun s => -fderiv ℝ F (t, s) (0, 1)) volume y₁ y₂ :=
        ((hFyCD1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hSeg).neg).intervalIntegrable_of_Icc hlt.le
      have hNegEq : F (t, y₁) - F (t, y₂) = ∫ s in y₁..y₂, (-fderiv ℝ F (t, s) (0, 1)) := by
        rw [intervalIntegral.integral_neg, hFTC]; ring
      rw [hNegEq]
      have hPt (s : ℝ) (hs : s ∈ Icc y₁ y₂) : c_lo ≤ -fderiv ℝ F (t, s) (0, 1) ∧ -fderiv ℝ F (t, s) (0, 1) ≤ c_hi := by
        have hEq := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds (hSeg s hs))).differentiableAt (by norm_num))
        rw [← hEq]; exact hFyB (t, s) (hSeg s hs)
      constructor
      · have h1 := intervalIntegral.integral_mono_on hlt.le (intervalIntegrable_const (μ := volume) (c := c_lo)) hI
          (fun s hs => (hPt s hs).1)
        simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
      · have h2 := intervalIntegral.integral_mono_on hlt.le hI (intervalIntegrable_const (μ := volume) (c := c_hi))
          (fun s hs => (hPt s hs).2)
        simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h2
    have hSeq (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : Tendsto (fun n : ℕ => F (1 / ((n + 2 : ℕ) : ℝ), y)) atTop (𝓝 (g y)) := by
      rw [← hFBdry y hy]
      have h0 : Tendsto (fun n : ℕ => ((1 / ((n + 2 : ℕ) : ℝ)), y)) atTop (𝓝[H_cl] (0, y)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).prodMk_nhds tendsto_const_nhds)
          (Eventually.of_forall fun n => ⟨⟨by positivity, by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < n + 2)⟩, hy⟩)
      exact (hFCont (0, y) ⟨⟨le_rfl, zero_lt_one⟩, hy⟩).tendsto.comp h0
    have hTIn (n : ℕ) : 1 / ((n + 2 : ℕ) : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < n + 2)⟩
    have hDiffLim := (hSeq y₁ hy₁).sub (hSeq y₂ hy₂)
    exact ⟨ge_of_tendsto' hDiffLim fun n => (hForT _ (hTIn n)).1,
      le_of_tendsto' hDiffLim fun n => (hForT _ (hTIn n)).2⟩
  intro y hy
  have hgD : HasDerivAt g (deriv g y) y :=
    ((hgCD.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt one_ne_zero).hasDerivAt
  have hSlope : Tendsto (fun h : ℝ => (g (y + h) - g y) / h) (𝓝[>] 0) (𝓝 (deriv g y)) := by
    simpa [slope_def_field, div_eq_inv_mul] using hgD.tendsto_slope_zero_right
  have hEv : ∀ᶠ h : ℝ in 𝓝[>] 0, c_lo ≤ -((g (y + h) - g y) / h) ∧ -((g (y + h) - g y) / h) ≤ c_hi := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hy.2)] with h ⟨hhPos, hhLt⟩
    have hyh : y + h ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith only [hy.1, hhPos], by linarith only [hhLt]⟩
    have hB := hSecBd y (y + h) hy hyh (by linarith only [hhPos])
    rw [add_sub_cancel_left] at hB
    have hEq : -((g (y + h) - g y) / h) = (g y - g (y + h)) / h := by ring
    rw [hEq, le_div_iff₀ hhPos, div_le_iff₀ hhPos]
    exact hB
  exact ⟨ge_of_tendsto hSlope.neg (hEv.mono fun _ h => h.1), le_of_tendsto hSlope.neg (hEv.mono fun _ h => h.2)⟩

/-- Exact degree-2 boundary Taylor coefficient `h₂(y) := -π² (g'(y))⁻⁴ g''(y)` ensuring
`(g(y) + (1/2) t² h₂(y))_tt + ∂_y(Φ(g'(y))) = 0` identically! -/
def boundaryH2 (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  -(Real.pi ^ 2) * (deriv g y)⁻¹ ^ 4 * iteratedDeriv 2 g y

lemma iterY_of_y_only (f : ℝ → ℝ) (j : ℕ) (p : ℝ × ℝ) :
    iterY (fun q => f q.2) j p = iteratedDeriv j f p.2 := by
  induction j generalizing p with
  | zero => simp [iterY, iteratedDeriv_zero]
  | succ k ih =>
    simp only [iterY_succ, iteratedDeriv_succ]
    exact congr_arg (fun h => deriv h p.2) (funext fun s => ih (p.1, s))

lemma iteratedDeriv_add_shift (f : ℝ → ℝ) (m j : ℕ) :
    iteratedDeriv j (iteratedDeriv m f) = iteratedDeriv (j + m) f := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, show k + 1 + m = (k + m) + 1 by omega, iteratedDeriv_succ]

/-- Uniform `ContDiffOn` and `IsTangentialJet` bounds for `boundaryH2 g` of ANY order `K ≥ 2`
from `g ∈ C^{K+3}((-1, 1))`, with constant `C_h2` depending ONLY on `(c_lo, B, K)`. -/
lemma unitHalfBox_h2_jet {c_lo B : ℝ} (hclo : 0 < c_lo) (hB : 0 ≤ B) (K : ℕ) :
    ∃ C_h2 : ℝ, 0 < C_h2 ∧ ∀ {g : ℝ → ℝ},
      ContDiffOn ℝ (K + 3 : ℕ) g (Ioo (-1 : ℝ) 1) →
      (∀ y ∈ Ioo (-1 : ℝ) 1, c_lo ≤ -deriv g y) →
      (∀ j : ℕ, 1 ≤ j → j ≤ K + 3 → ∀ y ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv j g y| ≤ B) →
      ContDiffOn ℝ (K + 1 : ℕ) (boundaryH2 g) (Ioo (-1 : ℝ) 1) ∧
      (∀ α : ℝ, 0 < α → α ≤ 1 →
        IsTangentialJet (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) K α C_h2 (fun p => boundaryH2 g p.2)) := by
  let B₂ : ℝ := 2 * B
  let C_inv : ℝ := invJetBound K c_lo B₂
  let C_inv2 : ℝ := (2 : ℝ) ^ (K + 1) * C_inv * C_inv
  let C_inv4 : ℝ := (2 : ℝ) ^ (K + 1) * C_inv2 * C_inv2
  let C_prod : ℝ := (2 : ℝ) ^ (K + 1) * C_inv4 * B₂
  let C_h2 : ℝ := Real.pi ^ 2 * C_prod + 1
  have hB₂NN : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hCinvNN : 0 ≤ C_inv := invJetBound_nonneg K hclo hB₂NN
  have hCinv2NN : 0 ≤ C_inv2 := by dsimp only [C_inv2]; positivity
  have hCinv4NN : 0 ≤ C_inv4 := by dsimp only [C_inv4]; positivity
  have hCprodNN : 0 ≤ C_prod := by dsimp only [C_prod]; positivity
  refine ⟨C_h2, by dsimp only [C_h2]; positivity, fun {g} hgCD hgLo hgB => ?_⟩
  have hIterCD (m : ℕ) (hm : m ≤ K + 3) : ContDiffOn ℝ (K + 3 - m : ℕ) (iteratedDeriv m g) (Ioo (-1 : ℝ) 1) := by
    induction m with
    | zero => simpa using hgCD
    | succ r ih =>
      have hPrev := ih (by omega)
      have hCast : ((K + 3 - (r + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((K + 3 - r : ℕ) : WithTop ℕ∞) := by norm_cast <;> omega
      simpa only [iteratedDeriv_succ] using hPrev.deriv_of_isOpen isOpen_Ioo hCast
  have hg1CD : ContDiffOn ℝ (K + 1 : ℕ) (deriv g) (Ioo (-1 : ℝ) 1) := by
    have h := (hIterCD 1 (by omega)).of_le (by norm_cast <;> omega : ((K + 1 : ℕ) : WithTop ℕ∞) ≤ ((K + 3 - 1 : ℕ) : WithTop ℕ∞))
    simpa only [iteratedDeriv_one] using h
  have hg2CD : ContDiffOn ℝ (K + 1 : ℕ) (iteratedDeriv 2 g) (Ioo (-1 : ℝ) 1) :=
    hIterCD 2 (by omega)
  have hh2CD : ContDiffOn ℝ (K + 1 : ℕ) (boundaryH2 g) (Ioo (-1 : ℝ) 1) := by
    refine (contDiffOn_const.mul ((hg1CD.inv fun y hy => ?_).pow 4)).mul hg2CD
    have hNeg : deriv g y < 0 := by linarith only [hclo, hgLo y hy]
    exact hNeg.ne
  refine ⟨hh2CD, fun α hαPos hαLe1 => ?_⟩
  let U : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hUOpen : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hDiam : ∀ p ∈ U, ∀ q ∈ U, dist p q ≤ 2 := fun p hp q hq => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
    exact ⟨⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩,
      ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩⟩
  have hPow2Le : (2 : ℝ) ^ (1 - α) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hαPos])
      _ = 2 := Real.rpow_one 2
  have hJetG1 : IsTangentialJet U K α B₂ (fun p => deriv g p.2) := by
    have h1 := IsTangentialJet.of_y_only (U := U) (y₁ := -1) (y₂ := 1) (D_U := 2) (m := K)
      hαPos hαLe1 hB one_le_two (fun _ hp => hp.2) hDiam
      (by simpa only [iteratedDeriv_one] using (hIterCD 1 (by omega)).of_le (by norm_cast <;> omega))
      (fun j hj y hy => by
        rw [← iteratedDeriv_one, iteratedDeriv_add_shift]; exact hgB (j + 1) (by omega) (by omega) y hy)
    exact h1.mono_const (by dsimp only [B₂]; nlinarith only [hB, hPow2Le])
  have hJetG2 : IsTangentialJet U K α B₂ (fun p => iteratedDeriv 2 g p.2) := by
    have h1 := IsTangentialJet.of_y_only (U := U) (y₁ := -1) (y₂ := 1) (D_U := 2) (m := K)
      hαPos hαLe1 hB one_le_two (fun _ hp => hp.2) hDiam
      (hIterCD 2 (by omega))
      (fun j hj y hy => by rw [iteratedDeriv_add_shift]; exact hgB (j + 2) (by omega) (by omega) y hy)
    exact h1.mono_const (by dsimp only [B₂]; nlinarith only [hB, hPow2Le])
  have hJetInv : IsTangentialJet U K α C_inv (fun p => (deriv g p.2)⁻¹) :=
    tangentialJet_inv hUOpen hB₂NN hclo hJetG1 fun p hp => by
      have hNeg : deriv g p.2 < 0 := by linarith only [hclo, hgLo p.2 hp.2]
      rw [abs_of_neg hNeg]; exact hgLo p.2 hp.2
  have hJetInv2 : IsTangentialJet U K α C_inv2 (fun p => (deriv g p.2)⁻¹ * (deriv g p.2)⁻¹) :=
    hJetInv.mul hUOpen hCinvNN hCinvNN hJetInv
  have hJetInv4 : IsTangentialJet U K α C_inv4 (fun p => (deriv g p.2)⁻¹ ^ 4) :=
    (hJetInv2.mul hUOpen hCinv2NN hCinv2NN hJetInv2).congr hUOpen (g₂ := fun p => (deriv g p.2)⁻¹ ^ 4) fun _ _ => by ring
  have hJetProd : IsTangentialJet U K α C_prod (fun p => (deriv g p.2)⁻¹ ^ 4 * iteratedDeriv 2 g p.2) :=
    hJetInv4.mul hUOpen hCinv4NN hB₂NN hJetG2
  have hJetH2 : IsTangentialJet U K α (Real.pi ^ 2 * C_prod) (fun p => boundaryH2 g p.2) := by
    have h := (hJetProd.const_mul hUOpen (-(Real.pi ^ 2))).congr hUOpen (g₂ := fun p => boundaryH2 g p.2)
      fun _ _ => by unfold boundaryH2; ring
    rwa [abs_neg, abs_of_nonneg (sq_nonneg Real.pi)] at h
  exact hJetH2.mono_const (by dsimp only [C_h2]; linarith)

private lemma p1_fderiv {g h₂ : ℝ → ℝ} {p : ℝ × ℝ}
    (hgD : HasDerivAt g (deriv g p.2) p.2) (hh2D : HasDerivAt h₂ (deriv h₂ p.2) p.2) :
    fderiv ℝ (fun q : ℝ × ℝ => g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * h₂ q.2) p (1, 0) = p.1 * h₂ p.2 ∧
    fderiv ℝ (fun q : ℝ × ℝ => g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * h₂ q.2) p (0, 1) =
      deriv g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * deriv h₂ p.2 := by
  have hD1 := hgD.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hD2 := (((hasDerivAt_pow 2 p.1).const_mul (1 / 2 : ℝ)).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p)))
  have hD3 := hh2D.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hTot := hD1.add (hD2.mul hD3)
  have hEq : fderiv ℝ (fun q : ℝ × ℝ => g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * h₂ q.2) p = _ := hTot.fderiv
  rw [hEq]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul]
  exact ⟨by ring, by ring⟩

private lemma shift_diffQuot_fderiv {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {h : ℝ}
    (hd1 : HasFDerivAt U (fderiv ℝ U (p.1, p.2 + h)) (p.1, p.2 + h))
    (hd2 : HasFDerivAt U (fderiv ℝ U p) p) (v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (U (q.1, q.2 + h) - U q) / h) p v =
    (fderiv ℝ U (p.1, p.2 + h) v - fderiv ℝ U p v) / h := by
  have hdShift := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).add_const h)
  have hDiff := ((hd1.comp p hdShift).sub hd2).const_smul h⁻¹
  have hEq : (fun q : ℝ × ℝ => (U (q.1, q.2 + h) - U q) / h) =
      h⁻¹ • ((U ∘ fun x : ℝ × ℝ => (x.1, x.2 + h)) - U) := funext fun q => by
    simp [div_eq_inv_mul]
  rw [hEq, hDiff.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [show (v.1, v.2) = v from rfl, div_eq_inv_mul]

set_option maxHeartbeats 800000 in
/-- **Difference-Quotient Widman Step on the Unit Half-Box (`unitHalfBox_U_diffQuotient_step`)**:
for `U(t, y) := F(t, y) - (g y + (1/2) t² boundaryH2 g y)` and any `0 < h < 1/16`, the reflected
tangential difference quotient `oddRefl w_h` satisfies a two-sided split-plane weak elliptic PDE
on `ball 0 (7/8)` with `h`-independent Dirichlet energy bound `E_big` on `ball 0 (3/4)` and
`h`-independent global `C^{0, α₀}` Hölder bound `H_W` on `ball 0 (1/2)`! -/
private theorem unitHalfBox_U_diffQuotient_step {c_lo c_hi M_t B : ℝ}
    (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) (hMt : 0 ≤ M_t) (hB : 0 ≤ B) :
    let lam : ℝ := Real.pi ^ 2 / c_hi ^ 4
    let Lam : ℝ := Real.pi ^ 2 / c_lo ^ 4
    let α₀ : ℝ := splitWidmanExp lam Lam
    ∃ E_big M_w0 H_W : ℝ, 0 < E_big ∧ 0 < M_w0 ∧ 0 < H_W ∧ 0 < α₀ ∧ α₀ ≤ 1 / 2 ∧
    ∀ {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ},
      ContinuousOn F (Ico (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) →
      (∀ y ∈ Ioo (-1 : ℝ) 1, F (0, y) = g y) →
      ContDiffOn ℝ 2 F (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, SatisfiesInverseHeightEquation F p) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, |fderiv ℝ F p (1, 0)| ≤ M_t) →
      ContDiffOn ℝ 5 g (Ioo (-1 : ℝ) 1) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ y ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv j g y| ≤ B) →
      let U : ℝ × ℝ → ℝ := fun p => F p - (g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * boundaryH2 g p.2)
      ∀ {h : ℝ}, 0 < h → h < 1 / 16 →
        let w_h : ℝ × ℝ → ℝ := fun p => (U (p.1, p.2 + h) - U p) / h
        (∀ p ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2), |oddRefl w_h p| ≤ M_w0) ∧
        (∀ p ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2), ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2),
          |oddRefl w_h p - oddRefl w_h q| ≤ H_W * dist p q ^ α₀) ∧
        (∫ p in {q : ℝ × ℝ | q ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2) ∧ 0 < q.1},
          ((fderiv ℝ w_h p (1, 0)) ^ 2 + (fderiv ℝ w_h p (0, 1)) ^ 2)) ≤ E_big := by
  intro lam Lam α₀
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  have hlamPos : 0 < lam := by dsimp only [lam]; positivity
  have hLamPos : 0 < Lam := by dsimp only [Lam]; positivity
  have hlamLeLam : lam ≤ Lam := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hclo 4) (pow_le_pow_left₀ hclo.le hchi 4)
  obtain ⟨C_h2, hCh2Pos, hH2Jet⟩ := unitHalfBox_h2_jet hclo hB 2
  let M_w0 : ℝ := c_hi + B + C_h2 + 1
  let M_R : ℝ := 2 * Lam * B + (1 / 2 : ℝ) * Lam * C_h2 + 1
  let E_big : ℝ :=
    (360 * max 1 Lam / min 1 lam) / (1 / 16 : ℝ) ^ 2 * (4 * (13 / 16 : ℝ) ^ 2 * M_w0 ^ 2) +
    (4 * (1 + lam⁻¹) / min 1 lam) * (4 * (13 / 16 : ℝ) ^ 2 * M_R ^ 2) + 1
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlamPos
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  have hMw0Pos : 0 < M_w0 := by dsimp only [M_w0]; positivity
  have hMRPos : 0 < M_R := by dsimp only [M_R]; positivity
  have hEbigPos : 0 < E_big := by dsimp only [E_big]; positivity
  -- Widman exponent and global Hölder constant on `ball 0 (1/2)` with `R_pad = 1/4`:
  let C_wid : ℝ := splitWidmanConst lam Lam
  let B_f : ℝ := splitWidmanRhsCoeff lam Lam M_R
  have hα₀Pos : 0 < α₀ := by
    have hKcGe1 : (1 : ℝ) ≤ (360 * max 1 Lam / min 1 lam) * 6400 := by
      have h1 : (360 : ℝ) ≤ 360 * max 1 Lam / min 1 lam := by
        rw [le_div_iff₀ hMinPos]; nlinarith only [le_max_left (1 : ℝ) Lam, min_le_left (1 : ℝ) lam]
      linarith only [h1]
    have hKcPos : (0 : ℝ) < (360 * max 1 Lam / min 1 lam) * 6400 := zero_lt_one.trans_le hKcGe1
    have hθPos : 0 < ((360 * max 1 Lam / min 1 lam) * 6400) / (1 + (360 * max 1 Lam / min 1 lam) * 6400) := by positivity
    have hθLt1 : ((360 * max 1 Lam / min 1 lam) * 6400) / (1 + (360 * max 1 Lam / min 1 lam) * 6400) < 1 :=
      (div_lt_one (by linarith only [hKcPos])).mpr (by linarith only [hKcPos])
    exact div_pos (Real.log_pos (one_lt_inv_iff₀.mpr ⟨hθPos, hθLt1⟩)) (mul_pos two_pos (Real.log_pos one_lt_two))
  have hα₀Le : α₀ ≤ 1 / 2 := by
    have hKcGe1 : (1 : ℝ) ≤ (360 * max 1 Lam / min 1 lam) * 6400 := by
      have h1 : (360 : ℝ) ≤ 360 * max 1 Lam / min 1 lam := by
        rw [le_div_iff₀ hMinPos]; nlinarith only [le_max_left (1 : ℝ) Lam, min_le_left (1 : ℝ) lam]
      linarith only [h1]
    have hKcPos : (0 : ℝ) < (360 * max 1 Lam / min 1 lam) * 6400 := zero_lt_one.trans_le hKcGe1
    have hθPos : 0 < ((360 * max 1 Lam / min 1 lam) * 6400) / (1 + (360 * max 1 Lam / min 1 lam) * 6400) := by positivity
    have hθGe : (1 / 2 : ℝ) ≤ ((360 * max 1 Lam / min 1 lam) * 6400) / (1 + (360 * max 1 Lam / min 1 lam) * 6400) := by
      rw [div_le_div_iff₀ two_pos (by linarith only [hKcPos])]; linarith only [hKcGe1]
    have hInvLe : (((360 * max 1 Lam / min 1 lam) * 6400) / (1 + (360 * max 1 Lam / min 1 lam) * 6400))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hθPos two_pos]; norm_num; exact hθGe
    have hLog := Real.log_le_log (inv_pos.mpr hθPos) hInvLe
    have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    change Real.log _ / (2 * Real.log 2) ≤ 1 / 2
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith only [hLog]
  let H_loc : ℝ := C_wid * Real.sqrt (E_big + B_f * (1 / 4 : ℝ) ^ 2) * (1 / 4 : ℝ) ^ (-α₀)
  let H_W : ℝ := max (max H_loc 0) (2 * M_w0 / (1 / 8 : ℝ) ^ α₀) + 1
  refine ⟨E_big, M_w0, H_W, hEbigPos, hMw0Pos, by dsimp only [H_W]; positivity, hα₀Pos, hα₀Le, ?_⟩
  intro F g hFCont hFBdry hFCD2 hFPDE hFyB hFtB hgCD hgB U h hhPos hhLt w_h
  let H : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  let H_cl : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hHOpen : IsOpen H := isOpen_Ioo.prod isOpen_Ioo
  have hgCD1 : ContDiffOn ℝ 1 g (Ioo (-1 : ℝ) 1) := hgCD.of_le (by norm_cast)
  have hgDerivB := unitHalfBox_deriv_g_bounds hFCont hFBdry hFCD2 hFyB hgCD1
  obtain ⟨hh2CD, hh2Jet⟩ := hH2Jet hgCD (fun y hy => (hgDerivB y hy).1) hgB
  have hh2Jet1 := hh2Jet 1 zero_lt_one le_rfl
  have hh2Bd (j : ℕ) (hj : j ≤ 2) (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : |iteratedDeriv j (boundaryH2 g) y| ≤ C_h2 := by
    have h1 := hh2Jet1.bound j hj (0, y) ⟨⟨by norm_num, by norm_num⟩, hy⟩
    rwa [iterY_of_y_only] at h1
  -- Properties of `P₁(t, y) := g y + (1/2) t² h₂(y)` and `U = F - P₁`:
  let h₂ : ℝ → ℝ := boundaryH2 g
  let P₁ : ℝ × ℝ → ℝ := fun p => g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * h₂ p.2
  have hP₁CD2 : ContDiffOn ℝ 2 P₁ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
    have h1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => g p.2) (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :=
      (hgCD.of_le (by norm_cast)).comp contDiffOn_snd fun p (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) => hp.2
    have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => h₂ p.2) (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :=
      (hh2CD.of_le (by norm_cast)).comp contDiffOn_snd fun p (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) => hp.2
    exact h1.add ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul h2)
  have hP₁Cont : ContinuousOn P₁ H_cl :=
    hP₁CD2.continuousOn.mono fun p hp => ⟨⟨by linarith only [hp.1.1], hp.1.2⟩, hp.2⟩
  have hUCont : ContinuousOn U H_cl := hFCont.sub hP₁Cont
  have hU0 (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : U (0, y) = 0 := by
    dsimp only [U]; rw [hFBdry y hy]; ring
  have hHSubBox : H ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun p hp => ⟨⟨by linarith only [hp.1.1], hp.1.2⟩, hp.2⟩
  have hUCD2 : ContDiffOn ℝ 2 U H := hFCD2.sub (hP₁CD2.mono hHSubBox)
  have hP₁FD (p : ℝ × ℝ) (hp : p.2 ∈ Ioo (-1 : ℝ) 1) :
      fderiv ℝ P₁ p (1, 0) = p.1 * h₂ p.2 ∧
      fderiv ℝ P₁ p (0, 1) = deriv g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * deriv h₂ p.2 :=
    p1_fderiv (((hgCD1.contDiffAt (isOpen_Ioo.mem_nhds hp)).differentiableAt one_ne_zero).hasDerivAt)
      ((((hh2CD.of_le (by norm_cast)).contDiffAt (isOpen_Ioo.mem_nhds hp)).differentiableAt one_ne_zero).hasDerivAt)
  have hUFD (p : ℝ × ℝ) (hp : p ∈ H) :
      fderiv ℝ U p (1, 0) = fderiv ℝ F p (1, 0) - p.1 * h₂ p.2 ∧
      fderiv ℝ U p (0, 1) = fderiv ℝ F p (0, 1) - (deriv g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * deriv h₂ p.2) := by
    have h1 := ((hFCD2.contDiffAt (hHOpen.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 := ((hP₁CD2.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hHSubBox hp))).differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (F - P₁) p (1, 0) = _ ∧ fderiv ℝ (F - P₁) p (0, 1) = _
    rw [(h1.sub h2).fderiv]
    simp only [ContinuousLinearMap.sub_apply, (hP₁FD p hp.2).1, (hP₁FD p hp.2).2, and_self]
  -- Exact weak EL equation for `U`: `∫ (U_t ψ_t + (Φ(F_y) - Φ(g'(y))) ψ_y) = 0` on `H`!
  have hUWeakEL {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ H) :
      (∫ p : ℝ × ℝ, (fderiv ℝ U p (1, 0) * fderiv ℝ ψ p (1, 0) +
        (inverseHeightFlux (fderiv ℝ F p (0, 1)) - inverseHeightFlux (deriv g p.2)) * fderiv ℝ ψ p (0, 1))) = 0 := by
    have hFEL := inverseHeight_weakEL_open hHOpen hFCD2 hFPDE
      (fun p hp => by linarith only [hclo, (hFyB p hp).1]) hψ hComp hSub
    have hP1tCD1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.1 * h₂ p.2) H :=
      contDiffOn_fst.mul ((hh2CD.of_le (by norm_cast)).comp contDiffOn_snd fun p (hp : p ∈ H) => hp.2)
    have hFluxGCD1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => inverseHeightFlux (deriv g p.2)) H := fun p hp => by
      have hNe : deriv g p.2 ≠ 0 := by linarith only [hclo, (hgDerivB p.2 hp.2).1]
      have h1 : ContDiffAt ℝ 1 inverseHeightFlux (deriv g p.2) := by
        have hEq : inverseHeightFlux = fun x : ℝ => -(Real.pi ^ 2 / 3) * (x⁻¹ ^ 3) := funext fun x => by
          unfold inverseHeightFlux; rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, inv_pow]
        rw [hEq]; exact contDiffAt_const.mul ((contDiffAt_id.inv hNe).pow 3)
      have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => deriv g q.2) p :=
        ((hgCD.of_le (by norm_cast)).deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞)) (by norm_num)).contDiffAt
          (isOpen_Ioo.mem_nhds hp.2) |>.comp p contDiffAt_snd
      exact (h1.comp p h2).contDiffWithinAt
    have hIBP1 := (ibp_open_dir hHOpen hP1tCD1 hψ hComp hSub).1
    have hIBP2 := (ibp_open_dir hHOpen hFluxGCD1 hψ hComp hSub).2
    have hCancel : (∫ p, fderiv ℝ (fun q => q.1 * h₂ q.2) p (1, 0) * ψ p) +
        (∫ p, fderiv ℝ (fun q => inverseHeightFlux (deriv g q.2)) p (0, 1) * ψ p) = 0 := by
      have hIntComp {f' : ℝ × ℝ → ℝ} (hf' : ContinuousOn f' H) : Integrable (fun p => f' p * ψ p) volume := by
        have hOn : IntegrableOn (fun p => f' p * ψ p) (tsupport ψ) volume :=
          ((hf'.mono hSub).mul hψ.continuous.continuousOn).integrableOn_compact hComp.isCompact
        refine ((integrable_indicator_iff (isClosed_tsupport ψ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
        by_cases hp : p ∈ tsupport ψ
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
      have hI1 := hIntComp ((hP1tCD1.continuousOn_fderiv_of_isOpen hHOpen le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ)))))
      have hI2 := hIntComp ((hFluxGCD1.continuousOn_fderiv_of_isOpen hHOpen le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ)))))
      rw [← integral_add hI1 hI2]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ H
      · have hD1 : fderiv ℝ (fun q : ℝ × ℝ => q.1 * h₂ q.2) p (1, 0) = h₂ p.2 := by
          have hd := ((hP1tCD1.contDiffAt (hHOpen.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
          have h1 := (hd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
          have h2 : deriv (fun s : ℝ => s * h₂ p.2) p.1 = h₂ p.2 :=
            (((hasDerivAt_id p.1).mul_const (h₂ p.2)).deriv).trans (one_mul _)
          exact h1.symm.trans h2
        have hD2 : fderiv ℝ (fun q : ℝ × ℝ => inverseHeightFlux (deriv g q.2)) p (0, 1) = -h₂ p.2 := by
          have hNe : deriv g p.2 ≠ 0 := by linarith only [hclo, (hgDerivB p.2 hp.2).1]
          have hd := ((hFluxGCD1.contDiffAt (hHOpen.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
          have h1 := (hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
          have hg2D : HasDerivAt (deriv g) (iteratedDeriv 2 g p.2) p.2 := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
            exact (((hgCD.of_le (by norm_cast)).deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞)) (by norm_num)).contDiffAt
              (isOpen_Ioo.mem_nhds hp.2)).differentiableAt one_ne_zero |>.hasDerivAt
          have h2 := ((hasDerivAt_inverseHeightFlux hNe).comp p.2 hg2D).deriv
          have hEq : fderiv ℝ (fun q => inverseHeightFlux (deriv g q.2)) p (0, 1) =
              Real.pi ^ 2 * (deriv g p.2)⁻¹ ^ 4 * iteratedDeriv 2 g p.2 := h1.symm.trans h2
          rw [hEq]; dsimp only [h₂, boundaryH2]; ring
        dsimp only; rw [hD1, hD2]; simp
      · have h0 : ψ p = 0 := image_eq_zero_of_notMem_tsupport fun hT => hp (hSub hT)
        simp [h0]
    have hP1EL : (∫ p, p.1 * h₂ p.2 * fderiv ℝ ψ p (1, 0)) +
        (∫ p, inverseHeightFlux (deriv g p.2) * fderiv ℝ ψ p (0, 1)) = 0 := by
      linarith only [hIBP1, hIBP2, hCancel]
    have hIntOfComp {f' φ : ℝ × ℝ → ℝ} (hf' : ContinuousOn f' H) (hφC : Continuous φ)
        (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ H) : Integrable (fun p => f' p * φ p) volume := by
      have hOn : IntegrableOn (fun p => f' p * φ p) (tsupport φ) volume :=
        ((hf'.mono hφSub).mul hφC.continuousOn).integrableOn_compact hφComp.isCompact
      refine ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ tsupport φ
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
    obtain ⟨hψtC, hψtComp, hψtSub⟩ := test_dir_props hψ hComp hSub (1, 0)
    obtain ⟨hψyC, hψyComp, hψySub⟩ := test_dir_props hψ hComp hSub (0, 1)
    have hIFt := hIntOfComp ((hFCD2.continuousOn_fderiv_of_isOpen hHOpen (by norm_num)).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ)))))
      hψtC hψtComp hψtSub
    have hIFyC : ContinuousOn (fun p => inverseHeightFlux (fderiv ℝ F p (0, 1))) H := fun p hp => by
      have hEq : fderiv ℝ F p (0, 1) = inverseHeightPartialY F p :=
        (inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds hp)).differentiableAt (by norm_num))).symm
      have hNe : fderiv ℝ F p (0, 1) ≠ 0 := by rw [hEq]; linarith only [hclo, (hFyB p hp).1]
      have h1 : ContinuousAt inverseHeightFlux (fderiv ℝ F p (0, 1)) := by
        have hF : inverseHeightFlux = fun x : ℝ => -(Real.pi ^ 2 / 3) * (x⁻¹ ^ 3) := funext fun x => by
          unfold inverseHeightFlux; rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, inv_pow]
        rw [hF]; exact continuousAt_const.mul ((continuousAt_id.inv₀ hNe).pow 3)
      have hFyAt : ContinuousAt (fun q => fderiv ℝ F q (0, 1)) p :=
        ((hFCD2.continuousOn_fderiv_of_isOpen hHOpen (by norm_num)).clm_apply
          (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).continuousAt (hHOpen.mem_nhds hp)
      exact (ContinuousAt.comp (f := fun q => fderiv ℝ F q (0, 1)) h1 hFyAt).continuousWithinAt
    have hIFlux := hIntOfComp hIFyC hψyC hψyComp hψySub
    have hIP1 := hIntOfComp hP1tCD1.continuousOn hψtC hψtComp hψtSub
    have hIFluxG := hIntOfComp hFluxGCD1.continuousOn hψyC hψyComp hψySub
    rw [integral_add hIFt hIFlux] at hFEL
    have hIFSum : Integrable (fun p => fderiv ℝ F p (1, 0) * fderiv ℝ ψ p (1, 0) +
        inverseHeightFlux (fderiv ℝ F p (0, 1)) * fderiv ℝ ψ p (0, 1)) volume := hIFt.add hIFlux
    have hIPSum : Integrable (fun p => p.1 * h₂ p.2 * fderiv ℝ ψ p (1, 0) +
        inverseHeightFlux (deriv g p.2) * fderiv ℝ ψ p (0, 1)) volume := hIP1.add hIFluxG
    have hSubInt : (∫ p, (fderiv ℝ U p (1, 0) * fderiv ℝ ψ p (1, 0) +
        (inverseHeightFlux (fderiv ℝ F p (0, 1)) - inverseHeightFlux (deriv g p.2)) * fderiv ℝ ψ p (0, 1))) =
        ((∫ p, fderiv ℝ F p (1, 0) * fderiv ℝ ψ p (1, 0)) + (∫ p, inverseHeightFlux (fderiv ℝ F p (0, 1)) * fderiv ℝ ψ p (0, 1))) -
        ((∫ p, p.1 * h₂ p.2 * fderiv ℝ ψ p (1, 0)) + (∫ p, inverseHeightFlux (deriv g p.2) * fderiv ℝ ψ p (0, 1))) := by
      rw [← integral_add hIFt hIFlux, ← integral_add hIP1 hIFluxG, ← integral_sub hIFSum hIPSum]
      refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
      by_cases hp : p ∈ H
      · rw [(hUFD p hp).1]; ring
      · have h0t : fderiv ℝ ψ p (1, 0) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (1, 0)) fun hT => hp (hψtSub hT)
        have h0y : fderiv ℝ ψ p (0, 1) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun hT => hp (hψySub hT)
        simp [h0t, h0y]
    rw [hSubInt, hFEL, hP1EL, sub_self]
  -- Now set up `w_h`, `a_h`, `R_h` on `Ω_h := Metric.ball 0 (7/8)`!
  let Ω_h : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) (7 / 8)
  have hΩhOpen : IsOpen Ω_h := Metric.isOpen_ball
  have hΩhSymm : ∀ p ∈ Ω_h, (-p.1, p.2) ∈ Ω_h := fun p hp => by
    simpa only [Ω_h, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, abs_neg] using hp
  have hInH {p : ℝ × ℝ} (hp : p ∈ Ω_h) (hpP : 0 < p.1) : p ∈ H ∧ (p.1, p.2 + h) ∈ H := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, max_lt_iff] at hp
    have h1 := abs_lt.mp hp.1; have h2 := abs_lt.mp hp.2
    exact ⟨⟨⟨hpP, by linarith only [h1.2]⟩, ⟨by linarith only [h2.1], by linarith only [h2.2]⟩⟩,
      ⟨⟨hpP, by linarith only [h1.2]⟩, ⟨by linarith only [h2.1, hhPos], by linarith only [h2.2, hhLt]⟩⟩⟩
  have hInHcl {p : ℝ × ℝ} (hp : p ∈ Ω_h) (hpNN : 0 ≤ p.1) : p ∈ H_cl ∧ (p.1, p.2 + h) ∈ H_cl := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, max_lt_iff] at hp
    have h1 := abs_lt.mp hp.1; have h2 := abs_lt.mp hp.2
    exact ⟨⟨⟨hpNN, by linarith only [h1.2]⟩, ⟨by linarith only [h2.1], by linarith only [h2.2]⟩⟩,
      ⟨⟨hpNN, by linarith only [h1.2]⟩, ⟨by linarith only [h2.1, hhPos], by linarith only [h2.2, hhLt]⟩⟩⟩
  let a_h (p : ℝ × ℝ) : ℝ := inverseHeightSecant (fderiv ℝ F (p.1, p.2 + h) (0, 1)) (fderiv ℝ F p (0, 1))
  let R_h (p : ℝ × ℝ) : ℝ :=
    (inverseHeightFlux (deriv g (p.2 + h)) - inverseHeightFlux (deriv g p.2)) / h -
    a_h p * ((deriv g (p.2 + h) - deriv g p.2) / h) -
    (1 / 2 : ℝ) * p.1 ^ 2 * a_h p * ((deriv h₂ (p.2 + h) - deriv h₂ p.2) / h)
  -- Bounds on `a_h`, `R_h`, `w_h`, `∇w_h` on `Ω_h ∩ {t > 0}`:
  have ha_hBounds (p : ℝ × ℝ) (hp : p ∈ Ω_h) (hpP : 0 < p.1) : lam ≤ a_h p ∧ a_h p ≤ Lam := by
    obtain ⟨h1, h2⟩ := hInH hp hpP
    have he1 := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds h2)).differentiableAt (by norm_num))
    have he2 := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds h1)).differentiableAt (by norm_num))
    dsimp only [a_h]; rw [← he1, ← he2]
    exact inverseHeightSecant_bounds hclo (hFyB _ h2).1 (hFyB _ h2).2 (hFyB _ h1).1 (hFyB _ h1).2
  have h1D_MVT {φ : ℝ → ℝ} {Mφ : ℝ} (hMφ : 0 ≤ Mφ) (hφCD : ContDiffOn ℝ 1 φ (Ioo (-1 : ℝ) 1))
      (hφBd : ∀ y ∈ Ioo (-1 : ℝ) 1, |deriv φ y| ≤ Mφ) {y : ℝ} (hy1 : y ∈ Ioo (-1 : ℝ) 1) (hy2 : y + h ∈ Ioo (-1 : ℝ) 1) :
      |(φ (y + h) - φ y) / h| ≤ Mφ := by
    have hSeg (s : ℝ) (hs : s ∈ Icc y (y + h)) : s ∈ Ioo (-1 : ℝ) 1 := ⟨hy1.1.trans_le hs.1, hs.2.trans_lt hy2.2⟩
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := y + h)
      (fun s hs => by
        rw [Set.uIcc_of_le (by linarith only [hhPos])] at hs
        exact ((hφCD.contDiffAt (isOpen_Ioo.mem_nhds (hSeg s hs))).differentiableAt one_ne_zero).hasDerivAt)
      (((hφCD.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hSeg).intervalIntegrable_of_Icc (by linarith only [hhPos]))
    rw [← hFTC, abs_div, abs_of_pos hhPos, div_le_iff₀ hhPos]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith only [hhPos])).trans ?_
    have hI : IntervalIntegrable (fun s => |deriv φ s|) volume y (y + h) :=
      (((hφCD.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hSeg).abs).intervalIntegrable_of_Icc (by linarith only [hhPos])
    have hM := intervalIntegral.integral_mono_on (by linarith only [hhPos]) hI (intervalIntegrable_const (μ := volume) (c := Mφ))
      fun s hs => hφBd s (hSeg s hs)
    simpa only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm] using hM
  have hRhBd (p : ℝ × ℝ) (hp : p ∈ Ω_h) (hpP : 0 < p.1) : |R_h p| ≤ M_R := by
    obtain ⟨h1, h2⟩ := hInH hp hpP
    have hDg1 := hgDerivB p.2 h1.2
    have hDg2 := hgDerivB (p.2 + h) h2.2
    have hNe1 : deriv g p.2 ≠ 0 := by linarith only [hclo, hDg1.1]
    have hNe2 : deriv g (p.2 + h) ≠ 0 := by linarith only [hclo, hDg2.1]
    have hSecG := inverseHeightSecant_bounds hclo hDg2.1 hDg2.2 hDg1.1 hDg1.2
    have hDgDiff : |(deriv g (p.2 + h) - deriv g p.2) / h| ≤ B :=
      h1D_MVT hB ((hgCD.of_le (by norm_cast)).deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞)) (by norm_num))
        (fun y hy => by
          have h2 : deriv (deriv g) y = iteratedDeriv 2 g y := by rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [h2]; exact hgB 2 (by omega) (by omega) y hy) h1.2 h2.2
    have hDh2Diff : |(deriv h₂ (p.2 + h) - deriv h₂ p.2) / h| ≤ C_h2 :=
      h1D_MVT hCh2Pos.le ((hh2CD.of_le (by norm_cast)).deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞)) (by norm_num))
        (fun y hy => by
          have h2 : deriv (deriv h₂) y = iteratedDeriv 2 h₂ y := by rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [h2]; exact hh2Bd 2 le_rfl y hy) h1.2 h2.2
    have hT1 : |(inverseHeightFlux (deriv g (p.2 + h)) - inverseHeightFlux (deriv g p.2)) / h| ≤ Lam * B := by
      rw [inverseHeightFlux_sub_eq_secant hNe2 hNe1, mul_div_assoc, abs_mul,
        abs_of_pos (hlamPos.trans_le hSecG.1)]
      exact mul_le_mul hSecG.2 hDgDiff (abs_nonneg _) hLamPos.le
    have haB := ha_hBounds p hp hpP
    have hT2 : |a_h p * ((deriv g (p.2 + h) - deriv g p.2) / h)| ≤ Lam * B := by
      rw [abs_mul, abs_of_pos (hlamPos.trans_le haB.1)]
      exact mul_le_mul haB.2 hDgDiff (abs_nonneg _) hLamPos.le
    have hT3 : |(1 / 2 : ℝ) * p.1 ^ 2 * a_h p * ((deriv h₂ (p.2 + h) - deriv h₂ p.2) / h)| ≤ (1 / 2 : ℝ) * Lam * C_h2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg p.1),
        abs_of_pos (hlamPos.trans_le haB.1)]
      have hpSq : p.1 ^ 2 ≤ 1 := by nlinarith only [h1.1.1, h1.1.2]
      have hA : (1 / 2 : ℝ) * p.1 ^ 2 * a_h p ≤ (1 / 2 : ℝ) * Lam := by nlinarith only [hpSq, haB.2, hlamPos, haB.1]
      exact mul_le_mul hA hDh2Diff (abs_nonneg _) (by positivity)
    dsimp only [R_h, M_R]
    have hTri1 := abs_sub ((inverseHeightFlux (deriv g (p.2 + h)) - inverseHeightFlux (deriv g p.2)) / h -
      a_h p * ((deriv g (p.2 + h) - deriv g p.2) / h))
      ((1 / 2 : ℝ) * p.1 ^ 2 * a_h p * ((deriv h₂ (p.2 + h) - deriv h₂ p.2) / h))
    have hTri2 := abs_sub ((inverseHeightFlux (deriv g (p.2 + h)) - inverseHeightFlux (deriv g p.2)) / h)
      (a_h p * ((deriv g (p.2 + h) - deriv g p.2) / h))
    linarith only [hTri1, hTri2, hT1, hT2, hT3]
  have hUGradBd (p : ℝ × ℝ) (hp : p ∈ H) :
      |fderiv ℝ U p (1, 0)| ≤ M_t + C_h2 ∧ |fderiv ℝ U p (0, 1)| ≤ c_hi + B + C_h2 := by
    have h1 := hUFD p hp
    constructor
    · rw [h1.1]
      have hA := abs_sub (fderiv ℝ F p (1, 0)) (p.1 * h₂ p.2)
      rw [abs_mul, abs_of_pos hp.1.1] at hA
      have hB1 : p.1 * |h₂ p.2| ≤ C_h2 := by
        have h2 := hh2Bd 0 (by omega) p.2 hp.2; rw [iteratedDeriv_zero] at h2
        nlinarith only [hp.1.1, hp.1.2, h2, hCh2Pos]
      linarith only [hA, hFtB p hp, hB1]
    · rw [h1.2]
      have hFyEq := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds hp)).differentiableAt (by norm_num))
      have hFyAbs : |fderiv ℝ F p (0, 1)| ≤ c_hi := by
        rw [← hFyEq, abs_of_neg (by linarith only [hclo, (hFyB p hp).1])]; exact (hFyB p hp).2
      have hDgAbs : |deriv g p.2| ≤ B := by rw [← iteratedDeriv_one]; exact hgB 1 le_rfl (by omega) p.2 hp.2
      have hDh2Abs : |(1 / 2 : ℝ) * p.1 ^ 2 * deriv h₂ p.2| ≤ C_h2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg p.1)]
        have h2 := hh2Bd 1 (by omega) p.2 hp.2; rw [iteratedDeriv_one] at h2
        have hSq : p.1 ^ 2 ≤ 1 := by nlinarith only [hp.1.1, hp.1.2]
        nlinarith only [hSq, h2, hCh2Pos]
      have hTri1 := abs_sub (fderiv ℝ F p (0, 1)) (deriv g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * deriv h₂ p.2)
      have hTri2 := abs_add_le (deriv g p.2) ((1 / 2 : ℝ) * p.1 ^ 2 * deriv h₂ p.2)
      linarith only [hTri1, hTri2, hFyAbs, hDgAbs, hDh2Abs]
  have hwhBd (p : ℝ × ℝ) (hp : p ∈ Ω_h) (hpNN : 0 ≤ p.1) : |w_h p| ≤ M_w0 := by
    rcases hpNN.eq_or_lt with h0 | hpP
    · have hp0 : p = (0, p.2) := by ext <;> simp [← h0]
      obtain ⟨h1, h2⟩ := hInHcl hp hpNN
      rw [hp0]; dsimp only [w_h]; rw [hU0 _ h2.2, hU0 _ h1.2, sub_self, zero_div, abs_zero]; exact hMw0Pos.le
    · obtain ⟨h1, h2⟩ := hInH hp hpP
      have hSeg (s : ℝ) (hs : s ∈ Icc p.2 (p.2 + h)) : (p.1, s) ∈ H :=
        ⟨h1.1, ⟨h1.2.1.trans_le hs.1, hs.2.trans_lt h2.2.2⟩⟩
      have hUyCont : ContinuousOn (fun s => fderiv ℝ U (p.1, s) (0, 1)) (Icc p.2 (p.2 + h)) :=
        ((hUCD2.continuousOn_fderiv_of_isOpen hHOpen (by norm_num)).clm_apply
          (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).comp (continuousOn_const.prodMk continuousOn_id) hSeg
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := p.2) (b := p.2 + h)
        (fun s hs => by
          rw [Set.uIcc_of_le (by linarith only [hhPos])] at hs
          have hd : HasFDerivAt U (fderiv ℝ U (p.1, s)) (p.1, s) :=
            ((hUCD2.contDiffAt (hHOpen.mem_nhds (hSeg s hs))).differentiableAt (by norm_num)).hasFDerivAt
          exact hd.comp_hasDerivAt s ((hasDerivAt_const s p.1).prodMk (hasDerivAt_id s)))
        (hUyCont.intervalIntegrable_of_Icc (by linarith only [hhPos]))
      simp only [Function.comp_apply] at hFTC
      change |(U (p.1, p.2 + h) - U (p.1, p.2)) / h| ≤ M_w0
      rw [← hFTC, abs_div, abs_of_pos hhPos, div_le_iff₀ hhPos]
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith only [hhPos])).trans ?_
      have hM := intervalIntegral.integral_mono_on (by linarith only [hhPos])
        (hUyCont.abs.intervalIntegrable_of_Icc (by linarith only [hhPos]))
        (intervalIntegrable_const (μ := volume) (c := M_w0))
        fun s hs => ((hUGradBd (p.1, s) (hSeg s hs)).2).trans (by dsimp only [M_w0]; linarith)
      simpa only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm] using hM
  -- Continuity, `C¹`, gradient bound (dependent on `h`), and weak PDE on `Ω_h ∩ {t > 0}`:
  have hwhCont : ContinuousOn w_h {p ∈ Ω_h | 0 ≤ p.1} :=
    ((hUCont.comp (continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const))
      fun p (hp : p ∈ {p ∈ Ω_h | 0 ≤ p.1}) => (hInHcl hp.1 hp.2).2).sub (hUCont.mono fun p (hp : p ∈ {p ∈ Ω_h | 0 ≤ p.1}) => (hInHcl hp.1 hp.2).1)).div_const h
  have hwh0 (y : ℝ) (hy : (0, y) ∈ Ω_h) : w_h (0, y) = 0 := by
    obtain ⟨h1, h2⟩ := hInHcl hy le_rfl
    dsimp only [w_h]; rw [hU0 _ h2.2, hU0 _ h1.2, sub_self, zero_div]
  have hwhCD1 : ContDiffOn ℝ 1 w_h {p ∈ Ω_h | 0 < p.1} :=
    (((hUCD2.of_le (by norm_cast)).comp (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const))
      fun p (hp : p ∈ {p ∈ Ω_h | 0 < p.1}) => (hInH hp.1 hp.2).2).sub ((hUCD2.of_le (by norm_cast)).mono fun p (hp : p ∈ {p ∈ Ω_h | 0 < p.1}) => (hInH hp.1 hp.2).1)).div_const h
  have hwhFD (p : ℝ × ℝ) (hp : p ∈ Ω_h) (hpP : 0 < p.1) (v : ℝ × ℝ) :
      fderiv ℝ w_h p v = (fderiv ℝ U (p.1, p.2 + h) v - fderiv ℝ U p v) / h := by
    obtain ⟨h1, h2⟩ := hInH hp hpP
    exact shift_diffQuot_fderiv
      (((hUCD2.contDiffAt (hHOpen.mem_nhds h2)).differentiableAt (by norm_num)).hasFDerivAt)
      (((hUCD2.contDiffAt (hHOpen.mem_nhds h1)).differentiableAt (by norm_num)).hasFDerivAt) v
  let M_gradH : ℝ := 2 * (M_t + C_h2 + c_hi + B + C_h2) / h
  have hMgradHNN : 0 ≤ M_gradH := by dsimp only [M_gradH]; positivity
  have hwhGradBd (p : ℝ × ℝ) (hp : p ∈ Ω_h) (hpP : 0 < p.1) :
      |fderiv ℝ w_h p (1, 0)| ≤ M_gradH ∧ |fderiv ℝ w_h p (0, 1)| ≤ M_gradH := by
    obtain ⟨h1, h2⟩ := hInH hp hpP
    have hb1 := hUGradBd p h1; have hb2 := hUGradBd (p.1, p.2 + h) h2
    rw [hwhFD p hp hpP (1, 0), hwhFD p hp hpP (0, 1), abs_div, abs_div, abs_of_pos hhPos]
    dsimp only [M_gradH]
    refine ⟨div_le_div_of_nonneg_right ?_ hhPos.le, div_le_div_of_nonneg_right ?_ hhPos.le⟩
    · linarith only [abs_sub (fderiv ℝ U (p.1, p.2 + h) (1, 0)) (fderiv ℝ U p (1, 0)), hb1.1, hb2.1, hclo, hchi, hB, hCh2Pos]
    · linarith only [abs_sub (fderiv ℝ U (p.1, p.2 + h) (0, 1)) (fderiv ℝ U p (0, 1)), hb1.2, hb2.2, hMt, hCh2Pos]
  have ha_hCont : ContinuousOn a_h {p ∈ Ω_h | 0 < p.1} := by
    have hFyC : ContinuousOn (fun p => fderiv ℝ F p (0, 1)) H :=
      (hFCD2.continuousOn_fderiv_of_isOpen hHOpen (by norm_num)).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
    have hC1 : ContinuousOn (fun p => fderiv ℝ F (p.1, p.2 + h) (0, 1)) {p ∈ Ω_h | 0 < p.1} :=
      hFyC.comp (continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const)) fun p (hp : p ∈ {p ∈ Ω_h | 0 < p.1}) => (hInH hp.1 hp.2).2
    have hC2 : ContinuousOn (fun p => fderiv ℝ F p (0, 1)) {p ∈ Ω_h | 0 < p.1} :=
      hFyC.mono fun p (hp : p ∈ {p ∈ Ω_h | 0 < p.1}) => (hInH hp.1 hp.2).1
    dsimp only [a_h, inverseHeightSecant]
    refine (continuousOn_const.mul (((hC1.pow 2).add (hC1.mul hC2)).add (hC2.pow 2))).div ((hC1.pow 3).mul (hC2.pow 3)) ?_
    intro p hp
    obtain ⟨h1, h2⟩ := hInH hp.1 hp.2
    have he1 := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds h2)).differentiableAt (by norm_num))
    have he2 := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds h1)).differentiableAt (by norm_num))
    exact mul_ne_zero (pow_ne_zero 3 (by rw [← he1]; linarith only [hclo, (hFyB _ h2).1]))
      (pow_ne_zero 3 (by rw [← he2]; linarith only [hclo, (hFyB _ h1).1]))
  have hRhCont : ContinuousOn R_h {p ∈ Ω_h | 0 < p.1} := by
    have hDgC : ContinuousOn (deriv g) (Ioo (-1 : ℝ) 1) := hgCD1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
    have hDh2C : ContinuousOn (deriv h₂) (Ioo (-1 : ℝ) 1) := (hh2CD.of_le (by norm_cast)).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
    have hFluxC (f' : ℝ × ℝ → ℝ) (hf' : ContinuousOn f' {p ∈ Ω_h | 0 < p.1}) (hNe : ∀ p ∈ {p ∈ Ω_h | 0 < p.1}, f' p ≠ 0) :
        ContinuousOn (fun p => inverseHeightFlux (f' p)) {p ∈ Ω_h | 0 < p.1} := fun p hp => by
      have hEq : inverseHeightFlux = fun x : ℝ => -(Real.pi ^ 2 / 3) * (x⁻¹ ^ 3) := funext fun x => by
        unfold inverseHeightFlux; rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, inv_pow]
      have h1 : ContinuousAt inverseHeightFlux (f' p) := by
        rw [hEq]; exact continuousAt_const.mul ((continuousAt_id.inv₀ (hNe p hp)).pow 3)
      exact h1.comp_continuousWithinAt (hf' p hp)
    have hDgS : ContinuousOn (fun p : ℝ × ℝ => deriv g (p.2 + h)) {p ∈ Ω_h | 0 < p.1} :=
      hDgC.comp (continuousOn_snd.add continuousOn_const) fun p (hp : p ∈ {p ∈ Ω_h | 0 < p.1}) => (hInH hp.1 hp.2).2.2
    have hDg0 : ContinuousOn (fun p : ℝ × ℝ => deriv g p.2) {p ∈ Ω_h | 0 < p.1} :=
      hDgC.comp continuousOn_snd fun p (hp : p ∈ {p ∈ Ω_h | 0 < p.1}) => (hInH hp.1 hp.2).1.2
    have hDh2S : ContinuousOn (fun p : ℝ × ℝ => deriv h₂ (p.2 + h)) {p ∈ Ω_h | 0 < p.1} :=
      hDh2C.comp (continuousOn_snd.add continuousOn_const) fun p (hp : p ∈ {p ∈ Ω_h | 0 < p.1}) => (hInH hp.1 hp.2).2.2
    have hDh20 : ContinuousOn (fun p : ℝ × ℝ => deriv h₂ p.2) {p ∈ Ω_h | 0 < p.1} :=
      hDh2C.comp continuousOn_snd fun p (hp : p ∈ {p ∈ Ω_h | 0 < p.1}) => (hInH hp.1 hp.2).1.2
    exact (((hFluxC _ hDgS fun p hp => by linarith only [hclo, (hgDerivB _ (hInH hp.1 hp.2).2.2).1]).sub
      (hFluxC _ hDg0 fun p hp => by linarith only [hclo, (hgDerivB _ (hInH hp.1 hp.2).1.2).1])).div_const h).sub
      (ha_hCont.mul ((hDgS.sub hDg0).div_const h)) |>.sub
      (((continuousOn_const.mul (continuousOn_fst.pow 2)).mul ha_hCont).mul ((hDh2S.sub hDh20).div_const h))
  -- Weak PDE for `w_h` on `{p ∈ Ω_h | 0 < p.1}`:
  have hPDEPos : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ {p ∈ Ω_h | 0 < p.1} →
      (∫ p : ℝ × ℝ, (fderiv ℝ w_h p (1, 0) * fderiv ℝ ψ p (1, 0) +
        a_h p * fderiv ℝ w_h p (0, 1) * fderiv ℝ ψ p (0, 1))) =
      ∫ p : ℝ × ℝ, R_h p * fderiv ℝ ψ p (0, 1) := by
    intro ψ hψ hComp hSub
    let e : ℝ × ℝ := (0, 1)
    let ψ_s : ℝ × ℝ → ℝ := fun q => ψ (q - h • e)
    have hψsCD : ContDiff ℝ (⊤ : ℕ∞) ψ_s := hψ.comp (contDiff_id.sub contDiff_const)
    have hψsSupp : tsupport ψ_s ⊆ (fun p => p + h • e) '' tsupport ψ :=
      closure_minimal (fun q hq => ⟨q - h • e, subset_tsupport ψ hq, sub_add_cancel q (h • e)⟩)
        (hComp.isCompact.image (continuous_id.add continuous_const)).isClosed
    have hψsComp : HasCompactSupport ψ_s :=
      (hComp.isCompact.image (continuous_id.add continuous_const)).of_isClosed_subset (isClosed_tsupport _) hψsSupp
    have hShiftPt (p : ℝ × ℝ) : p + h • e = (p.1, p.2 + h) := by ext <;> simp [e]
    have hψsSubH : tsupport ψ_s ⊆ H := hψsSupp.trans fun q ⟨p, hp, hEq⟩ => by
      subst hEq; dsimp only; rw [hShiftPt p]; exact (hInH (hSub hp).1 (hSub hp).2).2
    have hψSubH : tsupport ψ ⊆ H := fun p hp => (hInH (hSub hp).1 (hSub hp).2).1
    have hFDψs (q : ℝ × ℝ) (v : ℝ × ℝ) : fderiv ℝ ψ_s q v = fderiv ℝ ψ (q - h • e) v := by
      have h1 := (hψ.differentiable (by simp) (q - h • e)).hasFDerivAt
      have h2 : HasFDerivAt (fun x : ℝ × ℝ => x - h • e) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
        (hasFDerivAt_id q).sub_const (h • e)
      change fderiv ℝ (ψ ∘ fun x => x - h • e) q v = _
      rw [(h1.comp q h2).fderiv]; simp
    have hEL1 := hUWeakEL hψsCD hψsComp hψsSubH
    have hEL2 := hUWeakEL hψ hComp hψSubH
    have hShift1 : (∫ q : ℝ × ℝ, (fderiv ℝ U q (1, 0) * fderiv ℝ ψ_s q (1, 0) +
        (inverseHeightFlux (fderiv ℝ F q (0, 1)) - inverseHeightFlux (deriv g q.2)) * fderiv ℝ ψ_s q (0, 1))) =
        ∫ p : ℝ × ℝ, (fderiv ℝ U (p.1, p.2 + h) (1, 0) * fderiv ℝ ψ p (1, 0) +
        (inverseHeightFlux (fderiv ℝ F (p.1, p.2 + h) (0, 1)) - inverseHeightFlux (deriv g (p.2 + h))) * fderiv ℝ ψ p (0, 1)) := by
      rw [← MeasureTheory.integral_add_right_eq_self _ (h • e)]
      refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
      simp only [hFDψs, add_sub_cancel_right]
      rw [hShiftPt p]
    rw [hShift1] at hEL1
    have hIntH {f' φ : ℝ × ℝ → ℝ} (hf' : ContinuousOn f' {p ∈ Ω_h | 0 < p.1}) (hφC : Continuous φ)
        (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ {p ∈ Ω_h | 0 < p.1}) :
        Integrable (fun p => f' p * φ p) volume := by
      have hOn : IntegrableOn (fun p => f' p * φ p) (tsupport φ) volume :=
        ((hf'.mono hφSub).mul hφC.continuousOn).integrableOn_compact hφComp.isCompact
      refine ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ tsupport φ
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
    obtain ⟨hψtC, hψtComp, hψtSub⟩ := test_dir_props hψ hComp hSub (1, 0)
    obtain ⟨hψyC, hψyComp, hψySub⟩ := test_dir_props hψ hComp hSub (0, 1)
    have hUtC : ContinuousOn (fun p => fderiv ℝ U p (1, 0)) H :=
      (hUCD2.continuousOn_fderiv_of_isOpen hHOpen (by norm_num)).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
    have hFlC : ContinuousOn (fun p => inverseHeightFlux (fderiv ℝ F p (0, 1)) - inverseHeightFlux (deriv g p.2)) H := fun p hp => by
      have hEq := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds hp)).differentiableAt (by norm_num))
      have hNeF : fderiv ℝ F p (0, 1) ≠ 0 := by rw [← hEq]; linarith only [hclo, (hFyB p hp).1]
      have hNeG : deriv g p.2 ≠ 0 := by linarith only [hclo, (hgDerivB p.2 hp.2).1]
      have hFlAt {x : ℝ} (hx : x ≠ 0) : ContinuousAt inverseHeightFlux x := by
        have hF : inverseHeightFlux = fun z : ℝ => -(Real.pi ^ 2 / 3) * (z⁻¹ ^ 3) := funext fun z => by
          unfold inverseHeightFlux; rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, inv_pow]
        rw [hF]; exact continuousAt_const.mul ((continuousAt_id.inv₀ hx).pow 3)
      have hFyAt : ContinuousAt (fun q => fderiv ℝ F q (0, 1)) p :=
        ((hFCD2.continuousOn_fderiv_of_isOpen hHOpen (by norm_num)).clm_apply
          (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).continuousAt (hHOpen.mem_nhds hp)
      have hDgAt : ContinuousAt (fun q : ℝ × ℝ => deriv g q.2) p :=
        ContinuousAt.comp (f := Prod.snd) ((hgCD1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt (isOpen_Ioo.mem_nhds hp.2))
          continuousAt_snd
      exact (ContinuousAt.comp (f := fun q => fderiv ℝ F q (0, 1)) (hFlAt hNeF) hFyAt).sub
        (ContinuousAt.comp (f := fun q : ℝ × ℝ => deriv g q.2) (hFlAt hNeG) hDgAt) |>.continuousWithinAt
    have hI_S : Integrable (fun p => fderiv ℝ U (p.1, p.2 + h) (1, 0) * fderiv ℝ ψ p (1, 0) +
        (inverseHeightFlux (fderiv ℝ F (p.1, p.2 + h) (0, 1)) - inverseHeightFlux (deriv g (p.2 + h))) * fderiv ℝ ψ p (0, 1)) volume :=
      (hIntH (hUtC.comp (continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const))
        fun p (hp : p ∈ {p ∈ Ω_h | 0 < p.1}) => (hInH hp.1 hp.2).2) hψtC hψtComp hψtSub).add
      (hIntH (hFlC.comp (continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const))
        fun p (hp : p ∈ {p ∈ Ω_h | 0 < p.1}) => (hInH hp.1 hp.2).2) hψyC hψyComp hψySub)
    have hI_0 : Integrable (fun p => fderiv ℝ U p (1, 0) * fderiv ℝ ψ p (1, 0) +
        (inverseHeightFlux (fderiv ℝ F p (0, 1)) - inverseHeightFlux (deriv g p.2)) * fderiv ℝ ψ p (0, 1)) volume :=
      (hIntH (hUtC.mono fun p (hp : p ∈ {p ∈ Ω_h | 0 < p.1}) => (hInH hp.1 hp.2).1) hψtC hψtComp hψtSub).add
      (hIntH (hFlC.mono fun p (hp : p ∈ {p ∈ Ω_h | 0 < p.1}) => (hInH hp.1 hp.2).1) hψyC hψyComp hψySub)
    have hI_R := hIntH hRhCont hψyC hψyComp hψySub
    have hComb : (∫ p, (fderiv ℝ w_h p (1, 0) * fderiv ℝ ψ p (1, 0) +
        a_h p * fderiv ℝ w_h p (0, 1) * fderiv ℝ ψ p (0, 1))) - (∫ p, R_h p * fderiv ℝ ψ p (0, 1)) = 0 := by
      have hI_L : Integrable (fun p => fderiv ℝ w_h p (1, 0) * fderiv ℝ ψ p (1, 0) +
          a_h p * fderiv ℝ w_h p (0, 1) * fderiv ℝ ψ p (0, 1)) volume :=
        (hIntH ((hwhCD1.continuousOn_fderiv_of_isOpen (hΩhOpen.inter (isOpen_fst_pos)) le_rfl).clm_apply
          (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))) hψtC hψtComp hψtSub).add
        (hIntH (ha_hCont.mul ((hwhCD1.continuousOn_fderiv_of_isOpen (hΩhOpen.inter (isOpen_fst_pos)) le_rfl).clm_apply
          (continuousOn_const (c := ((0 : ℝ), (1 : ℝ)))))) hψyC hψyComp hψySub)
      rw [← integral_sub hI_L hI_R]
      have h0 : h⁻¹ * ((∫ p, (fderiv ℝ U (p.1, p.2 + h) (1, 0) * fderiv ℝ ψ p (1, 0) +
          (inverseHeightFlux (fderiv ℝ F (p.1, p.2 + h) (0, 1)) - inverseHeightFlux (deriv g (p.2 + h))) * fderiv ℝ ψ p (0, 1))) -
          (∫ p, (fderiv ℝ U p (1, 0) * fderiv ℝ ψ p (1, 0) +
          (inverseHeightFlux (fderiv ℝ F p (0, 1)) - inverseHeightFlux (deriv g p.2)) * fderiv ℝ ψ p (0, 1)))) = 0 := by
        rw [hEL1, hEL2, sub_self, mul_zero]
      refine Eq.trans ?_ h0
      rw [← integral_sub hI_S hI_0, ← integral_const_mul]
      refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
      by_cases hp : p ∈ {q ∈ Ω_h | 0 < q.1}
      · obtain ⟨h1, h2⟩ := hInH hp.1 hp.2
        have he1 := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds h2)).differentiableAt (by norm_num))
        have he2 := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds h1)).differentiableAt (by norm_num))
        have hNe1 : fderiv ℝ F (p.1, p.2 + h) (0, 1) ≠ 0 := by rw [← he1]; linarith only [hclo, (hFyB _ h2).1]
        have hNe2 : fderiv ℝ F p (0, 1) ≠ 0 := by rw [← he2]; linarith only [hclo, (hFyB _ h1).1]
        have hSec := inverseHeightFlux_sub_eq_secant hNe1 hNe2
        have hUF1 := (hUFD p h1).2; have hUF2 := (hUFD (p.1, p.2 + h) h2).2
        dsimp only [R_h, a_h] at hSec ⊢
        rw [hwhFD p hp.1 hp.2 (1, 0), hwhFD p hp.1 hp.2 (0, 1), hUF1, hUF2]
        have hFyDiff : fderiv ℝ F (p.1, p.2 + h) (0, 1) - fderiv ℝ F p (0, 1) =
            (fderiv ℝ F (p.1, p.2 + h) (0, 1) - (deriv g (p.2 + h) + 1 / 2 * p.1 ^ 2 * deriv h₂ (p.2 + h)) -
              (fderiv ℝ F p (0, 1) - (deriv g p.2 + 1 / 2 * p.1 ^ 2 * deriv h₂ p.2))) +
            (deriv g (p.2 + h) - deriv g p.2) + (1 / 2 : ℝ) * p.1 ^ 2 * (deriv h₂ (p.2 + h) - deriv h₂ p.2) := by ring
        have hEqSec : inverseHeightFlux (fderiv ℝ F (p.1, p.2 + h) (0, 1)) - inverseHeightFlux (fderiv ℝ F p (0, 1)) =
            inverseHeightSecant (fderiv ℝ F (p.1, p.2 + h) (0, 1)) (fderiv ℝ F p (0, 1)) *
              ((fderiv ℝ F (p.1, p.2 + h) (0, 1) - (deriv g (p.2 + h) + 1 / 2 * p.1 ^ 2 * deriv h₂ (p.2 + h)) -
                (fderiv ℝ F p (0, 1) - (deriv g p.2 + 1 / 2 * p.1 ^ 2 * deriv h₂ p.2))) +
              (deriv g (p.2 + h) - deriv g p.2) + (1 / 2 : ℝ) * p.1 ^ 2 * (deriv h₂ (p.2 + h) - deriv h₂ p.2)) := by
          rw [← hFyDiff]; exact hSec
        have hNeH : h ≠ 0 := hhPos.ne'
        calc ((fderiv ℝ U (p.1, p.2 + h) (1, 0) - fderiv ℝ U p (1, 0)) / h * fderiv ℝ ψ p (1, 0) +
              inverseHeightSecant (fderiv ℝ F (p.1, p.2 + h) (0, 1)) (fderiv ℝ F p (0, 1)) *
                ((fderiv ℝ F (p.1, p.2 + h) (0, 1) - (deriv g (p.2 + h) + 1 / 2 * p.1 ^ 2 * deriv h₂ (p.2 + h)) -
                  (fderiv ℝ F p (0, 1) - (deriv g p.2 + 1 / 2 * p.1 ^ 2 * deriv h₂ p.2))) / h) * fderiv ℝ ψ p (0, 1)) -
            ((inverseHeightFlux (deriv g (p.2 + h)) - inverseHeightFlux (deriv g p.2)) / h -
              inverseHeightSecant (fderiv ℝ F (p.1, p.2 + h) (0, 1)) (fderiv ℝ F p (0, 1)) * ((deriv g (p.2 + h) - deriv g p.2) / h) -
              1 / 2 * p.1 ^ 2 * inverseHeightSecant (fderiv ℝ F (p.1, p.2 + h) (0, 1)) (fderiv ℝ F p (0, 1)) *
                ((deriv h₂ (p.2 + h) - deriv h₂ p.2) / h)) * fderiv ℝ ψ p (0, 1)
            = h⁻¹ * ((fderiv ℝ U (p.1, p.2 + h) (1, 0) - fderiv ℝ U p (1, 0)) * fderiv ℝ ψ p (1, 0) +
              (inverseHeightSecant (fderiv ℝ F (p.1, p.2 + h) (0, 1)) (fderiv ℝ F p (0, 1)) *
                ((fderiv ℝ F (p.1, p.2 + h) (0, 1) - (deriv g (p.2 + h) + 1 / 2 * p.1 ^ 2 * deriv h₂ (p.2 + h)) -
                  (fderiv ℝ F p (0, 1) - (deriv g p.2 + 1 / 2 * p.1 ^ 2 * deriv h₂ p.2))) +
                (deriv g (p.2 + h) - deriv g p.2) + 1 / 2 * p.1 ^ 2 * (deriv h₂ (p.2 + h) - deriv h₂ p.2)) -
              (inverseHeightFlux (deriv g (p.2 + h)) - inverseHeightFlux (deriv g p.2))) * fderiv ℝ ψ p (0, 1)) := by
              field_simp [hNeH]; ring
          _ = h⁻¹ * ((fderiv ℝ U (p.1, p.2 + h) (1, 0) * fderiv ℝ ψ p (1, 0) +
                (inverseHeightFlux (fderiv ℝ F (p.1, p.2 + h) (0, 1)) - inverseHeightFlux (deriv g (p.2 + h))) * fderiv ℝ ψ p (0, 1)) -
              (fderiv ℝ U p (1, 0) * fderiv ℝ ψ p (1, 0) +
                (inverseHeightFlux (fderiv ℝ F p (0, 1)) - inverseHeightFlux (deriv g p.2)) * fderiv ℝ ψ p (0, 1))) := by
              rw [← hEqSec]; ring
      · have h0t : fderiv ℝ ψ p (1, 0) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (1, 0)) fun hT => hp (hψtSub hT)
        have h0y : fderiv ℝ ψ p (0, 1) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun hT => hp (hψySub hT)
        simp [h0t, h0y]
    linarith only [hComb]
  -- Lift `w_h` across `{t = 0}` via `weakDivElliptic_oddRefl_of_halfPlane`!
  have hMemLpPos (v : ℝ × ℝ) (hv : v = (1, 0) ∨ v = (0, 1)) (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKSub : K ⊆ Ω_h) :
      MemLp (fun p => fderiv ℝ w_h p v) 2 (volume.restrict (K ∩ {p : ℝ × ℝ | 0 < p.1})) := by
    haveI : IsFiniteMeasure (volume.restrict (K ∩ {p : ℝ × ℝ | 0 < p.1})) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono Set.inter_subset_left).trans_lt hK.measure_lt_top⟩
    have hCont : ContinuousOn (fun p => fderiv ℝ w_h p v) (K ∩ {p : ℝ × ℝ | 0 < p.1}) :=
      ((hwhCD1.continuousOn_fderiv_of_isOpen (hΩhOpen.inter (isOpen_fst_pos)) le_rfl).clm_apply
        (continuousOn_const (c := v))).mono fun p hp => ⟨hKSub hp.1, hp.2⟩
    refine MemLp.of_bound (hCont.aestronglyMeasurable (hK.measurableSet.inter (isOpen_fst_pos).measurableSet))
      M_gradH ?_
    filter_upwards [ae_restrict_mem (hK.measurableSet.inter (isOpen_fst_pos).measurableSet)] with p hp
    rw [Real.norm_eq_abs]; rcases hv with rfl | rfl
    · exact (hwhGradBd p (hKSub hp.1) hp.2).1
    · exact (hwhGradBd p (hKSub hp.1) hp.2).2
  have hWeakRefl := weakDivElliptic_oddRefl_of_halfPlane hΩhOpen hΩhSymm hLamPos.le hMRPos.le
    ha_hCont hRhCont (fun p hp hpP => by rw [abs_of_pos (hlamPos.trans_le (ha_hBounds p hp hpP).1)]; exact (ha_hBounds p hp hpP).2)
    hRhBd hwhCont hwh0 hwhCD1 (hMemLpPos (1, 0) (Or.inl rfl)) (hMemLpPos (0, 1) (Or.inr rfl)) hPDEPos
  -- Split-plane properties of `oddRefl w_h`, `evenRefl a_h`, `oddRefl R_h` on `Ω_h \ {t = 0}`:
  obtain ⟨hOddCD1, hOddFDPos, hOddFDNeg⟩ := oddRefl_contDiffOn_split hΩhOpen hΩhSymm hwhCD1
  have hSplitCont {f' : ℝ × ℝ → ℝ} (hf' : ContinuousOn f' {p ∈ Ω_h | 0 < p.1}) (s : ℝ) :
      ContinuousOn (fun p => if 0 ≤ p.1 then f' p else s * f' (-p.1, p.2)) (Ω_h \ {p : ℝ × ℝ | p.1 = 0}) := fun p ⟨hp, hp0⟩ => by
    rcases lt_or_gt_of_ne hp0 with hN | hP
    · have hEv : (fun q : ℝ × ℝ => if 0 ≤ q.1 then f' q else s * f' (-q.1, q.2)) =ᶠ[𝓝 p] fun q => s * f' (-q.1, q.2) :=
        Filter.eventually_of_mem ((isOpen_fst_neg).mem_nhds hN) fun q hq => if_neg (not_le.mpr hq)
      have hfAt : ContinuousAt f' (-p.1, p.2) :=
        hf'.continuousAt ((hΩhOpen.inter (isOpen_fst_pos)).mem_nhds
          ⟨hΩhSymm p hp, by show 0 < -p.1; linarith only [hN]⟩)
      have hAt : ContinuousAt (fun q : ℝ × ℝ => s * f' (-q.1, q.2)) p :=
        continuousAt_const.mul (ContinuousAt.comp (f := fun q : ℝ × ℝ => (-q.1, q.2)) hfAt ((continuousAt_fst.neg).prodMk continuousAt_snd))
      exact (hAt.congr hEv.symm).continuousWithinAt
    · have hEv : (fun q : ℝ × ℝ => if 0 ≤ q.1 then f' q else s * f' (-q.1, q.2)) =ᶠ[𝓝 p] f' :=
        Filter.eventually_of_mem ((isOpen_fst_pos).mem_nhds hP) fun q hq => if_pos hq.le
      exact ((hf'.continuousAt ((hΩhOpen.inter (isOpen_fst_pos)).mem_nhds ⟨hp, hP⟩)).congr hEv.symm).continuousWithinAt
  have haSplitC : ContinuousOn (evenRefl a_h) (Ω_h \ {p : ℝ × ℝ | p.1 = 0}) :=
    (hSplitCont ha_hCont 1).congr fun p _ => by dsimp only [evenRefl]; split_ifs <;> ring
  have hRSplitC : ContinuousOn (oddRefl R_h) (Ω_h \ {p : ℝ × ℝ | p.1 = 0}) :=
    (hSplitCont hRhCont (-1)).congr fun p _ => by dsimp only [oddRefl]; split_ifs <;> ring
  have haSplitGe (p : ℝ × ℝ) (hp : p ∈ Ω_h) (hp0 : p.1 ≠ 0) : lam ≤ evenRefl a_h p := by
    rcases lt_or_gt_of_ne hp0 with hN | hP
    · rw [evenRefl_of_neg _ hN]; exact (ha_hBounds _ (hΩhSymm p hp) (by linarith only [hN])).1
    · rw [evenRefl_of_nonneg _ hP.le]; exact (ha_hBounds _ hp hP).1
  have haSplitLe (p : ℝ × ℝ) (hp : p ∈ Ω_h) (hp0 : p.1 ≠ 0) : evenRefl a_h p ≤ Lam := by
    rcases lt_or_gt_of_ne hp0 with hN | hP
    · rw [evenRefl_of_neg _ hN]; exact (ha_hBounds _ (hΩhSymm p hp) (by linarith only [hN])).2
    · rw [evenRefl_of_nonneg _ hP.le]; exact (ha_hBounds _ hp hP).2
  have hRSplitBd (p : ℝ × ℝ) (hp : p ∈ Ω_h) (hp0 : p.1 ≠ 0) : |oddRefl R_h p| ≤ M_R := by
    rcases lt_or_gt_of_ne hp0 with hN | hP
    · rw [oddRefl_of_neg _ hN, abs_neg]; exact hRhBd _ (hΩhSymm p hp) (by linarith only [hN])
    · rw [oddRefl_of_nonneg _ hP.le]; exact hRhBd _ hp hP
  have hOddBd (p : ℝ × ℝ) (hp : p ∈ Ω_h) : |oddRefl w_h p| ≤ M_w0 := by
    rcases le_total 0 p.1 with hpNN | hpNP
    · rw [oddRefl_of_nonneg _ hpNN]; exact hwhBd p hp hpNN
    · rcases hpNP.eq_or_lt with h0 | hN
      · rw [oddRefl_of_nonneg _ (le_of_eq h0.symm)]; exact hwhBd p hp (le_of_eq h0.symm)
      · rw [oddRefl_of_neg _ hN, abs_neg]; exact hwhBd (-p.1, p.2) (hΩhSymm p hp) (by linarith only [hN])
  have hOddGradBd (p : ℝ × ℝ) (hp : p ∈ Ω_h) (hp0 : p.1 ≠ 0) :
      |fderiv ℝ (oddRefl w_h) p (1, 0)| ≤ M_gradH ∧ |fderiv ℝ (oddRefl w_h) p (0, 1)| ≤ M_gradH := by
    rcases lt_or_gt_of_ne hp0 with hN | hP
    · rw [(hOddFDNeg p hp hN).1, (hOddFDNeg p hp hN).2, abs_neg]
      exact hwhGradBd _ (hΩhSymm p hp) (by linarith only [hN])
    · rw [(hOddFDPos p hp hP).1, (hOddFDPos p hp hP).2]; exact hwhGradBd p hp hP
  have hgtEq (p : ℝ × ℝ) (hp : p ∈ Ω_h) (hp0 : p.1 ≠ 0) :
      evenRefl (fun q => fderiv ℝ w_h q (1, 0)) p = fderiv ℝ (oddRefl w_h) p (1, 0) := by
    rcases lt_or_gt_of_ne hp0 with hN | hP
    · rw [evenRefl_of_neg _ hN, (hOddFDNeg p hp hN).1]
    · rw [evenRefl_of_nonneg _ hP.le, (hOddFDPos p hp hP).1]
  have hgyEq (p : ℝ × ℝ) (hp : p ∈ Ω_h) (hp0 : p.1 ≠ 0) :
      oddRefl (fun q => fderiv ℝ w_h q (0, 1)) p = fderiv ℝ (oddRefl w_h) p (0, 1) := by
    rcases lt_or_gt_of_ne hp0 with hN | hP
    · rw [oddRefl_of_neg _ hN, (hOddFDNeg p hp hN).2]
    · rw [oddRefl_of_nonneg _ hP.le, (hOddFDPos p hp hP).2]
  -- ONE single Caccioppoli call on `ball 0 (3/4) ⊂ closedBall 0 (13/16) ⊆ Ω_h` gives `h`-independent energy `≤ E_big`!
  have hCaccBig := splitPlane_caccioppoli_ball hΩhOpen (p₀ := (0 : ℝ × ℝ)) (r := 3 / 4) (R := 13 / 16)
    (by norm_num) (by norm_num) hlamPos hlamLeLam hMRPos.le hMgradHNN
    (Metric.closedBall_subset_ball (by norm_num))
    haSplitC continuousOn_const hRSplitC haSplitGe haSplitLe (fun _ _ _ => by rw [abs_zero]; exact hMRPos.le) hRSplitBd
    (oddRefl_continuousOn hΩhSymm hwhCont hwh0) hOddCD1 hOddGradBd hgtEq hgyEq hWeakRefl 0
  have hEnergy34 : (∫ p in Metric.ball (0 : ℝ × ℝ) (3 / 4),
      ((evenRefl (fun q => fderiv ℝ w_h q (1, 0)) p) ^ 2 + (oddRefl (fun q => fderiv ℝ w_h q (0, 1)) p) ^ 2)) ≤ E_big := by
    have hB13Sub : Metric.ball (0 : ℝ × ℝ) (13 / 16) ⊆ Ω_h := Metric.ball_subset_ball (by norm_num)
    have hWInt : IntegrableOn (fun p => (oddRefl w_h p - 0) ^ 2) (Metric.ball (0 : ℝ × ℝ) (13 / 16)) :=
      ((((oddRefl_continuousOn hΩhSymm hwhCont hwh0).mono (Metric.closedBall_subset_ball (by norm_num))).sub continuousOn_const).pow 2 |>.integrableOn_compact
        (isCompact_closedBall 0 (13 / 16))).mono_set Metric.ball_subset_closedBall
    have hIntW : (∫ p in Metric.ball (0 : ℝ × ℝ) (13 / 16) \ Metric.ball (0 : ℝ × ℝ) (3 / 4), (oddRefl w_h p - 0) ^ 2) ≤
        4 * (13 / 16 : ℝ) ^ 2 * M_w0 ^ 2 := by
      have h1 : (∫ p in Metric.ball (0 : ℝ × ℝ) (13 / 16) \ Metric.ball (0 : ℝ × ℝ) (3 / 4), (oddRefl w_h p - 0) ^ 2) ≤
          ∫ p in Metric.ball (0 : ℝ × ℝ) (13 / 16), (oddRefl w_h p - 0) ^ 2 :=
        setIntegral_mono_set hWInt (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (diff_subset (s := Metric.ball 0 (13 / 16)) (t := Metric.ball 0 (3 / 4))))
      have h2 := setIntegral_mono_on hWInt (integrableOn_const (C := M_w0 ^ 2) (hs := MeasureTheory.measure_ball_lt_top.ne))
        measurableSet_ball fun p hp => by rw [sub_zero, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hOddBd p (hB13Sub hp)) 2
      rw [setIntegral_const, smul_eq_mul, volume_real_sqBall 0 (by norm_num)] at h2
      exact h1.trans h2
    have hRInt : IntegrableOn (fun p => (0 : ℝ) ^ 2 + (oddRefl R_h p) ^ 2) (Metric.ball (0 : ℝ × ℝ) (13 / 16)) := by
      haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℝ × ℝ) (13 / 16))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
      have hAE : (Metric.ball (0 : ℝ × ℝ) (13 / 16) : Set (ℝ × ℝ)) =ᵐ[volume]
          (Metric.ball (0 : ℝ × ℝ) (13 / 16) \ {p : ℝ × ℝ | p.1 = 0}) := by
        rw [ae_eq_set]
        exact ⟨measure_mono_null (fun _ hp => by by_contra h; exact hp.2 ⟨hp.1, h⟩) volume_verticalLine_zero,
          measure_mono_null (fun _ hp => (hp.2 hp.1.1).elim) measure_empty⟩
      have hM : AEStronglyMeasurable (fun p => (0 : ℝ) ^ 2 + (oddRefl R_h p) ^ 2) (volume.restrict (Metric.ball (0 : ℝ × ℝ) (13 / 16))) := by
        rw [Measure.restrict_congr_set hAE]
        exact (continuousOn_const.add ((hRSplitC.mono (Set.diff_subset_diff_left hB13Sub)).pow 2)).aestronglyMeasurable
          (measurableSet_ball.diff (isClosed_eq continuous_fst continuous_const).measurableSet)
      refine (MemLp.of_bound hM (M_R ^ 2) ?_).integrable one_le_two
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
      rw [Real.norm_eq_abs, zero_pow two_ne_zero, zero_add, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hRSplitBd p (hB13Sub hp) hp0) 2
    have hIntR : (∫ p in Metric.ball (0 : ℝ × ℝ) (13 / 16), ((0 : ℝ) ^ 2 + (oddRefl R_h p) ^ 2)) ≤
        4 * (13 / 16 : ℝ) ^ 2 * M_R ^ 2 := by
      have h2 : (∫ p in Metric.ball (0 : ℝ × ℝ) (13 / 16), ((0 : ℝ) ^ 2 + (oddRefl R_h p) ^ 2)) ≤
          ∫ _p in Metric.ball (0 : ℝ × ℝ) (13 / 16), M_R ^ 2 := by
        refine setIntegral_mono_ae_restrict hRInt (integrableOn_const (C := M_R ^ 2) (hs := MeasureTheory.measure_ball_lt_top.ne)) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
        rw [zero_pow two_ne_zero, zero_add, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hRSplitBd p (hB13Sub hp) hp0) 2
      rw [setIntegral_const, smul_eq_mul, volume_real_sqBall 0 (by norm_num)] at h2
      exact h2
    have hDiffEq : ((13 / 16 : ℝ) - 3 / 4) ^ 2 = (1 / 16 : ℝ) ^ 2 := by norm_num
    rw [hDiffEq] at hCaccBig
    have h1 := mul_le_mul_of_nonneg_left hIntW (by positivity : 0 ≤ (360 * max 1 Lam / min 1 lam) / (1 / 16 : ℝ) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hIntR (by positivity : 0 ≤ 4 * (1 + lam⁻¹) / min 1 lam)
    dsimp only [E_big]; linarith only [hCaccBig, h1, h2]
  have hGInt34 : IntegrableOn (fun p => (evenRefl (fun q => fderiv ℝ w_h q (1, 0)) p) ^ 2 +
      (oddRefl (fun q => fderiv ℝ w_h q (0, 1)) p) ^ 2) (Metric.ball (0 : ℝ × ℝ) (3 / 4)) := by
    have hCl : IntegrableOn (fun p => (evenRefl (fun q => fderiv ℝ w_h q (1, 0)) p) ^ 2 +
        (oddRefl (fun q => fderiv ℝ w_h q (0, 1)) p) ^ 2) (Metric.closedBall (0 : ℝ × ℝ) (3 / 4)) :=
      (hWeakRefl.gt_memLp _ (isCompact_closedBall 0 (3 / 4)) (Metric.closedBall_subset_ball (by norm_num))).integrable_sq.add
        (hWeakRefl.gy_memLp _ (isCompact_closedBall 0 (3 / 4)) (Metric.closedBall_subset_ball (by norm_num))).integrable_sq
    exact hCl.mono_set Metric.ball_subset_closedBall
  -- Inhomogeneous split-plane Widman on `ball 0 (1/2)` with `R_pad = 1/4`!
  have hPad12 (p : ℝ × ℝ) (hp : p ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2)) : Metric.closedBall p (1 / 4) ⊆ Ω_h := fun x hx => by
    rw [Metric.mem_ball] at hp ⊢; rw [Metric.mem_closedBall] at hx
    calc dist x 0 ≤ dist x p + dist p 0 := dist_triangle _ _ _
      _ < 1 / 4 + 1 / 2 := add_lt_add_of_le_of_lt hx hp
      _ < 7 / 8 := by norm_num
  have hEnergy12 (p : ℝ × ℝ) (hp : p ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2)) :
      (∫ q in Metric.ball p (1 / 4), ((evenRefl (fun z => fderiv ℝ w_h z (1, 0)) q) ^ 2 +
        (oddRefl (fun z => fderiv ℝ w_h z (0, 1)) q) ^ 2)) ≤ E_big := by
    have hSub : Metric.ball p (1 / 4) ⊆ Metric.ball (0 : ℝ × ℝ) (3 / 4) := fun x hx => by
      rw [Metric.mem_ball] at hp hx ⊢
      calc dist x 0 ≤ dist x p + dist p 0 := dist_triangle _ _ _
        _ < 1 / 4 + 1 / 2 := add_lt_add hx hp
        _ = 3 / 4 := by norm_num
    exact (setIntegral_mono_set hGInt34 (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall hSub)).trans hEnergy34
  obtain ⟨_, _, hCwidNN, _, hWidLoc⟩ := splitPlane_inhomogeneous_widman_holder hΩhOpen Metric.isOpen_ball
    hlamPos hlamLeLam (by norm_num : (0 : ℝ) < 1 / 4) hEbigPos.le hMRPos.le hMgradHNN hPad12
    haSplitC continuousOn_const hRSplitC haSplitGe haSplitLe (fun _ _ _ => by rw [abs_zero]; exact hMRPos.le) hRSplitBd
    (oddRefl_continuousOn hΩhSymm hwhCont hwh0) hOddCD1 hOddGradBd hgtEq hgyEq hWeakRefl hEnergy12
  have hGlobHold : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2), ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2),
      |oddRefl w_h p - oddRefl w_h q| ≤ H_W * dist p q ^ α₀ := by
    have hLoc : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2), ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2),
        dist p q ≤ 1 / 8 → |oddRefl w_h p - oddRefl w_h q| ≤ max H_loc 0 * dist p q ^ α₀ := fun p hp q hq hD => by
      have h1 := hWidLoc p hp q hq (by linarith only [hD])
      have hPow : (dist p q / (1 / 4 : ℝ)) ^ α₀ = (1 / 4 : ℝ) ^ (-α₀) * dist p q ^ α₀ := by
        rw [Real.div_rpow dist_nonneg (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]
      rw [hPow] at h1
      have h2 : C_wid * Real.sqrt (E_big + B_f * (1 / 4 : ℝ) ^ 2) * ((1 / 4 : ℝ) ^ (-α₀) * dist p q ^ α₀) =
          H_loc * dist p q ^ α₀ := by dsimp only [H_loc]; ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    have hG := holder_global_of_local_and_bound (by norm_num : (0 : ℝ) < 1 / 8) hα₀Pos (le_max_right _ _) hMw0Pos.le
      (fun p hp => hOddBd p (Metric.ball_subset_ball (by norm_num) hp)) hLoc
    intro p hp q hq
    exact (hG p hp q hq).trans (mul_le_mul_of_nonneg_right (by dsimp only [H_W]; linarith) (Real.rpow_nonneg dist_nonneg _))
  refine ⟨fun p hp => hOddBd p (Metric.ball_subset_ball (by norm_num) hp), hGlobHold, ?_⟩
  -- Energy on `{q ∈ ball 0 (1/2) | 0 < q.1} ⊆ ball 0 (3/4)`:
  have hSubPos : {q : ℝ × ℝ | q ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2) ∧ 0 < q.1} ⊆ Metric.ball (0 : ℝ × ℝ) (3 / 4) :=
    fun _ hq => Metric.ball_subset_ball (by norm_num) hq.1
  have hEqPos : (∫ p in {q : ℝ × ℝ | q ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2) ∧ 0 < q.1},
      ((fderiv ℝ w_h p (1, 0)) ^ 2 + (fderiv ℝ w_h p (0, 1)) ^ 2)) =
      ∫ p in {q : ℝ × ℝ | q ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2) ∧ 0 < q.1},
      ((evenRefl (fun q => fderiv ℝ w_h q (1, 0)) p) ^ 2 + (oddRefl (fun q => fderiv ℝ w_h q (0, 1)) p) ^ 2) :=
    setIntegral_congr_fun (measurableSet_ball.inter (isOpen_fst_pos).measurableSet)
      fun p hp => by rw [evenRefl_of_nonneg _ hp.2.le, oddRefl_of_nonneg _ hp.2.le]
  rw [hEqPos]
  exact (setIntegral_mono_set hGInt34 (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall hSubPos)).trans hEnergy34

set_option maxHeartbeats 800000 in
/-- **Base `C^{2, α₀/2}` Boundary Regularity on the Unit Half-Box (`inverseHeight_unitHalfBox_base_C2`)**:
passing `h_n = 1/(32(n+1)) → 0⁺` via Fatou's lemma + `weakDivElliptic_oddRefl_of_halfPlane` +
`schauder_interior_holder_of_weakDivElliptic` shows that `W_odd := oddRefl (if 0 < t then U_y else 0)`
is `C^{1, α₀/2}` across `{t = 0}` on `ball 0 (3/8)` and satisfies the two-sided divergence-form PDE
`div(diag(1, a_even) ∇W_odd) = ∂_y Q_0` on `ball 0 (3/8)` with bounds depending ONLY on `(c_lo, c_hi, M_t, B)`! -/
theorem inverseHeight_unitHalfBox_base_C2 {c_lo c_hi M_t B : ℝ}
    (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) (hMt : 0 ≤ M_t) (hB : 0 ≤ B) :
    let lam : ℝ := Real.pi ^ 2 / c_hi ^ 4
    let Lam : ℝ := Real.pi ^ 2 / c_lo ^ 4
    let α₁ : ℝ := splitWidmanExp lam Lam / 2
    ∃ C₁ : ℝ, 0 < C₁ ∧ 0 < α₁ ∧ α₁ ≤ 1 / 4 ∧
    ∀ {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ},
      ContinuousOn F (Ico (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) →
      (∀ y ∈ Ioo (-1 : ℝ) 1, F (0, y) = g y) →
      ContDiffOn ℝ 2 F (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, SatisfiesInverseHeightEquation F p) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, |fderiv ℝ F p (1, 0)| ≤ M_t) →
      ContDiffOn ℝ 5 g (Ioo (-1 : ℝ) 1) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ y ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv j g y| ≤ B) →
      let U : ℝ × ℝ → ℝ := fun p => F p - (g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * boundaryH2 g p.2)
      let W : ℝ × ℝ → ℝ := fun p => if 0 < p.1 then fderiv ℝ U p (0, 1) else 0
      let W_odd : ℝ × ℝ → ℝ := oddRefl W
      let F_y_even : ℝ × ℝ → ℝ := fun p =>
        (if 0 ≤ p.1 then W_odd p else -W_odd p) + deriv g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * deriv (boundaryH2 g) p.2
      let a_even : ℝ × ℝ → ℝ := fun p => Real.pi ^ 2 / (F_y_even p) ^ 4
      let R₁_even : ℝ × ℝ → ℝ := fun p =>
        (Real.pi ^ 2 / (deriv g p.2) ^ 4 - a_even p) * iteratedDeriv 2 g p.2 -
        (1 / 2 : ℝ) * p.1 ^ 2 * a_even p * iteratedDeriv 2 (boundaryH2 g) p.2
      let Q_0 : ℝ × ℝ → ℝ := fun p => if 0 ≤ p.1 then R₁_even p else -R₁_even p
      let B₀ : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) (3 / 8)
      (∀ p ∈ B₀, c_lo ≤ -F_y_even p ∧ -F_y_even p ≤ c_hi) ∧
      ContDiffOn ℝ 1 W_odd B₀ ∧
      (∀ p ∈ B₀, |W_odd p| ≤ C₁ ∧ |fderiv ℝ W_odd p (1, 0)| ≤ C₁ ∧ |fderiv ℝ W_odd p (0, 1)| ≤ C₁) ∧
      (∀ p ∈ B₀, ∀ q ∈ B₀,
        |W_odd p - W_odd q| ≤ C₁ * dist p q ^ α₁ ∧
        |fderiv ℝ W_odd p (1, 0) - fderiv ℝ W_odd q (1, 0)| ≤ C₁ * dist p q ^ α₁ ∧
        |fderiv ℝ W_odd p (0, 1) - fderiv ℝ W_odd q (0, 1)| ≤ C₁ * dist p q ^ α₁) ∧
      IsWeakDivEllipticRHS B₀ a_even (fun _ => 0) Q_0 W_odd
        (fun p => fderiv ℝ W_odd p (1, 0)) (fun p => fderiv ℝ W_odd p (0, 1)) := by
  intro lam Lam α₁
  let α₀ : ℝ := splitWidmanExp lam Lam
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  have hlamPos : 0 < lam := by dsimp only [lam]; positivity
  have hLamPos : 0 < Lam := by dsimp only [Lam]; positivity
  have hlamLeLam : lam ≤ Lam := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hclo 4) (pow_le_pow_left₀ hclo.le hchi 4)
  obtain ⟨E_big, M_w0, H_W, hEbigPos, hMw0Pos, hHWPos, hα₀Pos, hα₀Le, hDQStep⟩ :=
    unitHalfBox_U_diffQuotient_step hclo hchi hMt hB
  obtain ⟨C_h2, hCh2Pos, hH2Jet⟩ := unitHalfBox_h2_jet hclo hB 2
  -- Deterministic Hölder constants for `a_even` and `Q_0` on `B_half := ball 0 (1/2)`:
  let C_W : ℝ := max M_w0 H_W
  let C_Fy : ℝ := C_W + 2 * B + (2 : ℝ) ^ 1 * (max ((1 / 2 : ℝ) ^ 2 / 2) ((1 / 2 : ℝ) * 1 ^ (1 - α₀))) * C_h2
  let C_inv : ℝ := invJetBound 0 c_lo C_Fy
  let C_inv2 : ℝ := 2 * C_inv * C_inv
  let C_inv4 : ℝ := 2 * C_inv2 * C_inv2
  let H_a : ℝ := Real.pi ^ 2 * C_inv4
  let C_ginv : ℝ := invJetBound 0 c_lo (2 * B)
  let C_ginv2 : ℝ := 2 * C_ginv * C_ginv
  let C_ginv4 : ℝ := 2 * C_ginv2 * C_ginv2
  let C_R1 : ℝ := 2 * (Real.pi ^ 2 * C_ginv4 + H_a) * (2 * B) +
    2 * (2 * (max ((1 / 2 : ℝ) ^ 2 / 2) ((1 / 2 : ℝ) * 1 ^ (1 - α₀))) * H_a) * C_h2
  let H_f : ℝ := 2 * C_R1
  let C_S : ℝ := schauderConst lam Lam α₀ H_a H_f (1 / 16) (2 * E_big)
  have hCWPos : 0 < C_W := lt_of_lt_of_le hMw0Pos (le_max_left _ _)
  have hCFyNN : 0 ≤ C_Fy := by dsimp only [C_Fy]; positivity
  have hCinvNN : 0 ≤ C_inv := invJetBound_nonneg 0 hclo hCFyNN
  have hHaNN : 0 ≤ H_a := by dsimp only [H_a, C_inv4, C_inv2]; positivity
  have hCginvNN : 0 ≤ C_ginv := invJetBound_nonneg 0 hclo (by positivity)
  have hHfNN : 0 ≤ H_f := by dsimp only [H_f, C_R1, C_ginv4, C_ginv2]; positivity
  let C₁ : ℝ := max (max C_S 0) (max M_w0 H_W) + 1
  refine ⟨C₁, by dsimp only [C₁]; positivity, half_pos hα₀Pos, by dsimp only [α₁]; linarith only [hα₀Le], ?_⟩
  intro F g hFCont hFBdry hFCD2 hFPDE hFyB hFtB hgCD hgB U W W_odd F_y_even a_even R₁_even Q_0 B₀
  let H : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  let B_half : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) (1 / 2)
  let B_halfPos : Set (ℝ × ℝ) := {p ∈ B_half | 0 < p.1}
  have hHOpen : IsOpen H := isOpen_Ioo.prod isOpen_Ioo
  have hBhalfOpen : IsOpen B_half := Metric.isOpen_ball
  have hBhalfPosOpen : IsOpen B_halfPos := hBhalfOpen.inter (isOpen_fst_pos)
  have hBhalfSymm : ∀ p ∈ B_half, (-p.1, p.2) ∈ B_half := fun p hp => by
    simpa only [B_half, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, abs_neg] using hp
  have hBhalfZero : ∀ p ∈ B_half, (0, p.2) ∈ B_half := fun p hp => by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero] at hp ⊢
    rw [abs_zero]; exact max_lt (by norm_num) ((le_max_right _ _).trans_lt hp)
  have hBhalfSubBox : B_half ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun p hp => by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, max_lt_iff] at hp
    have h1 := abs_lt.mp hp.1; have h2 := abs_lt.mp hp.2
    exact ⟨⟨by linarith only [h1.1], by linarith only [h1.2]⟩, ⟨by linarith only [h2.1], by linarith only [h2.2]⟩⟩
  have hBhalfPosSubH : B_halfPos ⊆ H := fun p hp => ⟨⟨hp.2, (hBhalfSubBox hp.1).1.2⟩, (hBhalfSubBox hp.1).2⟩
  have hgCD1 : ContDiffOn ℝ 1 g (Ioo (-1 : ℝ) 1) := hgCD.of_le (by norm_cast)
  have hgDerivB := unitHalfBox_deriv_g_bounds hFCont hFBdry hFCD2 hFyB hgCD1
  obtain ⟨hh2CD, hh2Jet⟩ := hH2Jet hgCD (fun y hy => (hgDerivB y hy).1) hgB
  let h₂ : ℝ → ℝ := boundaryH2 g
  have hP₁CD2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * h₂ p.2) (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :=
    ((hgCD.of_le (by norm_cast)).comp contDiffOn_snd fun p (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) => hp.2).add
      ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul ((hh2CD.of_le (by norm_cast)).comp contDiffOn_snd fun p (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) => hp.2))
  have hUCD2 : ContDiffOn ℝ 2 U H := hFCD2.sub (hP₁CD2.mono fun p hp => ⟨⟨by linarith only [hp.1.1], hp.1.2⟩, hp.2⟩)
  -- Step 1: Pass `h_n = 1/(32(n+1)) → 0⁺` to get `C^{0, α₀}` bounds on `W_odd` on `B_half`!
  let h_n (n : ℕ) : ℝ := 1 / (32 * ((n + 1 : ℕ) : ℝ))
  have hhnPos (n : ℕ) : 0 < h_n n := by dsimp only [h_n]; positivity
  have hhnLt (n : ℕ) : h_n n < 1 / 16 := by
    dsimp only [h_n]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    linarith only [h1]
  have hhnTend : Tendsto h_n atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by norm_num)))
      (Eventually.of_forall hhnPos)
  let w_n (n : ℕ) (p : ℝ × ℝ) : ℝ := (U (p.1, p.2 + h_n n) - U p) / h_n n
  have hStepN (n : ℕ) := hDQStep hFCont hFBdry hFCD2 hFPDE hFyB hFtB hgCD hgB (hhnPos n) (hhnLt n)
  have hwnTend (p : ℝ × ℝ) (hp : p ∈ B_half) : Tendsto (fun n => oddRefl (w_n n) p) atTop (𝓝 (W_odd p)) := by
    have hPosLim (q : ℝ × ℝ) (hq : q ∈ B_halfPos) : Tendsto (fun n => w_n n q) atTop (𝓝 (W q)) := by
      have hd : HasDerivAt (fun s => U (q.1, s)) (fderiv ℝ U q (0, 1)) q.2 := by
        have h1 : HasFDerivAt U (fderiv ℝ U q) q :=
          ((hUCD2.contDiffAt (hHOpen.mem_nhds (hBhalfPosSubH hq))).differentiableAt (by norm_num)).hasFDerivAt
        exact h1.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
      have hSlope : Tendsto (fun s => (U (q.1, q.2 + s) - U q) / s) (𝓝[>] 0) (𝓝 (fderiv ℝ U q (0, 1))) := by
        simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero_right
      dsimp only [W]; rw [if_pos hq.2]; exact hSlope.comp hhnTend
    rcases lt_trichotomy p.1 0 with hN | h0 | hP
    · have hEq : (fun n => oddRefl (w_n n) p) = fun n => -w_n n (-p.1, p.2) := funext fun n => oddRefl_of_neg _ hN
      rw [hEq]; dsimp only [W_odd]; rw [oddRefl_of_neg _ hN]
      exact (hPosLim (-p.1, p.2) ⟨hBhalfSymm p hp, by linarith only [hN]⟩).neg
    · have hp0 : p = (0, p.2) := by ext <;> simp [h0]
      have hEq : (fun n => oddRefl (w_n n) p) = fun _ => (0 : ℝ) := funext fun n => by
        rw [hp0, oddRefl_of_nonneg _ le_rfl]; dsimp only [w_n, U]
        have hy1 : p.2 ∈ Ioo (-1 : ℝ) 1 := (hBhalfSubBox hp).2
        have hy2 : p.2 + h_n n ∈ Ioo (-1 : ℝ) 1 := by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, max_lt_iff] at hp
          have := abs_lt.mp hp.2; exact ⟨by linarith only [this.1, hhnPos n], by linarith only [this.2, hhnLt n]⟩
        rw [hFBdry _ hy2, hFBdry _ hy1]; ring
      rw [hEq]; dsimp only [W_odd, W]; rw [hp0, oddRefl_of_nonneg _ le_rfl, if_neg (lt_irrefl 0)]
      exact tendsto_const_nhds
    · have hEq : (fun n => oddRefl (w_n n) p) = fun n => w_n n p := funext fun n => oddRefl_of_nonneg _ hP.le
      rw [hEq]; dsimp only [W_odd]; rw [oddRefl_of_nonneg _ hP.le]
      exact hPosLim p ⟨hp, hP⟩
  have hWoddBd (p : ℝ × ℝ) (hp : p ∈ B_half) : |W_odd p| ≤ M_w0 :=
    le_of_tendsto' (hwnTend p hp).abs fun n => (hStepN n).1 p hp
  have hWoddHold (p : ℝ × ℝ) (hp : p ∈ B_half) (q : ℝ × ℝ) (hq : q ∈ B_half) :
      |W_odd p - W_odd q| ≤ H_W * dist p q ^ α₀ :=
    le_of_tendsto' ((hwnTend p hp).sub (hwnTend q hq)).abs fun n => (hStepN n).2.1 p hp q hq
  have hWoddCont : ContinuousOn W_odd B_half :=
    continuousOn_of_holder hα₀Pos hHWPos.le hWoddHold
  have hWContPos : ContinuousOn W {p ∈ B_half | 0 ≤ p.1} :=
    (hWoddCont.mono fun p (hp : p ∈ {p ∈ B_half | 0 ≤ p.1}) => hp.1).congr fun p hp => (oddRefl_of_nonneg W hp.2).symm
  have hW0 (y : ℝ) (_hy : (0, y) ∈ B_half) : W (0, y) = 0 := if_neg (lt_irrefl 0)
  have hWCD1Pos : ContDiffOn ℝ 1 W B_halfPos :=
    (((hUCD2.fderiv_of_isOpen hHOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const).mono hBhalfPosSubH).congr
      fun p hp => if_pos hp.2
  -- Step 2: Fatou's lemma gives `∫_{B_halfPos} (W_t² + W_y²) ≤ E_big` and `MemLp 2` up to `{t = 0}`!
  have hGradLim (p : ℝ × ℝ) (hp : p ∈ B_halfPos) :
      Tendsto (fun n => (fderiv ℝ (w_n n) p (1, 0)) ^ 2 + (fderiv ℝ (w_n n) p (0, 1)) ^ 2)
        atTop (𝓝 ((fderiv ℝ W p (1, 0)) ^ 2 + (fderiv ℝ W p (0, 1)) ^ 2)) := by
    have hUtCD1 : ContDiffOn ℝ 1 (fun q => fderiv ℝ U q (1, 0)) H :=
      (hUCD2.fderiv_of_isOpen hHOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    have hUyCD1 : ContDiffOn ℝ 1 (fun q => fderiv ℝ U q (0, 1)) H :=
      (hUCD2.fderiv_of_isOpen hHOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    have hSchwarzU : fderiv ℝ (fun q => fderiv ℝ U q (1, 0)) p (0, 1) = fderiv ℝ (fun q => fderiv ℝ U q (0, 1)) p (1, 0) := by
      have hSymm := (hUCD2.contDiffAt (hHOpen.mem_nhds (hBhalfPosSubH hp))).isSymmSndFDerivAt (by norm_num)
      have hFD (v w : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ U q v) p w = fderiv ℝ (fderiv ℝ U) p w v := by
        have h1 := ((hUCD2.fderiv_of_isOpen hHOpen (m := (1 : ℕ∞)) (by norm_num)).contDiffAt (hHOpen.mem_nhds (hBhalfPosSubH hp))).differentiableAt one_ne_zero
        have h2 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p h1.hasFDerivAt).fderiv
        change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ U) p w = _
        rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      rw [hFD (1, 0) (0, 1), hFD (0, 1) (1, 0)]; exact hSymm (0, 1) (1, 0)
    have hWEv : W =ᶠ[𝓝 p] fun q => fderiv ℝ U q (0, 1) :=
      Filter.eventually_of_mem (isOpen_fst_pos.mem_nhds (show 0 < p.1 from hp.2)) fun q hq => if_pos hq
    have hwnFD (n : ℕ) (v : ℝ × ℝ) : fderiv ℝ (w_n n) p v = (fderiv ℝ U (p.1, p.2 + h_n n) v - fderiv ℝ U p v) / h_n n := by
      have hpShift : (p.1, p.2 + h_n n) ∈ H := by
        have hpB := hp.1
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, max_lt_iff] at hpB
        have h1 := abs_lt.mp hpB.1; have h2 := abs_lt.mp hpB.2
        exact ⟨⟨hp.2, by linarith only [h1.2]⟩, ⟨by linarith only [h2.1, hhnPos n], by linarith only [h2.2, hhnLt n]⟩⟩
      exact shift_diffQuot_fderiv
        (((hUCD2.contDiffAt (hHOpen.mem_nhds hpShift)).differentiableAt (by norm_num)).hasFDerivAt)
        (((hUCD2.contDiffAt (hHOpen.mem_nhds (hBhalfPosSubH hp))).differentiableAt (by norm_num)).hasFDerivAt) v
    have hLimT : Tendsto (fun n => fderiv ℝ (w_n n) p (1, 0)) atTop (𝓝 (fderiv ℝ W p (1, 0))) := by
      simp_rw [hwnFD _ (1, 0)]
      rw [hWEv.fderiv_eq, ← hSchwarzU]
      have hd : HasDerivAt (fun s => fderiv ℝ U (p.1, s) (1, 0)) (fderiv ℝ (fun q => fderiv ℝ U q (1, 0)) p (0, 1)) p.2 := by
        have h1 : HasFDerivAt (fun q => fderiv ℝ U q (1, 0)) (fderiv ℝ (fun q => fderiv ℝ U q (1, 0)) p) p :=
          ((hUtCD1.contDiffAt (hHOpen.mem_nhds (hBhalfPosSubH hp))).differentiableAt one_ne_zero).hasFDerivAt
        exact h1.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      have hS : Tendsto (fun s => (fderiv ℝ U (p.1, p.2 + s) (1, 0) - fderiv ℝ U p (1, 0)) / s)
          (𝓝[>] 0) (𝓝 (fderiv ℝ (fun q => fderiv ℝ U q (1, 0)) p (0, 1))) := by
        simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero_right
      exact hS.comp hhnTend
    have hLimY : Tendsto (fun n => fderiv ℝ (w_n n) p (0, 1)) atTop (𝓝 (fderiv ℝ W p (0, 1))) := by
      simp_rw [hwnFD _ (0, 1)]
      rw [hWEv.fderiv_eq]
      have hd : HasDerivAt (fun s => fderiv ℝ U (p.1, s) (0, 1)) (fderiv ℝ (fun q => fderiv ℝ U q (0, 1)) p (0, 1)) p.2 := by
        have h1 : HasFDerivAt (fun q => fderiv ℝ U q (0, 1)) (fderiv ℝ (fun q => fderiv ℝ U q (0, 1)) p) p :=
          ((hUyCD1.contDiffAt (hHOpen.mem_nhds (hBhalfPosSubH hp))).differentiableAt one_ne_zero).hasFDerivAt
        exact h1.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      have hS : Tendsto (fun s => (fderiv ℝ U (p.1, p.2 + s) (0, 1) - fderiv ℝ U p (0, 1)) / s)
          (𝓝[>] 0) (𝓝 (fderiv ℝ (fun q => fderiv ℝ U q (0, 1)) p (0, 1))) := by
        simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero_right
      exact hS.comp hhnTend
    exact (hLimT.pow 2).add (hLimY.pow 2)
  have hFatou : (∫⁻ p in B_halfPos, ENNReal.ofReal ((fderiv ℝ W p (1, 0)) ^ 2 + (fderiv ℝ W p (0, 1)) ^ 2)) ≤
      ENNReal.ofReal E_big := by
    let g_n (n : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal ((fderiv ℝ (w_n n) p (1, 0)) ^ 2 + (fderiv ℝ (w_n n) p (0, 1)) ^ 2)
    have hMeas (n : ℕ) : AEMeasurable (g_n n) (volume.restrict B_halfPos) := by
      have hwnCD1 : ContDiffOn ℝ 1 (w_n n) B_halfPos :=
        (((hUCD2.of_le (by norm_cast)).comp (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const))
          fun p hp => by
            have hpB := hp.1
            rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, max_lt_iff] at hpB
            have h1 := abs_lt.mp hpB.1; have h2 := abs_lt.mp hpB.2
            exact ⟨⟨hp.2, by linarith only [h1.2]⟩, ⟨by linarith only [h2.1, hhnPos n], by linarith only [h2.2, hhnLt n]⟩⟩).sub
          ((hUCD2.of_le (by norm_cast)).mono hBhalfPosSubH)).div_const (h_n n)
      have hC : ContinuousOn (fun p => (fderiv ℝ (w_n n) p (1, 0)) ^ 2 + (fderiv ℝ (w_n n) p (0, 1)) ^ 2) B_halfPos :=
        (((hwnCD1.continuousOn_fderiv_of_isOpen hBhalfPosOpen le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).pow 2).add
        (((hwnCD1.continuousOn_fderiv_of_isOpen hBhalfPosOpen le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).pow 2)
      exact (ENNReal.continuous_ofReal.comp_continuousOn hC).aemeasurable hBhalfPosOpen.measurableSet
    have hAELim : ∀ᵐ p ∂(volume.restrict B_halfPos),
        ENNReal.ofReal ((fderiv ℝ W p (1, 0)) ^ 2 + (fderiv ℝ W p (0, 1)) ^ 2) = liminf (fun n => g_n n p) atTop := by
      filter_upwards [ae_restrict_mem hBhalfPosOpen.measurableSet] with p hp
      exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hGradLim p hp)).liminf_eq).symm
    rw [lintegral_congr_ae hAELim]
    refine (MeasureTheory.lintegral_liminf_le' hMeas).trans ?_
    refine liminf_le_of_le ⟨0, Eventually.of_forall fun _ => zero_le⟩ fun b hb => ?_
    rcases hb.exists with ⟨n, hn⟩
    refine hn.trans ?_
    have hIntN : IntegrableOn (fun p => (fderiv ℝ (w_n n) p (1, 0)) ^ 2 + (fderiv ℝ (w_n n) p (0, 1)) ^ 2) B_halfPos := by
      haveI : IsFiniteMeasure (volume.restrict B_halfPos) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono (show B_halfPos ⊆ B_half from fun _ h => h.1)).trans_lt MeasureTheory.measure_ball_lt_top⟩
      have hwnCD1 : ContDiffOn ℝ 1 (w_n n) B_halfPos :=
        (((hUCD2.of_le (by norm_cast)).comp (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const))
          fun p hp => by
            have hpB := hp.1
            rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, max_lt_iff] at hpB
            have h1 := abs_lt.mp hpB.1; have h2 := abs_lt.mp hpB.2
            exact ⟨⟨hp.2, by linarith only [h1.2]⟩, ⟨by linarith only [h2.1, hhnPos n], by linarith only [h2.2, hhnLt n]⟩⟩).sub
          ((hUCD2.of_le (by norm_cast)).mono hBhalfPosSubH)).div_const (h_n n)
      have hC : ContinuousOn (fun p => (fderiv ℝ (w_n n) p (1, 0)) ^ 2 + (fderiv ℝ (w_n n) p (0, 1)) ^ 2) B_halfPos :=
        (((hwnCD1.continuousOn_fderiv_of_isOpen hBhalfPosOpen le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).pow 2).add
        (((hwnCD1.continuousOn_fderiv_of_isOpen hBhalfPosOpen le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).pow 2)
      -- Bounded on `B_halfPos` since `|∇U|` is uniformly bounded on `H`!
      have hUGradB (q : ℝ × ℝ) (hq : q ∈ H) : |fderiv ℝ U q (1, 0)| ≤ M_t + C_h2 ∧ |fderiv ℝ U q (0, 1)| ≤ c_hi + B + C_h2 := by
        have hP₁FD (r : ℝ × ℝ) (hr : r.2 ∈ Ioo (-1 : ℝ) 1) :
            fderiv ℝ (fun z : ℝ × ℝ => g z.2 + (1 / 2 : ℝ) * z.1 ^ 2 * h₂ z.2) r (1, 0) = r.1 * h₂ r.2 ∧
            fderiv ℝ (fun z : ℝ × ℝ => g z.2 + (1 / 2 : ℝ) * z.1 ^ 2 * h₂ z.2) r (0, 1) = deriv g r.2 + (1 / 2 : ℝ) * r.1 ^ 2 * deriv h₂ r.2 :=
          p1_fderiv (((hgCD1.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt)
            ((((hh2CD.of_le (by norm_cast)).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt)
        have hd1 := ((hFCD2.contDiffAt (hHOpen.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
        have hd2 := ((hP₁CD2.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith only [hq.1.1], hq.1.2⟩, hq.2⟩)).differentiableAt (by norm_num)).hasFDerivAt
        have hFD : fderiv ℝ U q = fderiv ℝ F q - fderiv ℝ (fun z : ℝ × ℝ => g z.2 + (1 / 2 : ℝ) * z.1 ^ 2 * h₂ z.2) q := (hd1.sub hd2).fderiv
        have hh2_0 : |h₂ q.2| ≤ C_h2 := by
          have h1 := (hh2Jet 1 zero_lt_one le_rfl).bound 0 (by omega) (0, q.2) ⟨⟨by norm_num, by norm_num⟩, hq.2⟩
          rwa [iterY_zero] at h1
        have hh2_1 : |deriv h₂ q.2| ≤ C_h2 := by
          have h1 := (hh2Jet 1 zero_lt_one le_rfl).bound 1 (by omega) (0, q.2) ⟨⟨by norm_num, by norm_num⟩, hq.2⟩
          rwa [iterY_of_y_only, iteratedDeriv_one] at h1
        rw [hFD, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, (hP₁FD q hq.2).1, (hP₁FD q hq.2).2]
        constructor
        · have hA := abs_sub (fderiv ℝ F q (1, 0)) (q.1 * h₂ q.2)
          rw [abs_mul, abs_of_pos hq.1.1] at hA
          nlinarith only [hA, hFtB q hq, hq.1.1, hq.1.2, hh2_0, hCh2Pos]
        · have hFyEq := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds hq)).differentiableAt (by norm_num))
          have hFyAbs : |fderiv ℝ F q (0, 1)| ≤ c_hi := by
            rw [← hFyEq, abs_of_neg (by linarith only [hclo, (hFyB q hq).1])]; exact (hFyB q hq).2
          have hDgAbs : |deriv g q.2| ≤ B := by rw [← iteratedDeriv_one]; exact hgB 1 le_rfl (by omega) q.2 hq.2
          have hTri1 := abs_sub (fderiv ℝ F q (0, 1)) (deriv g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * deriv h₂ q.2)
          have hTri2 := abs_add_le (deriv g q.2) ((1 / 2 : ℝ) * q.1 ^ 2 * deriv h₂ q.2)
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg q.1)] at hTri2
          have hSq : q.1 ^ 2 ≤ 1 := by nlinarith only [hq.1.1, hq.1.2]
          nlinarith only [hTri1, hTri2, hFyAbs, hDgAbs, hSq, hh2_1, hCh2Pos]
      let M_n : ℝ := 2 * (2 * (M_t + C_h2 + c_hi + B + C_h2) / h_n n) ^ 2
      refine (MemLp.of_bound (hC.aestronglyMeasurable hBhalfPosOpen.measurableSet) M_n ?_).integrable one_le_two
      filter_upwards [ae_restrict_mem hBhalfPosOpen.measurableSet] with p hp
      have hpShift : (p.1, p.2 + h_n n) ∈ H := by
        have hpB := hp.1
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, max_lt_iff] at hpB
        have h1 := abs_lt.mp hpB.1; have h2 := abs_lt.mp hpB.2
        exact ⟨⟨hp.2, by linarith only [h1.2]⟩, ⟨by linarith only [h2.1, hhnPos n], by linarith only [h2.2, hhnLt n]⟩⟩
      have hFDn (v : ℝ × ℝ) : fderiv ℝ (w_n n) p v = (fderiv ℝ U (p.1, p.2 + h_n n) v - fderiv ℝ U p v) / h_n n :=
        shift_diffQuot_fderiv
          (((hUCD2.contDiffAt (hHOpen.mem_nhds hpShift)).differentiableAt (by norm_num)).hasFDerivAt)
          (((hUCD2.contDiffAt (hHOpen.mem_nhds (hBhalfPosSubH hp))).differentiableAt (by norm_num)).hasFDerivAt) v
      have hb1 := hUGradB p (hBhalfPosSubH hp); have hb2 := hUGradB (p.1, p.2 + h_n n) hpShift
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hFDn (1, 0), hFDn (0, 1)]
      have hA : |(fderiv ℝ U (p.1, p.2 + h_n n) (1, 0) - fderiv ℝ U p (1, 0)) / h_n n| ≤ 2 * (M_t + C_h2 + c_hi + B + C_h2) / h_n n := by
        rw [abs_div, abs_of_pos (hhnPos n)]
        exact div_le_div_of_nonneg_right (by linarith only [abs_sub (fderiv ℝ U (p.1, p.2 + h_n n) (1, 0)) (fderiv ℝ U p (1, 0)), hb1.1, hb2.1, hclo, hchi, hB, hCh2Pos]) (hhnPos n).le
      have hB' : |(fderiv ℝ U (p.1, p.2 + h_n n) (0, 1) - fderiv ℝ U p (0, 1)) / h_n n| ≤ 2 * (M_t + C_h2 + c_hi + B + C_h2) / h_n n := by
        rw [abs_div, abs_of_pos (hhnPos n)]
        exact div_le_div_of_nonneg_right (by linarith only [abs_sub (fderiv ℝ U (p.1, p.2 + h_n n) (0, 1)) (fderiv ℝ U p (0, 1)), hb1.2, hb2.2, hMt, hCh2Pos]) (hhnPos n).le
      have hS1 := pow_le_pow_left₀ (abs_nonneg _) hA 2
      have hS2 := pow_le_pow_left₀ (abs_nonneg _) hB' 2
      rw [sq_abs] at hS1 hS2; dsimp only [M_n]; linarith only [hS1, hS2]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntN (Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hStepN n).2.2
  -- Extract `IntegrableOn (W_t² + W_y²) B_halfPos`, `∫ ≤ E_big`, and `MemLp 2` on `K ∩ {t > 0}`!
  have hWGradInt : IntegrableOn (fun p => (fderiv ℝ W p (1, 0)) ^ 2 + (fderiv ℝ W p (0, 1)) ^ 2) B_halfPos := by
    have hC : ContinuousOn (fun p => (fderiv ℝ W p (1, 0)) ^ 2 + (fderiv ℝ W p (0, 1)) ^ 2) B_halfPos :=
      (((hWCD1Pos.continuousOn_fderiv_of_isOpen hBhalfPosOpen le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).pow 2).add
      (((hWCD1Pos.continuousOn_fderiv_of_isOpen hBhalfPosOpen le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).pow 2)
    refine ⟨hC.aestronglyMeasurable hBhalfPosOpen.measurableSet, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
    exact hFatou.trans_lt ENNReal.ofReal_lt_top
  have hWEnergyPos : (∫ p in B_halfPos, ((fderiv ℝ W p (1, 0)) ^ 2 + (fderiv ℝ W p (0, 1)) ^ 2)) ≤ E_big := by
    have h1 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hWGradInt (Eventually.of_forall fun _ => by positivity)
    rw [← h1] at hFatou
    exact (ENNReal.ofReal_le_ofReal_iff hEbigPos.le).mp hFatou
  have hWDirMemLp (v : ℝ × ℝ) (hv : v = (1, 0) ∨ v = (0, 1)) (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKSub : K ⊆ B_half) :
      MemLp (fun p => fderiv ℝ W p v) 2 (volume.restrict (K ∩ {p : ℝ × ℝ | 0 < p.1})) := by
    have hSub : K ∩ {p : ℝ × ℝ | 0 < p.1} ⊆ B_halfPos := fun _ hp => ⟨hKSub hp.1, hp.2⟩
    have hC : ContinuousOn (fun p => fderiv ℝ W p v) (K ∩ {p : ℝ × ℝ | 0 < p.1}) :=
      ((hWCD1Pos.continuousOn_fderiv_of_isOpen hBhalfPosOpen le_rfl).clm_apply (continuousOn_const (c := v))).mono hSub
    refine (memLp_two_iff_integrable_sq (hC.aestronglyMeasurable (hK.measurableSet.inter (isOpen_fst_pos).measurableSet))).mpr ?_
    refine (hWGradInt.mono_set hSub).mono' ((hC.pow 2).aestronglyMeasurable (hK.measurableSet.inter (isOpen_fst_pos).measurableSet)) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases hv with rfl | rfl
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  -- Step 3: Weak PDE for `W` on `B_halfPos`, then odd reflection via `weakDivElliptic_oddRefl_of_halfPlane`!
  have hF_y_even_pos (p : ℝ × ℝ) (hp : p ∈ B_halfPos) : F_y_even p = fderiv ℝ F p (0, 1) := by
    have hpH := hBhalfPosSubH hp
    have hd1 := ((hFCD2.contDiffAt (hHOpen.mem_nhds hpH)).differentiableAt (by norm_num)).hasFDerivAt
    have hd2 := ((hP₁CD2.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith only [hpH.1.1], hpH.1.2⟩, hpH.2⟩)).differentiableAt (by norm_num)).hasFDerivAt
    have hP1y := (p1_fderiv (((hgCD1.contDiffAt (isOpen_Ioo.mem_nhds hpH.2)).differentiableAt one_ne_zero).hasDerivAt)
      ((((hh2CD.of_le (by norm_cast)).contDiffAt (isOpen_Ioo.mem_nhds hpH.2)).differentiableAt one_ne_zero).hasDerivAt)).2
    have hUFDy : fderiv ℝ U p (0, 1) = fderiv ℝ F p (0, 1) - (deriv g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * deriv h₂ p.2) := by
      have hEq : fderiv ℝ U p = fderiv ℝ F p - fderiv ℝ (fun z : ℝ × ℝ => g z.2 + (1 / 2 : ℝ) * z.1 ^ 2 * h₂ z.2) p := (hd1.sub hd2).fderiv
      rw [hEq, ContinuousLinearMap.sub_apply, hP1y]
    dsimp only [F_y_even, W_odd, W]
    rw [if_pos hp.2.le, oddRefl_of_nonneg _ hp.2.le, if_pos hp.2, hUFDy]; ring
  have hFyEvenBounds (p : ℝ × ℝ) (hp : p ∈ B_half) : c_lo ≤ -F_y_even p ∧ -F_y_even p ≤ c_hi := by
    have hEv (q : ℝ × ℝ) : F_y_even (-q.1, q.2) = F_y_even q := by
      dsimp only [F_y_even, W_odd]; rcases lt_trichotomy q.1 0 with hN | h0 | hP
      · rw [if_pos (by linarith only [hN]), if_neg (not_le.mpr hN), oddRefl_neg_fst _ hN.ne]; ring
      · have hq0 : q = (0, q.2) := by ext <;> simp [h0]
        rw [hq0, neg_zero]
      · rw [if_neg (by linarith only [hP]), if_pos hP.le, oddRefl_neg_fst _ hP.ne']; ring
    rcases lt_trichotomy p.1 0 with hN | h0 | hP
    · rw [← hEv p, hF_y_even_pos _ ⟨hBhalfSymm p hp, by linarith only [hN]⟩]
      have hEq := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds (hBhalfPosSubH ⟨hBhalfSymm p hp, by linarith only [hN]⟩))).differentiableAt (by norm_num))
      rw [← hEq]; exact hFyB _ (hBhalfPosSubH ⟨hBhalfSymm p hp, by linarith only [hN]⟩)
    · have hp0 : p = (0, p.2) := by ext <;> simp [h0]
      rw [hp0]; dsimp only [F_y_even, W_odd, W]
      rw [if_pos le_rfl, oddRefl_of_nonneg _ le_rfl, if_neg (lt_irrefl 0)]
      simpa using hgDerivB p.2 (hBhalfSubBox hp).2
    · rw [hF_y_even_pos p ⟨hp, hP⟩]
      have hEq := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds (hBhalfPosSubH ⟨hp, hP⟩))).differentiableAt (by norm_num))
      rw [← hEq]; exact hFyB _ (hBhalfPosSubH ⟨hp, hP⟩)
  have haEvenBounds (p : ℝ × ℝ) (hp : p ∈ B_half) : lam ≤ a_even p ∧ a_even p ≤ Lam := by
    have hB' := hFyEvenBounds p hp
    have hNeg : F_y_even p < 0 := by linarith only [hclo, hB'.1]
    have hPowEq : (F_y_even p) ^ 4 = (-F_y_even p) ^ 4 := by ring
    dsimp only [a_even, lam, Lam]; rw [hPowEq]
    exact ⟨div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (hclo.trans_le hB'.1) 4) (pow_le_pow_left₀ (hclo.trans_le hB'.1).le hB'.2 4),
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hclo 4) (pow_le_pow_left₀ hclo.le hB'.1 4)⟩
  -- `IsTangentialJet` order-0 (`C^{0, α₀}`) bounds on `a_even` and `Q_0` on `B_half`!
  have hBhalfDiam (p : ℝ × ℝ) (hp : p ∈ B_half) (q : ℝ × ℝ) (hq : q ∈ B_half) : dist p q ≤ 1 := by
    rw [Metric.mem_ball] at hp hq
    exact le_of_lt (calc dist p q ≤ dist p 0 + dist 0 q := dist_triangle p 0 q
      _ < 1 / 2 + 1 / 2 := add_lt_add hp (by rw [dist_comm]; exact hq)
      _ = 1 := by norm_num)
  have hJetWodd0 : IsTangentialJet B_half 0 α₀ C_W W_odd :=
    ⟨fun j hj => by omega,
     fun j hj p hp => by rcases Nat.eq_zero_of_le_zero hj with rfl; rw [iterY_zero]; exact (hWoddBd p hp).trans (le_max_left _ _),
     fun j hj p hp q hq => by
       rcases Nat.eq_zero_of_le_zero hj with rfl; rw [iterY_zero]
       exact (hWoddHold p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))⟩
  have hWoddSymm (p : ℝ × ℝ) : W_odd (-p.1, p.2) = -W_odd p := by
    rcases eq_or_ne p.1 0 with h0 | hNe
    · have hp0 : p = (0, p.2) := by ext <;> simp [h0]
      rw [hp0, neg_zero]; dsimp only [W_odd, W]; rw [oddRefl_of_nonneg _ le_rfl, if_neg (lt_irrefl 0), neg_zero]
    · exact oddRefl_neg_fst W hNe
  have hJetWabs0 : IsTangentialJet B_half 0 α₀ C_W (fun p => if 0 ≤ p.1 then W_odd p else -W_odd p) :=
    (hJetWodd0.even_of_odd hα₀Pos.le hCWPos.le hBhalfSymm hWoddSymm).2
  have hJetG1_0 : IsTangentialJet B_half 0 α₀ (2 * B) (fun p => deriv g p.2) := by
    have h1 := IsTangentialJet.of_y_only (U := B_half) (y₁ := -1) (y₂ := 1) (D_U := 1) (m := 0)
      hα₀Pos (by linarith only [hα₀Le]) hB le_rfl (fun p hp => (hBhalfSubBox hp).2) hBhalfDiam
      (by exact ((hgCD.of_le (by norm_cast)).deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞)) (by norm_num)))
      (fun j hj y hy => by
        rw [← iteratedDeriv_one, iteratedDeriv_add_shift]; exact hgB (j + 1) (by omega) (by omega) y hy)
    exact h1.mono_const (by rw [Real.one_rpow, mul_one]; linarith only [hB])
  have hJetG2_0 : IsTangentialJet B_half 0 α₀ (2 * B) (fun p => iteratedDeriv 2 g p.2) := by
    have hg2CD : ContDiffOn ℝ 1 (iteratedDeriv 2 g) (Ioo (-1 : ℝ) 1) := by
      have h1 : ContDiffOn ℝ 4 (deriv g) (Ioo (-1 : ℝ) 1) :=
        (hgCD.deriv_of_isOpen isOpen_Ioo (m := (4 : ℕ∞)) (by norm_num))
      have h2 : ContDiffOn ℝ 3 (deriv (deriv g)) (Ioo (-1 : ℝ) 1) :=
        h1.deriv_of_isOpen isOpen_Ioo (m := (3 : ℕ∞)) (by norm_num)
      have hEq : iteratedDeriv 2 g = deriv (deriv g) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [hEq]; exact h2.of_le (by norm_cast)
    have h1 := IsTangentialJet.of_y_only (U := B_half) (y₁ := -1) (y₂ := 1) (D_U := 1) (m := 0)
      hα₀Pos (by linarith only [hα₀Le]) hB le_rfl (fun p hp => (hBhalfSubBox hp).2) hBhalfDiam hg2CD
      (fun j hj y hy => by rw [iteratedDeriv_add_shift]; exact hgB (j + 2) (by omega) (by omega) y hy)
    exact h1.mono_const (by rw [Real.one_rpow, mul_one]; linarith only [hB])
  have hJetH2_α0 := (hh2Jet α₀ hα₀Pos (by linarith only [hα₀Le])).mono_set hBhalfSubBox
  have hJetDh2_1 : IsTangentialJet B_half 1 α₀ C_h2 (fun p => deriv h₂ p.2) :=
    hJetH2_α0.derivY.congr hBhalfOpen (g₂ := fun p => deriv h₂ p.2) fun p _ => by
      rw [iterY_of_y_only, iteratedDeriv_one]
  have hJetDh2_0 : IsTangentialJet B_half 0 α₀ C_h2 (fun p => deriv h₂ p.2) :=
    hJetDh2_1.mono_order (Nat.zero_le 1)
  have hJetD2h2_0 : IsTangentialJet B_half 0 α₀ C_h2 (fun p => iteratedDeriv 2 h₂ p.2) :=
    hJetDh2_1.derivY.congr hBhalfOpen (g₂ := fun p => iteratedDeriv 2 h₂ p.2) fun p _ => by
      rw [iterY_of_y_only, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hJetTsq_0 : IsTangentialJet B_half 0 α₀ (max ((1 / 2 : ℝ) ^ 2 / 2) ((1 / 2 : ℝ) * 1 ^ (1 - α₀)))
      (fun p => (1 / 2 : ℝ) * p.1 ^ 2) :=
    IsTangentialJet.t_sq (by norm_num) hα₀Pos (by linarith only [hα₀Le]) le_rfl
      (fun p hp => by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Prod.fst_zero, sub_zero, max_lt_iff] at hp; exact hp.1.le)
      hBhalfDiam 0
  have hJetFy0 : IsTangentialJet B_half 0 α₀ C_Fy F_y_even :=
    (hJetWabs0.add hBhalfOpen hJetG1_0).add hBhalfOpen
      (hJetTsq_0.mul hBhalfOpen (by positivity) hCh2Pos.le hJetDh2_0)
  have hJetA0 : IsTangentialJet B_half 0 α₀ H_a a_even := by
    have hInv := tangentialJet_inv hBhalfOpen hCFyNN hclo hJetFy0 fun p hp => by
      have hNeg : F_y_even p < 0 := by linarith only [hclo, (hFyEvenBounds p hp).1]
      rw [abs_of_neg hNeg]; exact (hFyEvenBounds p hp).1
    have hInv2 := hInv.mul hBhalfOpen hCinvNN hCinvNN hInv
    have hInv4 := (hInv2.mul hBhalfOpen (by positivity) (by positivity) hInv2).congr hBhalfOpen
      (g₂ := fun p => (F_y_even p)⁻¹ ^ 4) fun _ _ => by ring
    have hA := (hInv4.const_mul hBhalfOpen (Real.pi ^ 2)).congr hBhalfOpen (g₂ := a_even) fun _ _ => by
      dsimp only [a_even]; rw [div_eq_mul_inv, inv_pow]
    exact hA.mono_const (by rw [abs_of_nonneg (sq_nonneg Real.pi)]; dsimp only [H_a, C_inv4, C_inv2]; ring_nf; exact le_rfl)
  have hJetR1_0 : IsTangentialJet B_half 0 α₀ C_R1 R₁_even := by
    have hGInv := tangentialJet_inv hBhalfOpen (by positivity) hclo hJetG1_0 fun p hp => by
      have hNeg : deriv g p.2 < 0 := by linarith only [hclo, (hgDerivB p.2 (hBhalfSubBox hp).2).1]
      rw [abs_of_neg hNeg]; exact (hgDerivB p.2 (hBhalfSubBox hp).2).1
    have hGInv2 := hGInv.mul hBhalfOpen hCginvNN hCginvNN hGInv
    have hGInv4 := (hGInv2.mul hBhalfOpen (by positivity) (by positivity) hGInv2).congr hBhalfOpen
      (g₂ := fun p => (deriv g p.2)⁻¹ ^ 4) fun _ _ => by ring
    have hGA := (hGInv4.const_mul hBhalfOpen (Real.pi ^ 2)).congr hBhalfOpen
      (g₂ := fun p => Real.pi ^ 2 / (deriv g p.2) ^ 4) fun _ _ => by dsimp only; rw [div_eq_mul_inv, inv_pow]
    rw [abs_of_nonneg (sq_nonneg Real.pi)] at hGA
    have hTerm1 := (hGA.sub hBhalfOpen hJetA0).mul hBhalfOpen (by positivity) (by positivity) hJetG2_0
    have hTerm2 := (hJetTsq_0.mul hBhalfOpen (by positivity) hHaNN hJetA0).mul hBhalfOpen (by positivity) hCh2Pos.le hJetD2h2_0
    exact ((hTerm1.sub hBhalfOpen hTerm2).congr hBhalfOpen (g₂ := R₁_even) fun _ _ => by dsimp only [R₁_even]).mono_const
      (by dsimp only [C_R1, C_ginv4, C_ginv2]; ring_nf; exact le_rfl)
  have hR1Even (p : ℝ × ℝ) (_hp : p ∈ B_half) : R₁_even (-p.1, p.2) = R₁_even p := by
    have hEvFy : F_y_even (-p.1, p.2) = F_y_even p := by
      dsimp only [F_y_even]; rcases lt_trichotomy p.1 0 with hN | h0 | hP
      · rw [if_pos (by linarith only [hN]), if_neg (not_le.mpr hN), hWoddSymm p]; ring
      · have hp0 : p = (0, p.2) := by ext <;> simp [h0]
        rw [hp0, neg_zero]
      · rw [if_neg (by linarith only [hP]), if_pos hP.le, hWoddSymm p]; ring
    dsimp only [R₁_even, a_even]; rw [hEvFy]; ring
  have hR1Zero (y : ℝ) (_hy : (0, y) ∈ B_half) : R₁_even (0, y) = 0 := by
    have hFy0 : F_y_even (0, y) = deriv g y := by
      dsimp only [F_y_even, W_odd, W]; rw [if_pos le_rfl, oddRefl_of_nonneg _ le_rfl, if_neg (lt_irrefl 0)]; ring
    dsimp only [R₁_even, a_even]; rw [hFy0]; ring
  have hJetQ0_0 : IsTangentialJet B_half 0 α₀ H_f Q_0 :=
    hJetR1_0.odd_of_even_zero hBhalfOpen hα₀Pos.le (by dsimp only [C_R1]; positivity) hBhalfSymm hBhalfZero hR1Even hR1Zero
  -- Weak PDE for `W` on `B_halfPos`: `∫ (W_t ψ_t + a_even W_y ψ_y) = ∫ R₁_even ψ_y`!
  have hWPDEPos : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ B_halfPos →
      (∫ p : ℝ × ℝ, (fderiv ℝ W p (1, 0) * fderiv ℝ ψ p (1, 0) +
        a_even p * fderiv ℝ W p (0, 1) * fderiv ℝ ψ p (0, 1))) =
      ∫ p : ℝ × ℝ, R₁_even p * fderiv ℝ ψ p (0, 1) := by
    intro ψ hψ hComp hSub
    have hFyPDE := inverseHeight_weakDivElliptic_Fy_open hHOpen hFCD2 hFPDE
      (fun p hp => by linarith only [hclo, (hFyB p hp).1]) hψ hComp (hSub.trans hBhalfPosSubH)
    have hth2CD1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.1 * deriv h₂ p.2) B_halfPos :=
      contDiffOn_fst.mul (((hh2CD.of_le (by norm_cast)).deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞)) (by norm_num)).comp
        contDiffOn_snd fun p hp => (hBhalfSubBox hp.1).2)
    have hh2CD1B : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => h₂ p.2) B_halfPos :=
      (hh2CD.of_le (by norm_cast)).comp contDiffOn_snd fun p hp => (hBhalfSubBox hp.1).2
    have hIBP_t := (ibp_open_dir hBhalfPosOpen hth2CD1 hψ hComp hSub).1
    have hIBP_y := (ibp_open_dir hBhalfPosOpen hh2CD1B hψ hComp hSub).2
    have hDtEq : (∫ p, fderiv ℝ (fun q : ℝ × ℝ => q.1 * deriv h₂ q.2) p (1, 0) * ψ p) =
        ∫ p, fderiv ℝ (fun q : ℝ × ℝ => h₂ q.2) p (0, 1) * ψ p := by
      refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
      by_cases hp : p ∈ B_halfPos
      · have h1 : fderiv ℝ (fun q : ℝ × ℝ => q.1 * deriv h₂ q.2) p (1, 0) = deriv h₂ p.2 := by
          have hd := ((hth2CD1.contDiffAt (hBhalfPosOpen.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
          have hA := (hd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
          have hB : deriv (fun s : ℝ => s * deriv h₂ p.2) p.1 = deriv h₂ p.2 :=
            (((hasDerivAt_id p.1).mul_const (deriv h₂ p.2)).deriv).trans (one_mul _)
          exact hA.symm.trans hB
        have h2 : fderiv ℝ (fun q : ℝ × ℝ => h₂ q.2) p (0, 1) = deriv h₂ p.2 := by
          have hd := ((hh2CD1B.contDiffAt (hBhalfPosOpen.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
          exact (hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm.trans rfl
        rw [h1, h2]
      · have h0 : ψ p = 0 := image_eq_zero_of_notMem_tsupport fun hT => hp (hSub hT)
        simp [h0]
    have hTH2Id : (∫ p, p.1 * deriv h₂ p.2 * fderiv ℝ ψ p (1, 0)) = ∫ p, h₂ p.2 * fderiv ℝ ψ p (0, 1) := by
      linarith only [hIBP_t, hIBP_y, hDtEq]
    have hWParts (p : ℝ × ℝ) (hp : p ∈ B_halfPos) :
        fderiv ℝ W p (1, 0) = fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (1, 0) - p.1 * deriv h₂ p.2 ∧
        fderiv ℝ W p (0, 1) = fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (0, 1) -
          (iteratedDeriv 2 g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * iteratedDeriv 2 h₂ p.2) := by
      have hEqNear : W =ᶠ[𝓝 p] fun q => fderiv ℝ F q (0, 1) - (deriv g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * deriv h₂ q.2) := by
        filter_upwards [hBhalfPosOpen.mem_nhds hp] with q hq
        have h1 := hF_y_even_pos q hq
        dsimp only [F_y_even, W_odd] at h1
        rw [if_pos hq.2.le, oddRefl_of_nonneg _ hq.2.le] at h1
        linarith only [h1]
      rw [hEqNear.fderiv_eq]
      have hFyCD1 : ContDiffOn ℝ 1 (fun q => fderiv ℝ F q (0, 1)) H :=
        (hFCD2.fderiv_of_isOpen hHOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
      have hSubCD1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => deriv g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * deriv h₂ q.2) B_halfPos :=
        (((hgCD.of_le (by norm_cast)).deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞)) (by norm_num)).comp contDiffOn_snd fun p (h : p ∈ B_halfPos) => (hBhalfSubBox h.1).2).add
          ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul
            (((hh2CD.of_le (by norm_cast)).deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞)) (by norm_num)).comp contDiffOn_snd fun p (h : p ∈ B_halfPos) => (hBhalfSubBox h.1).2))
      have hd1 := ((hFyCD1.contDiffAt (hHOpen.mem_nhds (hBhalfPosSubH hp))).differentiableAt one_ne_zero).hasFDerivAt
      have hd2 := ((hSubCD1.contDiffAt (hBhalfPosOpen.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
      have hDSub (v : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ F q (0, 1) - (deriv g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * deriv h₂ q.2)) p v =
          fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p v - fderiv ℝ (fun q : ℝ × ℝ => deriv g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * deriv h₂ q.2) p v := by
        change fderiv ℝ ((fun q => fderiv ℝ F q (0, 1)) - fun q => deriv g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * deriv h₂ q.2) p v = _
        rw [(hd1.sub hd2).fderiv]; simp
      have hSubT : fderiv ℝ (fun q : ℝ × ℝ => deriv g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * deriv h₂ q.2) p (1, 0) = p.1 * deriv h₂ p.2 := by
        have h1 := (hd2.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
        have h2 : deriv (fun s : ℝ => deriv g p.2 + (1 / 2 : ℝ) * s ^ 2 * deriv h₂ p.2) p.1 = p.1 * deriv h₂ p.2 := by
          have h := ((((hasDerivAt_pow 2 p.1).const_mul (1 / 2 : ℝ)).mul_const (deriv h₂ p.2)).const_add (deriv g p.2)).deriv
          convert h using 1; ring
        exact h1.symm.trans h2
      have hSubY : fderiv ℝ (fun q : ℝ × ℝ => deriv g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * deriv h₂ q.2) p (0, 1) =
          iteratedDeriv 2 g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * iteratedDeriv 2 h₂ p.2 := by
        have h1 := (hd2.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
        have hg2D : HasDerivAt (deriv g) (iteratedDeriv 2 g p.2) p.2 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (((hgCD.of_le (by norm_cast)).deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞)) (by norm_num)).contDiffAt
            (isOpen_Ioo.mem_nhds (hBhalfSubBox hp.1).2)).differentiableAt one_ne_zero |>.hasDerivAt
        have hh22D : HasDerivAt (deriv h₂) (iteratedDeriv 2 h₂ p.2) p.2 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (((hh2CD.of_le (by norm_cast)).deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞)) (by norm_num)).contDiffAt
            (isOpen_Ioo.mem_nhds (hBhalfSubBox hp.1).2)).differentiableAt one_ne_zero |>.hasDerivAt
        exact h1.symm.trans (hg2D.add (hh22D.const_mul ((1 / 2 : ℝ) * p.1 ^ 2))).deriv
      rw [hDSub (1, 0), hDSub (0, 1), hSubT, hSubY]; exact ⟨rfl, rfl⟩
    have hIntComp {f' φ : ℝ × ℝ → ℝ} (hf' : ContinuousOn f' B_halfPos) (hφC : Continuous φ)
        (hφComp : HasCompactSupport φ) (hφSub : tsupport φ ⊆ B_halfPos) : Integrable (fun p => f' p * φ p) volume := by
      have hOn : IntegrableOn (fun p => f' p * φ p) (tsupport φ) volume :=
        ((hf'.mono hφSub).mul hφC.continuousOn).integrableOn_compact hφComp.isCompact
      refine ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ tsupport φ
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
    obtain ⟨hψtC, hψtComp, hψtSub⟩ := test_dir_props hψ hComp hSub (1, 0)
    obtain ⟨hψyC, hψyComp, hψySub⟩ := test_dir_props hψ hComp hSub (0, 1)
    have hFyCD1 : ContDiffOn ℝ 1 (fun q => fderiv ℝ F q (0, 1)) H :=
      (hFCD2.fderiv_of_isOpen hHOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    have haC : ContinuousOn a_even B_halfPos :=
      (continuousOn_of_holder hα₀Pos hHaNN (hJetA0.holder 0 le_rfl)).mono fun _ hp => hp.1
    have hR1C : ContinuousOn R₁_even B_halfPos :=
      (continuousOn_of_holder hα₀Pos (by dsimp only [C_R1]; positivity) (hJetR1_0.holder 0 le_rfl)).mono fun _ hp => hp.1
    have hI_F : Integrable (fun p => fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (1, 0) * fderiv ℝ ψ p (1, 0) +
        a_even p * fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (0, 1) * fderiv ℝ ψ p (0, 1)) volume :=
      (hIntComp (((hFyCD1.continuousOn_fderiv_of_isOpen hHOpen le_rfl).clm_apply
        (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).mono hBhalfPosSubH) hψtC hψtComp hψtSub).add
      (hIntComp (haC.mul (((hFyCD1.continuousOn_fderiv_of_isOpen hHOpen le_rfl).clm_apply
        (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).mono hBhalfPosSubH)) hψyC hψyComp hψySub)
    have hI_th2 := hIntComp hth2CD1.continuousOn hψtC hψtComp hψtSub
    have hI_h2 := hIntComp hh2CD1B.continuousOn hψyC hψyComp hψySub
    have hI_W : Integrable (fun p => fderiv ℝ W p (1, 0) * fderiv ℝ ψ p (1, 0) +
        a_even p * fderiv ℝ W p (0, 1) * fderiv ℝ ψ p (0, 1)) volume :=
      (hIntComp ((hWCD1Pos.continuousOn_fderiv_of_isOpen hBhalfPosOpen le_rfl).clm_apply
        (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))) hψtC hψtComp hψtSub).add
      (hIntComp (haC.mul ((hWCD1Pos.continuousOn_fderiv_of_isOpen hBhalfPosOpen le_rfl).clm_apply
        (continuousOn_const (c := ((0 : ℝ), (1 : ℝ)))))) hψyC hψyComp hψySub)
    have hI_R := hIntComp hR1C hψyC hψyComp hψySub
    have hFyPDE' : (∫ p, (fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (1, 0) * fderiv ℝ ψ p (1, 0) +
        a_even p * fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (0, 1) * fderiv ℝ ψ p (0, 1))) = 0 := by
      refine Eq.trans ?_ hFyPDE
      refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
      by_cases hp : p ∈ B_halfPos
      · dsimp only [a_even]; rw [hF_y_even_pos p hp]
      · have h0t : fderiv ℝ ψ p (1, 0) = 0 := image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (1, 0)) fun hT => hp (hψtSub hT)
        have h0y : fderiv ℝ ψ p (0, 1) = 0 := image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun hT => hp (hψySub hT)
        simp [h0t, h0y]
    have hDiff0 : (∫ p, (fderiv ℝ W p (1, 0) * fderiv ℝ ψ p (1, 0) + a_even p * fderiv ℝ W p (0, 1) * fderiv ℝ ψ p (0, 1))) -
        (∫ p, R₁_even p * fderiv ℝ ψ p (0, 1)) = 0 := by
      rw [← integral_sub hI_W hI_R]
      have h0 : (∫ p, (fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (1, 0) * fderiv ℝ ψ p (1, 0) +
          a_even p * fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (0, 1) * fderiv ℝ ψ p (0, 1))) -
          ((∫ p, p.1 * deriv h₂ p.2 * fderiv ℝ ψ p (1, 0)) - (∫ p, h₂ p.2 * fderiv ℝ ψ p (0, 1))) = 0 := by
        rw [hFyPDE', hTH2Id, sub_self, sub_self]
      have hI_thSub : Integrable (fun p => p.1 * deriv h₂ p.2 * fderiv ℝ ψ p (1, 0) - h₂ p.2 * fderiv ℝ ψ p (0, 1)) volume :=
        hI_th2.sub hI_h2
      refine Eq.trans ?_ h0
      rw [← integral_sub hI_th2 hI_h2, ← integral_sub hI_F hI_thSub]
      refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
      by_cases hp : p ∈ B_halfPos
      · obtain ⟨hWt, hWy⟩ := hWParts p hp
        dsimp only [R₁_even, h₂, boundaryH2]
        rw [hWt, hWy, inv_pow, ← div_eq_mul_inv]
        ring
      · have h0t : fderiv ℝ ψ p (1, 0) = 0 := image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (1, 0)) fun hT => hp (hψtSub hT)
        have h0y : fderiv ℝ ψ p (0, 1) = 0 := image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun hT => hp (hψySub hT)
        simp [h0t, h0y]
    linarith only [hDiff0]
  have hCR1NN : 0 ≤ C_R1 := by dsimp only [C_R1, H_a, C_inv4, C_inv2, C_ginv4, C_ginv2]; positivity
  have hWeakRefl := weakDivElliptic_oddRefl_of_halfPlane (a := a_even) (f₂ := R₁_even) hBhalfOpen hBhalfSymm hLamPos.le hCR1NN
    ((continuousOn_of_holder hα₀Pos hHaNN (hJetA0.holder 0 le_rfl)).mono fun _ hp => hp.1)
    ((continuousOn_of_holder hα₀Pos hCR1NN (hJetR1_0.holder 0 le_rfl)).mono fun _ hp => hp.1)
    (fun p hp _ => by rw [abs_of_pos (hlamPos.trans_le (haEvenBounds p hp).1)]; exact (haEvenBounds p hp).2)
    (fun p hp _ => by simpa only [iterY_zero] using hJetR1_0.bound 0 le_rfl p hp)
    hWContPos hW0 hWCD1Pos (hWDirMemLp (1, 0) (Or.inl rfl)) (hWDirMemLp (0, 1) (Or.inr rfl)) hWPDEPos
  -- Replace `evenRefl a_even` by `a_even` and `oddRefl R₁_even` by `Q_0` (agreeing everywhere on `B_half`!):
  have hWeakMain : IsWeakDivEllipticRHS B_half a_even (fun _ => 0) Q_0 W_odd
      (evenRefl (fun p => fderiv ℝ W p (1, 0))) (oddRefl (fun p => fderiv ℝ W p (0, 1))) :=
    { w_memLp := hWeakRefl.w_memLp
      gt_memLp := hWeakRefl.gt_memLp
      gy_memLp := hWeakRefl.gy_memLp
      weak_dt := hWeakRefl.weak_dt
      weak_dy := hWeakRefl.weak_dy
      weak_pde := fun ψ hψ hComp hSub => by
        have h1 := hWeakRefl.weak_pde ψ hψ hComp hSub
        have haEq (p : ℝ × ℝ) (hp : p ∈ B_half) : evenRefl a_even p = a_even p := by
          have hEvFy : F_y_even (-p.1, p.2) = F_y_even p := by
            dsimp only [F_y_even]; rcases lt_trichotomy p.1 0 with hN | h0 | hP
            · rw [if_pos (by linarith only [hN]), if_neg (not_le.mpr hN), hWoddSymm p]; ring
            · have hp0 : p = (0, p.2) := by ext <;> simp [h0]
              rw [hp0, neg_zero]
            · rw [if_neg (by linarith only [hP]), if_pos hP.le, hWoddSymm p]; ring
          dsimp only [evenRefl, a_even]; split_ifs with h
          · rfl
          · rw [hEvFy]
        have hQEq (p : ℝ × ℝ) (hp : p ∈ B_half) : oddRefl R₁_even p = Q_0 p := by
          dsimp only [oddRefl, Q_0]; split_ifs with h
          · rfl
          · rw [hR1Even p hp]
        have hL : (∫ p, (evenRefl (fun q => fderiv ℝ W q (1, 0)) p * fderiv ℝ ψ p (1, 0) +
            a_even p * oddRefl (fun q => fderiv ℝ W q (0, 1)) p * fderiv ℝ ψ p (0, 1))) =
            ∫ p, (evenRefl (fun q => fderiv ℝ W q (1, 0)) p * fderiv ℝ ψ p (1, 0) +
            evenRefl a_even p * oddRefl (fun q => fderiv ℝ W q (0, 1)) p * fderiv ℝ ψ p (0, 1)) :=
          congr_arg (MeasureTheory.integral volume) (funext fun p => by
            by_cases hp : p ∈ B_half
            · rw [haEq p hp]
            · have h0y : fderiv ℝ ψ p (0, 1) = 0 :=
                image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun hT => hp ((test_dir_props hψ hComp hSub (0, 1)).2.2 hT)
              simp [h0y])
        have hR : (∫ p, ((0 : ℝ) * fderiv ℝ ψ p (1, 0) + Q_0 p * fderiv ℝ ψ p (0, 1))) =
            ∫ p, ((0 : ℝ) * fderiv ℝ ψ p (1, 0) + oddRefl R₁_even p * fderiv ℝ ψ p (0, 1)) :=
          congr_arg (MeasureTheory.integral volume) (funext fun p => by
            by_cases hp : p ∈ B_half
            · rw [hQEq p hp]
            · have h0y : fderiv ℝ ψ p (0, 1) = 0 :=
                image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun hT => hp ((test_dir_props hψ hComp hSub (0, 1)).2.2 hT)
              simp [h0y])
        rw [hL, hR]; exact h1 }
  -- Step 4: Energy bound on `ball p (1/16) ⊆ B_half` (`≤ 2 * E_big`) + `schauder_interior_holder_of_weakDivElliptic`!
  have hPadB0 (p : ℝ × ℝ) (hp : p ∈ B₀) : Metric.closedBall p (1 / 16) ⊆ B_half := fun x hx => by
    rw [Metric.mem_ball] at hp ⊢; rw [Metric.mem_closedBall] at hx
    calc dist x 0 ≤ dist x p + dist p 0 := dist_triangle _ _ _
      _ < 1 / 16 + 3 / 8 := add_lt_add_of_le_of_lt hx hp
      _ < 1 / 2 := by norm_num
  have hEnergyB0 (p : ℝ × ℝ) (hp : p ∈ B₀) :
      (∫ q in Metric.ball p (1 / 16), ((evenRefl (fun z => fderiv ℝ W z (1, 0)) q) ^ 2 +
        (oddRefl (fun z => fderiv ℝ W z (0, 1)) q) ^ 2)) ≤ 2 * E_big := by
    let G (q : ℝ × ℝ) : ℝ := (evenRefl (fun z => fderiv ℝ W z (1, 0)) q) ^ 2 + (oddRefl (fun z => fderiv ℝ W z (0, 1)) q) ^ 2
    have hBallSub : Metric.ball p (1 / 16) ⊆ B_half := Metric.ball_subset_closedBall.trans (hPadB0 p hp)
    have hGIntB : IntegrableOn G (Metric.ball p (1 / 16)) := by
      have hCl : IntegrableOn G (Metric.closedBall p (1 / 16)) :=
        (hWeakMain.gt_memLp _ (isCompact_closedBall p (1 / 16)) (hPadB0 p hp)).integrable_sq.add
          (hWeakMain.gy_memLp _ (isCompact_closedBall p (1 / 16)) (hPadB0 p hp)).integrable_sq
      exact hCl.mono_set Metric.ball_subset_closedBall
    have hGIntPos : IntegrableOn G B_halfPos :=
      hWGradInt.congr_fun (fun q hq => by dsimp only [G]; rw [evenRefl_of_nonneg _ hq.2.le, oddRefl_of_nonneg _ hq.2.le])
        hBhalfPosOpen.measurableSet
    have hGIntNeg : IntegrableOn G ((fun q : ℝ × ℝ => (-q.1, q.2)) ⁻¹' B_halfPos) := by
      have hMP := measurePreserving_neg_fst.restrict_preimage hBhalfPosOpen.measurableSet
      have h1 : IntegrableOn (G ∘ fun q : ℝ × ℝ => (-q.1, q.2)) ((fun q : ℝ × ℝ => (-q.1, q.2)) ⁻¹' B_halfPos) :=
        memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hGIntPos).comp_measurePreserving hMP)
      refine h1.congr_fun (fun q hq => ?_) (hBhalfPosOpen.preimage ((continuous_neg.comp continuous_fst).prodMk continuous_snd)).measurableSet
      have hN : q.1 < 0 := by have hP : 0 < (-q.1 : ℝ) := hq.2; linarith only [hP]
      dsimp only [G, Function.comp_apply]
      rw [evenRefl_of_neg _ hN, oddRefl_of_neg _ hN, evenRefl_of_nonneg _ (by linarith only [hN]),
        oddRefl_of_nonneg _ (by linarith only [hN]), neg_sq]
    have hGIntU : IntegrableOn G B_half := by
      have hAE : (B_half : Set (ℝ × ℝ)) =ᵐ[volume] ((B_halfPos ∪ (fun q : ℝ × ℝ => (-q.1, q.2)) ⁻¹' B_halfPos : Set (ℝ × ℝ))) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun q hq => ?_) volume_verticalLine_zero,
          measure_mono_null (fun q hq => by
            rcases hq.1 with h1 | h2
            · exact (hq.2 h1.1).elim
            · have := hBhalfSymm (-q.1, q.2) h2.1; rw [neg_neg] at this; exact (hq.2 this).elim) measure_empty⟩
        by_contra h0
        rcases lt_or_gt_of_ne h0 with hN | hP
        · exact hq.2 (Or.inr ⟨hBhalfSymm q hq.1, by linarith only [hN]⟩)
        · exact hq.2 (Or.inl ⟨hq.1, hP⟩)
      rw [IntegrableOn, Measure.restrict_congr_set hAE]
      exact integrableOn_union.mpr ⟨hGIntPos, hGIntNeg⟩
    have hMono : (∫ q in Metric.ball p (1 / 16), G q) ≤ ∫ q in B_half, G q :=
      setIntegral_mono_set hGIntU (Eventually.of_forall fun _ => by dsimp only [G]; positivity) (Eventually.of_forall hBallSub)
    have hEvenInd : Integrable (B_half.indicator G) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr hGIntU
    have hTwo := integral_eq_two_mul_pos_of_even_fst hEvenInd fun q hq0 => by
      by_cases hq : q ∈ B_half
      · rw [Set.indicator_of_mem (hBhalfSymm q hq), Set.indicator_of_mem hq]
        dsimp only [G]; rw [evenRefl_neg_fst, oddRefl_neg_fst _ hq0, neg_sq]
      · have hNot : (-q.1, q.2) ∉ B_half := fun hM => hq (by simpa using hBhalfSymm (-q.1, q.2) hM)
        rw [Set.indicator_of_notMem hNot, Set.indicator_of_notMem hq]
    rw [integral_indicator measurableSet_ball] at hTwo
    have hPosEq : (∫ q in {x : ℝ × ℝ | 0 < x.1}, B_half.indicator G q) =
        ∫ q in B_halfPos, ((fderiv ℝ W q (1, 0)) ^ 2 + (fderiv ℝ W q (0, 1)) ^ 2) := by
      rw [setIntegral_indicator measurableSet_ball, show {x : ℝ × ℝ | 0 < x.1} ∩ B_half = B_halfPos by ext; simp [B_halfPos, and_comm]]
      exact setIntegral_congr_fun hBhalfPosOpen.measurableSet fun q hq => by
        dsimp only [G]; rw [evenRefl_of_nonneg _ hq.2.le, oddRefl_of_nonneg _ hq.2.le]
    rw [hPosEq] at hTwo
    linarith only [hMono, hTwo, hWEnergyPos]
  obtain ⟨hCSNN, hWoddCD1, hAEt, hAEy, hSupS, hHoldS⟩ :=
    schauder_interior_holder_of_weakDivElliptic Metric.isOpen_ball hlamPos hlamLeLam hα₀Pos (by linarith only [hα₀Le])
      hHaNN hHfNN (by norm_num : (0 : ℝ) < 1 / 16) (by positivity : 0 ≤ 2 * E_big) hPadB0
      (fun p hp => (haEvenBounds p hp).1) (fun p hp => (haEvenBounds p hp).2)
      (hJetA0.holder 0 le_rfl) (fun _ _ _ _ => by rw [sub_self, abs_zero]; positivity)
      (hJetQ0_0.holder 0 le_rfl) hWoddCont hWeakMain hEnergyB0
  have hB0Sub : B₀ ⊆ B_half := Metric.ball_subset_ball (by norm_num)
  have hC1GeCS : C_S ≤ C₁ := le_trans (le_max_left C_S 0) (le_trans (le_max_left _ _) (by dsimp only [C₁]; linarith))
  have hC1GeMw0 : M_w0 ≤ C₁ := le_trans (le_max_left M_w0 H_W) (le_trans (le_max_right _ _) (by dsimp only [C₁]; linarith))
  have hC1GeHW : H_W ≤ C₁ := le_trans (le_max_right M_w0 H_W) (le_trans (le_max_right _ _) (by dsimp only [C₁]; linarith))
  refine ⟨fun p hp => hFyEvenBounds p (hB0Sub hp), hWoddCD1,
    fun p hp => ⟨(hWoddBd p (hB0Sub hp)).trans hC1GeMw0, (hSupS p hp).1.trans hC1GeCS, (hSupS p hp).2.trans hC1GeCS⟩,
    fun p hp q hq => ⟨?_, (hHoldS p hp q hq).1.trans (mul_le_mul_of_nonneg_right hC1GeCS (Real.rpow_nonneg dist_nonneg _)),
      (hHoldS p hp q hq).2.trans (mul_le_mul_of_nonneg_right hC1GeCS (Real.rpow_nonneg dist_nonneg _))⟩, ?_⟩
  · -- Upgrade `dist p q ^ α₀ ≤ dist p q ^ α₁` since `dist p q ≤ 1` on `B₀ = ball 0 (3/8)` and `α₁ ≤ α₀`!
    have hDistLe1 : dist p q ≤ 1 := hBhalfDiam p (hB0Sub hp) q (hB0Sub hq)
    have hPow : dist p q ^ α₀ ≤ dist p q ^ α₁ := by
      rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with h0 | hdPos
      · rw [← h0, Real.zero_rpow hα₀Pos.ne', Real.zero_rpow (half_pos hα₀Pos).ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hdPos hDistLe1 (by dsimp only [α₁]; linarith only [hα₀Pos])
    exact (hWoddHold p (hB0Sub hp) q (hB0Sub hq)).trans
      ((mul_le_mul_of_nonneg_left hPow hHWPos.le).trans (mul_le_mul_of_nonneg_right hC1GeHW (Real.rpow_nonneg dist_nonneg _)))
  · -- Construct `IsWeakDivEllipticRHS B₀ a_even 0 Q_0 W_odd (∂_t W_odd) (∂_y W_odd)` from `hWeakMain`, `hAEt`, `hAEy`:
    have hMemLpB0 {f' : ℝ × ℝ → ℝ} (hf' : ContinuousOn f' B₀) (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKSub : K ⊆ B₀) :
        MemLp f' 2 (volume.restrict K) := by
      obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hf'.mono hKSub).norm).bddAbove
      haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      refine MemLp.of_bound ((hf'.mono hKSub).aestronglyMeasurable hK.measurableSet) (max M 0) ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact (hM ⟨x, hx, rfl⟩).trans (le_max_left M 0)
    have hWtC : ContinuousOn (fun p => fderiv ℝ W_odd p (1, 0)) B₀ :=
      (hWoddCD1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
    have hWyC : ContinuousOn (fun p => fderiv ℝ W_odd p (0, 1)) B₀ :=
      (hWoddCD1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
    exact {
      w_memLp := hMemLpB0 hWoddCD1.continuousOn
      gt_memLp := hMemLpB0 hWtC
      gy_memLp := hMemLpB0 hWyC
      weak_dt := fun ψ hψ hComp hSub => (ibp_open_dir Metric.isOpen_ball hWoddCD1 hψ hComp hSub).1
      weak_dy := fun ψ hψ hComp hSub => (ibp_open_dir Metric.isOpen_ball hWoddCD1 hψ hComp hSub).2
      weak_pde := fun ψ hψ hComp hSub => by
        have h1 := hWeakMain.weak_pde ψ hψ hComp (hSub.trans hB0Sub)
        rw [← h1]
        have hAE_t := (ae_restrict_iff' measurableSet_ball).mp hAEt
        have hAE_y := (ae_restrict_iff' measurableSet_ball).mp hAEy
        refine integral_congr_ae ?_
        filter_upwards [hAE_t, hAE_y] with p hpt hpy
        by_cases hp : p ∈ B₀
        · rw [hpt hp, hpy hp]
        · have h0t : fderiv ℝ ψ p (1, 0) = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (1, 0)) fun hT => hp ((test_dir_props hψ hComp hSub (1, 0)).2.2 hT)
          have h0y : fderiv ℝ ψ p (0, 1) = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun hT => hp ((test_dir_props hψ hComp hSub (0, 1)).2.2 hT)
          simp [h0t, h0y]
    }

/-! ### Part 4: Tangential `y`-Bootstrap and Algebraic Normal-Derivative Recovery (`C^K` on Unit Half-Box) -/

/-- Recursive tangential right-hand side for `j`-th `y`-differentiation of
`div(diag(1, a) ∇W) = ∂_y Q₀`. -/
def tangentialRhs (a W Q₀ : ℝ × ℝ → ℝ) : ℕ → (ℝ × ℝ → ℝ)
  | 0 => Q₀
  | j + 1 => fun p => iterY (tangentialRhs a W Q₀ j) 1 p - iterY a 1 p * iterY W (j + 1) p

/-- Deterministic tangential jet bound for `tangentialRhs a W Q₀ j` at order `k + 1 - j`. -/
def tangentialRhsBound (C_a C_W C_Q : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => C_Q
  | j + 1 => tangentialRhsBound C_a C_W C_Q k j + (2 : ℝ) ^ (k + 1 - (j + 1) + 1) * C_a * C_W

private lemma tangentialRhsBound_nonneg {C_a C_W C_Q : ℝ} (ha : 0 ≤ C_a) (hW : 0 ≤ C_W) (hQ : 0 ≤ C_Q)
    (k j : ℕ) : 0 ≤ tangentialRhsBound C_a C_W C_Q k j := by
  induction j with
  | zero => exact hQ
  | succ r ih => dsimp only [tangentialRhsBound]; positivity

private lemma IsTangentialJet.iterY_shift {U : Set (ℝ × ℝ)} {m : ℕ} {α C : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsTangentialJet U m α C g) (r : ℕ) (hr : r ≤ m) :
    IsTangentialJet U (m - r) α C (iterY g r) := by
  induction r with
  | zero => simpa using h
  | succ s ih =>
    have hPrev := ih (by omega)
    have hCast : m - s = (m - (s + 1)) + 1 := by omega
    rw [hCast] at hPrev
    exact hPrev.derivY

private lemma tangentialRhs_jet {U : Set (ℝ × ℝ)} (hU : IsOpen U) {k : ℕ} {α C_a C_W C_Q : ℝ}
    (hCa : 0 ≤ C_a) (hCW : 0 ≤ C_W) {a W Q₀ : ℝ × ℝ → ℝ}
    (ha : IsTangentialJet U (k + 1) α C_a a)
    (hW : IsTangentialJet U (k + 1) α C_W W)
    (hQ : IsTangentialJet U (k + 1) α C_Q Q₀) :
    ∀ j ≤ k, IsTangentialJet U (k + 1 - j) α (tangentialRhsBound C_a C_W C_Q k j) (tangentialRhs a W Q₀ j) := by
  intro j
  induction j with
  | zero => intro _; simpa [tangentialRhs, tangentialRhsBound] using hQ
  | succ r ih =>
    intro hr
    have hPrev := ih (by omega)
    have hCast : k + 1 - r = (k + 1 - (r + 1)) + 1 := by omega
    rw [hCast] at hPrev
    have hQDeriv : IsTangentialJet U (k + 1 - (r + 1)) α (tangentialRhsBound C_a C_W C_Q k r)
        (iterY (tangentialRhs a W Q₀ r) 1) := hPrev.derivY
    have haDeriv : IsTangentialJet U (k + 1 - (r + 1)) α C_a (iterY a 1) :=
      ha.derivY.mono_order (by omega)
    have hWShift : IsTangentialJet U (k + 1 - (r + 1)) α C_W (iterY W (r + 1)) :=
      hW.iterY_shift (r + 1) (by omega)
    exact hQDeriv.sub hU (haDeriv.mul hU hCa hCW hWShift)

/-- Deterministic tangential jet bounds on `a_even` and `Q_0` of order `m` on any ball `ball 0 R`
(`R ≤ 1/2`) from `W_odd ∈ IsTangentialJet (ball 0 R) m α C_W` and `g ∈ C^{m+5}((-1, 1))`. -/
private lemma unitHalfBox_coeff_jets {c_lo B C_W : ℝ} (hclo : 0 < c_lo) (hB : 0 ≤ B) (hCW : 0 ≤ C_W) (m : ℕ) :
    ∃ C_a C_Q : ℝ, 0 < C_a ∧ 0 < C_Q ∧
    ∀ {R α : ℝ}, 0 < R → R ≤ 1 / 2 → 0 < α → α ≤ 1 →
      ∀ {g : ℝ → ℝ} {W_odd : ℝ × ℝ → ℝ},
        ContDiffOn ℝ (m + 5 : ℕ) g (Ioo (-1 : ℝ) 1) →
        (∀ y ∈ Ioo (-1 : ℝ) 1, c_lo ≤ -deriv g y) →
        (∀ j : ℕ, 1 ≤ j → j ≤ m + 5 → ∀ y ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv j g y| ≤ B) →
        (∀ p : ℝ × ℝ, W_odd (-p.1, p.2) = -W_odd p) →
        IsTangentialJet (Metric.ball (0 : ℝ × ℝ) R) m α C_W W_odd →
        let F_y_even : ℝ × ℝ → ℝ := fun p =>
          (if 0 ≤ p.1 then W_odd p else -W_odd p) + deriv g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * deriv (boundaryH2 g) p.2
        let a_even : ℝ × ℝ → ℝ := fun p => Real.pi ^ 2 / (F_y_even p) ^ 4
        let R₁_even : ℝ × ℝ → ℝ := fun p =>
          (Real.pi ^ 2 / (deriv g p.2) ^ 4 - a_even p) * iteratedDeriv 2 g p.2 -
          (1 / 2 : ℝ) * p.1 ^ 2 * a_even p * iteratedDeriv 2 (boundaryH2 g) p.2
        let Q_0 : ℝ × ℝ → ℝ := fun p => if 0 ≤ p.1 then R₁_even p else -R₁_even p
        (∀ p ∈ Metric.ball (0 : ℝ × ℝ) R, c_lo ≤ -F_y_even p) →
        IsTangentialJet (Metric.ball (0 : ℝ × ℝ) R) m α C_a a_even ∧
        IsTangentialJet (Metric.ball (0 : ℝ × ℝ) R) m α C_Q Q_0 := by
  obtain ⟨C_h2, hCh2Pos, hH2Jet⟩ := unitHalfBox_h2_jet hclo hB (m + 2)
  let C_Fy : ℝ := C_W + B + (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) * C_h2
  let C_inv : ℝ := invJetBound m c_lo C_Fy
  let C_inv2 : ℝ := (2 : ℝ) ^ (m + 1) * C_inv * C_inv
  let C_inv4 : ℝ := (2 : ℝ) ^ (m + 1) * C_inv2 * C_inv2
  let C_a : ℝ := Real.pi ^ 2 * C_inv4 + 1
  let C_ginv : ℝ := invJetBound m c_lo B
  let C_ginv2 : ℝ := (2 : ℝ) ^ (m + 1) * C_ginv * C_ginv
  let C_ginv4 : ℝ := (2 : ℝ) ^ (m + 1) * C_ginv2 * C_ginv2
  let C_R1 : ℝ := (2 : ℝ) ^ (m + 1) * (Real.pi ^ 2 * C_ginv4 + C_a) * B +
    (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) * C_a) * C_h2
  let C_Q : ℝ := 2 * C_R1 + 1
  have hCFyNN : 0 ≤ C_Fy := by dsimp only [C_Fy]; positivity
  have hCinvNN : 0 ≤ C_inv := invJetBound_nonneg m hclo hCFyNN
  have hCaPos : 0 < C_a := by dsimp only [C_a, C_inv4, C_inv2]; positivity
  have hCginvNN : 0 ≤ C_ginv := invJetBound_nonneg m hclo hB
  have hCR1NN : 0 ≤ C_R1 := by dsimp only [C_R1, C_ginv4, C_ginv2]; positivity
  refine ⟨C_a, C_Q, hCaPos, by dsimp only [C_Q]; positivity, ?_⟩
  intro R α hRPos hRLe hαPos hαLe g W_odd hgCD hgLo hgB hWoddSymm hJetW F_y_even a_even R₁_even Q_0 hFyLo
  let B_R : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) R
  have hBROpen : IsOpen B_R := Metric.isOpen_ball
  have hBRSymm : ∀ p ∈ B_R, (-p.1, p.2) ∈ B_R := fun p hp => by
    simpa only [B_R, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, abs_neg] using hp
  have hBRZero : ∀ p ∈ B_R, (0, p.2) ∈ B_R := fun p hp => by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero] at hp ⊢
    rw [abs_zero]; exact max_lt hRPos ((le_max_right _ _).trans_lt hp)
  have hBRSubBox : B_R ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun p hp => by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, max_lt_iff] at hp
    have h1 := abs_lt.mp hp.1; have h2 := abs_lt.mp hp.2
    exact ⟨⟨by linarith only [h1.1, hRLe], by linarith only [h1.2, hRLe]⟩,
      ⟨by linarith only [h2.1, hRLe], by linarith only [h2.2, hRLe]⟩⟩
  have hBRDiam : ∀ p ∈ B_R, ∀ q ∈ B_R, dist p q ≤ 1 := fun p hp q hq => by
    rw [Metric.mem_ball] at hp hq
    exact le_of_lt (calc dist p q ≤ dist p 0 + dist 0 q := dist_triangle p 0 q
      _ < R + R := add_lt_add hp (by rw [dist_comm]; exact hq)
      _ ≤ 1 := by linarith only [hRLe])
  have hIterCD (r : ℕ) (hr : r ≤ m + 5) : ContDiffOn ℝ (m + 5 - r : ℕ) (iteratedDeriv r g) (Ioo (-1 : ℝ) 1) := by
    induction r with
    | zero => simpa using hgCD
    | succ s ih =>
      have hPrev := ih (by omega)
      have hCast : ((m + 5 - (s + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((m + 5 - s : ℕ) : WithTop ℕ∞) := by norm_cast <;> omega
      simpa only [iteratedDeriv_succ] using hPrev.deriv_of_isOpen isOpen_Ioo hCast
  have hJetWabs : IsTangentialJet B_R m α C_W (fun p => if 0 ≤ p.1 then W_odd p else -W_odd p) :=
    (hJetW.even_of_odd hαPos.le hCW hBRSymm hWoddSymm).2
  have hJetG1 : IsTangentialJet B_R m α B (fun p => deriv g p.2) := by
    have hCD : ContDiffOn ℝ (m + 1 : ℕ) (deriv g) (Ioo (-1 : ℝ) 1) := by
      have h := (hIterCD 1 (by omega)).of_le (by norm_cast <;> omega : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ((m + 5 - 1 : ℕ) : WithTop ℕ∞))
      simpa only [iteratedDeriv_one] using h
    have h1 := IsTangentialJet.of_y_only (U := B_R) (y₁ := -1) (y₂ := 1) (D_U := 1) (m := m)
      hαPos hαLe hB le_rfl (fun p hp => (hBRSubBox hp).2) hBRDiam hCD
      (fun j hj y hy => by rw [← iteratedDeriv_one, iteratedDeriv_add_shift]; exact hgB (j + 1) (by omega) (by omega) y hy)
    exact h1.mono_const (by rw [Real.one_rpow, mul_one])
  have hJetG2 : IsTangentialJet B_R m α B (fun p => iteratedDeriv 2 g p.2) := by
    have hCD : ContDiffOn ℝ (m + 1 : ℕ) (iteratedDeriv 2 g) (Ioo (-1 : ℝ) 1) :=
      (hIterCD 2 (by omega)).of_le (by norm_cast <;> omega)
    have h1 := IsTangentialJet.of_y_only (U := B_R) (y₁ := -1) (y₂ := 1) (D_U := 1) (m := m)
      hαPos hαLe hB le_rfl (fun p hp => (hBRSubBox hp).2) hBRDiam hCD
      (fun j hj y hy => by rw [iteratedDeriv_add_shift]; exact hgB (j + 2) (by omega) (by omega) y hy)
    exact h1.mono_const (by rw [Real.one_rpow, mul_one])
  have hJetH2 : IsTangentialJet B_R (m + 2) α C_h2 (fun p => boundaryH2 g p.2) :=
    ((hH2Jet (by simpa [show m + 2 + 3 = m + 5 by omega] using hgCD) hgLo
      (fun j hj1 hj2 => hgB j hj1 (by omega))).2 α hαPos hαLe).mono_set hBRSubBox
  have hJetDh2_1 : IsTangentialJet B_R (m + 1) α C_h2 (fun p => deriv (boundaryH2 g) p.2) :=
    hJetH2.derivY.congr hBROpen (g₂ := fun p => deriv (boundaryH2 g) p.2) fun p _ => by
      rw [iterY_of_y_only, iteratedDeriv_one]
  have hJetDh2 : IsTangentialJet B_R m α C_h2 (fun p => deriv (boundaryH2 g) p.2) :=
    hJetDh2_1.mono_order (Nat.le_succ m)
  have hJetD2h2 : IsTangentialJet B_R m α C_h2 (fun p => iteratedDeriv 2 (boundaryH2 g) p.2) :=
    hJetDh2_1.derivY.congr hBROpen (g₂ := fun p => iteratedDeriv 2 (boundaryH2 g) p.2) fun p _ => by
      rw [iterY_of_y_only, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hJetTsq : IsTangentialJet B_R m α (1 / 2 : ℝ) (fun p => (1 / 2 : ℝ) * p.1 ^ 2) := by
    have h1 := IsTangentialJet.t_sq (U := B_R) (R := R) (D_U := 1) hRPos.le hαPos hαLe le_rfl
      (fun p hp => by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Prod.fst_zero, sub_zero, max_lt_iff] at hp; exact hp.1.le)
      hBRDiam m
    exact h1.mono_const (by rw [Real.one_rpow, mul_one]; exact max_le (by nlinarith only [hRPos, hRLe]) hRLe)
  have hJetFy : IsTangentialJet B_R m α C_Fy F_y_even :=
    (hJetWabs.add hBROpen hJetG1).add hBROpen (hJetTsq.mul hBROpen (by norm_num) hCh2Pos.le hJetDh2)
  have hJetA : IsTangentialJet B_R m α C_a a_even := by
    have hInv := tangentialJet_inv hBROpen hCFyNN hclo hJetFy fun p hp => by
      have hNeg : F_y_even p < 0 := by linarith only [hclo, hFyLo p hp]
      rw [abs_of_neg hNeg]; exact hFyLo p hp
    have hInv2 := hInv.mul hBROpen hCinvNN hCinvNN hInv
    have hInv4 := (hInv2.mul hBROpen (by positivity) (by positivity) hInv2).congr hBROpen
      (g₂ := fun p => (F_y_even p)⁻¹ ^ 4) fun _ _ => by ring
    have hA := (hInv4.const_mul hBROpen (Real.pi ^ 2)).congr hBROpen (g₂ := a_even) fun _ _ => by
      dsimp only [a_even]; rw [div_eq_mul_inv, inv_pow]
    exact hA.mono_const (by rw [abs_of_nonneg (sq_nonneg Real.pi)]; dsimp only [C_a, C_inv4, C_inv2]; linarith)
  have hJetR1 : IsTangentialJet B_R m α C_R1 R₁_even := by
    have hGInv := tangentialJet_inv hBROpen hB hclo hJetG1 fun p hp => by
      have hNeg : deriv g p.2 < 0 := by linarith only [hclo, hgLo p.2 (hBRSubBox hp).2]
      rw [abs_of_neg hNeg]; exact hgLo p.2 (hBRSubBox hp).2
    have hGInv2 := hGInv.mul hBROpen hCginvNN hCginvNN hGInv
    have hGInv4 := (hGInv2.mul hBROpen (by positivity) (by positivity) hGInv2).congr hBROpen
      (g₂ := fun p => (deriv g p.2)⁻¹ ^ 4) fun _ _ => by ring
    have hGA := (hGInv4.const_mul hBROpen (Real.pi ^ 2)).congr hBROpen
      (g₂ := fun p => Real.pi ^ 2 / (deriv g p.2) ^ 4) fun _ _ => by dsimp only; rw [div_eq_mul_inv, inv_pow]
    rw [abs_of_nonneg (sq_nonneg Real.pi)] at hGA
    have hTerm1 := (hGA.sub hBROpen hJetA).mul hBROpen (by positivity) hB hJetG2
    have hTerm2 := (hJetTsq.mul hBROpen (by norm_num) hCaPos.le hJetA).mul hBROpen (by positivity) hCh2Pos.le hJetD2h2
    exact ((hTerm1.sub hBROpen hTerm2).congr hBROpen (g₂ := R₁_even) fun _ _ => rfl).mono_const
      (by dsimp only [C_R1, C_ginv4, C_ginv2]; exact le_rfl)
  have hR1Even (p : ℝ × ℝ) (_hp : p ∈ B_R) : R₁_even (-p.1, p.2) = R₁_even p := by
    have hEvFy : F_y_even (-p.1, p.2) = F_y_even p := by
      dsimp only [F_y_even]; rcases lt_trichotomy p.1 0 with hN | h0 | hP
      · rw [if_pos (by linarith only [hN]), if_neg (not_le.mpr hN), hWoddSymm p]; ring
      · have hp0 : p = (0, p.2) := by ext <;> simp [h0]
        rw [hp0, neg_zero]
      · rw [if_neg (by linarith only [hP]), if_pos hP.le, hWoddSymm p]; ring
    dsimp only [R₁_even, a_even]; rw [hEvFy]; ring
  have hR1Zero (y : ℝ) (_hy : (0, y) ∈ B_R) : R₁_even (0, y) = 0 := by
    have hW0 : W_odd (0, y) = 0 := by
      have h := hWoddSymm (0, y); rw [neg_zero] at h; linarith only [h]
    have hFy0 : F_y_even (0, y) = deriv g y := by
      dsimp only [F_y_even]; rw [if_pos le_rfl, hW0]; ring
    dsimp only [R₁_even, a_even]; rw [hFy0]; ring
  have hJetQ0 : IsTangentialJet B_R m α C_Q Q_0 :=
    (hJetR1.odd_of_even_zero hBROpen hαPos.le hCR1NN hBRSymm hBRZero hR1Even hR1Zero).mono_const
      (by dsimp only [C_Q]; linarith)
  exact ⟨hJetA, hJetQ0⟩

set_option maxHeartbeats 800000 in
/-- **Higher-Order Tangential `y`-Bootstrap (`inverseHeight_unitHalfBox_tangential_bootstrap`)**:
for every `N : ℕ`, if `g ∈ C^{N+5}((-1, 1))`, then on `B_N := ball 0 ((3/8) * (1/3)^N)` with
`α_N := α₁ * (1/2)^N`:
1. `W_odd ∈ IsTangentialJet B_N (N + 1) α_N C_N`,
2. every `iterY W_odd j` (`j ≤ N`) is `ContDiffOn ℝ 1` on `B_N` with `C^{0, α_N}` `t`- and `y`-partials bounded by `C_N`,
3. `iterY W_odd N` solves `div(diag(1, a_even) ∇(iterY W_odd N)) = ∂_y (tangentialRhs a_even W_odd Q_0 N)` on `B_N`! -/
theorem inverseHeight_unitHalfBox_tangential_bootstrap {c_lo c_hi M_t B : ℝ}
    (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) (hMt : 0 ≤ M_t) (hB : 0 ≤ B) (N : ℕ) :
    let lam : ℝ := Real.pi ^ 2 / c_hi ^ 4
    let Lam : ℝ := Real.pi ^ 2 / c_lo ^ 4
    let α₁ : ℝ := splitWidmanExp lam Lam / 2
    let r_N : ℝ := (3 / 8 : ℝ) * (1 / 3 : ℝ) ^ N
    let α_N : ℝ := α₁ * (1 / 2 : ℝ) ^ N
    ∃ C_N : ℝ, 0 < C_N ∧ 0 < α_N ∧ α_N ≤ 1 / 4 ∧
    ∀ {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ},
      ContinuousOn F (Ico (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) →
      (∀ y ∈ Ioo (-1 : ℝ) 1, F (0, y) = g y) →
      ContDiffOn ℝ 2 F (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, SatisfiesInverseHeightEquation F p) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, |fderiv ℝ F p (1, 0)| ≤ M_t) →
      ContDiffOn ℝ (N + 5 : ℕ) g (Ioo (-1 : ℝ) 1) →
      (∀ j : ℕ, 1 ≤ j → j ≤ N + 5 → ∀ y ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv j g y| ≤ B) →
      let U : ℝ × ℝ → ℝ := fun p => F p - (g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * boundaryH2 g p.2)
      let W : ℝ × ℝ → ℝ := fun p => if 0 < p.1 then fderiv ℝ U p (0, 1) else 0
      let W_odd : ℝ × ℝ → ℝ := oddRefl W
      let F_y_even : ℝ × ℝ → ℝ := fun p =>
        (if 0 ≤ p.1 then W_odd p else -W_odd p) + deriv g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * deriv (boundaryH2 g) p.2
      let a_even : ℝ × ℝ → ℝ := fun p => Real.pi ^ 2 / (F_y_even p) ^ 4
      let R₁_even : ℝ × ℝ → ℝ := fun p =>
        (Real.pi ^ 2 / (deriv g p.2) ^ 4 - a_even p) * iteratedDeriv 2 g p.2 -
        (1 / 2 : ℝ) * p.1 ^ 2 * a_even p * iteratedDeriv 2 (boundaryH2 g) p.2
      let Q_0 : ℝ × ℝ → ℝ := fun p => if 0 ≤ p.1 then R₁_even p else -R₁_even p
      let B_N : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) r_N
      (∀ p ∈ B_N, c_lo ≤ -F_y_even p ∧ -F_y_even p ≤ c_hi) ∧
      IsTangentialJet B_N (N + 1) α_N C_N W_odd ∧
      (∀ j ≤ N, ContDiffOn ℝ 1 (iterY W_odd j) B_N ∧
        (∀ p ∈ B_N, |fderiv ℝ (iterY W_odd j) p (1, 0)| ≤ C_N ∧ |fderiv ℝ (iterY W_odd j) p (0, 1)| ≤ C_N) ∧
        (∀ p ∈ B_N, ∀ q ∈ B_N,
          |fderiv ℝ (iterY W_odd j) p (1, 0) - fderiv ℝ (iterY W_odd j) q (1, 0)| ≤ C_N * dist p q ^ α_N ∧
          |fderiv ℝ (iterY W_odd j) p (0, 1) - fderiv ℝ (iterY W_odd j) q (0, 1)| ≤ C_N * dist p q ^ α_N)) ∧
      IsWeakDivEllipticRHS B_N a_even (fun _ => 0) (tangentialRhs a_even W_odd Q_0 N) (iterY W_odd N)
        (fun p => fderiv ℝ (iterY W_odd N) p (1, 0)) (fun p => fderiv ℝ (iterY W_odd N) p (0, 1)) := by
  intro lam Lam α₁
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  have hlamPos : 0 < lam := by dsimp only [lam]; positivity
  have hlamLeLam : lam ≤ Lam := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hclo 4) (pow_le_pow_left₀ hclo.le hchi 4)
  induction N with
  | zero =>
    intro r_0 α_0
    have hr0 : r_0 = 3 / 8 := by dsimp only [r_0]; ring
    have hα0 : α_0 = α₁ := by dsimp only [α_0]; ring
    obtain ⟨C₁, hC1Pos, hα1Pos, hα1Le, hBase⟩ := inverseHeight_unitHalfBox_base_C2 hclo hchi hMt hB
    refine ⟨C₁, hC1Pos, by rw [hα0]; exact hα1Pos, by rw [hα0]; exact hα1Le, ?_⟩
    intro F g hFCont hFBdry hFCD2 hFPDE hFyB hFtB hgCD hgB U W W_odd F_y_even a_even R₁_even Q_0 B₀
    have hB0Eq : B₀ = Metric.ball (0 : ℝ × ℝ) (3 / 8) := by dsimp only [B₀]; rw [hr0]
    obtain ⟨hFyEv, hWCD1, hWBd, hWHold, hWPDE⟩ := hBase hFCont hFBdry hFCD2 hFPDE hFyB hFtB hgCD hgB
    rw [← hB0Eq] at hFyEv hWCD1 hWBd hWHold hWPDE
    rw [hα0]
    have hDeriv0 (p : ℝ × ℝ) (hp : p ∈ B₀) : HasDerivAt (fun s => W_odd (p.1, s)) (fderiv ℝ W_odd p (0, 1)) p.2 := by
      have hd : HasFDerivAt W_odd (fderiv ℝ W_odd p) p :=
        ((hWCD1.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
      exact hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have hIter1 (p : ℝ × ℝ) (hp : p ∈ B₀) : iterY W_odd 1 p = fderiv ℝ W_odd p (0, 1) := (hDeriv0 p hp).deriv
    have hJet1 : IsTangentialJet B₀ 1 α₁ C₁ W_odd := by
      refine ⟨fun j hj p hp => ?_, fun j hj p hp => ?_, fun j hj p hp q hq => ?_⟩
      · have : j = 0 := by omega
        subst this; rw [iterY_zero, hIter1 p hp]; exact hDeriv0 p hp
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
        · rw [iterY_zero]; exact (hWBd p hp).1
        · rw [hIter1 p hp]; exact (hWBd p hp).2.2
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
        · rw [iterY_zero]; exact (hWHold p hp q hq).1
        · rw [hIter1 p hp, hIter1 q hq]; exact (hWHold p hp q hq).2.2
    refine ⟨hFyEv, hJet1, fun j hj => ?_, hWPDE⟩
    rcases Nat.eq_zero_of_le_zero hj with rfl
    exact ⟨hWCD1, fun p hp => ⟨(hWBd p hp).2.1, (hWBd p hp).2.2⟩, fun p hp q hq => ⟨(hWHold p hp q hq).2.1, (hWHold p hp q hq).2.2⟩⟩
  | succ k ih =>
    intro r_next α_next
    let r_k : ℝ := (3 / 8 : ℝ) * (1 / 3 : ℝ) ^ k
    let α_k : ℝ := α₁ * (1 / 2 : ℝ) ^ k
    obtain ⟨C_k, hCkPos, hαkPos, hαkLe, hIH⟩ := ih
    have hrkPos : 0 < r_k := by dsimp only [r_k]; positivity
    have hrkLe : r_k ≤ 1 / 2 := by
      have h1 : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp only [r_k]; linarith only [h1]
    have hRPos : 0 < (2 / 3 : ℝ) * r_k := by positivity
    have hRHalf : ((2 / 3 : ℝ) * r_k) / 2 = r_next := by dsimp only [r_next, r_k]; rw [pow_succ]; ring
    have hαHalf : α_k / 2 = α_next := by dsimp only [α_next, α_k]; rw [pow_succ]; ring
    obtain ⟨C_a, C_Q, hCaPos, hCQPos, hCoeffJets⟩ := unitHalfBox_coeff_jets hclo hB hCkPos.le (k + 1)
    let C_Qk : ℝ := tangentialRhsBound C_a C_k C_Q k k
    have hCQkNN : 0 ≤ C_Qk := tangentialRhsBound_nonneg hCaPos.le hCkPos.le hCQPos.le k k
    let R : ℝ := (2 / 3 : ℝ) * r_k
    let H_rhs : ℝ := C_Qk + C_a * C_k + C_a * C_k
    let E_dq : ℝ :=
      (80 * max 1 Lam / min 1 lam) * 16 * C_k ^ 2 +
      (4 * (1 + lam⁻¹) / min 1 lam) * ((1 / 4 : ℝ) * R ^ 2 * (C_a * C_k + C_Qk) ^ 2)
    let C_S : ℝ := schauderConst lam Lam α_k C_a H_rhs (R / 8) E_dq
    let C_next : ℝ := max C_k (max C_S 0) + 1
    refine ⟨C_next, by dsimp only [C_next]; positivity, by rw [← hαHalf]; exact half_pos hαkPos,
      by rw [← hαHalf]; linarith only [hαkLe, hαkPos], ?_⟩
    intro F g hFCont hFBdry hFCD2 hFPDE hFyB hFtB hgCD hgB U W W_odd F_y_even a_even R₁_even Q_0 B_next
    let B_k : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) r_k
    have hBnextSub : B_next ⊆ B_k := Metric.ball_subset_ball (by
      have hP : (0 : ℝ) < (1 / 3 : ℝ) ^ k := by positivity
      dsimp only [r_next, r_k]; rw [pow_succ]; linarith only [hP])
    have hClosSub : Metric.closedBall (0 : ℝ × ℝ) R ⊆ B_k :=
      Metric.closedBall_subset_ball (by dsimp only [R]; linarith only [hrkPos])
    have hgCD_k : ContDiffOn ℝ (k + 5 : ℕ) g (Ioo (-1 : ℝ) 1) := hgCD.of_le (by norm_cast <;> omega)
    obtain ⟨hFyEv_k, hJetW_k, hCD1_k, hPDE_k⟩ :=
      hIH hFCont hFBdry hFCD2 hFPDE hFyB hFtB hgCD_k (fun j hj1 hj2 => hgB j hj1 (by omega))
    have hgDerivB := unitHalfBox_deriv_g_bounds hFCont hFBdry hFCD2 hFyB (hgCD.of_le (by norm_cast <;> omega))
    have hWoddSymm (p : ℝ × ℝ) : W_odd (-p.1, p.2) = -W_odd p := by
      rcases eq_or_ne p.1 0 with h0 | hNe
      · have hp0 : p = (0, p.2) := by ext <;> simp [h0]
        rw [hp0, neg_zero]; dsimp only [W_odd, W]; rw [oddRefl_of_nonneg _ le_rfl, if_neg (lt_irrefl 0), neg_zero]
      · exact oddRefl_neg_fst W hNe
    obtain ⟨hJetA_k, hJetQ0_k⟩ := hCoeffJets hrkPos hrkLe hαkPos (by linarith only [hαkLe])
      (by simpa [show k + 1 + 5 = (k + 1) + 5 from rfl] using hgCD) (fun y hy => (hgDerivB y hy).1)
      (fun j hj1 hj2 => hgB j hj1 (by omega)) hWoddSymm hJetW_k (fun p hp => (hFyEv_k p hp).1)
    have hJetQk : IsTangentialJet B_k 1 α_k C_Qk (tangentialRhs a_even W_odd Q_0 k) := by
      simpa only [Nat.add_sub_cancel_left] using
        tangentialRhs_jet Metric.isOpen_ball hCaPos.le hCkPos.le hJetA_k hJetW_k hJetQ0_k k le_rfl
    have haBounds (p : ℝ × ℝ) (hp : p ∈ B_k) : lam ≤ a_even p ∧ a_even p ≤ Lam := by
      have hB' := hFyEv_k p hp
      have hPowEq : (F_y_even p) ^ 4 = (-F_y_even p) ^ 4 := by ring
      dsimp only [a_even, lam, Lam]; rw [hPowEq]
      exact ⟨div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (hclo.trans_le hB'.1) 4) (pow_le_pow_left₀ (hclo.trans_le hB'.1).le hB'.2 4),
        div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hclo 4) (pow_le_pow_left₀ hclo.le hB'.1 4)⟩
    -- Apply `tangential_diffQuotient_schauder_step` to `w := iterY W_odd k` on `B_k`!
    obtain ⟨hCSNN, hwyCD1, hwyBd, hwyHold⟩ := tangential_diffQuotient_schauder_step Metric.isOpen_ball
      hRPos hlamPos hlamLeLam hαkPos (by linarith only [hαkLe])
      hCaPos.le hCaPos.le hCaPos.le hCQkNN hCQkNN hCkPos.le hCkPos.le hClosSub
      (hJetA_k.continuousOn hαkPos hCaPos.le (Nat.zero_le _))
      (hJetQk.continuousOn hαkPos hCQkNN (Nat.zero_le _))
      (hJetA_k.continuousOn hαkPos hCaPos.le (by omega))
      (hJetQk.continuousOn hαkPos hCQkNN le_rfl)
      (hCD1_k k le_rfl).1
      (fun p hp => (haBounds p hp).1) (fun p hp => (haBounds p hp).2)
      (hJetA_k.holder 0 (Nat.zero_le _))
      (fun p hp => hJetA_k.hasDeriv 0 (by omega) p hp)
      (hJetA_k.bound 1 (by omega)) (hJetA_k.holder 1 (by omega))
      (fun p hp => hJetQk.hasDeriv 0 (by omega) p hp)
      (hJetQk.bound 1 le_rfl) (hJetQk.holder 1 le_rfl)
      (hCD1_k k le_rfl).2.1 (hCD1_k k le_rfl).2.2 hPDE_k
    rw [hRHalf] at hwyCD1 hwyBd hwyHold
    rw [hαHalf] at hwyHold
    -- Identify `iterY W_odd (k + 1)` with `fun p => fderiv ℝ (iterY W_odd k) p (0, 1)` on `B_k`!
    have hWk1Eq : Set.EqOn (iterY W_odd (k + 1)) (fun p => fderiv ℝ (iterY W_odd k) p (0, 1)) B_k := fun p hp => by
      have hd : HasFDerivAt (iterY W_odd k) (fderiv ℝ (iterY W_odd k) p) p :=
        (((hCD1_k k le_rfl).1.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
      exact (hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    have hWk1CD1 : ContDiffOn ℝ 1 (iterY W_odd (k + 1)) B_next := hwyCD1.congr (hWk1Eq.mono hBnextSub)
    have hWk1FD (p : ℝ × ℝ) (hp : p ∈ B_next) (v : ℝ × ℝ) :
        fderiv ℝ (iterY W_odd (k + 1)) p v = fderiv ℝ (fun q => fderiv ℝ (iterY W_odd k) q (0, 1)) p v := by
      have hEv : iterY W_odd (k + 1) =ᶠ[𝓝 p] fun q => fderiv ℝ (iterY W_odd k) q (0, 1) :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (hBnextSub hp)) hWk1Eq
      rw [hEv.fderiv_eq]
    have hBnextDiam (p : ℝ × ℝ) (hp : p ∈ B_next) (q : ℝ × ℝ) (hq : q ∈ B_next) : dist p q ≤ 1 := by
      have hp' := hBnextSub hp; have hq' := hBnextSub hq
      rw [Metric.mem_ball] at hp' hq'
      exact le_of_lt (calc dist p q ≤ dist p 0 + dist 0 q := dist_triangle p 0 q
        _ < r_k + r_k := add_lt_add hp' (by rw [dist_comm]; exact hq')
        _ ≤ 1 := by linarith only [hrkLe])
    have hPowStep (p : ℝ × ℝ) (hp : p ∈ B_next) (q : ℝ × ℝ) (hq : q ∈ B_next) : dist p q ^ α_k ≤ dist p q ^ α_next := by
      rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with h0 | hdPos
      · rw [← h0, Real.zero_rpow hαkPos.ne', Real.zero_rpow (by rw [← hαHalf]; exact (half_pos hαkPos).ne')]
      · exact Real.rpow_le_rpow_of_exponent_ge hdPos (hBnextDiam p hp q hq) (by rw [← hαHalf]; linarith only [hαkPos])
    have hCnextGeCk : C_k ≤ C_next := le_trans (le_max_left _ _) (by dsimp only [C_next]; linarith)
    have hCnextGeCS : C_S ≤ C_next := le_trans (le_max_left C_S 0) (le_trans (le_max_right _ _) (by dsimp only [C_next]; linarith))
    have hJetW_low : IsTangentialJet B_next (k + 1) α_next C_k W_odd := by
      have h1 := (hJetW_k.mono_set hBnextSub).mono_alpha (α₁ := α_next) hCkPos.le (by rw [← hαHalf]; exact half_pos hαkPos)
        (by rw [← hαHalf]; linarith only [hαkPos]) le_rfl hBnextDiam
      simpa only [Real.one_rpow, mul_one] using h1
    have hDerivK1 (p : ℝ × ℝ) (hp : p ∈ B_next) :
        HasDerivAt (fun s => iterY W_odd (k + 1) (p.1, s)) (fderiv ℝ (iterY W_odd (k + 1)) p (0, 1)) p.2 := by
      have hd : HasFDerivAt (iterY W_odd (k + 1)) (fderiv ℝ (iterY W_odd (k + 1)) p) p :=
        ((hWk1CD1.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
      exact hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have hIterK2 (p : ℝ × ℝ) (hp : p ∈ B_next) : iterY W_odd (k + 2) p = fderiv ℝ (iterY W_odd (k + 1)) p (0, 1) :=
      (hDerivK1 p hp).deriv
    have hJetW_next : IsTangentialJet B_next (k + 2) α_next C_next W_odd := by
      refine ⟨fun j hj p hp => ?_, fun j hj p hp => ?_, fun j hj p hp q hq => ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hLt | rfl
        · exact hJetW_low.hasDeriv j hLt p hp
        · rw [hIterK2 p hp]; exact hDerivK1 p hp
      · rcases Nat.lt_or_eq_of_le hj with hLt | rfl
        · exact (hJetW_low.bound j (Nat.le_of_lt_succ hLt) p hp).trans hCnextGeCk
        · rw [hIterK2 p hp, hWk1FD p hp (0, 1)]; exact (hwyBd p hp).2.trans hCnextGeCS
      · rcases Nat.lt_or_eq_of_le hj with hLt | rfl
        · exact (hJetW_low.holder j (Nat.le_of_lt_succ hLt) p hp q hq).trans
            (mul_le_mul_of_nonneg_right hCnextGeCk (Real.rpow_nonneg dist_nonneg _))
        · rw [hIterK2 p hp, hIterK2 q hq, hWk1FD p hp (0, 1), hWk1FD q hq (0, 1)]
          exact (hwyHold p hp q hq).2.trans (mul_le_mul_of_nonneg_right hCnextGeCS (Real.rpow_nonneg dist_nonneg _))
    -- Restrict `hPDE_k` to `B_next`, differentiate tangentially via `weakDivElliptic_tangential_deriv`, and rewrite to `iterY W_odd (k + 1)`!
    have hPDE_k_sub : IsWeakDivEllipticRHS B_next a_even (fun _ => 0) (tangentialRhs a_even W_odd Q_0 k) (iterY W_odd k)
        (fun p => fderiv ℝ (iterY W_odd k) p (1, 0)) (fun p => fderiv ℝ (iterY W_odd k) p (0, 1)) :=
      { w_memLp := fun K hK hKSub => hPDE_k.w_memLp K hK (hKSub.trans hBnextSub)
        gt_memLp := fun K hK hKSub => hPDE_k.gt_memLp K hK (hKSub.trans hBnextSub)
        gy_memLp := fun K hK hKSub => hPDE_k.gy_memLp K hK (hKSub.trans hBnextSub)
        weak_dt := fun ψ hψ hComp hSub => hPDE_k.weak_dt ψ hψ hComp (hSub.trans hBnextSub)
        weak_dy := fun ψ hψ hComp hSub => hPDE_k.weak_dy ψ hψ hComp (hSub.trans hBnextSub)
        weak_pde := fun ψ hψ hComp hSub => hPDE_k.weak_pde ψ hψ hComp (hSub.trans hBnextSub) }
    have hPDE_wy := weakDivElliptic_tangential_deriv Metric.isOpen_ball
      ((hJetA_k.continuousOn hαkPos hCaPos.le (Nat.zero_le _)).mono hBnextSub)
      ((hJetA_k.continuousOn hαkPos hCaPos.le (by omega)).mono hBnextSub)
      ((hJetQk.continuousOn hαkPos hCQkNN (Nat.zero_le _)).mono hBnextSub)
      ((hJetQk.continuousOn hαkPos hCQkNN le_rfl).mono hBnextSub)
      (fun p hp => hJetA_k.hasDeriv 0 (by omega) p (hBnextSub hp))
      (fun p hp => hJetQk.hasDeriv 0 (by omega) p (hBnextSub hp))
      ((hCD1_k k le_rfl).1.mono hBnextSub) hwyCD1 hPDE_k_sub
    have hPDE_next : IsWeakDivEllipticRHS B_next a_even (fun _ => 0) (tangentialRhs a_even W_odd Q_0 (k + 1)) (iterY W_odd (k + 1))
        (fun p => fderiv ℝ (iterY W_odd (k + 1)) p (1, 0)) (fun p => fderiv ℝ (iterY W_odd (k + 1)) p (0, 1)) :=
      { w_memLp := fun K hK hKSub => (hPDE_wy.w_memLp K hK hKSub).ae_eq (by
          filter_upwards [ae_restrict_mem hK.measurableSet] with p hp; exact (hWk1Eq (hBnextSub (hKSub hp))).symm)
        gt_memLp := fun K hK hKSub => (hPDE_wy.gt_memLp K hK hKSub).ae_eq (by
          filter_upwards [ae_restrict_mem hK.measurableSet] with p hp; exact (hWk1FD p (hKSub hp) (1, 0)).symm)
        gy_memLp := fun K hK hKSub => (hPDE_wy.gy_memLp K hK hKSub).ae_eq (by
          filter_upwards [ae_restrict_mem hK.measurableSet] with p hp; exact (hWk1FD p (hKSub hp) (0, 1)).symm)
        weak_dt := fun ψ hψ hComp hSub => (ibp_open_dir Metric.isOpen_ball hWk1CD1 hψ hComp hSub).1
        weak_dy := fun ψ hψ hComp hSub => (ibp_open_dir Metric.isOpen_ball hWk1CD1 hψ hComp hSub).2
        weak_pde := fun ψ hψ hComp hSub => by
          have h1 := hPDE_wy.weak_pde ψ hψ hComp hSub
          have hL : (∫ p, (fderiv ℝ (iterY W_odd (k + 1)) p (1, 0) * fderiv ℝ ψ p (1, 0) +
              a_even p * fderiv ℝ (iterY W_odd (k + 1)) p (0, 1) * fderiv ℝ ψ p (0, 1))) =
              ∫ p, (fderiv ℝ (fun q => fderiv ℝ (iterY W_odd k) q (0, 1)) p (1, 0) * fderiv ℝ ψ p (1, 0) +
              a_even p * fderiv ℝ (fun q => fderiv ℝ (iterY W_odd k) q (0, 1)) p (0, 1) * fderiv ℝ ψ p (0, 1)) :=
            congr_arg (MeasureTheory.integral volume) (funext fun p => by
              by_cases hp : p ∈ B_next
              · rw [hWk1FD p hp (1, 0), hWk1FD p hp (0, 1)]
              · have h0t : fderiv ℝ ψ p (1, 0) = 0 := image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (1, 0)) fun hT => hp ((test_dir_props hψ hComp hSub (1, 0)).2.2 hT)
                have h0y : fderiv ℝ ψ p (0, 1) = 0 := image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun hT => hp ((test_dir_props hψ hComp hSub (0, 1)).2.2 hT)
                simp [h0t, h0y])
          have hR : (∫ p, ((0 : ℝ) * fderiv ℝ ψ p (1, 0) + tangentialRhs a_even W_odd Q_0 (k + 1) p * fderiv ℝ ψ p (0, 1))) =
              ∫ p, ((0 : ℝ) * fderiv ℝ ψ p (1, 0) +
                (iterY (tangentialRhs a_even W_odd Q_0 k) 1 p - iterY a_even 1 p * fderiv ℝ (iterY W_odd k) p (0, 1)) * fderiv ℝ ψ p (0, 1)) :=
            congr_arg (MeasureTheory.integral volume) (funext fun p => by
              by_cases hp : p ∈ B_next
              · dsimp only [tangentialRhs]; rw [hWk1Eq (hBnextSub hp)]
              · have h0y : fderiv ℝ ψ p (0, 1) = 0 := image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun hT => hp ((test_dir_props hψ hComp hSub (0, 1)).2.2 hT)
                simp [h0y])
          rw [hL, hR]; exact h1 }
    refine ⟨fun p hp => hFyEv_k p (hBnextSub hp), hJetW_next, fun j hj => ?_, hPDE_next⟩
    rcases Nat.lt_or_eq_of_le hj with hLt | rfl
    · have hOld := hCD1_k j (Nat.le_of_lt_succ hLt)
      refine ⟨hOld.1.mono hBnextSub, fun p hp => ⟨(hOld.2.1 p (hBnextSub hp)).1.trans hCnextGeCk, (hOld.2.1 p (hBnextSub hp)).2.trans hCnextGeCk⟩,
        fun p hp q hq => ⟨?_, ?_⟩⟩
      · exact ((hOld.2.2 p (hBnextSub hp) q (hBnextSub hq)).1.trans (mul_le_mul_of_nonneg_left (hPowStep p hp q hq) hCkPos.le)).trans
          (mul_le_mul_of_nonneg_right hCnextGeCk (Real.rpow_nonneg dist_nonneg _))
      · exact ((hOld.2.2 p (hBnextSub hp) q (hBnextSub hq)).2.trans (mul_le_mul_of_nonneg_left (hPowStep p hp q hq) hCkPos.le)).trans
          (mul_le_mul_of_nonneg_right hCnextGeCk (Real.rpow_nonneg dist_nonneg _))
    · refine ⟨hWk1CD1, fun p hp => ?_, fun p hp q hq => ?_⟩
      · rw [hWk1FD p hp (1, 0), hWk1FD p hp (0, 1)]
        exact ⟨(hwyBd p hp).1.trans hCnextGeCS, (hwyBd p hp).2.trans hCnextGeCS⟩
      · rw [hWk1FD p hp (1, 0), hWk1FD q hq (1, 0), hWk1FD p hp (0, 1), hWk1FD q hq (0, 1)]
        exact ⟨(hwyHold p hp q hq).1.trans (mul_le_mul_of_nonneg_right hCnextGeCS (Real.rpow_nonneg dist_nonneg _)),
          (hwyHold p hp q hq).2.trans (mul_le_mul_of_nonneg_right hCnextGeCS (Real.rpow_nonneg dist_nonneg _))⟩

private lemma iterPartial_append (f : ℝ × ℝ → ℝ) (γ δ : List Bool) :
    iterPartial (iterPartial f δ) γ = iterPartial f (γ ++ δ) := by
  induction γ with
  | nil => rfl
  | cons b γ' ih =>
    funext p; simp only [iterPartial_cons, List.cons_append, ih]

private lemma iterPartial_replicate_true_eq_iterY {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ K f U) (m : ℕ) (hm : m ≤ K) :
    Set.EqOn (iterPartial f (List.replicate m true)) (iterY f m) U := by
  induction m with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro p hp
    have hIH := ih (by omega)
    have hCD : ContDiffOn ℝ 1 (iterPartial f (List.replicate r true)) U := by
      have hGen (β : List Bool) (hβ : β.length ≤ K) : ContDiffOn ℝ (K - β.length : ℕ) (iterPartial f β) U := by
        induction β with
        | nil => simpa using hf
        | cons d η ihη =>
          simp only [List.length_cons] at hβ ⊢
          have hCast : ((K - (η.length + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((K - η.length : ℕ) : WithTop ℕ∞) := by norm_cast <;> omega
          exact ((ihη (by omega)).fderiv_of_isOpen hU hCast).clm_apply contDiffOn_const
      exact (hGen (List.replicate r true) (by simp; omega)).of_le (by norm_cast; simp; omega)
    have hOpen : IsOpen ((fun s : ℝ => (p.1, s)) ⁻¹' U) := hU.preimage (continuous_const.prodMk continuous_id)
    have hEv : (fun s => iterPartial f (List.replicate r true) (p.1, s)) =ᶠ[𝓝 p.2] fun s => iterY f r (p.1, s) :=
      Filter.eventuallyEq_of_mem (hOpen.mem_nhds hp) fun s hs => hIH hs
    have hd : HasFDerivAt (iterPartial f (List.replicate r true)) (fderiv ℝ (iterPartial f (List.replicate r true)) p) p :=
      ((hCD.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    have hDeriv := (hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    simp only [List.replicate_succ, iterPartial_cons, partialVec_true, iterY_succ]
    exact hDeriv.symm.trans hEv.deriv_eq

private lemma iteratedFDerivWithin_add_const {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {k : ℕ} (hk : 1 ≤ k) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ k F S) (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ S) :
    iteratedFDerivWithin ℝ k (fun q => F q + c) S p = iteratedFDerivWithin ℝ k F S p := by
  have hAdd := iteratedFDerivWithin_add_apply (𝕜 := ℝ) (i := k) (hF p hp) (contDiffWithinAt_const (c := c)) hS hp
  have hC0 : iteratedFDerivWithin ℝ k (fun _ : ℝ × ℝ => c) S p = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    ext v; rw [iteratedFDerivWithin_succ_apply_right hS hp]
    have hZ : Set.EqOn (fderivWithin ℝ (fun _ : ℝ × ℝ => c) S) (fun _ => 0) S := fun _ _ => fderivWithin_const_apply c
    rw [iteratedFDerivWithin_congr hZ hp, iteratedFDerivWithin_fun_zero]; simp
  change iteratedFDerivWithin ℝ k (F + fun _ => c) S p = _
  rw [hAdd, hC0, add_zero]

private lemma lipschitz_rect_of_deriv_bounds {a₁ a₂ b₁ b₂ M_1 M_2 : ℝ} (hM1 : 0 ≤ M_1) (hM2 : 0 ≤ M_2)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂))
    (hB1 : ∀ p ∈ Ioo a₁ a₂ ×ˢ Ioo b₁ b₂, |fderiv ℝ f p (1, 0)| ≤ M_1)
    (hB2 : ∀ p ∈ Ioo a₁ a₂ ×ˢ Ioo b₁ b₂, |fderiv ℝ f p (0, 1)| ≤ M_2)
    {p q : ℝ × ℝ} (hp : p ∈ Ioo a₁ a₂ ×ˢ Ioo b₁ b₂) (hq : q ∈ Ioo a₁ a₂ ×ˢ Ioo b₁ b₂) :
    |f p - f q| ≤ (M_1 + M_2) * dist p q := by
  let O : Set (ℝ × ℝ) := Ioo a₁ a₂ ×ˢ Ioo b₁ b₂
  have hOOpen : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hSeg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : q + s • (p - q) ∈ O := by
    have h1 : (q + s • (p - q)).1 = (1 - s) * q.1 + s * p.1 := by simp; ring
    have h2 : (q + s • (p - q)).2 = (1 - s) * q.2 + s * p.2 := by simp; ring
    rw [Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo, h1, h2]
    rcases hs.1.eq_or_lt with rfl | hsP
    · simpa using hq
    · rcases hs.2.eq_or_lt with rfl | hsL
      · simpa using hp
      · exact ⟨⟨by nlinarith only [hp.1.1, hq.1.1, hsP, hsL], by nlinarith only [hp.1.2, hq.1.2, hsP, hsL]⟩,
          ⟨by nlinarith only [hp.2.1, hq.2.1, hsP, hsL], by nlinarith only [hp.2.2, hq.2.2, hsP, hsL]⟩⟩
  have hFtC : ContinuousOn (fun x => fderiv ℝ f x (1, 0)) O :=
    (hf.continuousOn_fderiv_of_isOpen hOOpen le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have hFyC : ContinuousOn (fun x => fderiv ℝ f x (0, 1)) O :=
    (hf.continuousOn_fderiv_of_isOpen hOOpen le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  have hCont : ContinuousOn (fun s : ℝ => fderiv ℝ f (q + s • (p - q)) (1, 0) * (p.1 - q.1) +
      fderiv ℝ f (q + s • (p - q)) (0, 1) * (p.2 - q.2)) (Icc 0 1) :=
    ((hFtC.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hSeg).mul continuousOn_const).add
    ((hFyC.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hSeg).mul continuousOn_const)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s => f (q + s • (p - q)))
    (f' := fun s => fderiv ℝ f (q + s • (p - q)) (1, 0) * (p.1 - q.1) + fderiv ℝ f (q + s • (p - q)) (0, 1) * (p.2 - q.2))
    (fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hd : HasFDerivAt f (fderiv ℝ f (q + s • (p - q))) (q + s • (p - q)) :=
        ((hf.contDiffAt (hOOpen.mem_nhds (hSeg s hs))).differentiableAt one_ne_zero).hasFDerivAt
      have hLine : HasDerivAt (fun τ : ℝ => q + τ • (p - q)) (p - q) s := by
        simpa using ((hasDerivAt_id s).smul_const (p - q)).const_add q
      have hC := hd.comp_hasDerivAt s hLine
      convert hC using 1
      · rfl
      have hDecomp : p - q = (p.1 - q.1) • ((1 : ℝ), (0 : ℝ)) + (p.2 - q.2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have hEval := congr_arg (fderiv ℝ f (q + s • (p - q))) hDecomp
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hEval
      rw [hEval]; ring)
    (hCont.intervalIntegrable_of_Icc zero_le_one)
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero] at hFTC
  rw [← hFTC]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  have hM := intervalIntegral.integral_mono_on zero_le_one (hCont.abs.intervalIntegrable_of_Icc zero_le_one)
    (intervalIntegrable_const (μ := volume) (c := (M_1 + M_2) * dist p q)) fun s hs => by
      have hT := abs_add_le (fderiv ℝ f (q + s • (p - q)) (1, 0) * (p.1 - q.1))
        (fderiv ℝ f (q + s • (p - q)) (0, 1) * (p.2 - q.2))
      rw [abs_mul, abs_mul] at hT
      have hdx : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hdy : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
      have h1 := mul_le_mul (hB1 _ (hSeg s hs)) hdx (abs_nonneg _) hM1
      have h2 := mul_le_mul (hB2 _ (hSeg s hs)) hdy (abs_nonneg _) hM2
      linarith only [hT, h1, h2]
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hM

private def partialTJetStepConst (K : ℕ) (c_lo C_base : ℝ) : ℕ → ℝ
  | 0 => C_base
  | n + 1 =>
    let C_prev := partialTJetStepConst K c_lo C_base n
    let C_inv := invJetBound (K - 2) c_lo C_prev
    let C_inv2 := (2 : ℝ) ^ (K - 2 + 1) * C_inv * C_inv
    let C_inv4 := (2 : ℝ) ^ (K - 2 + 1) * C_inv2 * C_inv2
    let C_a := Real.pi ^ 2 * C_inv4
    max C_prev ((2 : ℝ) ^ (K - 2 + 1) * C_a * C_prev)

private lemma partialTJetStepConst_pos (K : ℕ) (c_lo : ℝ) {C_base : ℝ} (hC : 0 < C_base) (n : ℕ) :
    0 < partialTJetStepConst K c_lo C_base n := by
  induction n with
  | zero => exact hC
  | succ r ih => exact lt_of_lt_of_le ih (le_max_left _ _)

set_option maxHeartbeats 800000 in
/-- **Unit Half-Box Higher Boundary Regularity (`inverseHeight_unitHalfBox_higher_regularity`)**:
for any `0 < c_lo ≤ c_hi`, `0 ≤ M_t`, `0 ≤ B`, and every `K ≥ 2`, letting `s_K := (3/16) * (1/3)^(K-2)`,
there exists a universal constant `C_K(c_lo, c_hi, M_t, B, K) > 0` such that any `C²` classical solution
`F` on `(0, 1) × (-1, 1)` continuous on `[0, 1) × (-1, 1)` with `F(0, y) = g y`, `g ∈ C^{K+3}((-1, 1))`,
`-F_y ∈ [c_lo, c_hi]`, `|F_t| ≤ M_t`, and `|g^(j)| ≤ B` (`1 ≤ j ≤ K + 3`) is `ContDiffOn ℝ K` up to the
closed boundary box `S_K := Icc 0 s_K ×ˢ Icc (-s_K) s_K` with
`‖iteratedFDerivWithin ℝ k F S_K p‖ ≤ C_K` for ALL `1 ≤ k ≤ K` and `p ∈ S_K`! -/
theorem inverseHeight_unitHalfBox_higher_regularity {c_lo c_hi M_t B : ℝ}
    (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) (hMt : 0 ≤ M_t) (hB : 0 ≤ B)
    (K : ℕ) (hK : 2 ≤ K) :
    let s_K : ℝ := (3 / 16 : ℝ) * (1 / 3 : ℝ) ^ (K - 2)
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ},
      ContinuousOn F (Ico (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) →
      (∀ y ∈ Ioo (-1 : ℝ) 1, F (0, y) = g y) →
      ContDiffOn ℝ 2 F (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, SatisfiesInverseHeightEquation F p) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, |fderiv ℝ F p (1, 0)| ≤ M_t) →
      ContDiffOn ℝ (K + 3 : ℕ) g (Ioo (-1 : ℝ) 1) →
      (∀ j : ℕ, 1 ≤ j → j ≤ K + 3 → ∀ y ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv j g y| ≤ B) →
      let S_K : Set (ℝ × ℝ) := Icc (0 : ℝ) s_K ×ˢ Icc (-s_K) s_K
      ContDiffOn ℝ K F S_K ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ p ∈ S_K, ‖iteratedFDerivWithin ℝ k F S_K p‖ ≤ C_K) := by
  intro s_K
  let N : ℕ := K - 2
  have hKeq : K = N + 2 := by omega
  have hK3eq : K + 3 = N + 5 := by omega
  have hsKPos : 0 < s_K := by dsimp only [s_K]; positivity
  have hsKLe : s_K ≤ 3 / 16 := by
    have h1 : (1 / 3 : ℝ) ^ (K - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [s_K]; linarith only [h1]
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  let Lam : ℝ := Real.pi ^ 2 / c_lo ^ 4
  have hLamPos : 0 < Lam := by dsimp only [Lam]; positivity
  obtain ⟨C_N, hCNPos, hαNPos, hαNLe, hBoot⟩ := inverseHeight_unitHalfBox_tangential_bootstrap hclo hchi hMt hB N
  obtain ⟨C_h2, hCh2Pos, hH2Jet⟩ := unitHalfBox_h2_jet hclo hB K
  obtain ⟨_C_int, _hCintPos, hIntHigher⟩ := inverseHeight_interior_higher_regularity hclo hchi K hK
  let α_N : ℝ := splitWidmanExp (Real.pi ^ 2 / c_hi ^ 4) (Real.pi ^ 2 / c_lo ^ 4) / 2 * (1 / 2 : ℝ) ^ N
  let C_Fy : ℝ := C_N + B + (2 : ℝ) ^ (N + 2) * (1 / 2 : ℝ) * C_h2
  let C_t1 : ℝ := C_N + 2 * C_h2
  let C_base : ℝ := max (max (M_t + B) (M_t + c_hi)) (max (max C_Fy (Lam * C_Fy + C_N + C_h2)) C_t1) + 1
  have hCbasePos : 0 < C_base := by dsimp only [C_base, C_Fy, C_t1]; positivity
  -- Deterministic constant sequence for PDE `t`-order induction `n = 1 .. K`:
  let jetConst : ℕ → ℝ := partialTJetStepConst K c_lo C_base
  have hJetConstPos : ∀ n, 0 < jetConst n := partialTJetStepConst_pos K c_lo hCbasePos
  let C_fin : ℝ := jetConst (K - 1)
  have hCfinPos : 0 < C_fin := hJetConstPos (K - 1)
  refine ⟨(2 : ℝ) ^ K * C_fin, by positivity, ?_⟩
  intro F g hFCont hFBdry hFCD2 hFPDE hFyB hFtB hgCD hgB S_K
  let H : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  let H_cl : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  let r_N : ℝ := (3 / 8 : ℝ) * (1 / 3 : ℝ) ^ N
  let B_N : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) r_N
  let H_sub : Set (ℝ × ℝ) := Ioo (0 : ℝ) s_K ×ˢ Ioo (-s_K) s_K
  have hHOpen : IsOpen H := isOpen_Ioo.prod isOpen_Ioo
  have hHsubOpen : IsOpen H_sub := isOpen_Ioo.prod isOpen_Ioo
  have hHsubInBN : H_sub ⊆ B_N := fun p hp => by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, max_lt_iff]
    have hEq : r_N = 2 * s_K := by dsimp only [r_N, s_K, N]; ring
    rw [hEq, abs_lt, abs_lt]
    exact ⟨⟨by linarith only [hp.1.1, hsKPos], by linarith only [hp.1.2, hsKPos]⟩,
      ⟨by linarith only [hp.2.1, hsKPos], by linarith only [hp.2.2, hsKPos]⟩⟩
  have hHsubInH : H_sub ⊆ H := fun p hp =>
    ⟨⟨hp.1.1, by linarith only [hp.1.2, hsKLe]⟩, ⟨by linarith only [hp.2.1, hsKLe], by linarith only [hp.2.2, hsKLe]⟩⟩
  have hSKInHcl : S_K ⊆ H_cl := fun p hp =>
    ⟨⟨hp.1.1, by linarith only [hp.1.2, hsKLe]⟩, ⟨by linarith only [hp.2.1, hsKLe], by linarith only [hp.2.2, hsKLe]⟩⟩
  have hBNSubBox : B_N ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun p hp => by
    have hrLe : r_N ≤ 3 / 8 := by
      have h1 : (1 / 3 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp only [r_N]; linarith only [h1]
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, max_lt_iff] at hp
    have h1 := abs_lt.mp hp.1; have h2 := abs_lt.mp hp.2
    exact ⟨⟨by linarith only [h1.1, hrLe], by linarith only [h1.2, hrLe]⟩,
      ⟨by linarith only [h2.1, hrLe], by linarith only [h2.2, hrLe]⟩⟩
  have hBNDiam (p : ℝ × ℝ) (hp : p ∈ B_N) (q : ℝ × ℝ) (hq : q ∈ B_N) : dist p q ≤ 1 := by
    have hrLe : r_N ≤ 3 / 8 := by
      have h1 : (1 / 3 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp only [r_N]; linarith only [h1]
    rw [Metric.mem_ball] at hp hq
    exact le_of_lt (calc dist p q ≤ dist p 0 + dist 0 q := dist_triangle p 0 q
      _ < r_N + r_N := add_lt_add hp (by rw [dist_comm]; exact hq)
      _ ≤ 1 := by linarith only [hrLe])
  have hHsubDiam (p : ℝ × ℝ) (hp : p ∈ H_sub) (q : ℝ × ℝ) (hq : q ∈ H_sub) : dist p q ≤ 1 :=
    hBNDiam p (hHsubInBN hp) q (hHsubInBN hq)
  have hDistPow (p : ℝ × ℝ) (hp : p ∈ H_sub) (q : ℝ × ℝ) (hq : q ∈ H_sub) : dist p q ≤ dist p q ^ α_N := by
    rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with h0 | hdPos
    · rw [← h0, Real.zero_rpow hαNPos.ne']
    · have hαLe1 : α_N ≤ 1 := by dsimp only [α_N]; linarith only [hαNLe]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hdPos (hHsubDiam p hp q hq) hαLe1
  -- Invoke tangential bootstrap and interior higher regularity!
  obtain ⟨hFyEv, hJetW, hWCD1, _hWPDE⟩ := hBoot hFCont hFBdry hFCD2 hFPDE hFyB hFtB
    (by simpa [hK3eq] using hgCD) (fun j hj1 hj2 => hgB j hj1 (by omega))
  let h₂ : ℝ → ℝ := boundaryH2 g
  let U : ℝ × ℝ → ℝ := fun p => F p - (g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * h₂ p.2)
  let W : ℝ × ℝ → ℝ := fun p => if 0 < p.1 then fderiv ℝ U p (0, 1) else 0
  let W_odd : ℝ × ℝ → ℝ := oddRefl W
  let F0 : ℝ × ℝ → ℝ := fun p => F p - g 0
  have hF0Cont : ContinuousOn F0 S_K := (hFCont.mono hSKInHcl).sub continuousOn_const
  have hFCD_Hsub : ContDiffOn ℝ K F H_sub := fun p hp => by
    let r_p : ℝ := min (p.1 / 2) ((1 - s_K) / 2)
    have hrpPos : 0 < r_p := lt_min (half_pos hp.1.1) (by linarith only [hsKLe])
    have hClosInH : Metric.closedBall p r_p ⊆ H := fun q hq => by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hq
      have hr1 : r_p ≤ p.1 / 2 := min_le_left _ _
      have hr2 : r_p ≤ (1 - s_K) / 2 := min_le_right _ _
      exact ⟨⟨by linarith only [hq.1.1, hr1, hp.1.1], by linarith only [hq.1.2, hr2, hp.1.2, hsKLe]⟩,
        ⟨by linarith only [hq.2.1, hr2, hp.2.1, hsKLe], by linarith only [hq.2.2, hr2, hp.2.2, hsKLe]⟩⟩
    exact ((hIntHigher hHOpen hrpPos hClosInH hFCD2 hFPDE hFyB).1.contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hrpPos)))).contDiffWithinAt
  have hF0CD_Hsub : ContDiffOn ℝ K F0 H_sub := hFCD_Hsub.sub contDiffOn_const
  have hF0Fderiv (p : ℝ × ℝ) (v : ℝ × ℝ) : fderiv ℝ F0 p v = fderiv ℝ F p v := by
    have hEq : fderiv ℝ F0 p = fderiv ℝ F p := fderiv_sub_const (g 0)
    rw [hEq]
  have hF0IterPartial {β : List Bool} (hβ : β ≠ []) : Set.EqOn (iterPartial F0 β) (iterPartial F β) H_sub := by
    cases β using List.reverseRecOn with
    | nil => exact (hβ rfl).elim
    | append_singleton γ b =>
      intro p hp
      rw [← iterPartial_fderiv F0 b γ, ← iterPartial_fderiv F b γ]
      exact iterPartial_congr_of_eqOn hHsubOpen (fun q _ => hF0Fderiv q (partialVec b)) γ hp
  -- Step 1: Bound `|F0|` and `|F0 p - F0 q|` on `H_sub`!
  have hgCD1 : ContDiffOn ℝ 1 g (Ioo (-1 : ℝ) 1) := hgCD.of_le (by norm_cast <;> omega)
  have hF0Bd0 (p : ℝ × ℝ) (hp : p ∈ H_sub) : |F0 p| ≤ M_t + B := by
    -- `|F(t, y) - F(0, y)| ≤ M_t * t ≤ M_t` via 1D FTC from `ε → 0⁺`:
    have hTdiff : |F p - F (0, p.2)| ≤ M_t := by
      have hForEps (ε : ℝ) (hεPos : 0 < ε) (hεLt : ε < p.1) : |F p - F (ε, p.2)| ≤ M_t * (p.1 - ε) := by
        have hSeg (s : ℝ) (hs : s ∈ Icc ε p.1) : (s, p.2) ∈ H :=
          ⟨⟨hεPos.trans_le hs.1, hs.2.trans_lt (hHsubInH hp).1.2⟩, (hHsubInH hp).2⟩
        have hFtC : ContinuousOn (fun s => fderiv ℝ F (s, p.2) (1, 0)) (Icc ε p.1) :=
          ((hFCD2.continuousOn_fderiv_of_isOpen hHOpen (by norm_num)).clm_apply
            (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).comp (continuousOn_id.prodMk continuousOn_const) hSeg
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := ε) (b := p.1)
          (f := fun s => F (s, p.2)) (f' := fun s => fderiv ℝ F (s, p.2) (1, 0))
          (fun s hs => by
            rw [Set.uIcc_of_le hεLt.le] at hs
            have hd : HasFDerivAt F (fderiv ℝ F (s, p.2)) (s, p.2) :=
              ((hFCD2.contDiffAt (hHOpen.mem_nhds (hSeg s hs))).differentiableAt (by norm_num)).hasFDerivAt
            exact hd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s p.2)))
          (hFtC.intervalIntegrable_of_Icc hεLt.le)
        change |F (p.1, p.2) - F (ε, p.2)| ≤ _
        rw [← hFTC]
        refine (intervalIntegral.abs_integral_le_integral_abs hεLt.le).trans ?_
        have hM := intervalIntegral.integral_mono_on hεLt.le (hFtC.abs.intervalIntegrable_of_Icc hεLt.le)
          (intervalIntegrable_const (μ := volume) (c := M_t)) fun s hs => hFtB _ (hSeg s hs)
        simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hM
      let e_n (n : ℕ) : ℝ := p.1 / ((n + 2 : ℕ) : ℝ)
      have hePos (n : ℕ) : 0 < e_n n := div_pos hp.1.1 (by positivity)
      have heLt (n : ℕ) : e_n n < p.1 := div_lt_self hp.1.1 (by exact_mod_cast (by omega : 1 < n + 2))
      have heTend : Tendsto e_n atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      have hPtTend : Tendsto (fun n => (e_n n, p.2)) atTop (𝓝[H_cl] (0, p.2)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (heTend.prodMk_nhds tendsto_const_nhds)
          (Eventually.of_forall fun n => ⟨⟨(hePos n).le, (heLt n).trans (hHsubInH hp).1.2⟩, (hHsubInH hp).2⟩)
      have hLim : Tendsto (fun n => |F p - F (e_n n, p.2)|) atTop (𝓝 |F p - F (0, p.2)|) :=
        ((tendsto_const_nhds.sub ((hFCont (0, p.2) ⟨⟨le_rfl, zero_lt_one⟩, (hHsubInH hp).2⟩).tendsto.comp hPtTend))).abs
      refine le_of_tendsto' hLim fun n => (hForEps (e_n n) (hePos n) (heLt n)).trans ?_
      have hLe1 : p.1 - e_n n ≤ 1 := by linarith only [hePos n, hp.1.2, hsKLe]
      nlinarith only [hMt, hLe1]
    have hGdiff : |g p.2 - g 0| ≤ B := by
      have hSeg (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) p.2) : s ∈ Ioo (-1 : ℝ) 1 := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith only [h1], h2.trans_lt (hHsubInH hp).2.2⟩
        · exact ⟨(hHsubInH hp).2.1.trans_le h1, by linarith only [h2]⟩
      have hDgC : ContinuousOn (deriv g) (Set.uIcc 0 p.2) :=
        (hgCD1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hSeg
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := p.2)
        (fun s hs => ((hgCD1.contDiffAt (isOpen_Ioo.mem_nhds (hSeg s hs))).differentiableAt one_ne_zero).hasDerivAt)
        hDgC.intervalIntegrable
      rw [← hFTC]
      have hBd (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) p.2) : |deriv g s| ≤ B := by
        rw [← iteratedDeriv_one]; exact hgB 1 le_rfl (by omega) s (hSeg s hs)
      rcases le_total 0 p.2 with hP | hN
      · refine (intervalIntegral.abs_integral_le_integral_abs hP).trans ?_
        have hM := intervalIntegral.integral_mono_on hP hDgC.abs.intervalIntegrable
          (intervalIntegrable_const (μ := volume) (c := B)) fun s hs => hBd s (by rw [Set.uIcc_of_le hP]; exact hs)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hM
        exact hM.trans (by nlinarith only [hB, hp.2.2, hsKLe])
      · rw [intervalIntegral.integral_symm, abs_neg]
        refine (intervalIntegral.abs_integral_le_integral_abs hN).trans ?_
        have hM := intervalIntegral.integral_mono_on hN hDgC.abs.intervalIntegrable.symm
          (intervalIntegrable_const (μ := volume) (c := B)) fun s hs => hBd s (by rw [Set.uIcc_of_ge hN]; exact hs)
        rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul] at hM
        exact hM.trans (by nlinarith only [hB, hp.2.1, hsKLe])
    have hEq : F0 p = (F p - F (0, p.2)) + (g p.2 - g 0) := by dsimp only [F0]; rw [hFBdry p.2 (hHsubInH hp).2]; ring
    rw [hEq]; exact (abs_add_le _ _).trans (add_le_add hTdiff hGdiff)
  have hF0Hold0 (p : ℝ × ℝ) (hp : p ∈ H_sub) (q : ℝ × ℝ) (hq : q ∈ H_sub) :
      |F0 p - F0 q| ≤ (M_t + c_hi) * dist p q ^ α_N := by
    have hLip := lipschitz_rect_of_deriv_bounds hMt hchiPos.le (hF0CD_Hsub.of_le (by norm_cast <;> omega))
      (fun x hx => by rw [hF0Fderiv]; exact hFtB x (hHsubInH hx))
      (fun x hx => by
        rw [hF0Fderiv]
        have hEq := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds (hHsubInH hx))).differentiableAt (by norm_num))
        rw [← hEq, abs_of_neg (by linarith only [hclo, (hFyB x (hHsubInH hx)).1])]; exact (hFyB x (hHsubInH hx)).2)
      hp hq
    exact hLip.trans (mul_le_mul_of_nonneg_left (hDistPow p hp q hq) (by positivity))
  -- Step 2: Build `IsTangentialJet B_N (N + 1) α_N C_Fy` for `F_y_even` (agreeing with `F_y` on `H_sub`)!
  have hgDerivB := unitHalfBox_deriv_g_bounds hFCont hFBdry hFCD2 hFyB hgCD1
  obtain ⟨hh2CD, hh2Jet⟩ := hH2Jet hgCD (fun y hy => (hgDerivB y hy).1) hgB
  have hJetH2_BN : IsTangentialJet B_N K α_N C_h2 (fun p => h₂ p.2) :=
    (hh2Jet α_N hαNPos (by dsimp only [α_N]; linarith only [hαNLe])).mono_set hBNSubBox
  have hJetDh2_BN : IsTangentialJet B_N (N + 1) α_N C_h2 (fun p => deriv h₂ p.2) := by
    have h1 : IsTangentialJet B_N (N + 1) α_N C_h2 (iterY (fun p => h₂ p.2) 1) := by
      have hCast : K = (N + 1) + 1 := by omega
      rw [hCast] at hJetH2_BN; exact hJetH2_BN.derivY
    exact h1.congr Metric.isOpen_ball (g₂ := fun p => deriv h₂ p.2) fun p _ => by
      rw [iterY_of_y_only, iteratedDeriv_one]
  have hIterCD (r : ℕ) (hr : r ≤ K + 3) : ContDiffOn ℝ (K + 3 - r : ℕ) (iteratedDeriv r g) (Ioo (-1 : ℝ) 1) := by
    induction r with
    | zero => simpa using hgCD
    | succ s ih =>
      have hPrev := ih (by omega)
      have hCast : ((K + 3 - (s + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((K + 3 - s : ℕ) : WithTop ℕ∞) := by norm_cast <;> omega
      simpa only [iteratedDeriv_succ] using hPrev.deriv_of_isOpen isOpen_Ioo hCast
  have hJetG1_BN : IsTangentialJet B_N (N + 1) α_N B (fun p => deriv g p.2) := by
    have hCD : ContDiffOn ℝ (N + 2 : ℕ) (deriv g) (Ioo (-1 : ℝ) 1) := by
      have h := (hIterCD 1 (by omega)).of_le (by norm_cast <;> omega : ((N + 2 : ℕ) : WithTop ℕ∞) ≤ ((K + 3 - 1 : ℕ) : WithTop ℕ∞))
      simpa only [iteratedDeriv_one] using h
    have h1 := IsTangentialJet.of_y_only (U := B_N) (y₁ := -1) (y₂ := 1) (D_U := 1) (m := N + 1)
      hαNPos (by linarith only [hαNLe]) hB le_rfl (fun p hp => (hBNSubBox hp).2) hBNDiam hCD
      (fun j hj y hy => by rw [← iteratedDeriv_one, iteratedDeriv_add_shift]; exact hgB (j + 1) (by omega) (by omega) y hy)
    exact h1.mono_const (by rw [Real.one_rpow, mul_one])
  have hJetTsq_BN : IsTangentialJet B_N (N + 1) α_N (1 / 2 : ℝ) (fun p => (1 / 2 : ℝ) * p.1 ^ 2) := by
    have hrLe : r_N ≤ 1 / 2 := by
      have h1 : (1 / 3 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp only [r_N]; linarith only [h1]
    have h1 := IsTangentialJet.t_sq (U := B_N) (R := r_N) (D_U := 1) (by dsimp only [r_N]; positivity)
      hαNPos (by linarith only [hαNLe]) le_rfl
      (fun p hp => by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Prod.fst_zero, sub_zero, max_lt_iff] at hp; exact hp.1.le)
      hBNDiam (N + 1)
    exact h1.mono_const (by rw [Real.one_rpow, mul_one]; exact max_le (by nlinarith only [hrLe, (by dsimp only [r_N]; positivity : 0 < r_N)]) hrLe)
  have hFyEqHsub : Set.EqOn (fun p => fderiv ℝ F p (0, 1))
      (fun p => W_odd p + deriv g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * deriv h₂ p.2) H_sub := fun p hp => by
    have hP1CD2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * h₂ q.2) (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :=
      ((hgCD.of_le (by norm_cast <;> omega)).comp contDiffOn_snd fun p (h : p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) => h.2).add
        ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul ((hh2CD.of_le (by norm_cast <;> omega)).comp contDiffOn_snd fun p (h : p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) => h.2))
    have hd1 := ((hFCD2.contDiffAt (hHOpen.mem_nhds (hHsubInH hp))).differentiableAt (by norm_num)).hasFDerivAt
    have hd2 := ((hP1CD2.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hBNSubBox (hHsubInBN hp)))).differentiableAt (by norm_num)).hasFDerivAt
    have hP1y := (p1_fderiv (((hgCD1.contDiffAt (isOpen_Ioo.mem_nhds (hHsubInH hp).2)).differentiableAt one_ne_zero).hasDerivAt)
      ((((hh2CD.of_le (by norm_cast <;> omega)).contDiffAt (isOpen_Ioo.mem_nhds (hHsubInH hp).2)).differentiableAt one_ne_zero).hasDerivAt)).2
    have hUFDy : fderiv ℝ U p (0, 1) = fderiv ℝ F p (0, 1) - (deriv g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * deriv h₂ p.2) := by
      have hEq : fderiv ℝ U p = fderiv ℝ F p - fderiv ℝ (fun q : ℝ × ℝ => g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * h₂ q.2) p := (hd1.sub hd2).fderiv
      rw [hEq, ContinuousLinearMap.sub_apply, hP1y]
    dsimp only [W_odd, W]; rw [oddRefl_of_nonneg _ hp.1.1.le, if_pos hp.1.1, hUFDy]; ring
  have hJetFy_Hsub : IsTangentialJet H_sub (N + 1) α_N C_Fy (fun p => fderiv ℝ F p (0, 1)) :=
    (((hJetW.add Metric.isOpen_ball hJetG1_BN).add Metric.isOpen_ball
      (hJetTsq_BN.mul Metric.isOpen_ball (by norm_num) hCh2Pos.le hJetDh2_BN)).mono_set hHsubInBN).congr hHsubOpen hFyEqHsub
  -- Step 3: Base `IsPartialTJet H_sub K 1 α_N C_base F0`!
  have hIterFyDecomp (j : ℕ) (hj : j ≤ N) :
      Set.EqOn (iterY (fun p => fderiv ℝ F p (0, 1)) j)
        (fun p => iterY W_odd j p + iteratedDeriv (j + 1) g p.2 + (1 / 2 : ℝ) * p.1 ^ 2 * iteratedDeriv (j + 1) h₂ p.2) H_sub := by
    induction j with
    | zero => intro p hp; simpa only [iterY_zero, Nat.zero_add, iteratedDeriv_one] using hFyEqHsub hp
    | succ r ih =>
      intro p hp
      have hIH := ih (by omega)
      have hOpen : IsOpen ((fun s : ℝ => (p.1, s)) ⁻¹' H_sub) := hHsubOpen.preimage (continuous_const.prodMk continuous_id)
      have hEv : (fun s => iterY (fun q => fderiv ℝ F q (0, 1)) r (p.1, s)) =ᶠ[𝓝 p.2]
          fun s => iterY W_odd r (p.1, s) + iteratedDeriv (r + 1) g s + (1 / 2 : ℝ) * p.1 ^ 2 * iteratedDeriv (r + 1) h₂ s :=
        Filter.eventuallyEq_of_mem (hOpen.mem_nhds hp) fun s hs => hIH hs
      simp only [iterY_succ]; rw [hEv.deriv_eq]
      have hd1 : HasDerivAt (fun s => iterY W_odd r (p.1, s)) (iterY W_odd (r + 1) p) p.2 :=
        hJetW.hasDeriv r (by omega) p (hHsubInBN hp)
      have hd2 : HasDerivAt (iteratedDeriv (r + 1) g) (iteratedDeriv (r + 2) g p.2) p.2 := by
        have h := (((hIterCD (r + 1) (by omega)).of_le (by norm_cast <;> omega : (1 : WithTop ℕ∞) ≤ ((K + 3 - (r + 1) : ℕ) : WithTop ℕ∞))).contDiffAt
          (isOpen_Ioo.mem_nhds (hHsubInH hp).2)).differentiableAt one_ne_zero |>.hasDerivAt
        rwa [← iteratedDeriv_succ] at h
      have hd3 : HasDerivAt (iteratedDeriv (r + 1) h₂) (iteratedDeriv (r + 2) h₂ p.2) p.2 := by
        have h1 := hJetH2_BN.hasDeriv (r + 1) (by omega) p (hHsubInBN hp)
        simpa only [iterY_of_y_only] using h1
      exact ((hd1.add hd2).add (hd3.const_mul ((1 / 2 : ℝ) * p.1 ^ 2))).deriv
  have hFytFormula (j : ℕ) (hj : j ≤ N) (p : ℝ × ℝ) (hp : p ∈ H_sub) :
      fderiv ℝ (iterY (fun q => fderiv ℝ F q (0, 1)) j) p (1, 0) =
      fderiv ℝ (iterY W_odd j) p (1, 0) + p.1 * iteratedDeriv (j + 1) h₂ p.2 := by
    have hEv : iterY (fun q => fderiv ℝ F q (0, 1)) j =ᶠ[𝓝 p]
        fun q => iterY W_odd j q + iteratedDeriv (j + 1) g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * iteratedDeriv (j + 1) h₂ q.2 :=
      Filter.eventuallyEq_of_mem (hHsubOpen.mem_nhds hp) (hIterFyDecomp j hj)
    rw [hEv.fderiv_eq]
    have hdW : HasFDerivAt (iterY W_odd j) (fderiv ℝ (iterY W_odd j) p) p :=
      (((hWCD1 j hj).1.contDiffAt (Metric.isOpen_ball.mem_nhds (hHsubInBN hp))).differentiableAt one_ne_zero).hasFDerivAt
    have hdg : HasDerivAt (iteratedDeriv (j + 1) g) (deriv (iteratedDeriv (j + 1) g) p.2) p.2 :=
      (((hIterCD (j + 1) (by omega)).of_le (by norm_cast <;> omega : (1 : WithTop ℕ∞) ≤ ((K + 3 - (j + 1) : ℕ) : WithTop ℕ∞))).contDiffAt
        (isOpen_Ioo.mem_nhds (hHsubInH hp).2)).differentiableAt one_ne_zero |>.hasDerivAt
    have hdh2 : HasDerivAt (iteratedDeriv (j + 1) h₂) (deriv (iteratedDeriv (j + 1) h₂) p.2) p.2 := by
      have h1 := hJetH2_BN.hasDeriv (j + 1) (by omega) p (hHsubInBN hp)
      have h2 : HasDerivAt (iteratedDeriv (j + 1) h₂) (iteratedDeriv (j + 2) h₂ p.2) p.2 := by simpa only [iterY_of_y_only] using h1
      rw [h2.deriv]; exact h2
    have hD1 := hdg.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    have hD2 := (((hasDerivAt_pow 2 p.1).const_mul (1 / 2 : ℝ)).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p)))
    have hD3 := hdh2.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    have hTot := (hdW.add hD1).add (hD2.mul hD3)
    have hEq : fderiv ℝ (fun q : ℝ × ℝ => iterY W_odd j q + iteratedDeriv (j + 1) g q.2 + (1 / 2 : ℝ) * q.1 ^ 2 * iteratedDeriv (j + 1) h₂ q.2) p = _ := hTot.fderiv
    rw [hEq]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul]
    ring
  have hFtHold (p : ℝ × ℝ) (hp : p ∈ H_sub) (q : ℝ × ℝ) (hq : q ∈ H_sub) :
      |fderiv ℝ F p (1, 0) - fderiv ℝ F q (1, 0)| ≤ (Lam * C_Fy + C_N + C_h2) * dist p q ^ α_N := by
    have hFtCD1 : ContDiffOn ℝ 1 (fun x => fderiv ℝ F x (1, 0)) H_sub :=
      (hFCD2.fderiv_of_isOpen hHOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const |>.mono hHsubInH
    have hFttBd (x : ℝ × ℝ) (hx : x ∈ H_sub) : |fderiv ℝ (fun z => fderiv ℝ F z (1, 0)) x (1, 0)| ≤ Lam * C_Fy := by
      -- `F_tt = -π² (F_y)⁻⁴ F_yy`:
      have hSecT : fderiv ℝ (fun z => fderiv ℝ F z (1, 0)) x (1, 0) = inverseHeightSecondT F x := by
        have hNear : deriv (fun s => F (s, x.2)) =ᶠ[𝓝 x.1] fun t => fderiv ℝ F (t, x.2) (1, 0) := by
          filter_upwards [(hHOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds (hHsubInH hx)] with t ht'
          have hd : HasFDerivAt F (fderiv ℝ F (t, x.2)) (t, x.2) :=
            ((hFCD2.contDiffAt (hHOpen.mem_nhds ht')).differentiableAt (by norm_num)).hasFDerivAt
          exact (hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x.2))).deriv
        unfold inverseHeightSecondT; rw [hNear.deriv_eq]
        have hd : HasFDerivAt (fun z => fderiv ℝ F z (1, 0)) (fderiv ℝ (fun z => fderiv ℝ F z (1, 0)) x) x :=
          ((hFtCD1.contDiffAt (hHsubOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
        exact (hd.comp_hasDerivAt x.1 ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))).deriv.symm
      have hSecY : fderiv ℝ (fun z => fderiv ℝ F z (0, 1)) x (0, 1) = inverseHeightSecondY F x := by
        have hFyCD1 : ContDiffOn ℝ 1 (fun z => fderiv ℝ F z (0, 1)) H :=
          (hFCD2.fderiv_of_isOpen hHOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
        have hNear : deriv (fun s => F (x.1, s)) =ᶠ[𝓝 x.2] fun y => fderiv ℝ F (x.1, y) (0, 1) := by
          filter_upwards [(hHOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds (hHsubInH hx)] with y hy'
          have hd : HasFDerivAt F (fderiv ℝ F (x.1, y)) (x.1, y) :=
            ((hFCD2.contDiffAt (hHOpen.mem_nhds hy')).differentiableAt (by norm_num)).hasFDerivAt
          exact (hd.comp_hasDerivAt y ((hasDerivAt_const y x.1).prodMk (hasDerivAt_id y))).deriv
        unfold inverseHeightSecondY; rw [hNear.deriv_eq]
        have hd : HasFDerivAt (fun z => fderiv ℝ F z (0, 1)) (fderiv ℝ (fun z => fderiv ℝ F z (0, 1)) x) x :=
          ((hFyCD1.contDiffAt (hHOpen.mem_nhds (hHsubInH hx))).differentiableAt one_ne_zero).hasFDerivAt
        exact (hd.comp_hasDerivAt x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))).deriv.symm
      have hPDE_x : inverseHeightSecondT F x = -(Real.pi ^ 2 * (inverseHeightPartialY F x)⁻¹ ^ 4 * inverseHeightSecondY F x) := by
        have h := hFPDE x (hHsubInH hx); unfold SatisfiesInverseHeightEquation at h; linarith only [h]
      have hFyyBd : |inverseHeightSecondY F x| ≤ C_Fy := by
        rw [← hSecY]
        have hEq1 : iterY (fun z => fderiv ℝ F z (0, 1)) 1 x = fderiv ℝ (fun z => fderiv ℝ F z (0, 1)) x (0, 1) := by
          have h1 := iterPartial_replicate_true_eq_iterY hHsubOpen hFCD_Hsub 2 hK hx
          have h2 : iterPartial F [true, true] x = fderiv ℝ (fun z => fderiv ℝ F z (0, 1)) x (0, 1) := rfl
          have h3 : iterY F 2 x = iterY (fun z => fderiv ℝ F z (0, 1)) 1 x := by
            have hOpen : IsOpen ((fun s : ℝ => (x.1, s)) ⁻¹' H_sub) := hHsubOpen.preimage (continuous_const.prodMk continuous_id)
            have hEv : (fun s => iterY F 1 (x.1, s)) =ᶠ[𝓝 x.2] fun s => fderiv ℝ F (x.1, s) (0, 1) :=
              Filter.eventuallyEq_of_mem (hOpen.mem_nhds hx) fun s hs =>
                (iterPartial_replicate_true_eq_iterY hHsubOpen hFCD_Hsub 1 (by omega) hs).symm
            exact hEv.deriv_eq
          rw [← h3, ← h1]; exact h2.symm
        rw [← hEq1]; exact hJetFy_Hsub.bound 1 (by omega) x hx
      have hPowBd : Real.pi ^ 2 * |(inverseHeightPartialY F x)⁻¹| ^ 4 ≤ Lam := by
        have hLo := (hFyB x (hHsubInH hx)).1
        have hAbs : |inverseHeightPartialY F x| = -inverseHeightPartialY F x := abs_of_neg (by linarith only [hclo, hLo])
        rw [abs_inv, hAbs, inv_pow, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hclo 4) (pow_le_pow_left₀ hclo.le hLo 4)
      rw [hSecT, hPDE_x, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg Real.pi), abs_pow]
      exact mul_le_mul hPowBd hFyyBd (abs_nonneg _) hLamPos.le
    have hFtyBd (x : ℝ × ℝ) (hx : x ∈ H_sub) : |fderiv ℝ (fun z => fderiv ℝ F z (1, 0)) x (0, 1)| ≤ C_N + C_h2 := by
      have hSwap := iterPartial_comm_of_contDiffOn hHsubOpen hFCD_Hsub (β₁ := [true, false]) (β₂ := [false, true])
        (by simp; omega) rfl rfl hx
      have h1 : iterPartial F [true, false] x = fderiv ℝ (fun z => fderiv ℝ F z (1, 0)) x (0, 1) := rfl
      have h2 : iterPartial F [false, true] x = fderiv ℝ (iterY (fun z => fderiv ℝ F z (0, 1)) 0) x (1, 0) := rfl
      rw [← h1, hSwap, h2, hFytFormula 0 (Nat.zero_le N) x hx]
      have hW := (hWCD1 0 (Nat.zero_le N)).2.1 x (hHsubInBN hx)
      have hh2 := hJetH2_BN.bound 1 (by omega) x (hHsubInBN hx)
      rw [iterY_of_y_only] at hh2
      have hT := abs_add_le (fderiv ℝ (iterY W_odd 0) x (1, 0)) (x.1 * iteratedDeriv 1 h₂ x.2)
      rw [abs_mul, abs_of_pos hx.1.1] at hT
      nlinarith only [hT, hW.1, hh2, hx.1.1, hx.1.2, hsKLe, hCh2Pos]
    have hLip := lipschitz_rect_of_deriv_bounds (by positivity) (by positivity) hFtCD1 hFttBd hFtyBd hp hq
    rw [← add_assoc] at hLip
    exact hLip.trans (mul_le_mul_of_nonneg_left (hDistPow p hp q hq) (by positivity))
  have hBaseJet : IsPartialTJet H_sub K 1 α_N C_base F0 := by
    have hCbaseGe0 : M_t + B ≤ C_base := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (by dsimp only [C_base]; linarith))
    have hCbaseGe0H : M_t + c_hi ≤ C_base := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (by dsimp only [C_base]; linarith))
    have hCbaseGeFy : C_Fy ≤ C_base := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (by dsimp only [C_base]; linarith)))
    have hCbaseGeFt : Lam * C_Fy + C_N + C_h2 ≤ C_base := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (by dsimp only [C_base]; linarith)))
    have hCbaseGeT1 : C_t1 ≤ C_base := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (by dsimp only [C_base]; linarith))
    have hPureYEq (m : ℕ) (hm : m + 1 ≤ K) :
        Set.EqOn (iterPartial F0 (List.replicate (m + 1) true)) (iterY (fun p => fderiv ℝ F p (0, 1)) m) H_sub := by
      intro p hp
      have h1 := hF0IterPartial (β := List.replicate (m + 1) true) (by simp) hp
      have h2 := iterPartial_replicate_true_eq_iterY hHsubOpen hFCD_Hsub (m + 1) hm hp
      have h3 : iterY F (m + 1) p = iterY (fun q => fderiv ℝ F q (0, 1)) m p := by
        have hEq1 : Set.EqOn (iterY F 1) (fun q => fderiv ℝ F q (0, 1)) H_sub := fun q hq =>
          (iterPartial_replicate_true_eq_iterY hHsubOpen hFCD_Hsub 1 (by omega) hq).symm
        rw [← iterY_succ_shift]; exact iterY_congr_of_eqOn hHsubOpen hEq1 m hp
      rw [h1, h2, h3]
    have hOneTEq (j : ℕ) (hj : j ≤ N) :
        Set.EqOn (iterPartial F0 (false :: List.replicate (j + 1) true))
          (fun p => fderiv ℝ (iterY W_odd j) p (1, 0) + p.1 * iteratedDeriv (j + 1) h₂ p.2) H_sub := by
      intro p hp
      simp only [iterPartial_cons, partialVec_false]
      have hEv : iterPartial F0 (List.replicate (j + 1) true) =ᶠ[𝓝 p] iterY (fun q => fderiv ℝ F q (0, 1)) j :=
        Filter.eventuallyEq_of_mem (hHsubOpen.mem_nhds hp) (hPureYEq j (by omega))
      rw [hEv.fderiv_eq, hFytFormula j hj p hp]
    refine ⟨hF0CD_Hsub, fun β hL hN p hp => ?_, fun β hL hN p hp q hq => ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with hF0 | hF1
      · cases hLen : β.length with
        | zero =>
          have hNil : β = [] := List.eq_nil_of_length_eq_zero hLen
          subst hNil; exact (hF0Bd0 p hp).trans hCbaseGe0
        | succ m =>
          have hComm := iterPartial_comm_of_contDiffOn hHsubOpen hF0CD_Hsub hL (β₂ := List.replicate (m + 1) true)
            (by simp [hLen]) (by rw [hF0]; simp [List.count_replicate]) hp
          rw [hComm, hPureYEq m (by omega) hp]
          exact (hJetFy_Hsub.bound m (by omega) p hp).trans hCbaseGeFy
      · rcases Nat.lt_or_eq_of_le (show 1 ≤ β.length by have := List.count_le_length (a := false) (l := β); omega) with hGe2 | hEq1
        · let j : ℕ := β.length - 2
          have hj : j ≤ N := by omega
          have hComm := iterPartial_comm_of_contDiffOn hHsubOpen hF0CD_Hsub hL
            (β₂ := false :: List.replicate (j + 1) true) (by simp [j]; omega) (by rw [hF1]; simp [List.count_replicate]) hp
          rw [hComm, hOneTEq j hj hp]
          have hW := (hWCD1 j hj).2.1 p (hHsubInBN hp)
          have hh2 := hJetH2_BN.bound (j + 1) (by omega) p (hHsubInBN hp)
          rw [iterY_of_y_only] at hh2
          have hT := abs_add_le (fderiv ℝ (iterY W_odd j) p (1, 0)) (p.1 * iteratedDeriv (j + 1) h₂ p.2)
          rw [abs_mul, abs_of_pos hp.1.1] at hT
          have hB' : |fderiv ℝ (iterY W_odd j) p (1, 0) + p.1 * iteratedDeriv (j + 1) h₂ p.2| ≤ C_t1 := by
            dsimp only [C_t1]; nlinarith only [hT, hW.1, hh2, hp.1.1, hp.1.2, hsKLe, hCh2Pos]
          exact hB'.trans hCbaseGeT1
        · have hComm := iterPartial_comm_of_contDiffOn hHsubOpen hF0CD_Hsub hL (β₂ := [false]) (by simp [← hEq1]) (by rw [hF1]; simp) hp
          rw [hComm]; change |fderiv ℝ F0 p (1, 0)| ≤ C_base
          rw [hF0Fderiv]; exact (hFtB p (hHsubInH hp)).trans (by linarith only [hCbaseGe0, hB])
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with hF0 | hF1
      · cases hLen : β.length with
        | zero =>
          have hNil : β = [] := List.eq_nil_of_length_eq_zero hLen
          subst hNil
          exact (hF0Hold0 p hp q hq).trans (mul_le_mul_of_nonneg_right hCbaseGe0H (Real.rpow_nonneg dist_nonneg _))
        | succ m =>
          have hCommP := iterPartial_comm_of_contDiffOn hHsubOpen hF0CD_Hsub hL (β₂ := List.replicate (m + 1) true)
            (by simp [hLen]) (by rw [hF0]; simp [List.count_replicate]) hp
          have hCommQ := iterPartial_comm_of_contDiffOn hHsubOpen hF0CD_Hsub hL (β₂ := List.replicate (m + 1) true)
            (by simp [hLen]) (by rw [hF0]; simp [List.count_replicate]) hq
          rw [hCommP, hCommQ, hPureYEq m (by omega) hp, hPureYEq m (by omega) hq]
          exact (hJetFy_Hsub.holder m (by omega) p hp q hq).trans (mul_le_mul_of_nonneg_right hCbaseGeFy (Real.rpow_nonneg dist_nonneg _))
      · rcases Nat.lt_or_eq_of_le (show 1 ≤ β.length by have := List.count_le_length (a := false) (l := β); omega) with hGe2 | hEq1
        · let j : ℕ := β.length - 2
          have hj : j ≤ N := by omega
          have hCommP := iterPartial_comm_of_contDiffOn hHsubOpen hF0CD_Hsub hL
            (β₂ := false :: List.replicate (j + 1) true) (by simp [j]; omega) (by rw [hF1]; simp [List.count_replicate]) hp
          have hCommQ := iterPartial_comm_of_contDiffOn hHsubOpen hF0CD_Hsub hL
            (β₂ := false :: List.replicate (j + 1) true) (by simp [j]; omega) (by rw [hF1]; simp [List.count_replicate]) hq
          rw [hCommP, hCommQ, hOneTEq j hj hp, hOneTEq j hj hq]
          have hW := (hWCD1 j hj).2.2 p (hHsubInBN hp) q (hHsubInBN hq)
          have hh2B := hJetH2_BN.bound (j + 1) (by omega) q (hHsubInBN hq)
          have hh2H := hJetH2_BN.holder (j + 1) (by omega) p (hHsubInBN hp) q (hHsubInBN hq)
          simp only [iterY_of_y_only] at hh2B hh2H
          have hSplit : (fderiv ℝ (iterY W_odd j) p (1, 0) + p.1 * iteratedDeriv (j + 1) h₂ p.2) -
              (fderiv ℝ (iterY W_odd j) q (1, 0) + q.1 * iteratedDeriv (j + 1) h₂ q.2) =
              (fderiv ℝ (iterY W_odd j) p (1, 0) - fderiv ℝ (iterY W_odd j) q (1, 0)) +
              (p.1 * (iteratedDeriv (j + 1) h₂ p.2 - iteratedDeriv (j + 1) h₂ q.2) +
                (p.1 - q.1) * iteratedDeriv (j + 1) h₂ q.2) := by ring
          rw [hSplit]
          have hT1 := abs_add_le (fderiv ℝ (iterY W_odd j) p (1, 0) - fderiv ℝ (iterY W_odd j) q (1, 0))
            (p.1 * (iteratedDeriv (j + 1) h₂ p.2 - iteratedDeriv (j + 1) h₂ q.2) +
              (p.1 - q.1) * iteratedDeriv (j + 1) h₂ q.2)
          have hT2 := abs_add_le (p.1 * (iteratedDeriv (j + 1) h₂ p.2 - iteratedDeriv (j + 1) h₂ q.2))
            ((p.1 - q.1) * iteratedDeriv (j + 1) h₂ q.2)
          rw [abs_mul, abs_mul, abs_of_pos hp.1.1] at hT2
          have hdp : |p.1 - q.1| ≤ dist p q ^ α_N :=
            (show |p.1 - q.1| ≤ dist p q by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _).trans (hDistPow p hp q hq)
          have hA : p.1 * |iteratedDeriv (j + 1) h₂ p.2 - iteratedDeriv (j + 1) h₂ q.2| ≤ C_h2 * dist p q ^ α_N :=
            (mul_le_mul_of_nonneg_left hh2H hp.1.1.le).trans
              ((mul_le_mul_of_nonneg_right (by linarith only [hp.1.2, hsKLe] : p.1 ≤ 1)
                (mul_nonneg hCh2Pos.le (Real.rpow_nonneg dist_nonneg _))).trans_eq (one_mul _))
          have hB' : |p.1 - q.1| * |iteratedDeriv (j + 1) h₂ q.2| ≤ C_h2 * dist p q ^ α_N := by
            have h1 := mul_le_mul hdp hh2B (abs_nonneg _) (Real.rpow_nonneg dist_nonneg _)
            linarith only [h1]
          have hTot : |fderiv ℝ (iterY W_odd j) p (1, 0) - fderiv ℝ (iterY W_odd j) q (1, 0) +
              (p.1 * (iteratedDeriv (j + 1) h₂ p.2 - iteratedDeriv (j + 1) h₂ q.2) +
                (p.1 - q.1) * iteratedDeriv (j + 1) h₂ q.2)| ≤ C_t1 * dist p q ^ α_N := by
            dsimp only [C_t1]; linarith only [hT1, hT2, hW.1, hA, hB']
          exact hTot.trans (mul_le_mul_of_nonneg_right hCbaseGeT1 (Real.rpow_nonneg dist_nonneg _))
        · have hCommP := iterPartial_comm_of_contDiffOn hHsubOpen hF0CD_Hsub hL (β₂ := [false]) (by simp [← hEq1]) (by rw [hF1]; simp) hp
          have hCommQ := iterPartial_comm_of_contDiffOn hHsubOpen hF0CD_Hsub hL (β₂ := [false]) (by simp [← hEq1]) (by rw [hF1]; simp) hq
          rw [hCommP, hCommQ]; change |fderiv ℝ F0 p (1, 0) - fderiv ℝ F0 q (1, 0)| ≤ _
          rw [hF0Fderiv, hF0Fderiv]
          exact (hFtHold p hp q hq).trans (mul_le_mul_of_nonneg_right hCbaseGeFt (Real.rpow_nonneg dist_nonneg _))
  -- Step 4: Algebraic PDE induction `r = 0 .. K - 1` yielding `IsPartialTJet H_sub K (r + 1) α_N (jetConst r) F0`!
  have hF0_PDE_eq : Set.EqOn (iterPartial F0 [false, false])
      (fun p => -((Real.pi ^ 2 * ((fderiv ℝ F0 p (0, 1))⁻¹ ^ 4)) * iterPartial F0 [true, true] p)) H_sub := fun p hp => by
    have hSecT : iterPartial F0 [false, false] p = inverseHeightSecondT F p := by
      have h1 := hF0IterPartial (β := [false, false]) (by simp) hp
      rw [h1]; change fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p (1, 0) = _
      have hNear : deriv (fun s => F (s, p.2)) =ᶠ[𝓝 p.1] fun t => fderiv ℝ F (t, p.2) (1, 0) := by
        filter_upwards [(hHOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds (hHsubInH hp)] with t ht'
        have hd : HasFDerivAt F (fderiv ℝ F (t, p.2)) (t, p.2) :=
          ((hFCD2.contDiffAt (hHOpen.mem_nhds ht')).differentiableAt (by norm_num)).hasFDerivAt
        exact (hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p.2))).deriv
      unfold inverseHeightSecondT; rw [hNear.deriv_eq]
      have hFtCD1 : ContDiffOn ℝ 1 (fun q => fderiv ℝ F q (1, 0)) H :=
        (hFCD2.fderiv_of_isOpen hHOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
      have hd : HasFDerivAt (fun q => fderiv ℝ F q (1, 0)) (fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p) p :=
        ((hFtCD1.contDiffAt (hHOpen.mem_nhds (hHsubInH hp))).differentiableAt one_ne_zero).hasFDerivAt
      exact (hd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv.symm
    have hSecY : iterPartial F0 [true, true] p = inverseHeightSecondY F p := by
      have h1 := hF0IterPartial (β := [true, true]) (by simp) hp
      rw [h1]; change fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (0, 1) = _
      have hNear : deriv (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun y => fderiv ℝ F (p.1, y) (0, 1) := by
        filter_upwards [(hHOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds (hHsubInH hp)] with y hy'
        have hd : HasFDerivAt F (fderiv ℝ F (p.1, y)) (p.1, y) :=
          ((hFCD2.contDiffAt (hHOpen.mem_nhds hy')).differentiableAt (by norm_num)).hasFDerivAt
        exact (hd.comp_hasDerivAt y ((hasDerivAt_const y p.1).prodMk (hasDerivAt_id y))).deriv
      unfold inverseHeightSecondY; rw [hNear.deriv_eq]
      have hFyCD1 : ContDiffOn ℝ 1 (fun q => fderiv ℝ F q (0, 1)) H :=
        (hFCD2.fderiv_of_isOpen hHOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
      have hd : HasFDerivAt (fun q => fderiv ℝ F q (0, 1)) (fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p) p :=
        ((hFyCD1.contDiffAt (hHOpen.mem_nhds (hHsubInH hp))).differentiableAt one_ne_zero).hasFDerivAt
      exact (hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm
    have hFyEq : fderiv ℝ F0 p (0, 1) = inverseHeightPartialY F p := by
      rw [hF0Fderiv]; exact (inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds (hHsubInH hp))).differentiableAt (by norm_num))).symm
    dsimp only; rw [hSecT, hSecY, hFyEq]
    have h := hFPDE p (hHsubInH hp); unfold SatisfiesInverseHeightEquation at h; linarith only [h]
  have hFullTJet : ∀ r : ℕ, IsPartialTJet H_sub K (r + 1) α_N (jetConst r) F0 := fun r => by
    induction r with
    | zero => exact hBaseJet
    | succ m ih =>
      have hCprevPos : 0 < jetConst m := hJetConstPos m
      have hKCast1 : K = (K - 1) + 1 := by omega
      have hKCast2 : K - 1 = (K - 2) + 1 := by omega
      have hFyJet : IsPartialTJet H_sub (K - 1) (m + 1) α_N (jetConst m) (fun p => fderiv ℝ F0 p (0, 1)) := by
        have h := ih; rw [hKCast1] at h; exact h.partial_true hHsubOpen
      have hFyyJet : IsPartialTJet H_sub (K - 2) (m + 1) α_N (jetConst m) (iterPartial F0 [true, true]) := by
        have h := hFyJet; rw [hKCast2] at h; exact h.partial_true hHsubOpen
      have hFyJet2 : IsPartialTJet H_sub (K - 2) (m + 1) α_N (jetConst m) (fun p => fderiv ℝ F0 p (0, 1)) :=
        hFyJet.mono_order (by omega)
      have hInv := partialTJet_inv hHsubOpen hCprevPos.le hclo hFyJet2 fun p hp => by
        rw [hF0Fderiv]
        have hEq := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHOpen.mem_nhds (hHsubInH hp))).differentiableAt (by norm_num))
        rw [← hEq, abs_of_neg (by linarith only [hclo, (hFyB p (hHsubInH hp)).1])]; exact (hFyB p (hHsubInH hp)).1
      have hCinvNN : 0 ≤ invJetBound (K - 2) c_lo (jetConst m) := invJetBound_nonneg (K - 2) hclo hCprevPos.le
      have hInv2 := hInv.mul hHsubOpen hCinvNN hCinvNN hInv
      have hInv4 := (hInv2.mul hHsubOpen (by positivity) (by positivity) hInv2).congr hHsubOpen
        (f₂ := fun p => (fderiv ℝ F0 p (0, 1))⁻¹ ^ 4) fun _ _ => by ring
      have hA := hInv4.const_mul hHsubOpen (Real.pi ^ 2)
      rw [abs_of_nonneg (sq_nonneg Real.pi)] at hA
      have hRhs := ((hA.mul hHsubOpen (by positivity) hCprevPos.le hFyyJet).neg hHsubOpen).congr hHsubOpen hF0_PDE_eq
      refine ⟨hF0CD_Hsub, fun β hL hN p hp => ?_, fun β hL hN p hp q hq => ?_⟩
      · rcases Nat.lt_or_eq_of_le hN with hLt | hEq
        · exact (ih.bound β hL (Nat.le_of_lt_succ hLt) p hp).trans (le_max_left _ _)
        · have hLenGe : m + 2 ≤ β.length := by have := List.count_le_length (a := false) (l := β); omega
          let γ : List Bool := List.replicate m false ++ List.replicate (β.length - (m + 2)) true
          have hComm := iterPartial_comm_of_contDiffOn hHsubOpen hF0CD_Hsub hL (β₂ := γ ++ [false, false])
            (by simp [γ]; omega) (by rw [hEq]; simp [γ, List.count_append, List.count_replicate]) hp
          rw [hComm, ← iterPartial_append]
          exact (hRhs.bound γ (by simp [γ]; omega) (by simp [γ, List.count_append, List.count_replicate]) p hp).trans (le_max_right _ _)
      · rcases Nat.lt_or_eq_of_le hN with hLt | hEq
        · exact (ih.holder β hL (Nat.le_of_lt_succ hLt) p hp q hq).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
        · have hLenGe : m + 2 ≤ β.length := by have := List.count_le_length (a := false) (l := β); omega
          let γ : List Bool := List.replicate m false ++ List.replicate (β.length - (m + 2)) true
          have hCommP := iterPartial_comm_of_contDiffOn hHsubOpen hF0CD_Hsub hL (β₂ := γ ++ [false, false])
            (by simp [γ]; omega) (by rw [hEq]; simp [γ, List.count_append, List.count_replicate]) hp
          have hCommQ := iterPartial_comm_of_contDiffOn hHsubOpen hF0CD_Hsub hL (β₂ := γ ++ [false, false])
            (by simp [γ]; omega) (by rw [hEq]; simp [γ, List.count_append, List.count_replicate]) hq
          rw [hCommP, hCommQ, ← iterPartial_append]
          exact (hRhs.holder γ (by simp [γ]; omega) (by simp [γ, List.count_append, List.count_replicate]) p hp q hq).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  -- Step 5: Closed-box extension `contDiffOn_closedBox_of_holder_openBox` on `S_K` and add back `g 0`!
  have hAllJet := hFullTJet (K - 1)
  have hKm1 : (K - 1) + 1 = K := by omega
  obtain ⟨hF0CD_SK, hF0Norm_SK⟩ := contDiffOn_closedBox_of_holder_openBox hsKPos (by linarith only [hsKPos])
    hαNPos hCfinPos.le hCfinPos.le K hF0Cont hF0CD_Hsub
    (fun β hL p hp => hAllJet.bound β hL (by have := List.count_le_length (a := false) (l := β); omega) p hp)
    (fun β hL p hp q hq => hAllJet.holder β hL (by have := List.count_le_length (a := false) (l := β); omega) p hp q hq)
  have hFEqF0 : F = fun p => F0 p + g 0 := funext fun p => by dsimp only [F0]; ring
  have hFCD_SK : ContDiffOn ℝ K F S_K := by rw [hFEqF0]; exact hF0CD_SK.add contDiffOn_const
  refine ⟨hFCD_SK, fun k hk1 hkK p hp => ?_⟩
  rw [hFEqF0, iteratedFDerivWithin_add_const (uniqueDiffOn_Icc_prod_Icc hsKPos (by linarith only [hsKPos]))
    hk1 (hF0CD_SK.of_le (by exact_mod_cast hkK)) (g 0) hp]
  exact (hF0Norm_SK k hkK p hp).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hkK) hCfinPos.le)

/-! ### Part 5: Rescaled Flat-Edge Regularity (Left, Right, and Full Vertical Strip — Pillar 1 Export #3) -/

/-- Density extension of `‖iteratedFDerivWithin ℝ k F S p‖ ≤ M` from open interior `O` to closed box `S`. -/
private lemma closedBox_norm_iteratedFDerivWithin_le_of_interior {a₁ a₂ b₁ b₂ M : ℝ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) {K k : ℕ} (hk : k ≤ K)
    {F : ℝ × ℝ → ℝ} (hFCD : ContDiffOn ℝ K F (Icc a₁ a₂ ×ˢ Icc b₁ b₂))
    (hIntBd : ∀ q ∈ Ioo a₁ a₂ ×ˢ Ioo b₁ b₂, ‖iteratedFDeriv ℝ k F q‖ ≤ M) :
    ∀ p ∈ Icc a₁ a₂ ×ˢ Icc b₁ b₂, ‖iteratedFDerivWithin ℝ k F (Icc a₁ a₂ ×ˢ Icc b₁ b₂) p‖ ≤ M := by
  let O : Set (ℝ × ℝ) := Ioo a₁ a₂ ×ˢ Ioo b₁ b₂
  let S : Set (ℝ × ℝ) := Icc a₁ a₂ ×ˢ Icc b₁ b₂
  have hOOpen : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hOSubS : O ⊆ S := prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hUniqS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc_prod_Icc ha hb
  intro p hp
  let c : ℝ × ℝ := ((a₁ + a₂) / 2, (b₁ + b₂) / 2)
  have hcO : c ∈ O := ⟨⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩,
    ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩⟩
  let φ (n : ℕ) : ℝ × ℝ :=
    ((1 - 1 / ((n + 2 : ℕ) : ℝ)) * p.1 + (1 / ((n + 2 : ℕ) : ℝ)) * c.1,
     (1 - 1 / ((n + 2 : ℕ) : ℝ)) * p.2 + (1 / ((n + 2 : ℕ) : ℝ)) * c.2)
  have hφInO (n : ℕ) : φ n ∈ O := by
    have hP : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
    have hLt1 : 1 / ((n + 2 : ℕ) : ℝ) < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < n + 2)
    have h1m : 0 < 1 - 1 / ((n + 2 : ℕ) : ℝ) := sub_pos.mpr hLt1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [φ] <;> nlinarith only [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hcO.1.1, hcO.1.2, hcO.2.1, hcO.2.2, hP, h1m]
  have hφTend : Tendsto φ atTop (𝓝[S] p) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n + 2 : ℕ) : ℝ)) * p.1 + (1 / ((n + 2 : ℕ) : ℝ)) * c.1) atTop (𝓝 p.1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const p.1).add (h0.mul_const c.1)
    have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n + 2 : ℕ) : ℝ)) * p.2 + (1 / ((n + 2 : ℕ) : ℝ)) * c.2) atTop (𝓝 p.2) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const p.2).add (h0.mul_const c.2)
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h1.prodMk_nhds h2)
      (Eventually.of_forall fun n => hOSubS (hφInO n))
  have hContNorm : ContinuousOn (fun q => ‖iteratedFDerivWithin ℝ k F S q‖) S :=
    (hFCD.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hUniqS).norm
  refine le_of_tendsto' ((hContNorm p hp).tendsto.comp hφTend) fun n => ?_
  have hEq : iteratedFDerivWithin ℝ k F S (φ n) = iteratedFDeriv ℝ k F (φ n) :=
    iteratedFDerivWithin_eq_iteratedFDeriv hUniqS
      ((hFCD.contDiffAt (Filter.mem_of_superset (hOOpen.mem_nhds (hφInO n)) hOSubS)).of_le (by exact_mod_cast hk))
      (hOSubS (hφInO n))
  dsimp only [Function.comp_apply]
  rw [hEq]; exact hIntBd (φ n) (hφInO n)

/-- Exact 1D scaling identity `iteratedDeriv j (fun η => r⁻¹ * g (y₀ + r * η)) η = r ^ (j - 1) * iteratedDeriv j g (y₀ + r * η)`. -/
private lemma iteratedDeriv_comp_affine_scale_1d {y₀ r : ℝ} (hr : 0 < r) {I : Set ℝ} (hI : IsOpen I)
    {K : ℕ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ K g I) :
    ∀ j ≤ K, ∀ η : ℝ, y₀ + r * η ∈ I →
      iteratedDeriv j (fun s => r⁻¹ * g (y₀ + r * s)) η =
      r ^ ((j : ℤ) - 1) * iteratedDeriv j g (y₀ + r * η) := by
  have hInner (j : ℕ) (hj : j ≤ K) : ∀ η : ℝ, y₀ + r * η ∈ I →
      iteratedDeriv j (fun s => g (y₀ + r * s)) η = r ^ j * iteratedDeriv j g (y₀ + r * η) := by
    induction j with
    | zero => intro η _; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro η hη
      have hOpenPre : IsOpen ((fun s : ℝ => y₀ + r * s) ⁻¹' I) := hI.preimage (continuous_const.add (continuous_const.mul continuous_id))
      have hEv : iteratedDeriv m (fun s => g (y₀ + r * s)) =ᶠ[𝓝 η] fun s => r ^ m * iteratedDeriv m g (y₀ + r * s) :=
        Filter.eventuallyEq_of_mem (hOpenPre.mem_nhds hη) fun s hs => ih (by omega) s hs
      rw [iteratedDeriv_succ, hEv.deriv_eq]
      have hmCD : ContDiffOn ℝ (K - m : ℕ) (iteratedDeriv m g) I := by
        clear hEv ih
        induction m with
        | zero => simpa using hg
        | succ t iht =>
          have hCast : ((K - (t + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((K - t : ℕ) : WithTop ℕ∞) := by norm_cast <;> omega
          simpa only [iteratedDeriv_succ] using (iht (by omega)).deriv_of_isOpen hI hCast
      have hd1 : HasDerivAt (iteratedDeriv m g) (deriv (iteratedDeriv m g) (y₀ + r * η)) (y₀ + r * η) :=
        (((hmCD.of_le (by norm_cast <;> omega : (1 : WithTop ℕ∞) ≤ ((K - m : ℕ) : WithTop ℕ∞))).contDiffAt
          (hI.mem_nhds hη)).differentiableAt one_ne_zero).hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ => y₀ + r * s) r η := by
        simpa using ((hasDerivAt_id η).const_mul r).const_add y₀
      have hD := ((hd1.comp η hd2).const_mul (r ^ m)).deriv
      exact hD.trans (by rw [iteratedDeriv_succ, pow_succ']; ring)
  intro j hj η hη
  have hConst : iteratedDeriv j (fun s => r⁻¹ * g (y₀ + r * s)) η = r⁻¹ * iteratedDeriv j (fun s => g (y₀ + r * s)) η := by
    induction j generalizing η with
    | zero => simp [iteratedDeriv_zero]
    | succ m ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hOpenPre : IsOpen ((fun s : ℝ => y₀ + r * s) ⁻¹' I) := hI.preimage (continuous_const.add (continuous_const.mul continuous_id))
      have hEv : iteratedDeriv m (fun s => r⁻¹ * g (y₀ + r * s)) =ᶠ[𝓝 η] fun s => r⁻¹ * iteratedDeriv m (fun u => g (y₀ + r * u)) s :=
        Filter.eventuallyEq_of_mem (hOpenPre.mem_nhds hη) fun s hs => ih (by omega) s hs
      rw [hEv.deriv_eq, deriv_const_mul]
      have hCD : ContDiffOn ℝ (K - m : ℕ) (iteratedDeriv m (fun u => g (y₀ + r * u))) ((fun s : ℝ => y₀ + r * s) ⁻¹' I) := by
        have hComp : ContDiffOn ℝ K (fun u => g (y₀ + r * u)) ((fun s : ℝ => y₀ + r * s) ⁻¹' I) :=
          hg.comp (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) fun _ h => h
        clear hEv ih
        induction m with
        | zero => simpa using hComp
        | succ t iht =>
          have hCast : ((K - (t + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((K - t : ℕ) : WithTop ℕ∞) := by norm_cast <;> omega
          simpa only [iteratedDeriv_succ] using (iht (by omega)).deriv_of_isOpen hOpenPre hCast
      exact ((hCD.of_le (by norm_cast <;> omega : (1 : WithTop ℕ∞) ≤ ((K - m : ℕ) : WithTop ℕ∞))).contDiffAt
        (hOpenPre.mem_nhds hη)).differentiableAt one_ne_zero
  rw [hConst, hInner j hj η hη, ← mul_assoc]
  have hPow : r⁻¹ * r ^ j = r ^ ((j : ℤ) - 1) := by
    rw [← zpow_neg_one, ← zpow_natCast, ← zpow_add₀ hr.ne', add_comm, sub_eq_add_neg]
  rw [hPow]

/-- Reflection `t ↦ -t` preserves `‖iteratedFDeriv ℝ k F p‖` identically on open sets! -/
private lemma iteratedFDeriv_comp_neg_fst_norm {k : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ k F U) {q : ℝ × ℝ} (hq : (-q.1, q.2) ∈ U) :
    ‖iteratedFDeriv ℝ k (fun x : ℝ × ℝ => F (-x.1, x.2)) q‖ = ‖iteratedFDeriv ℝ k F (-q.1, q.2)‖ := by
  let Φ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΦApp (x : ℝ × ℝ) : Φ x = (-x.1, x.2) := by ext <;> simp [Φ]
  have hΦNorm (x : ℝ × ℝ) : ‖Φ x‖ = ‖x‖ := by
    simp only [hΦApp, Prod.norm_def, Real.norm_eq_abs, abs_neg]
  have hΦInv (x : ℝ × ℝ) : Φ (Φ x) = x := by rw [hΦApp, hΦApp, neg_neg]
  have hEval : ∀ (r : ℕ) {G : ℝ × ℝ → ℝ}, ContDiffOn ℝ r G U → ∀ {z : ℝ × ℝ}, (-z.1, z.2) ∈ U →
      ∀ m : Fin r → ℝ × ℝ,
        iteratedFDeriv ℝ r (fun x : ℝ × ℝ => G (-x.1, x.2)) z m =
        iteratedFDeriv ℝ r G (-z.1, z.2) (fun i => Φ (m i)) := by
    intro r
    induction r with
    | zero => intro G _ z _ m; simp
    | succ n ih =>
      intro G hG z hz m
      have hPreOpen : IsOpen ((fun x : ℝ × ℝ => (-x.1, x.2)) ⁻¹' U) :=
        hU.preimage ((continuous_neg.comp continuous_fst).prodMk continuous_snd)
      have hCompCD : ContDiffOn ℝ (n + 1 : ℕ) (fun x : ℝ × ℝ => G (-x.1, x.2)) ((fun x : ℝ × ℝ => (-x.1, x.2)) ⁻¹' U) :=
        hG.comp ((contDiffOn_fst.neg).prodMk contDiffOn_snd) fun _ hx => hx
      have hFD1 : ContDiffAt ℝ n (fderiv ℝ (fun x : ℝ × ℝ => G (-x.1, x.2))) z :=
        (hCompCD.fderiv_of_isOpen hPreOpen (m := (n : ℕ∞)) (by norm_cast)).contDiffAt (hPreOpen.mem_nhds hz)
      have hFD2 : ContDiffAt ℝ n (fderiv ℝ G) (-z.1, z.2) :=
        (hG.fderiv_of_isOpen hU (m := (n : ℕ∞)) (by norm_cast)).contDiffAt (hU.mem_nhds hz)
      let v : ℝ × ℝ := m (Fin.last n)
      have hEv1 : (iteratedFDeriv ℝ n (fderiv ℝ (fun x : ℝ × ℝ => G (-x.1, x.2))) z (Fin.init m)) v =
          iteratedFDeriv ℝ n (fun x => fderiv ℝ (fun y : ℝ × ℝ => G (-y.1, y.2)) x v) z (Fin.init m) := by
        have hC := (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left hFD1 (i := n) le_rfl
        simpa [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_def, ContinuousLinearMap.apply_apply] using (congr_arg (fun T => T (Fin.init m)) hC).symm
      have hEv2 : (iteratedFDeriv ℝ n (fderiv ℝ G) (-z.1, z.2) (Fin.init (fun i => Φ (m i)))) (Φ v) =
          iteratedFDeriv ℝ n (fun w => fderiv ℝ G w (Φ v)) (-z.1, z.2) (Fin.init (fun i => Φ (m i))) := by
        have hC := (ContinuousLinearMap.apply ℝ ℝ (Φ v)).iteratedFDeriv_comp_left hFD2 (i := n) le_rfl
        simpa [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_def, ContinuousLinearMap.apply_apply] using (congr_arg (fun T => T (Fin.init (fun i => Φ (m i)))) hC).symm
      have hNear : (fun x : ℝ × ℝ => fderiv ℝ (fun y : ℝ × ℝ => G (-y.1, y.2)) x v) =ᶠ[𝓝 z]
          fun x => fderiv ℝ G (-x.1, x.2) (Φ v) := by
        filter_upwards [hPreOpen.mem_nhds hz] with x hx
        have hd := ((hG.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
        have hΦd : HasFDerivAt (fun y : ℝ × ℝ => (-y.1, y.2)) Φ x := by
          simpa only [show (fun y : ℝ × ℝ => (-y.1, y.2)) = Φ from funext fun y => (hΦApp y).symm] using Φ.hasFDerivAt
        change fderiv ℝ (G ∘ fun y : ℝ × ℝ => (-y.1, y.2)) x v = _
        rw [(hd.comp x hΦd).fderiv, ContinuousLinearMap.comp_apply]
      have hGvCD : ContDiffOn ℝ n (fun w => fderiv ℝ G w (Φ v)) U :=
        (hG.fderiv_of_isOpen hU (m := (n : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right, hEv1, hEv2]
      rw [(hNear.iteratedFDeriv ℝ n).eq_of_nhds, ih hGvCD hz (Fin.init m)]
      rfl
  apply le_antisymm
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
    rw [hEval k hF hq m]
    have h1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ k F (-q.1, q.2)) (fun i => Φ (m i))
    simpa only [hΦNorm] using h1
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
    have h1 := hEval k hF hq (fun i => Φ (m i))
    simp only [hΦInv] at h1
    rw [← h1]
    have h2 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ k (fun x : ℝ × ℝ => F (-x.1, x.2)) q) (fun i => Φ (m i))
    simpa only [hΦNorm] using h2

set_option maxHeartbeats 800000 in
/-- **Pillar 1 Export #3a — Left Flat-Vertical Boundary Regularity (`inverseHeight_flat_vertical_regularity`)**:
rescaled version of `inverseHeight_unitHalfBox_higher_regularity` at any left edge `(t₁, y₀)` and scale `r > 0`,
yielding `ContDiffOn ℝ K F S` on `S := Icc t₁ (t₁ + s_K * r) ×ˢ Icc (y₀ - s_K * r) (y₀ + s_K * r)` with
scale-invariant quantitative bounds `‖iteratedFDerivWithin ℝ k F S p‖ ≤ C_K * r ^ (1 - (k : ℤ))` (`1 ≤ k ≤ K`)! -/
theorem inverseHeight_flat_vertical_regularity {c_lo c_hi M_t B : ℝ}
    (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) (hMt : 0 ≤ M_t) (hB : 0 ≤ B)
    (K : ℕ) (hK : 2 ≤ K) :
    let s_K : ℝ := (3 / 16 : ℝ) * (1 / 3 : ℝ) ^ (K - 2)
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {t₁ y₀ r : ℝ}, 0 < r → ∀ {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ},
      ContinuousOn F (Ico t₁ (t₁ + r) ×ˢ Ioo (y₀ - r) (y₀ + r)) →
      (∀ y ∈ Ioo (y₀ - r) (y₀ + r), F (t₁, y) = g y) →
      ContDiffOn ℝ 2 F (Ioo t₁ (t₁ + r) ×ˢ Ioo (y₀ - r) (y₀ + r)) →
      (∀ p ∈ Ioo t₁ (t₁ + r) ×ˢ Ioo (y₀ - r) (y₀ + r), SatisfiesInverseHeightEquation F p) →
      (∀ p ∈ Ioo t₁ (t₁ + r) ×ˢ Ioo (y₀ - r) (y₀ + r), c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
      (∀ p ∈ Ioo t₁ (t₁ + r) ×ˢ Ioo (y₀ - r) (y₀ + r), |fderiv ℝ F p (1, 0)| ≤ M_t) →
      ContDiffOn ℝ (K + 3 : ℕ) g (Ioo (y₀ - r) (y₀ + r)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ K + 3 → ∀ y ∈ Ioo (y₀ - r) (y₀ + r), |iteratedDeriv j g y| ≤ B * r ^ (1 - (j : ℤ))) →
      let S : Set (ℝ × ℝ) := Icc t₁ (t₁ + s_K * r) ×ˢ Icc (y₀ - s_K * r) (y₀ + s_K * r)
      ContDiffOn ℝ K F S ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ p ∈ S, ‖iteratedFDerivWithin ℝ k F S p‖ ≤ C_K * r ^ (1 - (k : ℤ))) := by
  intro s_K
  have hsKPos : 0 < s_K := by dsimp only [s_K]; positivity
  obtain ⟨C_K, hCKPos, hUnit⟩ := inverseHeight_unitHalfBox_higher_regularity hclo hchi hMt hB K hK
  refine ⟨C_K, hCKPos, ?_⟩
  intro t₁ y₀ r hr F g hFCont hFBdry hFCD2 hFPDE hFyB hFtB hgCD hgB S
  let p₀ : ℝ × ℝ := (t₁, y₀)
  let Φ (x : ℝ × ℝ) : ℝ × ℝ := p₀ + r • x
  let Φinv (p : ℝ × ℝ) : ℝ × ℝ := r⁻¹ • (p - p₀)
  let F_s (x : ℝ × ℝ) : ℝ := r⁻¹ * F (Φ x)
  let g_s (η : ℝ) : ℝ := r⁻¹ * g (y₀ + r * η)
  let H_unit : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  let H_unitCl : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  let H_r : Set (ℝ × ℝ) := Ioo t₁ (t₁ + r) ×ˢ Ioo (y₀ - r) (y₀ + r)
  let H_rCl : Set (ℝ × ℝ) := Ico t₁ (t₁ + r) ×ˢ Ioo (y₀ - r) (y₀ + r)
  have hHunitOpen : IsOpen H_unit := isOpen_Ioo.prod isOpen_Ioo
  have hHrOpen : IsOpen H_r := isOpen_Ioo.prod isOpen_Ioo
  have hΦMapsOpen : ∀ x ∈ H_unit, Φ x ∈ H_r := fun x hx => by
    dsimp only [Φ, p₀, H_r]; rw [Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨⟨by nlinarith only [hx.1.1, hr], by nlinarith only [hx.1.2, hr]⟩,
      ⟨by nlinarith only [hx.2.1, hr], by nlinarith only [hx.2.2, hr]⟩⟩
  have hΦMapsCl : ∀ x ∈ H_unitCl, Φ x ∈ H_rCl := fun x hx => by
    dsimp only [Φ, p₀, H_rCl]; rw [Set.mem_prod, Set.mem_Ico, Set.mem_Ioo]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨⟨by nlinarith only [hx.1.1, hr], by nlinarith only [hx.1.2, hr]⟩,
      ⟨by nlinarith only [hx.2.1, hr], by nlinarith only [hx.2.2, hr]⟩⟩
  have hΦCDTop : ContDiff ℝ (⊤ : ℕ∞) Φ :=
    contDiff_const.add (contDiff_id.const_smul r)
  have hΦinvCDTop : ContDiff ℝ (⊤ : ℕ∞) Φinv :=
    (contDiff_id.sub contDiff_const).const_smul r⁻¹
  have hFsCont : ContinuousOn F_s H_unitCl :=
    continuousOn_const.mul (hFCont.comp hΦCDTop.continuous.continuousOn hΦMapsCl)
  have hFsBdry (η : ℝ) (hη : η ∈ Ioo (-1 : ℝ) 1) : F_s (0, η) = g_s η := by
    dsimp only [F_s, g_s, Φ, p₀]
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero]
    rw [hFBdry (y₀ + r * η) ⟨by nlinarith only [hη.1, hr], by nlinarith only [hη.2, hr]⟩]
  have hFsCD2 : ContDiffOn ℝ 2 F_s H_unit :=
    contDiffOn_const.mul (hFCD2.comp (hΦCDTop.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hΦMapsOpen)
  have hFsFD (x : ℝ × ℝ) (hx : x ∈ H_unit) : fderiv ℝ F_s x = fderiv ℝ F (Φ x) := by
    have hd1 := ((hFCD2.contDiffAt (hHrOpen.mem_nhds (hΦMapsOpen x hx))).differentiableAt (by norm_num)).hasFDerivAt
    have hΦd : HasFDerivAt Φ (r • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := by
      have hAdd := (hasFDerivAt_const (𝕜 := ℝ) p₀ x).add ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
      rwa [zero_add] at hAdd
    have hComp := (hd1.comp x hΦd).const_smul r⁻¹
    have hEq : F_s = r⁻¹ • (F ∘ Φ) := funext fun _ => rfl
    rw [hEq, hComp.fderiv]; refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hFsPy (x : ℝ × ℝ) (hx : x ∈ H_unit) : inverseHeightPartialY F_s x = inverseHeightPartialY F (Φ x) := by
    rw [inverseHeightPartialY_eq_fderiv ((hFsCD2.contDiffAt (hHunitOpen.mem_nhds hx)).differentiableAt (by norm_num)),
      inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hHrOpen.mem_nhds (hΦMapsOpen x hx))).differentiableAt (by norm_num)),
      hFsFD x hx]
  have hFsPDE (x : ℝ × ℝ) (hx : x ∈ H_unit) : SatisfiesInverseHeightEquation F_s x := by
    have hF1t : ContDiffOn ℝ 1 (fun p => fderiv ℝ F p (1, 0)) H_r :=
      (hFCD2.fderiv_of_isOpen hHrOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    have hF1y : ContDiffOn ℝ 1 (fun p => fderiv ℝ F p (0, 1)) H_r :=
      (hFCD2.fderiv_of_isOpen hHrOpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    have hSecT : inverseHeightSecondT F_s x = r * inverseHeightSecondT F (Φ x) := by
      have hNear1 : deriv (fun s => F_s (s, x.2)) =ᶠ[𝓝 x.1] fun t => fderiv ℝ F (Φ (t, x.2)) (1, 0) := by
        filter_upwards [(hHunitOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hx] with t ht
        have hd := ((hFsCD2.contDiffAt (hHunitOpen.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt
        exact ((hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x.2))).deriv).trans (by rw [hFsFD _ ht])
      have hNear2 : deriv (fun s => F (s, (Φ x).2)) =ᶠ[𝓝 (Φ x).1] fun t => fderiv ℝ F (t, (Φ x).2) (1, 0) := by
        filter_upwards [(hHrOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds (hΦMapsOpen x hx)] with t ht
        have hd := ((hFCD2.contDiffAt (hHrOpen.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt
        exact (hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (Φ x).2))).deriv
      unfold inverseHeightSecondT; rw [hNear1.deriv_eq, hNear2.deriv_eq]
      have hd1 := ((hF1t.contDiffAt (hHrOpen.mem_nhds (hΦMapsOpen x hx))).differentiableAt one_ne_zero).hasFDerivAt
      have hd2 : HasDerivAt (fun s : ℝ => Φ (s, x.2)) (r • ((1 : ℝ), (0 : ℝ))) x.1 := by
        have h : (fun s : ℝ => Φ (s, x.2)) = fun s => (t₁ + r * s, y₀ + r * x.2) := funext fun s => by dsimp only [Φ, p₀]; ext <;> simp
        rw [h]
        have hd1' : HasDerivAt (fun s : ℝ => t₁ + r * s) r x.1 := by simpa using ((hasDerivAt_id x.1).const_mul r).const_add t₁
        convert hd1'.prodMk (hasDerivAt_const x.1 (y₀ + r * x.2)) using 1; ext <;> simp
      have hL := (hd1.comp_hasDerivAt x.1 hd2).deriv
      rw [ContinuousLinearMap.map_smul, smul_eq_mul] at hL
      have hR := (hd1.comp_hasDerivAt (Φ x).1 ((hasDerivAt_id (Φ x).1).prodMk (hasDerivAt_const (Φ x).1 (Φ x).2))).deriv
      exact hL.trans (congr_arg (r * ·) hR.symm)
    have hSecY : inverseHeightSecondY F_s x = r * inverseHeightSecondY F (Φ x) := by
      have hNear1 : deriv (fun s => F_s (x.1, s)) =ᶠ[𝓝 x.2] fun y => fderiv ℝ F (Φ (x.1, y)) (0, 1) := by
        filter_upwards [(hHunitOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hx] with y hy
        have hd := ((hFsCD2.contDiffAt (hHunitOpen.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
        exact ((hd.comp_hasDerivAt y ((hasDerivAt_const y x.1).prodMk (hasDerivAt_id y))).deriv).trans (by rw [hFsFD _ hy]; rfl)
      have hNear2 : deriv (fun s => F ((Φ x).1, s)) =ᶠ[𝓝 (Φ x).2] fun y => fderiv ℝ F ((Φ x).1, y) (0, 1) := by
        filter_upwards [(hHrOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds (hΦMapsOpen x hx)] with y hy
        have hd := ((hFCD2.contDiffAt (hHrOpen.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
        exact (hd.comp_hasDerivAt y ((hasDerivAt_const y (Φ x).1).prodMk (hasDerivAt_id y))).deriv
      unfold inverseHeightSecondY; rw [hNear1.deriv_eq, hNear2.deriv_eq]
      have hd1 := ((hF1y.contDiffAt (hHrOpen.mem_nhds (hΦMapsOpen x hx))).differentiableAt one_ne_zero).hasFDerivAt
      have hd2 : HasDerivAt (fun s : ℝ => Φ (x.1, s)) (r • ((0 : ℝ), (1 : ℝ))) x.2 := by
        have h : (fun s : ℝ => Φ (x.1, s)) = fun s => (t₁ + r * x.1, y₀ + r * s) := funext fun s => by dsimp only [Φ, p₀]; ext <;> simp
        rw [h]
        have hd2' : HasDerivAt (fun s : ℝ => y₀ + r * s) r x.2 := by simpa using ((hasDerivAt_id x.2).const_mul r).const_add y₀
        convert (hasDerivAt_const x.2 (t₁ + r * x.1)).prodMk hd2' using 1; ext <;> simp
      have hL := (hd1.comp_hasDerivAt x.2 hd2).deriv
      rw [ContinuousLinearMap.map_smul, smul_eq_mul] at hL
      have hR := (hd1.comp_hasDerivAt (Φ x).2 ((hasDerivAt_const (Φ x).2 (Φ x).1).prodMk (hasDerivAt_id (Φ x).2))).deriv
      exact hL.trans (congr_arg (r * ·) hR.symm)
    unfold SatisfiesInverseHeightEquation
    rw [hSecT, hFsPy x hx, hSecY, ← mul_assoc, mul_comm (Real.pi ^ 2 * _), mul_assoc, ← mul_add, hFPDE (Φ x) (hΦMapsOpen x hx), mul_zero]
  have hgsCD : ContDiffOn ℝ (K + 3 : ℕ) g_s (Ioo (-1 : ℝ) 1) :=
    contDiffOn_const.mul (hgCD.comp (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
      fun η hη => ⟨by nlinarith only [hη.1, hr], by nlinarith only [hη.2, hr]⟩)
  have hgsB (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ K + 3) (η : ℝ) (hη : η ∈ Ioo (-1 : ℝ) 1) :
      |iteratedDeriv j g_s η| ≤ B := by
    have hMem : y₀ + r * η ∈ Ioo (y₀ - r) (y₀ + r) := ⟨by nlinarith only [hη.1, hr], by nlinarith only [hη.2, hr]⟩
    rw [iteratedDeriv_comp_affine_scale_1d hr isOpen_Ioo hgCD j hj2 η hMem, abs_mul, abs_of_pos (zpow_pos hr _)]
    have h1 := mul_le_mul_of_nonneg_left (hgB j hj1 hj2 (y₀ + r * η) hMem) (zpow_nonneg hr.le ((j : ℤ) - 1))
    refine h1.trans_eq ?_
    rw [mul_comm B, ← mul_assoc, ← zpow_add₀ hr.ne', show ((j : ℤ) - 1) + (1 - (j : ℤ)) = 0 by ring, zpow_zero, one_mul]
  obtain ⟨hFsCD_SK, hFsNorm_SK⟩ := hUnit hFsCont hFsBdry hFsCD2 hFsPDE
    (fun x hx => by rw [hFsPy x hx]; exact hFyB (Φ x) (hΦMapsOpen x hx))
    (fun x hx => by rw [hFsFD x hx]; exact hFtB (Φ x) (hΦMapsOpen x hx))
    hgsCD hgsB
  let S_K : Set (ℝ × ℝ) := Icc (0 : ℝ) s_K ×ˢ Icc (-s_K) s_K
  have hΦinvMaps : ∀ p ∈ S, Φinv p ∈ S_K := fun p hp => by
    dsimp only [Φinv, p₀, S_K]; rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    exact ⟨⟨mul_nonneg (inv_nonneg.mpr hr.le) (by linarith only [hp.1.1]),
            by rw [inv_mul_le_iff₀ hr]; linarith only [hp.1.2]⟩,
           ⟨by rw [le_inv_mul_iff₀ hr]; linarith only [hp.2.1],
            by rw [inv_mul_le_iff₀ hr]; linarith only [hp.2.2]⟩⟩
  have hΦΦinv (p : ℝ × ℝ) : Φ (Φinv p) = p := by
    dsimp only [Φ, Φinv]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hFCD_S : ContDiffOn ℝ K F S := by
    have hEq : Set.EqOn F (fun p => r * F_s (Φinv p)) S := fun p _ => by
      dsimp only [F_s]; rw [hΦΦinv p, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    exact (contDiffOn_const.mul (hFsCD_SK.comp (hΦinvCDTop.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hΦinvMaps)).congr hEq
  refine ⟨hFCD_S, fun k hk1 hkK => ?_⟩
  refine closedBox_norm_iteratedFDerivWithin_le_of_interior (by nlinarith only [hsKPos, hr]) (by nlinarith only [hsKPos, hr])
    hkK hFCD_S fun p hp => ?_
  let q : ℝ × ℝ := Φinv p
  have hqO : q ∈ Ioo (0 : ℝ) s_K ×ˢ Ioo (-s_K) s_K := by
    dsimp only [q, Φinv, p₀]; rw [Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    exact ⟨⟨mul_pos (inv_pos.mpr hr) (by linarith only [hp.1.1]),
            by rw [inv_mul_lt_iff₀ hr]; linarith only [hp.1.2]⟩,
           ⟨by rw [lt_inv_mul_iff₀ hr]; linarith only [hp.2.1],
            by rw [inv_mul_lt_iff₀ hr]; linarith only [hp.2.2]⟩⟩
  have hqS : q ∈ S_K := prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self hqO
  have hOOpen : IsOpen (Ioo t₁ (t₁ + s_K * r) ×ˢ Ioo (y₀ - s_K * r) (y₀ + s_K * r)) := isOpen_Ioo.prod isOpen_Ioo
  have hOSubS : Ioo t₁ (t₁ + s_K * r) ×ˢ Ioo (y₀ - s_K * r) (y₀ + s_K * r) ⊆ S :=
    prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hFCDk : ContDiffOn ℝ k F (Ioo t₁ (t₁ + s_K * r) ×ˢ Ioo (y₀ - s_K * r) (y₀ + s_K * r)) :=
    (hFCD_S.mono hOSubS).of_le (by exact_mod_cast hkK)
  have hFsNorm : ‖iteratedFDeriv ℝ k F_s q‖ ≤ C_K := by
    have hEq := iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc_prod_Icc hsKPos (by linarith only [hsKPos]))
      ((hFsCD_SK.contDiffAt (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hqO)
        (prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))).of_le (by exact_mod_cast hkK)) hqS
    rw [← hEq]; exact hFsNorm_SK k hk1 hkK q hqS
  have hScale : iteratedFDeriv ℝ k F_s q = (r ^ ((k : ℤ) - 1)) • iteratedFDeriv ℝ k F p := by
    ext v
    have hCompCD : ContDiffAt ℝ k (fun x => F (Φ x)) q :=
      (hFCDk.comp (hΦCDTop.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn fun x hx => by
        dsimp only [Φ, p₀]; rw [Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        exact ⟨⟨by nlinarith only [hx.1.1, hr], by nlinarith only [hx.1.2, hr]⟩,
          ⟨by nlinarith only [hx.2.1, hr], by nlinarith only [hx.2.2, hr]⟩⟩).contDiffAt
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hqO)
    have hSmul := congr_arg (fun T => T v) (iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := k) (a := r⁻¹) hCompCD)
    change (iteratedFDeriv ℝ k (r⁻¹ • fun x => F (Φ x)) q) v = _
    have hqEq : p₀ + r • q = p := hΦΦinv p
    rw [hSmul, ContinuousMultilinearMap.smul_apply, smul_eq_mul,
      iteratedFDeriv_comp_affine_scale hOOpen hFCDk (by rw [hqEq]; exact hp) v, hqEq]
    simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul]
    have hPow : r⁻¹ * r ^ k = r ^ ((k : ℤ) - 1) := by
      rw [← zpow_neg_one, ← zpow_natCast, ← zpow_add₀ hr.ne', add_comm, sub_eq_add_neg]
    rw [← mul_assoc, hPow]
  rw [hScale, norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos hr _)] at hFsNorm
  have hMul := mul_le_mul_of_nonneg_right hFsNorm (zpow_nonneg hr.le (1 - (k : ℤ)))
  refine le_trans ?_ hMul
  rw [mul_comm (r ^ _), mul_assoc, ← zpow_add₀ hr.ne', show ((k : ℤ) - 1) + (1 - (k : ℤ)) = 0 by ring, zpow_zero, mul_one]

/-- **Pillar 1 Export #3b — Right Flat-Vertical Boundary Regularity (`inverseHeight_flat_vertical_regularity_right`)**:
symmetric mirror of `inverseHeight_flat_vertical_regularity` at a right vertical edge `t = t₂` via `t ↦ -t`. -/
theorem inverseHeight_flat_vertical_regularity_right {c_lo c_hi M_t B : ℝ}
    (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) (hMt : 0 ≤ M_t) (hB : 0 ≤ B)
    (K : ℕ) (hK : 2 ≤ K) :
    let s_K : ℝ := (3 / 16 : ℝ) * (1 / 3 : ℝ) ^ (K - 2)
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {t₂ y₀ r : ℝ}, 0 < r → ∀ {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ},
      ContinuousOn F (Ioc (t₂ - r) t₂ ×ˢ Ioo (y₀ - r) (y₀ + r)) →
      (∀ y ∈ Ioo (y₀ - r) (y₀ + r), F (t₂, y) = g y) →
      ContDiffOn ℝ 2 F (Ioo (t₂ - r) t₂ ×ˢ Ioo (y₀ - r) (y₀ + r)) →
      (∀ p ∈ Ioo (t₂ - r) t₂ ×ˢ Ioo (y₀ - r) (y₀ + r), SatisfiesInverseHeightEquation F p) →
      (∀ p ∈ Ioo (t₂ - r) t₂ ×ˢ Ioo (y₀ - r) (y₀ + r), c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
      (∀ p ∈ Ioo (t₂ - r) t₂ ×ˢ Ioo (y₀ - r) (y₀ + r), |fderiv ℝ F p (1, 0)| ≤ M_t) →
      ContDiffOn ℝ (K + 3 : ℕ) g (Ioo (y₀ - r) (y₀ + r)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ K + 3 → ∀ y ∈ Ioo (y₀ - r) (y₀ + r), |iteratedDeriv j g y| ≤ B * r ^ (1 - (j : ℤ))) →
      let S : Set (ℝ × ℝ) := Icc (t₂ - s_K * r) t₂ ×ˢ Icc (y₀ - s_K * r) (y₀ + s_K * r)
      ContDiffOn ℝ K F S ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ p ∈ S, ‖iteratedFDerivWithin ℝ k F S p‖ ≤ C_K * r ^ (1 - (k : ℤ))) := by
  intro s_K
  have hsKPos : 0 < s_K := by dsimp only [s_K]; positivity
  obtain ⟨C_K, hCKPos, hLeft⟩ := inverseHeight_flat_vertical_regularity hclo hchi hMt hB K hK
  refine ⟨C_K, hCKPos, ?_⟩
  intro t₂ y₀ r hr F g hFCont hFBdry hFCD2 hFPDE hFyB hFtB hgCD hgB S
  let F_r (p : ℝ × ℝ) : ℝ := F (-p.1, p.2)
  let O_L : Set (ℝ × ℝ) := Ioo (-t₂) (-t₂ + r) ×ˢ Ioo (y₀ - r) (y₀ + r)
  let O_R : Set (ℝ × ℝ) := Ioo (t₂ - r) t₂ ×ˢ Ioo (y₀ - r) (y₀ + r)
  have hOLOpen : IsOpen O_L := isOpen_Ioo.prod isOpen_Ioo
  have hOROpen : IsOpen O_R := isOpen_Ioo.prod isOpen_Ioo
  have hMapOpen : ∀ p ∈ O_L, (-p.1, p.2) ∈ O_R := fun p hp =>
    ⟨⟨by linarith only [hp.1.2], by linarith only [hp.1.1]⟩, hp.2⟩
  have hMapCl : ∀ p ∈ Ico (-t₂) (-t₂ + r) ×ˢ Ioo (y₀ - r) (y₀ + r), (-p.1, p.2) ∈ Ioc (t₂ - r) t₂ ×ˢ Ioo (y₀ - r) (y₀ + r) :=
    fun p hp => ⟨⟨by linarith only [hp.1.2], by linarith only [hp.1.1]⟩, hp.2⟩
  have hFrCont : ContinuousOn F_r (Ico (-t₂) (-t₂ + r) ×ˢ Ioo (y₀ - r) (y₀ + r)) :=
    hFCont.comp ((continuousOn_fst.neg).prodMk continuousOn_snd) hMapCl
  have hFrBdry (y : ℝ) (hy : y ∈ Ioo (y₀ - r) (y₀ + r)) : F_r (-t₂, y) = g y := by
    dsimp only [F_r]; rw [neg_neg]; exact hFBdry y hy
  have hFrCD2 : ContDiffOn ℝ 2 F_r O_L :=
    hFCD2.comp ((contDiffOn_fst.neg).prodMk contDiffOn_snd) hMapOpen
  have hFrPy (p : ℝ × ℝ) : inverseHeightPartialY F_r p = inverseHeightPartialY F (-p.1, p.2) := rfl
  have hFrSecY (p : ℝ × ℝ) : inverseHeightSecondY F_r p = inverseHeightSecondY F (-p.1, p.2) := rfl
  have hFrSecT (p : ℝ × ℝ) (hp : p ∈ O_L) : inverseHeightSecondT F_r p = inverseHeightSecondT F (-p.1, p.2) := by
    have hNear : deriv (fun s => F_r (s, p.2)) =ᶠ[𝓝 p.1] fun s => -(deriv (fun u => F (u, p.2)) (-s)) := by
      filter_upwards [(hOLOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with s hs
      have hd : HasDerivAt (fun u => F (u, p.2)) (deriv (fun u => F (u, p.2)) (-s)) (-s) := by
        have hf := ((hFCD2.contDiffAt (hOROpen.mem_nhds (hMapOpen (s, p.2) hs))).differentiableAt (by norm_num)).hasFDerivAt
        exact (hf.comp_hasDerivAt (-s) ((hasDerivAt_id (-s)).prodMk (hasDerivAt_const (-s) p.2))).differentiableAt.hasDerivAt
      have h2 := (hd.comp s (hasDerivAt_neg s)).deriv
      simpa [F_r, Function.comp_def] using h2
    unfold inverseHeightSecondT; rw [hNear.deriv_eq]
    have hd2 : HasDerivAt (fun u => deriv (fun w => F (w, p.2)) u) (deriv (fun u => deriv (fun w => F (w, p.2)) u) (-p.1)) (-p.1) := by
      have hF1t : ContDiffOn ℝ 1 (fun q => fderiv ℝ F q (1, 0)) O_R :=
        (hFCD2.fderiv_of_isOpen hOROpen (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
      have hEq1 : (fun u => deriv (fun w => F (w, p.2)) u) =ᶠ[𝓝 (-p.1)] fun u => fderiv ℝ F (u, p.2) (1, 0) := by
        filter_upwards [(hOROpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds (hMapOpen p hp)] with u hu
        have hf := ((hFCD2.contDiffAt (hOROpen.mem_nhds hu)).differentiableAt (by norm_num)).hasFDerivAt
        exact (hf.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u p.2))).deriv
      have hf := ((hF1t.contDiffAt (hOROpen.mem_nhds (hMapOpen p hp))).differentiableAt one_ne_zero).hasFDerivAt
      have h1 := (hf.comp_hasDerivAt (-p.1) ((hasDerivAt_id (-p.1)).prodMk (hasDerivAt_const (-p.1) p.2))).congr_of_eventuallyEq hEq1
      exact h1.differentiableAt.hasDerivAt
    have hD := ((hd2.comp p.1 (hasDerivAt_neg p.1)).neg).deriv
    simpa [Function.comp_def] using hD
  have hFrFt (p : ℝ × ℝ) (hp : p ∈ O_L) : |fderiv ℝ F_r p (1, 0)| ≤ M_t := by
    have hd := ((hFCD2.contDiffAt (hOROpen.mem_nhds (hMapOpen p hp))).differentiableAt (by norm_num)).hasFDerivAt
    let Ψ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hΨd : HasFDerivAt (fun q : ℝ × ℝ => (-q.1, q.2)) Ψ p := by
      simpa only [show (fun q : ℝ × ℝ => (-q.1, q.2)) = Ψ from funext fun q => by ext <;> simp [Ψ]] using Ψ.hasFDerivAt
    change |fderiv ℝ (F ∘ fun q : ℝ × ℝ => (-q.1, q.2)) p (1, 0)| ≤ M_t
    rw [(hd.comp p hΨd).fderiv, ContinuousLinearMap.comp_apply,
      show Ψ (1, 0) = -((1 : ℝ), (0 : ℝ)) by ext <;> simp [Ψ], map_neg, abs_neg]
    exact hFtB (-p.1, p.2) (hMapOpen p hp)
  have hFrPDE (p : ℝ × ℝ) (hp : p ∈ O_L) : SatisfiesInverseHeightEquation F_r p := by
    unfold SatisfiesInverseHeightEquation
    rw [hFrSecT p hp, hFrPy p, hFrSecY p]; exact hFPDE (-p.1, p.2) (hMapOpen p hp)
  obtain ⟨hFrCD_SL, hFrNorm_SL⟩ := hLeft hr hFrCont hFrBdry hFrCD2 hFrPDE
    (fun p hp => by rw [hFrPy p]; exact hFyB (-p.1, p.2) (hMapOpen p hp)) hFrFt hgCD hgB
  let S_L : Set (ℝ × ℝ) := Icc (-t₂) (-t₂ + s_K * r) ×ˢ Icc (y₀ - s_K * r) (y₀ + s_K * r)
  have hFCD_S : ContDiffOn ℝ K F S := by
    have hEq : Set.EqOn F (fun p : ℝ × ℝ => F_r (-p.1, p.2)) S := fun p _ => by dsimp only [F_r]; rw [neg_neg]
    exact (hFrCD_SL.comp ((contDiffOn_fst.neg).prodMk contDiffOn_snd) fun p (hp : p ∈ S) =>
      ⟨⟨by linarith only [hp.1.2], by dsimp only [S, s_K] at hp; linarith only [hp.1.1]⟩, hp.2⟩).congr hEq
  refine ⟨hFCD_S, fun k hk1 hkK => ?_⟩
  refine closedBox_norm_iteratedFDerivWithin_le_of_interior (by nlinarith only [hsKPos, hr]) (by nlinarith only [hsKPos, hr])
    hkK hFCD_S fun p hp => ?_
  let q : ℝ × ℝ := (-p.1, p.2)
  have hqO : q ∈ Ioo (-t₂) (-t₂ + s_K * r) ×ˢ Ioo (y₀ - s_K * r) (y₀ + s_K * r) :=
    ⟨⟨by linarith only [hp.1.2], by linarith only [hp.1.1]⟩, hp.2⟩
  have hqSL : q ∈ S_L := prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self hqO
  have hNormEq := iteratedFDeriv_comp_neg_fst_norm (isOpen_Ioo.prod isOpen_Ioo)
    ((hFCD_S.mono (prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)).of_le (by exact_mod_cast hkK))
    (q := q) (by simpa only [q, neg_neg] using hp)
  have hF_rEq : iteratedFDeriv ℝ k F_r q = iteratedFDerivWithin ℝ k F_r S_L q :=
    (iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc_prod_Icc (by nlinarith only [hsKPos, hr]) (by nlinarith only [hsKPos, hr]))
      ((hFrCD_SL.contDiffAt (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hqO)
        (prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))).of_le (by exact_mod_cast hkK)) hqSL).symm
  have hNegQ : (-q.1, q.2) = p := by dsimp only [q]; rw [neg_neg]
  rw [hNegQ] at hNormEq
  rw [← hNormEq]; change ‖iteratedFDeriv ℝ k F_r q‖ ≤ _
  rw [hF_rEq]; exact hFrNorm_SL k hk1 hkK q hqSL

set_option maxHeartbeats 800000 in
/-- **Pillar 1 Export #3 — Global Vertical-Strip Higher Regularity (`inverseHeight_vertical_strip_regularity`)**:
for any `0 < c_lo ≤ c_hi`, `0 ≤ M_t`, `0 ≤ B`, and every `K ≥ 2`, there exists a universal constant
`C_K(c_lo, c_hi, M_t, B, K) > 0` such that any `C²` classical solution `F` on `(t₁, t₂) × (y₁, y₂)`
continuous on `[t₁, t₂] × (y₁, y₂)` with `-F_y ∈ [c_lo, c_hi]`, `|F_t| ≤ M_t`, and `C^{K+3}` vertical traces
`g_L = F(t₁, ·)`, `g_R = F(t₂, ·)` satisfying `|g_L^(j)|, |g_R^(j)| ≤ B * r ^ (1 - j)` (`1 ≤ j ≤ K + 3`,
`r := min (t₂ - t₁) δ`) is `ContDiffOn ℝ K` on the closed vertical strip
`S := Icc t₁ t₂ ×ˢ Icc (y₁ + δ) (y₂ - δ)` and satisfies
`‖iteratedFDerivWithin ℝ k F S p‖ ≤ C_K * r ^ (1 - (k : ℤ))` for ALL `1 ≤ k ≤ K` and ALL `p ∈ S`! -/
theorem inverseHeight_vertical_strip_regularity {c_lo c_hi M_t B : ℝ}
    (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) (hMt : 0 ≤ M_t) (hB : 0 ≤ B)
    (K : ℕ) (hK : 2 ≤ K) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {t₁ t₂ y₁ y₂ δ : ℝ}, t₁ < t₂ → 0 < δ → y₁ + δ < y₂ - δ →
      let r : ℝ := min (t₂ - t₁) δ
      ∀ {F : ℝ × ℝ → ℝ} {g_L g_R : ℝ → ℝ},
        ContinuousOn F (Icc t₁ t₂ ×ˢ Ioo y₁ y₂) →
        (∀ y ∈ Ioo y₁ y₂, F (t₁, y) = g_L y ∧ F (t₂, y) = g_R y) →
        ContDiffOn ℝ 2 F (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) →
        (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
        (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂, |fderiv ℝ F p (1, 0)| ≤ M_t) →
        ContDiffOn ℝ (K + 3 : ℕ) g_L (Ioo y₁ y₂) →
        ContDiffOn ℝ (K + 3 : ℕ) g_R (Ioo y₁ y₂) →
        (∀ j : ℕ, 1 ≤ j → j ≤ K + 3 → ∀ y ∈ Ioo y₁ y₂,
          |iteratedDeriv j g_L y| ≤ B * r ^ (1 - (j : ℤ)) ∧ |iteratedDeriv j g_R y| ≤ B * r ^ (1 - (j : ℤ))) →
        let S : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc (y₁ + δ) (y₂ - δ)
        ContDiffOn ℝ K F S ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ p ∈ S, ‖iteratedFDerivWithin ℝ k F S p‖ ≤ C_K * r ^ (1 - (k : ℤ))) := by
  let s_K : ℝ := (3 / 16 : ℝ) * (1 / 3 : ℝ) ^ (K - 2)
  have hsKPos : 0 < s_K := by dsimp only [s_K]; positivity
  have hsKLe : s_K ≤ 3 / 16 := by
    have h1 : (1 / 3 : ℝ) ^ (K - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [s_K]; linarith only [h1]
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  obtain ⟨C_L, hCLPos, hLeft⟩ := inverseHeight_flat_vertical_regularity hclo hchi hMt hB K hK
  obtain ⟨C_R, hCRPos, hRight⟩ := inverseHeight_flat_vertical_regularity_right hclo hchi hMt hB K hK
  -- Uniform interior constant covering ALL `2 ≤ k ≤ K` at radius `(s_K / 4) * r`:
  have hIntAll : ∃ C_int : ℝ, 0 < C_int ∧ ∀ k : ℕ, 2 ≤ k → k ≤ K →
      ∀ {Ω : Set (ℝ × ℝ)}, IsOpen Ω → ∀ {p₀ : ℝ × ℝ} {ρ : ℝ}, 0 < ρ → Metric.closedBall p₀ ρ ⊆ Ω →
        ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 F Ω → (∀ p ∈ Ω, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ Ω, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
        ContDiffOn ℝ k F (Metric.ball p₀ (ρ / 2)) ∧
        ∀ p ∈ Metric.ball p₀ (ρ / 2), ‖iteratedFDeriv ℝ k F p‖ ≤ C_int * ρ ^ (1 - (k : ℤ)) := by
    have hEx (k : ℕ) (hk : 2 ≤ k) := inverseHeight_interior_higher_regularity hclo hchi k hk
    let C_each (k : ℕ) : ℝ := if hk : 2 ≤ k then (hEx k hk).choose else 1
    let C_int : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ C_each + 1
    have hGe (k : ℕ) (hkK : k ≤ K) : C_each k ≤ C_int := by
      have h1 : C_each k ≤ (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ C_each :=
        Finset.le_sup' C_each (Finset.mem_range.mpr (Nat.lt_succ_of_le hkK))
      dsimp only [C_int]; linarith only [h1]
    have hPos : 0 < C_int := by
      have h0 : (1 : ℝ) ≤ C_int := by simpa only [C_each, show ¬(2 ≤ (0 : ℕ)) by omega, dite_false] using hGe 0 (Nat.zero_le K)
      linarith only [h0]
    refine ⟨C_int, hPos, fun k hk2 hkK {Ω} hΩ {p₀ ρ} hr hClos {F} hF hPDE hFy => ?_⟩
    have hSpec := (hEx k hk2).choose_spec
    obtain ⟨hCD, hBd⟩ := hSpec.2 hΩ hr hClos hF hPDE hFy
    refine ⟨hCD, fun p hp => (hBd p hp).trans (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hr.le _))⟩
    simpa only [C_each, dif_pos hk2] using hGe k hkK
  obtain ⟨C_int, hCintPos, hInt⟩ := hIntAll
  -- Account for `(s_K / 4) ^ (1 - k) ≤ (s_K / 4) ^ (1 - K)` since `s_K / 4 < 1` and `1 - K ≤ 1 - k`:
  have hsK4Pos : 0 < s_K / 4 := by positivity
  have hsK4Le1 : s_K / 4 ≤ 1 := by linarith only [hsKLe]
  let C_strip : ℝ := max (max C_L C_R) (max (M_t + c_hi) (C_int * (s_K / 4) ^ (1 - (K : ℤ))))
  have hCstripPos : 0 < C_strip := lt_of_lt_of_le hCLPos (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C_strip, hCstripPos, ?_⟩
  intro t₁ t₂ y₁ y₂ δ ht hδ hy r F g_L g_R hFCont hFBdry hFCD2 hFPDE hFyB hFtB hgLCD hgRCD hgB S
  have hrPos : 0 < r := lt_min (sub_pos.mpr ht) hδ
  have hrLeT : r ≤ t₂ - t₁ := min_le_left _ _
  have hrLeδ : r ≤ δ := min_le_right _ _
  have hROpen : IsOpen (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) := isOpen_Ioo.prod isOpen_Ioo
  have hLeftAt (y₀ : ℝ) (hy₀ : y₀ ∈ Icc (y₁ + δ) (y₂ - δ)) :
      let S_L : Set (ℝ × ℝ) := Icc t₁ (t₁ + s_K * r) ×ˢ Icc (y₀ - s_K * r) (y₀ + s_K * r)
      ContDiffOn ℝ K F S_L ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ p ∈ S_L, ‖iteratedFDerivWithin ℝ k F S_L p‖ ≤ C_L * r ^ (1 - (k : ℤ))) := by
    have hSubY : Ioo (y₀ - r) (y₀ + r) ⊆ Ioo y₁ y₂ := fun y hy' =>
      ⟨by linarith only [hy'.1, hy₀.1, hrLeδ], by linarith only [hy'.2, hy₀.2, hrLeδ]⟩
    have hSubCl : Ico t₁ (t₁ + r) ×ˢ Ioo (y₀ - r) (y₀ + r) ⊆ Icc t₁ t₂ ×ˢ Ioo y₁ y₂ := fun p hp =>
      ⟨⟨hp.1.1, by linarith only [hp.1.2, hrLeT]⟩, hSubY hp.2⟩
    have hSubOpen : Ioo t₁ (t₁ + r) ×ˢ Ioo (y₀ - r) (y₀ + r) ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂ := fun p hp =>
      ⟨⟨hp.1.1, by linarith only [hp.1.2, hrLeT]⟩, hSubY hp.2⟩
    exact hLeft hrPos (hFCont.mono hSubCl) (fun y hy' => (hFBdry y (hSubY hy')).1)
      (hFCD2.mono hSubOpen) (fun p hp => hFPDE p (hSubOpen hp))
      (fun p hp => hFyB p (hSubOpen hp)) (fun p hp => hFtB p (hSubOpen hp))
      (hgLCD.mono hSubY) (fun j hj1 hj2 y hy' => (hgB j hj1 hj2 y (hSubY hy')).1)
  have hRightAt (y₀ : ℝ) (hy₀ : y₀ ∈ Icc (y₁ + δ) (y₂ - δ)) :
      let S_R : Set (ℝ × ℝ) := Icc (t₂ - s_K * r) t₂ ×ˢ Icc (y₀ - s_K * r) (y₀ + s_K * r)
      ContDiffOn ℝ K F S_R ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ p ∈ S_R, ‖iteratedFDerivWithin ℝ k F S_R p‖ ≤ C_R * r ^ (1 - (k : ℤ))) := by
    have hSubY : Ioo (y₀ - r) (y₀ + r) ⊆ Ioo y₁ y₂ := fun y hy' =>
      ⟨by linarith only [hy'.1, hy₀.1, hrLeδ], by linarith only [hy'.2, hy₀.2, hrLeδ]⟩
    have hSubCl : Ioc (t₂ - r) t₂ ×ˢ Ioo (y₀ - r) (y₀ + r) ⊆ Icc t₁ t₂ ×ˢ Ioo y₁ y₂ := fun p hp =>
      ⟨⟨by linarith only [hp.1.1, hrLeT], hp.1.2⟩, hSubY hp.2⟩
    have hSubOpen : Ioo (t₂ - r) t₂ ×ˢ Ioo (y₀ - r) (y₀ + r) ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂ := fun p hp =>
      ⟨⟨by linarith only [hp.1.1, hrLeT], hp.1.2⟩, hSubY hp.2⟩
    exact hRight hrPos (hFCont.mono hSubCl) (fun y hy' => (hFBdry y (hSubY hy')).2)
      (hFCD2.mono hSubOpen) (fun p hp => hFPDE p (hSubOpen hp))
      (fun p hp => hFyB p (hSubOpen hp)) (fun p hp => hFtB p (hSubOpen hp))
      (hgRCD.mono hSubY) (fun j hj1 hj2 y hy' => (hgB j hj1 hj2 y (hSubY hy')).2)
  -- Step 1: Pointwise `ContDiffOn ℝ K F S` by 3-way split!
  have hFCD_S : ContDiffOn ℝ K F S := fun p hp => by
    by_cases hL : p.1 ≤ t₁ + (s_K / 2) * r
    · obtain ⟨hCD_L, _⟩ := hLeftAt p.2 hp.2
      let S_L : Set (ℝ × ℝ) := Icc t₁ (t₁ + s_K * r) ×ˢ Icc (p.2 - s_K * r) (p.2 + s_K * r)
      have hpL : p ∈ S_L := ⟨⟨hp.1.1, by nlinarith only [hL, hsKPos, hrPos]⟩,
        ⟨by nlinarith only [hsKPos, hrPos], by nlinarith only [hsKPos, hrPos]⟩⟩
      have hMemNhds : S_L ∈ 𝓝[S] p := by
        let V : Set (ℝ × ℝ) := Ioo (t₁ - 1) (t₁ + s_K * r) ×ˢ Ioo (p.2 - s_K * r) (p.2 + s_K * r)
        have hpV : p ∈ V := ⟨⟨by linarith only [hp.1.1], by nlinarith only [hL, hsKPos, hrPos]⟩,
          ⟨by nlinarith only [hsKPos, hrPos], by nlinarith only [hsKPos, hrPos]⟩⟩
        refine Filter.mem_of_superset (inter_mem_nhdsWithin S ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpV)) ?_
        rintro q ⟨hqS, hqV⟩
        exact ⟨⟨hqS.1.1, hqV.1.2.le⟩, ⟨hqV.2.1.le, hqV.2.2.le⟩⟩
      exact (hCD_L p hpL).mono_of_mem_nhdsWithin hMemNhds
    · by_cases hR : t₂ - (s_K / 2) * r ≤ p.1
      · obtain ⟨hCD_R, _⟩ := hRightAt p.2 hp.2
        let S_R : Set (ℝ × ℝ) := Icc (t₂ - s_K * r) t₂ ×ˢ Icc (p.2 - s_K * r) (p.2 + s_K * r)
        have hpR : p ∈ S_R := ⟨⟨by nlinarith only [hR, hsKPos, hrPos], hp.1.2⟩,
          ⟨by nlinarith only [hsKPos, hrPos], by nlinarith only [hsKPos, hrPos]⟩⟩
        have hMemNhds : S_R ∈ 𝓝[S] p := by
          let V : Set (ℝ × ℝ) := Ioo (t₂ - s_K * r) (t₂ + 1) ×ˢ Ioo (p.2 - s_K * r) (p.2 + s_K * r)
          have hpV : p ∈ V := ⟨⟨by nlinarith only [hR, hsKPos, hrPos], by linarith only [hp.1.2]⟩,
            ⟨by nlinarith only [hsKPos, hrPos], by nlinarith only [hsKPos, hrPos]⟩⟩
          refine Filter.mem_of_superset (inter_mem_nhdsWithin S ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpV)) ?_
          rintro q ⟨hqS, hqV⟩
          exact ⟨⟨hqV.1.1.le, hqS.1.2⟩, ⟨hqV.2.1.le, hqV.2.2.le⟩⟩
        exact (hCD_R p hpR).mono_of_mem_nhdsWithin hMemNhds
      · push_neg at hL hR
        have hClosIn : Metric.closedBall p ((s_K / 4) * r) ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂ := fun q hq => by
          rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hq
          exact ⟨⟨by nlinarith only [hq.1.1, hL, hsKPos, hrPos], by nlinarith only [hq.1.2, hR, hsKPos, hrPos]⟩,
            ⟨by nlinarith only [hq.2.1, hp.2.1, hsKLe, hrLeδ, hrPos], by nlinarith only [hq.2.2, hp.2.2, hsKLe, hrLeδ, hrPos]⟩⟩
        obtain ⟨hCD_M, _⟩ := hInt K hK le_rfl hROpen (by positivity) hClosIn hFCD2 hFPDE hFyB
        exact (hCD_M.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))).contDiffWithinAt
  -- Step 2: Uniform derivative norm bound on `S` via open-interior bound + `closedBox_norm_iteratedFDerivWithin_le_of_interior`!
  refine ⟨hFCD_S, fun k hk1 hkK => ?_⟩
  refine closedBox_norm_iteratedFDerivWithin_le_of_interior ht hy hkK hFCD_S fun q hq => ?_
  have hqS : q ∈ S := prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self hq
  by_cases hL : q.1 ≤ t₁ + (s_K / 2) * r
  · obtain ⟨hCD_L, hBd_L⟩ := hLeftAt q.2 hqS.2
    let S_L : Set (ℝ × ℝ) := Icc t₁ (t₁ + s_K * r) ×ˢ Icc (q.2 - s_K * r) (q.2 + s_K * r)
    have hqOL : q ∈ Ioo t₁ (t₁ + s_K * r) ×ˢ Ioo (q.2 - s_K * r) (q.2 + s_K * r) :=
      ⟨⟨hq.1.1, by nlinarith only [hL, hsKPos, hrPos]⟩,
       ⟨by nlinarith only [hsKPos, hrPos], by nlinarith only [hsKPos, hrPos]⟩⟩
    have hqSL : q ∈ S_L := prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self hqOL
    have hEq := iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc_prod_Icc (by nlinarith only [hsKPos, hrPos]) (by nlinarith only [hsKPos, hrPos]))
      ((hCD_L.contDiffAt (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hqOL)
        (prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))).of_le (by exact_mod_cast hkK)) hqSL
    rw [← hEq]
    exact (hBd_L k hk1 hkK q hqSL).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left C_L C_R) (le_max_left _ _)) (zpow_nonneg hrPos.le _))
  · by_cases hR : t₂ - (s_K / 2) * r ≤ q.1
    · obtain ⟨hCD_R, hBd_R⟩ := hRightAt q.2 hqS.2
      let S_R : Set (ℝ × ℝ) := Icc (t₂ - s_K * r) t₂ ×ˢ Icc (q.2 - s_K * r) (q.2 + s_K * r)
      have hqOR : q ∈ Ioo (t₂ - s_K * r) t₂ ×ˢ Ioo (q.2 - s_K * r) (q.2 + s_K * r) :=
        ⟨⟨by nlinarith only [hR, hsKPos, hrPos], hq.1.2⟩,
         ⟨by nlinarith only [hsKPos, hrPos], by nlinarith only [hsKPos, hrPos]⟩⟩
      have hqSR : q ∈ S_R := prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self hqOR
      have hEq := iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc_prod_Icc (by nlinarith only [hsKPos, hrPos]) (by nlinarith only [hsKPos, hrPos]))
        ((hCD_R.contDiffAt (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hqOR)
          (prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))).of_le (by exact_mod_cast hkK)) hqSR
      rw [← hEq]
      exact (hBd_R k hk1 hkK q hqSR).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right C_L C_R) (le_max_left _ _)) (zpow_nonneg hrPos.le _))
    · push_neg at hL hR
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
      · -- `k = 1`: `‖iteratedFDeriv ℝ 1 F q‖ = ‖fderiv ℝ F q‖ ≤ M_t + c_hi = (M_t + c_hi) * r ^ 0`!
        have hqR : q ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂ := ⟨hq.1, ⟨by linarith only [hq.2.1, hδ], by linarith only [hq.2.2, hδ]⟩⟩
        have hNorm1 : ‖iteratedFDeriv ℝ 1 F q‖ ≤ M_t + c_hi := by
          refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
          rw [iteratedFDeriv_one_apply]
          have hDecomp : m 0 = (m 0).1 • ((1 : ℝ), (0 : ℝ)) + (m 0).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          have hEval := congr_arg (fderiv ℝ F q) hDecomp
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hEval
          rw [hEval, Real.norm_eq_abs]
          have hFyAbs : |fderiv ℝ F q (0, 1)| ≤ c_hi := by
            have hEq := inverseHeightPartialY_eq_fderiv ((hFCD2.contDiffAt (hROpen.mem_nhds hqR)).differentiableAt (by norm_num))
            rw [← hEq, abs_of_neg (by linarith only [hclo, (hFyB q hqR).1])]; exact (hFyB q hqR).2
          have hT := abs_add_le ((m 0).1 * fderiv ℝ F q (1, 0)) ((m 0).2 * fderiv ℝ F q (0, 1))
          rw [abs_mul, abs_mul] at hT
          have hv1 : |(m 0).1| ≤ ‖m 0‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le (m 0)
          have hv2 : |(m 0).2| ≤ ‖m 0‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le (m 0)
          have hA := mul_le_mul hv1 (hFtB q hqR) (abs_nonneg _) (norm_nonneg _)
          have hB' := mul_le_mul hv2 hFyAbs (abs_nonneg _) (norm_nonneg _)
          rw [Fin.prod_univ_one]
          linarith only [hT, hA, hB']
        have hPow0 : r ^ (1 - ((1 : ℕ) : ℤ)) = 1 := by simp
        rw [hPow0, mul_one]
        exact hNorm1.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · -- `2 ≤ k ≤ K`: interior higher regularity on `closedBall q ((s_K / 4) * r) ⊆ R`!
        have hClosIn : Metric.closedBall q ((s_K / 4) * r) ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂ := fun z hz => by
          rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hz
          exact ⟨⟨by nlinarith only [hz.1.1, hL, hsKPos, hrPos], by nlinarith only [hz.1.2, hR, hsKPos, hrPos]⟩,
            ⟨by nlinarith only [hz.2.1, hq.2.1, hsKLe, hrLeδ, hrPos], by nlinarith only [hz.2.2, hq.2.2, hsKLe, hrLeδ, hrPos]⟩⟩
        obtain ⟨_, hBd_M⟩ := hInt k hk2 hkK hROpen (by positivity) hClosIn hFCD2 hFPDE hFyB
        have h1 := hBd_M q (Metric.mem_ball_self (by positivity))
        rw [mul_zpow, ← mul_assoc] at h1
        have hPowMon : (s_K / 4) ^ (1 - (k : ℤ)) ≤ (s_K / 4) ^ (1 - (K : ℤ)) :=
          zpow_le_zpow_right_of_le_one₀ hsK4Pos hsK4Le1 (by omega)
        have hCGe : C_int * (s_K / 4) ^ (1 - (k : ℤ)) ≤ C_strip :=
          (mul_le_mul_of_nonneg_left hPowMon hCintPos.le).trans (le_trans (le_max_right _ _) (le_max_right _ _))
        exact h1.trans (mul_le_mul_of_nonneg_right hCGe (zpow_nonneg hrPos.le _))

end

end AggarwalHuang
