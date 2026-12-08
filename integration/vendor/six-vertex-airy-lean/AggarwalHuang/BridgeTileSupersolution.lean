import AggarwalHuang.InverseHeightHigherRegularity
import AggarwalHuang.StieltjesSubordinationPDE
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Local Subordinated Supersolution Matching on Space-Time Tiles

Given a smooth solution `F` of the inverse-height PDE `F_tt + π² F_y⁻⁴ F_yy = 0` on an open
neighborhood `Ω` of `[0, L⁻¹] × [a, b]` with `‖iteratedFDeriv ℝ k F p‖ ≤ B * L^(k - 1)` for
`1 ≤ k ≤ 36`, define the global strict supersolution
  `H(t, y) := F(t, y) + δ * t * (L⁻¹ - t) + (1 / 2) * δ * τ_tile²`
and, around any tile center `(t₀, y₀) ∈ [0, L⁻¹] × [a, b]`, the canonical elliptic quadratic tilt
  `q(Δt, Δy) := (1 / 2) * δ * (Δt² + (c_y⁴ / π²) * Δy²) - (1 / 4) * δ * τ_tile²`
where `c_y := -inverseHeightPartialY F (t₀, y₀) ∈ [B⁻¹, B]` and `σ_tile := (π / c_y²) * τ_tile`.

Setting `W(t, y) := H(t, y) + q(t - t₀, y - y₀)`:
1. **Exact boundary & core barriers (`tile_supersolution_barriers`)**:
   - On the global boundary `∂([0, L⁻¹] × [a, b])`: `W(t, y) ≥ F(t, y) + (1 / 4) * δ * τ_tile²`.
   - On the tile boundary (`|t - t₀| = τ_tile` or `|y - y₀| = σ_tile`):
     `W(t, y) ≥ H(t, y) + (1 / 4) * δ * τ_tile²`.
   - On the tile inner core (`|t - t₀| ≤ τ_tile / 2` and `|y - y₀| ≤ σ_tile / 2`):
     `W(t, y) ≤ H(t, y)`.
2. **Algebraic `t`-derivative jet induction & 1D Taylor comparison (`exists_tile_subordinated_matching`)**:
   Matching the order-`K = 35` Cauchy data of `W` at `(t₀, y₀)` via
   `exists_subordinated_inverseHeight_matching_cauchyJet` yields a compactly supported positive
   density `ρ₀` and subordinated inverse-height PDE solution `S` satisfying
     `|S(τs + Δt, y_star + Δy) - W(t₀ + Δt, y₀ + Δy)| ≤ (1 / 100) * δ * τ_tile²`
   uniformly over the entire tile `|Δt| ≤ τ_tile`, `|Δy| ≤ σ_tile` whenever
   `δ = N^{-(91/100)} * L²`, `τ_tile = N^{-(3/100)} * L⁻¹`, `B⁻¹ ≤ L ≤ N^{1/4000}`, and `N ≥ N₀(B)`.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set Finset
open scoped Topology BigOperators ENNReal

noncomputable section

set_option maxRecDepth 4000
set_option exponentiation.threshold 64

/-! ### Part 1: Elementary 1D Taylor Bound and `iterPartial` Jet Algebra -/

/-- Elementary 1D Taylor remainder bound on `[0, 1]` via repeated FTC induction (zero external Taylor API). -/
lemma real_taylor_bound_unit (n : ℕ) :
    ∀ {f : ℝ → ℝ} {U : Set ℝ}, IsOpen U → Icc (0 : ℝ) 1 ⊆ U → ContDiffOn ℝ n f U →
      ∀ {M : ℝ}, 0 ≤ M → (∀ u ∈ Icc (0 : ℝ) 1, |iteratedDeriv n f u| ≤ M) →
      ∀ x ∈ Icc (0 : ℝ) 1,
        |f x - ∑ k ∈ Finset.range n, (iteratedDeriv k f 0 / (k.factorial : ℝ)) * x ^ k| ≤
          M * x ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero =>
    intro f U _ _ _ M _ hRem x hx
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    simpa only [iteratedDeriv_zero] using hRem x hx
  | succ n ih =>
    intro f U hU hSub hf M hM hRem x hx
    have hDCont : ContDiffOn ℝ n (deriv f) U := by
      have h1 : ContDiffOn ℝ (n : ℕ∞) (deriv f) U :=
        hf.deriv_of_isOpen hU (by exact_mod_cast le_rfl)
      exact h1
    have hIH : ∀ t ∈ Icc (0 : ℝ) 1,
        |deriv f t - ∑ k ∈ Finset.range n, (iteratedDeriv (k + 1) f 0 / (k.factorial : ℝ)) * t ^ k| ≤
          M * t ^ n / (n.factorial : ℝ) := by
      intro t ht
      have h1 := ih hU hSub hDCont hM
        (fun u hu => by rw [← iteratedDeriv_succ']; exact hRem u hu) t ht
      simpa only [iteratedDeriv_succ'] using h1
    let g (t : ℝ) : ℝ :=
      f t - ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f 0 / (k.factorial : ℝ)) * t ^ k
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero,
        zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, zero_add, sub_self]
    have hgDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt g (deriv f t - ∑ k ∈ Finset.range n, (iteratedDeriv (k + 1) f 0 / (k.factorial : ℝ)) * t ^ k) t := by
      have hfD : HasDerivAt f (deriv f t) t :=
        ((hf.contDiffAt (hU.mem_nhds (hSub ht))).differentiableAt (by simp)).hasDerivAt
      have hPolyD : HasDerivAt (fun s : ℝ =>
          ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f 0 / (k.factorial : ℝ)) * s ^ k)
          (∑ k ∈ Finset.range n, (iteratedDeriv (k + 1) f 0 / (k.factorial : ℝ)) * t ^ k) t := by
        have hSum : HasDerivAt (fun s : ℝ =>
            ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f 0 / (k.factorial : ℝ)) * s ^ k)
            (∑ k ∈ Finset.range (n + 1),
              (iteratedDeriv k f 0 / (k.factorial : ℝ)) * ((k : ℝ) * t ^ (k - 1))) t := by
          refine HasDerivAt.fun_sum fun k _ => ?_
          exact (hasDerivAt_pow k t).const_mul _
        convert hSum using 1
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hFac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        have hK1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hFac, hK1]
      exact hfD.sub hPolyD
    have hContG' : ContinuousOn (fun t : ℝ =>
        deriv f t - ∑ k ∈ Finset.range n, (iteratedDeriv (k + 1) f 0 / (k.factorial : ℝ)) * t ^ k) (Icc 0 x) := by
      have hSubX : Icc (0 : ℝ) x ⊆ U := fun t ht => hSub ⟨ht.1, ht.2.trans hx.2⟩
      exact (hDCont.continuousOn.mono hSubX).sub
        (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow k)).continuousOn
    have hFTC : g x = ∫ t in (0 : ℝ)..x,
        (deriv f t - ∑ k ∈ Finset.range n, (iteratedDeriv (k + 1) f 0 / (k.factorial : ℝ)) * t ^ k) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by
          rw [Set.uIcc_of_le hx.1] at ht
          exact hgDeriv t ⟨ht.1, ht.2.trans hx.2⟩)
        (hContG'.intervalIntegrable_of_Icc hx.1)
      rw [hg0, sub_zero] at h1; exact h1.symm
    change |g x| ≤ M * x ^ (n + 1) / ((n + 1).factorial : ℝ)
    rw [hFTC]
    have hIntLe := intervalIntegral.norm_integral_le_of_norm_le hx.1
      (f := fun t : ℝ => deriv f t - ∑ k ∈ Finset.range n, (iteratedDeriv (k + 1) f 0 / (k.factorial : ℝ)) * t ^ k)
      (g := fun t : ℝ => M * t ^ n / (n.factorial : ℝ))
      (ae_of_all _ fun t ht => by
        have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans hx.2⟩
        rw [Real.norm_eq_abs]
        exact hIH t htIcc)
      ((continuous_const.mul (continuous_pow n)).div_const (n.factorial : ℝ) |>.intervalIntegrable (μ := volume) 0 x)
    rw [Real.norm_eq_abs] at hIntLe
    refine hIntLe.trans_eq ?_
    rw [show (fun t : ℝ => M * t ^ n / (n.factorial : ℝ)) = fun t => (M / (n.factorial : ℝ)) * t ^ n by
          funext t; ring,
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hFac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hN1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hFac, hN1]

/-- Schwarz symmetry for `iterPartial` on any two adjacent coordinate directions. -/
lemma iterPartial_swap_head {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g U) (b₁ b₂ : Bool) {p : ℝ × ℝ} (hp : p ∈ U) :
    iterPartial g [b₁, b₂] p = iterPartial g [b₂, b₁] p := by
  have hAt : ContDiffAt ℝ 2 g p := hg.contDiffAt (hU.mem_nhds hp)
  have hSymm := hAt.isSymmSndFDerivAt (by simp)
  have hApply (c₁ c₂ : Bool) :
      iterPartial g [c₁, c₂] p = fderiv ℝ (fderiv ℝ g) p (partialVec c₁) (partialVec c₂) := by
    change fderiv ℝ (fun q => fderiv ℝ g q (partialVec c₂)) p (partialVec c₁) = _
    have hF1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p :=
      ((hAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)).hasFDerivAt
    have hComp := (ContinuousLinearMap.apply ℝ ℝ (partialVec c₂)).hasFDerivAt.comp p hF1
    simpa only [iterPartial_cons, iterPartial_nil, Function.comp_def, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] using
      congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (partialVec c₁)) hComp.fderiv
  rw [hApply b₁ b₂, hApply b₂ b₁]
  exact hSymm (partialVec b₁) (partialVec b₂)

/-- `iterPartial` preserves `ContDiffOn` with order reduced by `β.length`. -/
lemma iterPartial_contDiffOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g : ℝ × ℝ → ℝ} :
    ∀ (β : List Bool) {m : ℕ}, ContDiffOn ℝ (m + β.length) g U → ContDiffOn ℝ m (iterPartial g β) U := by
  intro β
  induction β with
  | nil => intro m hg; simpa using hg
  | cons b β ih =>
    intro m hg
    have hg1 : ContDiffOn ℝ ((m + 1) + β.length) g U :=
      hg.of_le (by norm_cast; simp only [List.length_cons]; omega)
    have hPrev : ContDiffOn ℝ (m + 1) (iterPartial g β) U := ih hg1
    have hFD : ContDiffOn ℝ m (fderiv ℝ (iterPartial g β)) U := by
      have h1 : ContDiffOn ℝ (m : ℕ∞) (fderiv ℝ (iterPartial g β)) U := by
        intro p hp
        exact ((hPrev.contDiffAt (hU.mem_nhds hp)).fderiv_right (by norm_cast)).contDiffWithinAt
      exact h1
    exact hFD.clm_apply contDiffOn_const

/-- Full Schwarz symmetry: permuting `β : List Bool` leaves `iterPartial g β` unchanged on an open
set `U` where `g` is `C^{β.length}`. -/
lemma iterPartial_perm {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g : ℝ × ℝ → ℝ} :
    ∀ {β₁ β₂ : List Bool}, β₁.Perm β₂ → ContDiffOn ℝ β₁.length g U →
      Set.EqOn (iterPartial g β₁) (iterPartial g β₂) U := by
  intro β₁ β₂ hPerm
  induction hPerm with
  | nil => intro _; exact Set.eqOn_refl _ _
  | @cons b l₁ l₂ hP ih =>
    intro hg p hp
    have hg' : ContDiffOn ℝ l₁.length g U := hg.of_le (by norm_cast; simp [List.length_cons])
    have hEq := ih hg'
    have hEv : iterPartial g l₁ =ᶠ[𝓝 p] iterPartial g l₂ := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) hEq
    simp only [iterPartial_cons, hEv.fderiv_eq]
  | swap b₂ b₁ β =>
    intro hg p hp
    have hg2 : ContDiffOn ℝ 2 (iterPartial g β) U := by
      have h1 : ContDiffOn ℝ (2 + β.length) g U :=
        hg.of_le (by norm_cast; simp only [List.length_cons]; omega)
      exact iterPartial_contDiffOn hU β h1
    exact iterPartial_swap_head hU hg2 b₁ b₂ hp
  | trans hP1 hP2 ih1 ih2 =>
    intro hg
    have hLen : _ = _ := hP1.length_eq
    exact (ih1 hg).trans (ih2 (hLen ▸ hg))

/-- Splitting `iterPartial g (α ++ β) = iterPartial (iterPartial g β) α`. -/
lemma iterPartial_append (g : ℝ × ℝ → ℝ) (α β : List Bool) :
    iterPartial g (α ++ β) = iterPartial (iterPartial g β) α := by
  induction α with
  | nil => rfl
  | cons b α ih => funext p; simp only [List.cons_append, iterPartial_cons, ih]

/-- Relation between pure `y`-partials `iterPartial g (replicate b true)` and `iteratedDeriv b`
along `y ↦ g (t₀, y)`. -/
lemma iterPartial_replicate_true {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g : ℝ × ℝ → ℝ} :
    ∀ (b : ℕ), ContDiffOn ℝ b g U → ∀ {t₀ y₀ : ℝ}, (t₀, y₀) ∈ U →
      iterPartial g (List.replicate b true) (t₀, y₀) = iteratedDeriv b (fun y : ℝ => g (t₀, y)) y₀ := by
  intro b
  induction b with
  | zero => intro _ t₀ y₀ _; simp
  | succ b ih =>
    intro hg t₀ y₀ hp
    rw [List.replicate_succ, iterPartial_cons, iteratedDeriv_succ]
    have hEqEv : (fun y : ℝ => iterPartial g (List.replicate b true) (t₀, y)) =ᶠ[𝓝 y₀]
        (fun y : ℝ => iteratedDeriv b (fun y' : ℝ => g (t₀, y')) y) := by
      have hOpenY : IsOpen {y : ℝ | (t₀, y) ∈ U} := hU.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hOpenY.mem_nhds hp] with y hy
      exact ih (hg.of_le (by norm_cast; omega)) hy
    rw [← hEqEv.deriv_eq]
    have hCDb : ContDiffOn ℝ 1 (iterPartial g (List.replicate b true)) U := by
      have h1 : ContDiffOn ℝ (1 + (List.replicate b true).length) g U :=
        hg.of_le (by norm_cast; simp only [List.length_replicate]; omega)
      exact iterPartial_contDiffOn hU (List.replicate b true) h1
    have hF : HasFDerivAt (iterPartial g (List.replicate b true))
        (fderiv ℝ (iterPartial g (List.replicate b true)) (t₀, y₀)) (t₀, y₀) :=
      ((hCDb.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hD := hF.comp_hasDerivAt y₀ ((hasDerivAt_const y₀ t₀).prodMk (hasDerivAt_id' y₀))
    exact hD.deriv.symm

/-- Relation between `iterPartial g (replicate b true ++ [false])` and `iteratedDeriv b` of `g_t(t₀, ·)`. -/
lemma iterPartial_replicate_true_false {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g : ℝ × ℝ → ℝ}
    (b : ℕ) (hg : ContDiffOn ℝ (b + 1) g U) {t₀ y₀ : ℝ} (hp : (t₀, y₀) ∈ U) :
    iterPartial g (List.replicate b true ++ [false]) (t₀, y₀) =
      iteratedDeriv b (fun y : ℝ => deriv (fun t : ℝ => g (t, y)) t₀) y₀ := by
  rw [iterPartial_append]
  have hCD1 : ContDiffOn ℝ b (iterPartial g [false]) U := by
    have h1 : ContDiffOn ℝ (b + ([false] : List Bool).length) g U := by simpa using hg
    exact iterPartial_contDiffOn hU [false] h1
  rw [iterPartial_replicate_true hU b hCD1 hp]
  have hEqEv : (fun y : ℝ => iterPartial g [false] (t₀, y)) =ᶠ[𝓝 y₀]
      (fun y : ℝ => deriv (fun t : ℝ => g (t, y)) t₀) := by
    have hOpenY : IsOpen {y : ℝ | (t₀, y) ∈ U} := hU.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hOpenY.mem_nhds hp] with y hy
    have hF : HasFDerivAt g (fderiv ℝ g (t₀, y)) (t₀, y) :=
      ((hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
    exact (hF.comp_hasDerivAt t₀ ((hasDerivAt_id' t₀).prodMk (hasDerivAt_const t₀ y))).deriv.symm
  exact Filter.EventuallyEq.iteratedDeriv_eq b hEqEv

/-- `iterPartial g [false, false]` agrees with `inverseHeightSecondT g` on an open `C²` set. -/
lemma iterPartial_false_false_eq {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g U) {p : ℝ × ℝ} (hp : p ∈ U) :
    iterPartial g [false, false] p = inverseHeightSecondT g p := by
  rcases p with ⟨τ, y⟩
  dsimp only [inverseHeightSecondT]
  have hEqEv : (fun t : ℝ => iterPartial g [false] (t, y)) =ᶠ[𝓝 τ]
      (fun t : ℝ => deriv (fun s : ℝ => g (s, y)) t) := by
    have hOpenT : IsOpen {t : ℝ | (t, y) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hOpenT.mem_nhds hp] with t ht
    have hF : HasFDerivAt g (fderiv ℝ g (t, y)) (t, y) :=
      ((hg.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    exact (hF.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))).deriv.symm
  rw [← hEqEv.deriv_eq]
  have hCD1 : ContDiffOn ℝ 1 (iterPartial g [false]) U := by
    have h1 : ContDiffOn ℝ (1 + ([false] : List Bool).length) g U := by norm_num at *; exact hg
    exact iterPartial_contDiffOn hU [false] h1
  have hF : HasFDerivAt (iterPartial g [false]) (fderiv ℝ (iterPartial g [false]) (τ, y)) (τ, y) :=
    ((hCD1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  exact (hF.comp_hasDerivAt τ ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ y))).deriv.symm

/-- `iterPartial g [true]` agrees with `inverseHeightPartialY g` on an open `C¹` set. -/
lemma iterPartial_true_eq {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g U) {p : ℝ × ℝ} (hp : p ∈ U) :
    iterPartial g [true] p = inverseHeightPartialY g p := by
  rcases p with ⟨τ, y⟩
  dsimp only [inverseHeightPartialY]
  have hF : HasFDerivAt g (fderiv ℝ g (τ, y)) (τ, y) :=
    ((hg.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  exact (hF.comp_hasDerivAt y ((hasDerivAt_const y τ).prodMk (hasDerivAt_id' y))).deriv.symm

/-- `iterPartial g [true, true]` agrees with `inverseHeightSecondY g` on an open `C²` set. -/
lemma iterPartial_true_true_eq {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g U) {p : ℝ × ℝ} (hp : p ∈ U) :
    iterPartial g [true, true] p = inverseHeightSecondY g p := by
  rcases p with ⟨τ, y⟩
  simpa only [List.replicate_succ, List.replicate_zero, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero,
    inverseHeightSecondY] using iterPartial_replicate_true hU 2 hg hp

/-- Pointwise jet bound at `0` restricted to multi-indices with at most `a` `t`-derivatives and
total length `≤ m`. Closed under `const`, `add`, `sub`, `smul`, `mul`, `inv`! -/
def HasSubJetAtZero (U : Set (ℝ × ℝ)) (m a : ℕ) (M : ℝ) (g : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ m g U ∧
    ∀ β : List Bool, β.length ≤ m → β.count false ≤ a → |iterPartial g β 0| ≤ M

lemma HasSubJetAtZero.mono {U : Set (ℝ × ℝ)} {m₁ m₂ a₁ a₂ : ℕ} {M₁ M₂ : ℝ} {g : ℝ × ℝ → ℝ}
    (h : HasSubJetAtZero U m₂ a₂ M₁ g) (hm : m₁ ≤ m₂) (ha : a₁ ≤ a₂) (hM : M₁ ≤ M₂) :
    HasSubJetAtZero U m₁ a₁ M₂ g :=
  ⟨h.1.of_le (by exact_mod_cast hm), fun β hβ hfa => (h.2 β (hβ.trans hm) (hfa.trans ha)).trans hM⟩

lemma HasSubJetAtZero.congr {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U)
    {m a : ℕ} {M : ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
    (h : HasSubJetAtZero U m a M g₁) (hEq : Set.EqOn g₂ g₁ U) :
    HasSubJetAtZero U m a M g₂ :=
  ⟨h.1.congr hEq, fun β hβ hfa => by rw [iterPartial_congr_of_eqOn hU hEq β h0]; exact h.2 β hβ hfa⟩

lemma HasSubJetAtZero.partial {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m a : ℕ} {M : ℝ} {g : ℝ × ℝ → ℝ}
    (h : HasSubJetAtZero U (m + 1) a M g) (b : Bool) (ha : b = false → 1 ≤ a) :
    HasSubJetAtZero U m (if b = false then a - 1 else a) M (iterPartial g [b]) := by
  refine ⟨?_, fun β hβ hfa => ?_⟩
  · have h1 : ContDiffOn ℝ (m + ([b] : List Bool).length) g U := by simpa using h.1
    exact iterPartial_contDiffOn hU [b] h1
  · rw [← iterPartial_append]
    have hLen : (β ++ [b]).length ≤ m + 1 := by simp; omega
    have hCnt : (β ++ [b]).count false ≤ a := by
      rw [List.count_append, List.count_singleton]
      cases b with
      | false =>
        simp at hfa ⊢
        have := ha rfl; omega
      | true =>
        simp at hfa ⊢
        omega
    exact h.2 (β ++ [b]) hLen hCnt

lemma HasSubJetAtZero.const {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U)
    (m a : ℕ) (c : ℝ) : HasSubJetAtZero U m a |c| (fun _ => c) := by
  refine ⟨contDiffOn_const, fun β _ _ => ?_⟩
  cases β with
  | nil => simp
  | cons b β =>
    have hZero : ∀ (γ : List Bool), 1 ≤ γ.length → Set.EqOn (iterPartial (fun _ => c) γ) (fun _ => 0) U := by
      intro γ
      induction γ with
      | nil => simp
      | cons d γ ih =>
        intro _ p hp
        cases γ with
        | nil => simp [iterPartial_cons]
        | cons d' γ' =>
          have hEv : iterPartial (fun _ => c) (d' :: γ') =ᶠ[𝓝 p] (fun _ => 0) :=
            Filter.eventuallyEq_of_mem (hU.mem_nhds hp) (ih (by simp))
          simp [iterPartial_cons, hEv.fderiv_eq]
    rw [hZero (b :: β) (by simp) h0, abs_zero]
    exact abs_nonneg c

lemma HasSubJetAtZero.add {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U) :
    ∀ (m a : ℕ) {M₁ M₂ : ℝ} {g₁ g₂ : ℝ × ℝ → ℝ},
      HasSubJetAtZero U m a M₁ g₁ → HasSubJetAtZero U m a M₂ g₂ →
      HasSubJetAtZero U m a (M₁ + M₂) (fun p => g₁ p + g₂ p) := by
  intro m
  induction m with
  | zero =>
    intro a M₁ M₂ g₁ g₂ h₁ h₂
    refine ⟨h₁.1.add h₂.1, fun β hβ _ => ?_⟩
    cases β with
    | nil =>
      exact (abs_add_le _ _).trans (add_le_add (h₁.2 [] le_rfl (Nat.zero_le _)) (h₂.2 [] le_rfl (Nat.zero_le _)))
    | cons _ _ => simp at hβ
  | succ m ih =>
    intro a M₁ M₂ g₁ g₂ h₁ h₂
    refine ⟨h₁.1.add h₂.1, fun β hβ hfa => ?_⟩
    cases β with
    | nil =>
      exact (abs_add_le _ _).trans (add_le_add (h₁.2 [] (Nat.zero_le _) (Nat.zero_le _))
        (h₂.2 [] (Nat.zero_le _) (Nat.zero_le _)))
    | cons b β =>
      have hP : (b :: β).Perm (β ++ [b]) := List.perm_append_singleton b β |>.symm
      rw [iterPartial_perm hU hP ((h₁.1.add h₂.1).of_le (by exact_mod_cast hβ)) h0, iterPartial_append]
      have hEq : Set.EqOn (iterPartial (fun p => g₁ p + g₂ p) [b])
          (fun p => iterPartial g₁ [b] p + iterPartial g₂ [b] p) U := fun p hp => by
        have hd1 := ((h₁.1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
        have hd2 := ((h₂.1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
        change fderiv ℝ (g₁ + g₂) p (partialVec b) = _
        rw [(hd1.add hd2).fderiv, ContinuousLinearMap.add_apply]; rfl
      rw [iterPartial_congr_of_eqOn hU hEq β h0]
      have hba : b = false → 1 ≤ a := by rintro rfl; simp at hfa; omega
      have hSub := ih (if b = false then a - 1 else a) (h₁.partial hU b hba) (h₂.partial hU b hba)
      have hfa' : β.count false ≤ if b = false then a - 1 else a := by
        cases b <;> simp at hfa ⊢ <;> omega
      exact hSub.2 β (by simp at hβ; omega) hfa'

lemma HasSubJetAtZero.neg {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U) :
    ∀ (m a : ℕ) {M : ℝ} {g : ℝ × ℝ → ℝ},
      HasSubJetAtZero U m a M g → HasSubJetAtZero U m a M (fun p => -g p) := by
  intro m
  induction m with
  | zero =>
    intro a M g h
    refine ⟨h.1.neg, fun β hβ _ => ?_⟩
    cases β with
    | nil => simpa only [iterPartial_nil, abs_neg] using h.2 [] le_rfl (Nat.zero_le _)
    | cons _ _ => simp at hβ
  | succ m ih =>
    intro a M g h
    refine ⟨h.1.neg, fun β hβ hfa => ?_⟩
    cases β with
    | nil => simpa only [iterPartial_nil, abs_neg] using h.2 [] (Nat.zero_le _) (Nat.zero_le _)
    | cons b β =>
      have hP : (b :: β).Perm (β ++ [b]) := (List.perm_append_singleton b β).symm
      rw [iterPartial_perm hU hP (h.1.neg.of_le (by exact_mod_cast hβ)) h0, iterPartial_append]
      have hEq : Set.EqOn (iterPartial (fun p => -g p) [b]) (fun p => -iterPartial g [b] p) U := fun p hp => by
        have hd := ((h.1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
        change fderiv ℝ (-g) p (partialVec b) = _
        rw [hd.neg.fderiv, ContinuousLinearMap.neg_apply]; rfl
      rw [iterPartial_congr_of_eqOn hU hEq β h0]
      have hba : b = false → 1 ≤ a := by rintro rfl; simp at hfa; omega
      have hSub := ih (if b = false then a - 1 else a) (h.partial hU b hba)
      have hfa' : β.count false ≤ if b = false then a - 1 else a := by
        cases b <;> simp at hfa ⊢ <;> omega
      exact hSub.2 β (by simp at hβ; omega) hfa'

lemma HasSubJetAtZero.sub {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U)
    {m a : ℕ} {M₁ M₂ : ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
    (h₁ : HasSubJetAtZero U m a M₁ g₁) (h₂ : HasSubJetAtZero U m a M₂ g₂) :
    HasSubJetAtZero U m a (M₁ + M₂) (fun p => g₁ p - g₂ p) :=
  (h₁.add hU h0 m a (h₂.neg hU h0 m a)).congr hU h0 fun _ _ => sub_eq_add_neg _ _

lemma HasSubJetAtZero.mul {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U) :
    ∀ (m a : ℕ) {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ → ∀ {g₁ g₂ : ℝ × ℝ → ℝ},
      HasSubJetAtZero U m a M₁ g₁ → HasSubJetAtZero U m a M₂ g₂ →
      HasSubJetAtZero U m a ((2 : ℝ) ^ m * M₁ * M₂) (fun p => g₁ p * g₂ p) := by
  intro m
  induction m with
  | zero =>
    intro a M₁ M₂ hM₁ _ g₁ g₂ h₁ h₂
    refine ⟨h₁.1.mul h₂.1, fun β hβ _ => ?_⟩
    cases β with
    | nil =>
      rw [iterPartial_nil, abs_mul, pow_zero, one_mul]
      exact mul_le_mul (h₁.2 [] le_rfl (Nat.zero_le _)) (h₂.2 [] le_rfl (Nat.zero_le _)) (abs_nonneg _) hM₁
    | cons _ _ => simp at hβ
  | succ m ih =>
    intro a M₁ M₂ hM₁ hM₂ g₁ g₂ h₁ h₂
    refine ⟨h₁.1.mul h₂.1, fun β hβ hfa => ?_⟩
    cases β with
    | nil =>
      rw [iterPartial_nil, abs_mul]
      have h12 := mul_le_mul (h₁.2 [] (Nat.zero_le _) (Nat.zero_le _))
        (h₂.2 [] (Nat.zero_le _) (Nat.zero_le _)) (abs_nonneg _) hM₁
      rw [iterPartial_nil, iterPartial_nil] at h12
      have hPow : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have hNN : 0 ≤ M₁ * M₂ := mul_nonneg hM₁ hM₂
      nlinarith
    | cons b β =>
      have hP : (b :: β).Perm (β ++ [b]) := (List.perm_append_singleton b β).symm
      rw [iterPartial_perm hU hP ((h₁.1.mul h₂.1).of_le (by exact_mod_cast hβ)) h0, iterPartial_append]
      have hEq : Set.EqOn (iterPartial (fun p => g₁ p * g₂ p) [b])
          (fun p => iterPartial g₁ [b] p * g₂ p + g₁ p * iterPartial g₂ [b] p) U := fun p hp => by
        have hd1 := ((h₁.1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
        have hd2 := ((h₂.1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
        change fderiv ℝ (g₁ * g₂) p (partialVec b) = _
        rw [(hd1.mul hd2).fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        dsimp only [iterPartial_cons, iterPartial_nil]; ring
      rw [iterPartial_congr_of_eqOn hU hEq β h0]
      let a' := if b = false then a - 1 else a
      have ha'Le : a' ≤ a := by dsimp only [a']; split_ifs <;> omega
      have hba : b = false → 1 ≤ a := by rintro rfl; simp at hfa; omega
      have hA := ih a' hM₁ hM₂ (h₁.partial hU b hba) (h₂.mono (Nat.le_succ m) ha'Le le_rfl)
      have hB := ih a' hM₁ hM₂ (h₁.mono (Nat.le_succ m) ha'Le le_rfl) (h₂.partial hU b hba)
      have hSum := hA.add hU h0 m a' hB
      have hfa' : β.count false ≤ a' := by dsimp only [a']; cases b <;> simp at hfa ⊢ <;> omega
      have hRes := hSum.2 β (by simp at hβ; omega) hfa'
      have hEqC : (2 : ℝ) ^ m * M₁ * M₂ + (2 : ℝ) ^ m * M₁ * M₂ = (2 : ℝ) ^ (m + 1) * M₁ * M₂ := by
        rw [pow_succ]; ring
      rwa [hEqC] at hRes

/-- Recursive bound constant for `HasSubJetAtZero.inv`. -/
def subInvConst (δ M : ℝ) : ℕ → ℝ
  | 0 => δ⁻¹
  | m + 1 =>
    let K := subInvConst δ M m
    max δ⁻¹ ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * K * K) * M)

lemma subInvConst_nonneg {δ M : ℝ} (hδ : 0 < δ) (_hM : 0 ≤ M) (m : ℕ) : 0 ≤ subInvConst δ M m := by
  cases m with
  | zero => exact inv_nonneg.mpr hδ.le
  | succ m => exact le_trans (inv_nonneg.mpr hδ.le) (le_max_left _ _)

lemma HasSubJetAtZero.inv {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U) :
    ∀ (m a : ℕ) {δ M : ℝ}, 0 < δ → 0 ≤ M → ∀ {g : ℝ × ℝ → ℝ},
      HasSubJetAtZero U m a M g → (∀ p ∈ U, δ ≤ |g p|) →
      HasSubJetAtZero U m a (subInvConst δ M m) (fun p => (g p)⁻¹) := by
  intro m
  induction m with
  | zero =>
    intro a δ M hδ _ g hg hLo
    refine ⟨hg.1.inv fun p hp => abs_pos.mp (hδ.trans_le (hLo p hp)), fun β hβ _ => ?_⟩
    cases β with
    | nil =>
      rw [iterPartial_nil, abs_inv]; exact inv_anti₀ hδ (hLo 0 h0)
    | cons _ _ => simp at hβ
  | succ m ih =>
    intro a δ M hδ hM g hg hLo
    have hNe : ∀ p ∈ U, g p ≠ 0 := fun p hp => abs_pos.mp (hδ.trans_le (hLo p hp))
    refine ⟨hg.1.inv hNe, fun β hβ hfa => ?_⟩
    cases β with
    | nil =>
      rw [iterPartial_nil, abs_inv]
      exact (inv_anti₀ hδ (hLo 0 h0)).trans (le_max_left _ _)
    | cons b β =>
      have hP : (b :: β).Perm (β ++ [b]) := (List.perm_append_singleton b β).symm
      change |iterPartial g⁻¹ (b :: β) 0| ≤ _
      rw [iterPartial_perm hU hP ((hg.1.inv hNe).of_le (by exact_mod_cast hβ)) h0, iterPartial_append]
      have hEq : Set.EqOn (iterPartial g⁻¹ [b])
          (fun p => -(((g p)⁻¹ * (g p)⁻¹) * iterPartial g [b] p)) U := fun p hp => by
        have hd := ((hg.1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
        have hInvD : HasFDerivAt (fun q => (g q)⁻¹) ((-(g p ^ 2)⁻¹) • fderiv ℝ g p) p := by
          have h1 := (hasDerivAt_inv (hNe p hp)).hasFDerivAt.comp p hd
          convert h1 using 1
          · rfl
          apply ContinuousLinearMap.ext; intro v
          simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, mul_comm]
        change fderiv ℝ (fun q => (g q)⁻¹) p (partialVec b) = _
        rw [hInvD.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
        dsimp only [iterPartial_cons, iterPartial_nil]
        field_simp [hNe p hp]
      rw [iterPartial_congr_of_eqOn hU hEq β h0]
      let a' := if b = false then a - 1 else a
      have ha'Le : a' ≤ a := by dsimp only [a']; split_ifs <;> omega
      have hba : b = false → 1 ≤ a := by rintro rfl; simp at hfa; omega
      have hInvM := ih a' hδ hM (hg.mono (Nat.le_succ m) ha'Le le_rfl) hLo
      have hKnn : 0 ≤ subInvConst δ M m := subInvConst_nonneg hδ hM m
      have hSq := hInvM.mul hU h0 m a' hKnn hKnn hInvM
      have hProd := (hSq.mul hU h0 m a' (by positivity) hM (hg.partial hU b hba)).neg hU h0 m a'
      have hfa' : β.count false ≤ a' := by dsimp only [a']; cases b <;> simp at hfa ⊢ <;> omega
      exact (hProd.2 β (by simp at hβ; omega) hfa').trans (le_max_right _ _)

/-- 1D ray iterated derivative bound from `iterPartial` bounds along the ray `u ↦ (u * Δt, u * Δy)`. -/
lemma abs_iteratedDeriv_ray_le (k : ℕ) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {Δt Δy : ℝ} :
    ∀ {g : ℝ × ℝ → ℝ} {M : ℝ} {u : ℝ}, 0 ≤ M → (u * Δt, u * Δy) ∈ U → ContDiffOn ℝ k g U →
      (∀ β : List Bool, β.length = k → |iterPartial g β (u * Δt, u * Δy)| ≤ M) →
      |iteratedDeriv k (fun s : ℝ => g (s * Δt, s * Δy)) u| ≤ (2 * max |Δt| |Δy|) ^ k * M := by
  induction k with
  | zero =>
    intro g M u _ _ _ hBd
    simpa only [iteratedDeriv_zero, iterPartial_nil, pow_zero, one_mul] using hBd [] rfl
  | succ k ih =>
    intro g M u hM huIn hg hBd
    rw [iteratedDeriv_succ']
    have hOpenS : IsOpen {s : ℝ | (s * Δt, s * Δy) ∈ U} :=
      hU.preimage ((continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const))
    have hEv : deriv (fun s : ℝ => g (s * Δt, s * Δy)) =ᶠ[𝓝 u]
        (fun s : ℝ => Δt * iterPartial g [false] (s * Δt, s * Δy) +
                      Δy * iterPartial g [true] (s * Δt, s * Δy)) := by
      filter_upwards [hOpenS.mem_nhds huIn] with s hs
      have hF : HasFDerivAt g (fderiv ℝ g (s * Δt, s * Δy)) (s * Δt, s * Δy) :=
        ((hg.contDiffAt (hU.mem_nhds hs)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      have hLine : HasDerivAt (fun r : ℝ => (r * Δt, r * Δy)) (Δt, Δy) s := by
        simpa only [one_mul] using ((hasDerivAt_id' s).mul_const Δt).prodMk ((hasDerivAt_id' s).mul_const Δy)
      have hD := (hF.comp_hasDerivAt s hLine).deriv
      have hSplit : (Δt, Δy) = Δt • partialVec false + Δy • partialVec true := by ext <;> simp
      change deriv (g ∘ fun r : ℝ => (r * Δt, r * Δy)) s = _
      rw [hD, hSplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
    rw [Filter.EventuallyEq.iteratedDeriv_eq k hEv]
    -- Linearity of `iteratedDeriv k` on `C^k` functions near `u`:
    have hCDc (b : Bool) : ContDiffOn ℝ k (iterPartial g [b]) U := by
      have h1 : ContDiffOn ℝ (k + ([b] : List Bool).length) g U := by simpa using hg
      exact iterPartial_contDiffOn hU [b] h1
    have hLineCD (b : Bool) : ContDiffAt ℝ k (fun s : ℝ => iterPartial g [b] (s * Δt, s * Δy)) u :=
      ((hCDc b).contDiffAt (hU.mem_nhds huIn)).comp u
        ((contDiffAt_id.mul contDiffAt_const).prodMk (contDiffAt_id.mul contDiffAt_const))
    have hAddLin : ∀ (n : ℕ) (f₁ f₂ : ℝ → ℝ) (x : ℝ),
        ContDiffAt ℝ n f₁ x → ContDiffAt ℝ n f₂ x →
        iteratedDeriv n (fun s => f₁ s + f₂ s) x = iteratedDeriv n f₁ x + iteratedDeriv n f₂ x :=
      fun _ _ _ _ hf₁ hf₂ => iteratedDeriv_add hf₁ hf₂
    have hScaleLin : ∀ (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ),
        iteratedDeriv n (fun s => c * f s) x = c * iteratedDeriv n f x := by
      intro n c
      induction n with
      | zero => intro f x; simp
      | succ n ihn =>
        intro f x
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have hEq : deriv (fun s => c * f s) = fun s => c * deriv f s := by
          ext s; exact deriv_const_mul_field c
        rw [hEq, ihn]
    rw [hAddLin k (fun s => Δt * iterPartial g [false] (s * Δt, s * Δy))
        (fun s => Δy * iterPartial g [true] (s * Δt, s * Δy)) u
        (contDiffAt_const.mul (hLineCD false)) (contDiffAt_const.mul (hLineCD true)),
      hScaleLin k Δt _ u, hScaleLin k Δy _ u]
    have hF1 := ih hM huIn (hCDc false) fun β hβ => by
      rw [← iterPartial_append]; exact hBd (β ++ [false]) (by simp [hβ])
    have hF2 := ih hM huIn (hCDc true) fun β hβ => by
      rw [← iterPartial_append]; exact hBd (β ++ [true]) (by simp [hβ])
    calc |Δt * iteratedDeriv k (fun s => iterPartial g [false] (s * Δt, s * Δy)) u +
          Δy * iteratedDeriv k (fun s => iterPartial g [true] (s * Δt, s * Δy)) u|
        ≤ |Δt| * |iteratedDeriv k (fun s => iterPartial g [false] (s * Δt, s * Δy)) u| +
          |Δy| * |iteratedDeriv k (fun s => iterPartial g [true] (s * Δt, s * Δy)) u| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (max |Δt| |Δy|) * ((2 * max |Δt| |Δy|) ^ k * M) +
          (max |Δt| |Δy|) * ((2 * max |Δt| |Δy|) ^ k * M) :=
          add_le_add (mul_le_mul (le_max_left _ _) hF1 (abs_nonneg _) (le_trans (abs_nonneg Δt) (le_max_left _ _)))
            (mul_le_mul (le_max_right _ _) hF2 (abs_nonneg _) (le_trans (abs_nonneg Δt) (le_max_left _ _)))
      _ = (2 * max |Δt| |Δy|) ^ (k + 1) * M := by rw [pow_succ]; ring

/-- Bounds `|iterPartial g β p| ≤ ‖iteratedFDeriv ℝ β.length g p‖` for any `g ∈ C^{β.length}` on open `U`. -/
lemma abs_iterPartial_le_norm_iteratedFDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    ∀ (β : List Bool) {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ β.length g U →
      ∀ p ∈ U, |iterPartial g β p| ≤ ‖iteratedFDeriv ℝ β.length g p‖ := by
  intro β
  induction β with
  | nil =>
    intro g _ p _
    rw [iterPartial_nil, List.length_nil, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  | cons b β ih =>
    intro g hg p hp
    have hP : (b :: β).Perm (β ++ [b]) := (List.perm_append_singleton b β).symm
    rw [iterPartial_perm hU hP hg hp, iterPartial_append]
    have hCD1 : ContDiffOn ℝ β.length (iterPartial g [b]) U := by
      have h1 : ContDiffOn ℝ (β.length + ([b] : List Bool).length) g U := by
        simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_add] using hg
      exact iterPartial_contDiffOn hU [b] h1
    have hStep := ih hCD1 p hp
    -- Compare `‖iteratedFDeriv ℝ β.length (fun q => fderiv ℝ g q (partialVec b)) p‖` to `‖iteratedFDeriv ℝ (β.length + 1) g p‖`!
    have hFderivCD : ContDiffAt ℝ β.length (fderiv ℝ g) p :=
      (hg.contDiffAt (hU.mem_nhds hp)).fderiv_right (by norm_cast)
    have hComp := (ContinuousLinearMap.apply ℝ ℝ (partialVec b)).iteratedFDeriv_comp_left hFderivCD (i := β.length) le_rfl
    have hNormVec : ‖partialVec b‖ = 1 := by
      cases b <;> simp [partialVec, Prod.norm_def]
    refine hStep.trans ?_
    have hEqFun : iterPartial g [b] = (ContinuousLinearMap.apply ℝ ℝ (partialVec b)) ∘ fderiv ℝ g := rfl
    rw [hEqFun, hComp]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
    let ms : Fin (β.length + 1) → ℝ × ℝ := Fin.snoc (α := fun _ => ℝ × ℝ) m (partialVec b)
    have hApp : ((ContinuousLinearMap.apply ℝ ℝ (partialVec b)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ β.length (fderiv ℝ g) p)) m =
        iteratedFDeriv ℝ (β.length + 1) g p ms := by
      change ((iteratedFDeriv ℝ β.length (fderiv ℝ g) p) m) (partialVec b) = _
      rw [iteratedFDeriv_succ_apply_right]
      simp [ms]
    rw [hApp]
    calc ‖iteratedFDeriv ℝ (β.length + 1) g p ms‖
        ≤ ‖iteratedFDeriv ℝ (β.length + 1) g p‖ * ∏ i : Fin (β.length + 1), ‖ms i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (β.length + 1) g p‖ * ∏ i : Fin β.length, ‖m i‖ := by
          rw [Fin.prod_univ_castSucc]
          have hLast : ‖ms (Fin.last β.length)‖ = 1 := by
            dsimp only [ms]; rw [Fin.snoc_last]; exact hNormVec
          rw [hLast, mul_one]
          congr 1; refine Finset.prod_congr rfl fun i _ => by dsimp only [ms]; rw [Fin.snoc_castSucc]

/-! ### Part 2: Global Supersolution `H` and Tile Perturbation `q` Barriers -/

/-- Global strict supersolution shift `H(t, y) = F(t, y) + δ t (L⁻¹ - t) + (1 / 2) δ τ²`. -/
def tileGlobalSuper (F : ℝ × ℝ → ℝ) (L δ τ_tile : ℝ) (p : ℝ × ℝ) : ℝ :=
  F p + δ * p.1 * (L⁻¹ - p.1) + (1 / 2 : ℝ) * δ * τ_tile ^ 2

/-- Pure quadratic elliptic tile tilt centered at `(t₀, y₀)`:
`q(Δt, Δy) = (1 / 2) δ (Δt² + (c_y⁴ / π²) Δy²) - (1 / 4) δ τ²`. -/
def tileQuadTilt (c_y δ τ_tile : ℝ) (Δt Δy : ℝ) : ℝ :=
  (1 / 2 : ℝ) * δ * (Δt ^ 2 + (c_y ^ 4 / Real.pi ^ 2) * Δy ^ 2) - (1 / 4 : ℝ) * δ * τ_tile ^ 2

/-- Local tile supersolution `W(t, y) = H(t, y) + q(t - t₀, y - y₀)`. -/
def tileLocalSuper (F : ℝ × ℝ → ℝ) (L δ τ_tile c_y t₀ y₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  tileGlobalSuper F L δ τ_tile p + tileQuadTilt c_y δ τ_tile (p.1 - t₀) (p.2 - y₀)

/-- **Exact Barrier Inequalities for `tileLocalSuper` (NO 9-region casework needed!):**
1. Everywhere on `[0, L⁻¹] × ℝ`: `F p ≤ H p ≤ F p + (1 / 4) δ L⁻² + (1 / 2) δ τ²`.
2. Everywhere on `[0, L⁻¹] × ℝ`: `F p + (1 / 4) δ τ² ≤ W p`.
3. On the tile boundary (`|t - t₀| = τ_tile` or `|y - y₀| = (π / c_y²) τ_tile`):
   `H p + (1 / 4) δ τ² ≤ W p`.
4. On the tile inner core (`|t - t₀| ≤ τ_tile / 2` and `|y - y₀| ≤ (π / c_y²) τ_tile / 2`):
   `W p ≤ H p`. -/
theorem tile_supersolution_barriers {F : ℝ × ℝ → ℝ} {L δ τ_tile c_y t₀ y₀ : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 < c_y) :
    let σ_tile := (Real.pi / c_y ^ 2) * τ_tile
    (∀ p : ℝ × ℝ, p.1 ∈ Icc 0 L⁻¹ →
      F p ≤ tileGlobalSuper F L δ τ_tile p ∧
      tileGlobalSuper F L δ τ_tile p ≤ F p + (1 / 4 : ℝ) * δ * L⁻¹ ^ 2 + (1 / 2 : ℝ) * δ * τ_tile ^ 2) ∧
    (∀ p : ℝ × ℝ, p.1 ∈ Icc 0 L⁻¹ →
      F p + (1 / 4 : ℝ) * δ * τ_tile ^ 2 ≤ tileLocalSuper F L δ τ_tile c_y t₀ y₀ p) ∧
    (∀ p : ℝ × ℝ, (|p.1 - t₀| = τ_tile ∨ |p.2 - y₀| = σ_tile) →
      tileGlobalSuper F L δ τ_tile p + (1 / 4 : ℝ) * δ * τ_tile ^ 2 ≤ tileLocalSuper F L δ τ_tile c_y t₀ y₀ p) ∧
    (∀ p : ℝ × ℝ, |p.1 - t₀| ≤ τ_tile / 2 → |p.2 - y₀| ≤ σ_tile / 2 →
      tileLocalSuper F L δ τ_tile c_y t₀ y₀ p ≤ tileGlobalSuper F L δ τ_tile p) := by
  intro σ_tile
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hBdry => ?_, fun p ht hy => ?_⟩
  · dsimp only [tileGlobalSuper]
    have hProdNN : 0 ≤ p.1 * (L⁻¹ - p.1) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    have hAMGM : p.1 * (L⁻¹ - p.1) ≤ (1 / 4 : ℝ) * L⁻¹ ^ 2 := by
      have hSq : 0 ≤ (p.1 - L⁻¹ / 2) ^ 2 := sq_nonneg _
      linarith
    constructor
    · nlinarith [mul_nonneg hδ hProdNN, mul_nonneg hδ (sq_nonneg τ_tile)]
    · nlinarith [mul_le_mul_of_nonneg_left hAMGM hδ]
  · dsimp only [tileLocalSuper, tileGlobalSuper, tileQuadTilt]
    have hProdNN : 0 ≤ p.1 * (L⁻¹ - p.1) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    have hQuadNN : 0 ≤ (p.1 - t₀) ^ 2 + (c_y ^ 4 / Real.pi ^ 2) * (p.2 - y₀) ^ 2 := by positivity
    nlinarith [mul_nonneg hδ hProdNN, mul_nonneg hδ hQuadNN]
  · dsimp only [tileLocalSuper, tileQuadTilt]
    have hGe : τ_tile ^ 2 ≤ (p.1 - t₀) ^ 2 + (c_y ^ 4 / Real.pi ^ 2) * (p.2 - y₀) ^ 2 := by
      rcases hBdry with ht | hy
      · have h1 : (p.1 - t₀) ^ 2 = τ_tile ^ 2 := by rw [← sq_abs, ht]
        have h2 : 0 ≤ (c_y ^ 4 / Real.pi ^ 2) * (p.2 - y₀) ^ 2 := by positivity
        linarith
      · have h1 : (p.2 - y₀) ^ 2 = σ_tile ^ 2 := by rw [← sq_abs, hy]
        have h2 : (c_y ^ 4 / Real.pi ^ 2) * σ_tile ^ 2 = τ_tile ^ 2 := by
          dsimp only [σ_tile]; field_simp [hc.ne', Real.pi_ne_zero]
        rw [h1, h2]; nlinarith [sq_nonneg (p.1 - t₀)]
    nlinarith [mul_le_mul_of_nonneg_left hGe hδ]
  · dsimp only [tileLocalSuper, tileQuadTilt]
    have hτNN : 0 ≤ τ_tile := by linarith [abs_nonneg (p.1 - t₀)]
    have hT : (p.1 - t₀) ^ 2 ≤ (τ_tile / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hY : (c_y ^ 4 / Real.pi ^ 2) * (p.2 - y₀) ^ 2 ≤ (τ_tile / 2) ^ 2 := by
      have h1 : (p.2 - y₀) ^ 2 ≤ (σ_tile / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      have h2 : (c_y ^ 4 / Real.pi ^ 2) * (σ_tile / 2) ^ 2 = (τ_tile / 2) ^ 2 := by
        dsimp only [σ_tile]; field_simp [hc.ne', Real.pi_ne_zero]
      calc _ ≤ (c_y ^ 4 / Real.pi ^ 2) * (σ_tile / 2) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (τ_tile / 2) ^ 2 := h2
    have hSum : (p.1 - t₀) ^ 2 + (c_y ^ 4 / Real.pi ^ 2) * (p.2 - y₀) ^ 2 ≤ τ_tile ^ 2 / 2 := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hSum hδ]

/-! ### Part 3: Unit-Scale Algebraic `t`-Derivative Induction and Main Tile Matching Theorem -/

set_option maxHeartbeats 1600000 in
/-- **Unit-Scale Algebraic PDE Induction:**
If `STld` solves `STld_tt + π² STld_y⁻⁴ STld_yy = 0` on an open ball `U` around `0`, `FTld` solves
`FTld_tt + π² FTld_y⁻⁴ FTld_yy = 0` on `U` with `‖iterPartial FTld β 0‖ ≤ M_F` (`|β| ≤ K`),
`WTld(t, y) = FTld(t, y) + δTld * Q(t, y)` where `Q(t, y) = c_a + c_b * t - (1 / 2) * t² + (1 / 2) * (c_y⁴ / π²) * y²`
(`c_y = -FTld_y(0)`), and `STld` matches the `K`-Cauchy jet of `WTld` at `0`, then:
1. `iterPartial (STld - WTld) β 0 = 0` for all `β.length ≤ 2`, and
2. `|iterPartial (STld - WTld) β 0| ≤ C_jet * δTld` for all `β.length < K`,
where `C_jet` depends ONLY on `(K, B)` (completely independent of `δTld ≤ 1 / (8 * B⁵)` and `L`)! -/
lemma unit_scale_tile_jet_error (K : ℕ) (hK : 3 ≤ K) {B : ℝ} (hB : 2 ≤ B) :
    ∃ C_jet : ℝ, 0 < C_jet ∧
      ∀ {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U)
        {FTld STld : ℝ × ℝ → ℝ} {δTld c_a c_b : ℝ},
        0 ≤ δTld → δTld ≤ 1 / (32 * B ^ 5) → |c_b| ≤ 2 →
        ContDiffOn ℝ K FTld U → ContDiffOn ℝ K STld U →
        (∀ p ∈ U, SatisfiesInverseHeightEquation FTld p) →
        (∀ p ∈ U, SatisfiesInverseHeightEquation STld p) →
        (∀ p ∈ U, (2 * B)⁻¹ ≤ -inverseHeightPartialY FTld p ∧ -inverseHeightPartialY FTld p ≤ 2 * B) →
        (∀ p ∈ U, (4 * B)⁻¹ ≤ -inverseHeightPartialY STld p ∧ -inverseHeightPartialY STld p ≤ 4 * B) →
        (∀ p ∈ U, |p.2| ≤ 1) →
        (∀ β : List Bool, 1 ≤ β.length → β.length ≤ K → |iterPartial FTld β 0| ≤ B) →
        (let c_y := -inverseHeightPartialY FTld 0
         let WTld := fun p : ℝ × ℝ => FTld p + δTld * (c_a + c_b * p.1 - (1 / 2 : ℝ) * p.1 ^ 2 +
           (1 / 2 : ℝ) * (c_y ^ 4 / Real.pi ^ 2) * p.2 ^ 2)
         (∀ j : Fin K, iteratedDeriv j.val (fun y : ℝ => STld (0, y)) 0 =
           iteratedDeriv j.val (fun y : ℝ => WTld (0, y)) 0) →
         (∀ j : Fin K, iteratedDeriv j.val (fun y : ℝ => deriv (fun t : ℝ => STld (t, y)) 0) 0 =
           iteratedDeriv j.val (fun y : ℝ => deriv (fun t : ℝ => WTld (t, y)) 0) 0) →
         (∀ β : List Bool, β.length ≤ 2 → iterPartial (fun p => STld p - WTld p) β 0 = 0) ∧
         (∀ β : List Bool, β.length < K → |iterPartial (fun p => STld p - WTld p) β 0| ≤ C_jet * δTld)) := by
  have hBPos : 0 < B := by linarith
  -- Construct an explicit recursive bound `M_a(a)` for `STld_y, STld_yy` and `D_a(a)` for `DTld := STld - WTld`
  -- depending ONLY on `(K, B, a)`!
  -- First, bound `FTld_y`, `FTld_yy`, `WTld_y`, `WTld_yy` uniformly at `0` for all `|β| ≤ K - 1` by `M_W := B + 4 * B^4`!
  let M_W : ℝ := B + 4 * B ^ 4
  have hMWPos : 0 < M_W := by dsimp only [M_W]; positivity
  -- Recursive constant `M_S(a)` bounding `|iterPartial STld β 0|` for `1 ≤ |β| ≤ K - 1`, `count false β ≤ a`:
  let invS (M : ℝ) : ℝ := subInvConst (4 * B)⁻¹ M K
  let M_S : ℕ → ℝ := Nat.rec M_W fun _ prev =>
    max prev (Real.pi ^ 2 * (2 : ℝ) ^ K *
      ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * invS prev * invS prev) * ((2 : ℝ) ^ K * invS prev * invS prev)) * prev)
  have hMSPos : ∀ a, 0 < M_S a := by
    intro a; induction a with
    | zero => exact hMWPos
    | succ a ih => exact lt_of_lt_of_le ih (le_max_left _ _)
  have hMSMono : ∀ a, M_S a ≤ M_S (a + 1) := fun a => le_max_left _ _
  -- Bound for the PDE residual `RTld = δTld * RTld₁`:
  let M_invF : ℝ := subInvConst (4 * B)⁻¹ M_W K
  let M_inv4 : ℝ := (2 : ℝ) ^ K * ((2 : ℝ) ^ K * M_invF * M_invF) * ((2 : ℝ) ^ K * M_invF * M_invF)
  let M_R1 : ℝ := (Real.pi ^ 2 * ((2 * B) ^ 4 / Real.pi ^ 2) * M_inv4 + 1) +
    Real.pi ^ 2 * (2 : ℝ) ^ K * M_W *
      ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * ((2 * B) ^ 4 / Real.pi ^ 2) * (M_W + M_W)) *
        ((2 : ℝ) ^ K * M_W * M_W + (2 : ℝ) ^ K * M_W * M_W)) * M_inv4) * M_inv4)
  -- Recursive constant `M_D(a)` bounding `|iterPartial DTld β 0| / δTld` for `|β| < K`, `count false β ≤ a`:
  let M_S_all : ℝ := M_S K
  let M_invS : ℝ := subInvConst (4 * B)⁻¹ M_S_all K
  let M_invS4 : ℝ := (2 : ℝ) ^ K * ((2 : ℝ) ^ K * M_invS * M_invS) * ((2 : ℝ) ^ K * M_invS * M_invS)
  let M_coeff1 : ℝ := Real.pi ^ 2 * M_invS4
  let M_coeff2 : ℝ := Real.pi ^ 2 * ((2 : ℝ) ^ K * M_W *
    ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * (M_S_all + M_W) *
      ((2 : ℝ) ^ K * M_S_all * M_S_all + (2 : ℝ) ^ K * M_W * M_W)) * M_invS4) * M_inv4))
  let M_D : ℕ → ℝ := Nat.rec 1 fun _ prev =>
    max prev ((2 : ℝ) ^ K * M_coeff1 * prev + (2 : ℝ) ^ K * M_coeff2 * prev + M_R1)
  have hMDPos : ∀ a, 0 < M_D a := by
    intro a; induction a with
    | zero => dsimp only [M_D]; norm_num
    | succ a ih => exact lt_of_lt_of_le ih (le_max_left _ _)
  refine ⟨M_D K, hMDPos K, ?_⟩
  intro U hU h0 FTld STld δTld c_a c_b hδNN hδHi hcb hFCD hSCD hFPDE hSPDE hFLo hSLo hYBd hFJet c_y WTld hMatch0 hMatch1
  have hcyLo : (2 * B)⁻¹ ≤ c_y := (hFLo 0 h0).1
  have hcyHi : c_y ≤ 2 * B := (hFLo 0 h0).2
  have hcyPos : 0 < c_y := lt_of_lt_of_le (by positivity) hcyLo
  let c₀ : ℝ := c_y ^ 4 / Real.pi ^ 2
  have hc₀NN : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have hc₀Hi : c₀ ≤ (2 * B) ^ 4 / Real.pi ^ 2 := by
    dsimp only [c₀]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hcyPos.le hcyHi 4) (sq_nonneg _)
  have hc₀HiB : c₀ ≤ 2 * B ^ 4 := by
    refine hc₀Hi.trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hPi9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    nlinarith [pow_nonneg hBPos.le 4]
  have hδc0 : δTld * c₀ ≤ (4 * B)⁻¹ := by
    calc δTld * c₀ ≤ (1 / (32 * B ^ 5)) * (2 * B ^ 4) := mul_le_mul hδHi hc₀HiB hc₀NN (by positivity)
      _ = 1 / (16 * B) := by field_simp [hBPos.ne']; ring
      _ ≤ (4 * B)⁻¹ := by
          rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]; linarith
  -- Smoothness and partial derivatives of `Q(p) = c_a + c_b * p.1 - (1/2) p.1^2 + (1/2) c₀ p.2^2` and `WTld`:
  let Q (p : ℝ × ℝ) : ℝ := c_a + c_b * p.1 - (1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * c₀ * p.2 ^ 2
  have hQCD : ContDiffOn ℝ K Q U := by
    have hC : ContDiff ℝ K Q :=
      (((contDiff_const.add (contDiff_const.mul contDiff_fst)).sub
        (contDiff_const.mul (contDiff_fst.pow 2))).add
        (contDiff_const.mul (contDiff_snd.pow 2)))
    exact hC.contDiffOn
  have hWCD : ContDiffOn ℝ K WTld U := hFCD.add (contDiffOn_const.mul hQCD)
  have hWyEq : Set.EqOn (iterPartial WTld [true]) (fun p => iterPartial FTld [true] p + δTld * c₀ * p.2) U := fun p hp => by
    have hF1 := ((hFCD.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
    have hQ1 : HasFDerivAt Q (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (c_b - p.1) +
        ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (c₀ * p.2)) p := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => c_a + c_b * q.1 - (1 / 2 : ℝ) * q.1 ^ 2)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (c_b - p.1)) p := by
        have hFst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
        have hSq : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2) ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
          have h0 := (hasDerivAt_pow 2 p.1).hasFDerivAt.comp p hFst
          convert h0 using 1
          · rfl
          apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩; simp; ring
        have ha := ((hasFDerivAt_const c_a p).add (hFst.const_mul c_b)).sub (hSq.const_mul (1 / 2 : ℝ))
        convert ha using 1
        apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩; simp; ring
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => (1 / 2 : ℝ) * c₀ * q.2 ^ 2)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (c₀ * p.2)) p := by
        have hSnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
        have hSq : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 2) ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
          have h0 := (hasDerivAt_pow 2 p.2).hasFDerivAt.comp p hSnd
          convert h0 using 1
          · rfl
          apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩; simp; ring
        have hb := hSq.const_mul ((1 / 2 : ℝ) * c₀)
        convert hb using 1
        apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩; simp; ring
      exact h1.add h2
    have hW1 := hF1.add (hQ1.const_mul δTld)
    have hWeq : WTld = FTld + fun y => δTld * Q y := by funext y; rfl
    change fderiv ℝ WTld p (0, 1) = fderiv ℝ FTld p (0, 1) + δTld * c₀ * p.2
    rw [hWeq, hW1.fderiv]
    simp [mul_assoc]
  have hWyyEq : Set.EqOn (iterPartial WTld [true, true]) (fun p => iterPartial FTld [true, true] p + δTld * c₀) U := fun p hp => by
    have hEv : iterPartial WTld [true] =ᶠ[𝓝 p] (fun q => iterPartial FTld [true] q + δTld * c₀ * q.2) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) hWyEq
    have hF2 : ContDiffOn ℝ 1 (iterPartial FTld [true]) U := by
      have h1 : ContDiffOn ℝ (1 + ([true] : List Bool).length) FTld U := hFCD.of_le (by norm_cast; simp; omega)
      exact iterPartial_contDiffOn hU [true] h1
    have hFD1 := ((hF2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hFD2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (δTld * c₀)
    dsimp only [iterPartial_cons]
    rw [hEv.fderiv_eq,
      show (fun q : ℝ × ℝ => iterPartial FTld [true] q + δTld * c₀ * q.2) =
        iterPartial FTld [true] + fun q => δTld * c₀ * q.2 from rfl,
      (hFD1.add hFD2).fderiv]
    simp
  have hWtEq : Set.EqOn (iterPartial WTld [false]) (fun p => iterPartial FTld [false] p + δTld * (c_b - p.1)) U := fun p hp => by
    have hF1 := ((hFCD.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
    have hQ1 : HasFDerivAt Q (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (c_b - p.1) +
        ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (c₀ * p.2)) p := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => c_a + c_b * q.1 - (1 / 2 : ℝ) * q.1 ^ 2)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (c_b - p.1)) p := by
        have hFst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
        have hSq : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2) ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
          have h0 := (hasDerivAt_pow 2 p.1).hasFDerivAt.comp p hFst
          convert h0 using 1
          · rfl
          apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩; simp; ring
        have ha := ((hasFDerivAt_const c_a p).add (hFst.const_mul c_b)).sub (hSq.const_mul (1 / 2 : ℝ))
        convert ha using 1
        apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩; simp; ring
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => (1 / 2 : ℝ) * c₀ * q.2 ^ 2)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (c₀ * p.2)) p := by
        have hSnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
        have hSq : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 2) ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
          have h0 := (hasDerivAt_pow 2 p.2).hasFDerivAt.comp p hSnd
          convert h0 using 1
          · rfl
          apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩; simp; ring
        have hb := hSq.const_mul ((1 / 2 : ℝ) * c₀)
        convert hb using 1
        apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩; simp; ring
      exact h1.add h2
    have hW1 := hF1.add (hQ1.const_mul δTld)
    have hWeq : WTld = FTld + fun y => δTld * Q y := by funext y; rfl
    change fderiv ℝ WTld p (1, 0) = fderiv ℝ FTld p (1, 0) + δTld * (c_b - p.1)
    rw [hWeq, hW1.fderiv]; simp
  have hWttEq : Set.EqOn (iterPartial WTld [false, false]) (fun p => iterPartial FTld [false, false] p - δTld) U := fun p hp => by
    have hEv : iterPartial WTld [false] =ᶠ[𝓝 p] (fun q => iterPartial FTld [false] q + δTld * (c_b - q.1)) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) hWtEq
    have hF2 : ContDiffOn ℝ 1 (iterPartial FTld [false]) U := by
      have h1 : ContDiffOn ℝ (1 + ([false] : List Bool).length) FTld U := hFCD.of_le (by norm_cast; simp; omega)
      exact iterPartial_contDiffOn hU [false] h1
    have hFD1 := ((hF2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hFD2 : HasFDerivAt (fun q : ℝ × ℝ => δTld * (c_b - q.1))
        (δTld • ((0 : (ℝ × ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      ((hasFDerivAt_const c_b p).sub (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))).const_mul δTld
    have hFD : HasFDerivAt (fun q : ℝ × ℝ => iterPartial FTld [false] q + δTld * (c_b - q.1)) _ p :=
      hFD1.add hFD2
    dsimp only [iterPartial_cons]
    rw [hEv.fderiv_eq, hFD.fderiv]
    simp; ring
  -- Lower bound `|WTld_y p| ≥ (4 * B)⁻¹` and `|FTld_y p| ≥ (4 * B)⁻¹` and `|STld_y p| ≥ (4 * B)⁻¹` everywhere on `U`!
  have hFyLo (p : ℝ × ℝ) (hp : p ∈ U) : (4 * B)⁻¹ ≤ |iterPartial FTld [true] p| := by
    rw [iterPartial_true_eq hU (hFCD.of_le (by norm_cast; omega)) hp]
    have h1 := (hFLo p hp).1
    have hNeg : inverseHeightPartialY FTld p ≤ 0 := by linarith [show (0 : ℝ) < (2 * B)⁻¹ by positivity]
    rw [abs_of_nonpos hNeg]
    have h2 : (4 * B)⁻¹ ≤ (2 * B)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    linarith
  have hWyLo (p : ℝ × ℝ) (hp : p ∈ U) : (4 * B)⁻¹ ≤ |iterPartial WTld [true] p| := by
    rw [hWyEq hp]; dsimp only
    rw [iterPartial_true_eq hU (hFCD.of_le (by norm_cast; omega)) hp]
    have h1 := (hFLo p hp).1
    have h2 : |δTld * c₀ * p.2| ≤ (4 * B)⁻¹ := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hδNN hc₀NN)]
      exact (mul_le_of_le_one_right (mul_nonneg hδNN hc₀NN) (hYBd p hp)).trans hδc0
    have h3 : (2 * B)⁻¹ - (4 * B)⁻¹ = (4 * B)⁻¹ := by field_simp [hBPos.ne']; ring
    have hNeg : inverseHeightPartialY FTld p + δTld * c₀ * p.2 ≤ -(4 * B)⁻¹ := by
      linarith [(abs_le.mp h2).2]
    rw [abs_of_nonpos (by linarith [show (0 : ℝ) < (4 * B)⁻¹ by positivity])]; linarith
  have hSyLo (p : ℝ × ℝ) (hp : p ∈ U) : (4 * B)⁻¹ ≤ |iterPartial STld [true] p| := by
    rw [iterPartial_true_eq hU (hSCD.of_le (by norm_cast; omega)) hp]
    have h1 := (hSLo p hp).1
    have hNeg : inverseHeightPartialY STld p ≤ 0 := by linarith [show (0 : ℝ) < (4 * B)⁻¹ by positivity]
    rw [abs_of_nonpos hNeg]; exact h1
  -- Coordinate jet helper for `p ↦ p.2` (value 0 at 0, first `y`-partial 1, all other partials 0):
  have hCoordYJet (m a : ℕ) : HasSubJetAtZero U m a 1 (fun p : ℝ × ℝ => p.2) := by
    refine ⟨contDiffOn_snd, fun β _ _ => ?_⟩
    cases β with
    | nil => simp
    | cons b β =>
      have hP : (b :: β).Perm (β ++ [b]) := (List.perm_append_singleton b β).symm
      rw [iterPartial_perm hU hP contDiff_snd.contDiffOn h0, iterPartial_append]
      have hEq : Set.EqOn (iterPartial (fun p : ℝ × ℝ => p.2) [b]) (fun _ => if b then (1 : ℝ) else 0) U := fun p _ => by
        dsimp only [iterPartial_cons, iterPartial_nil]
        rw [(hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).fderiv]
        cases b <;> simp
      rw [iterPartial_congr_of_eqOn hU hEq β h0]
      have hC := (HasSubJetAtZero.const hU h0 β.length β.length (if b then (1 : ℝ) else 0)).2 β le_rfl List.count_le_length
      refine hC.trans ?_; cases b <;> simp
  have hCoordTJet (m a : ℕ) : HasSubJetAtZero U m a 1 (fun p : ℝ × ℝ => p.1) := by
    refine ⟨contDiffOn_fst, fun β _ _ => ?_⟩
    cases β with
    | nil => simp
    | cons b β =>
      have hP : (b :: β).Perm (β ++ [b]) := (List.perm_append_singleton b β).symm
      rw [iterPartial_perm hU hP contDiff_fst.contDiffOn h0, iterPartial_append]
      have hEq : Set.EqOn (iterPartial (fun p : ℝ × ℝ => p.1) [b]) (fun _ => if b then (0 : ℝ) else 1) U := fun p _ => by
        dsimp only [iterPartial_cons, iterPartial_nil]
        rw [(hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).fderiv]
        cases b <;> simp
      rw [iterPartial_congr_of_eqOn hU hEq β h0]
      have hC := (HasSubJetAtZero.const hU h0 β.length β.length (if b then (0 : ℝ) else 1)).2 β le_rfl List.count_le_length
      refine hC.trans ?_; cases b <;> simp
  -- `HasSubJetAtZero` bounds for `FTld_y`, `FTld_yy`, `WTld_y`, `WTld_yy`:
  have hFyJet (m a : ℕ) (hm : m + 1 ≤ K) : HasSubJetAtZero U m a M_W (iterPartial FTld [true]) := by
    refine ⟨iterPartial_contDiffOn hU [true] (hFCD.of_le (by exact_mod_cast hm)), fun β hβ _ => ?_⟩
    rw [← iterPartial_append]
    exact (hFJet (β ++ [true]) (by simp) (by simp; omega)).trans (by dsimp only [M_W]; linarith [pow_pos hBPos 4])
  have hFyyJet (m a : ℕ) (hm : m + 2 ≤ K) : HasSubJetAtZero U m a M_W (iterPartial FTld [true, true]) := by
    refine ⟨iterPartial_contDiffOn hU [true, true] (hFCD.of_le (by exact_mod_cast hm)), fun β hβ _ => ?_⟩
    rw [← iterPartial_append]
    exact (hFJet (β ++ [true, true]) (by simp) (by simp; omega)).trans (by dsimp only [M_W]; linarith [pow_pos hBPos 4])
  have hWyJet (m a : ℕ) (hm : m + 1 ≤ K) : HasSubJetAtZero U m a M_W (iterPartial WTld [true]) := by
    have hF' : HasSubJetAtZero U m a B (iterPartial FTld [true]) :=
      ⟨iterPartial_contDiffOn hU [true] (hFCD.of_le (by exact_mod_cast hm)), fun β hβ _ => by
        rw [← iterPartial_append]; exact hFJet (β ++ [true]) (by simp) (by simp; omega)⟩
    have hLin : HasSubJetAtZero U m a (δTld * c₀) (fun p : ℝ × ℝ => δTld * c₀ * p.2) := by
      have h1 := (HasSubJetAtZero.const hU h0 m a (δTld * c₀)).mul hU h0 m a (abs_nonneg _) zero_le_one (hCoordYJet m a)
      -- Wait: constant * coordY has bound `δTld * c₀` directly without `2^m`!
      refine ⟨contDiffOn_const.mul contDiffOn_snd, fun β hβ hfa => ?_⟩
      have hScale : ∀ (γ : List Bool), Set.EqOn (iterPartial (fun p : ℝ × ℝ => δTld * c₀ * p.2) γ)
          (fun p => δTld * c₀ * iterPartial (fun q : ℝ × ℝ => q.2) γ p) U := by
        intro γ; induction γ with
        | nil => exact Set.eqOn_refl _ _
        | cons b γ ih =>
          intro p hp
          have hEv := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) ih
          have hG := ((iterPartial_contDiffOn hU γ (contDiff_snd.contDiffOn.of_le (by simp : ((1 + γ.length : ℕ) : WithTop ℕ∞) ≤ ⊤))).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
          dsimp only [iterPartial_cons]; rw [hEv.fderiv_eq, (hG.hasFDerivAt.const_mul (δTld * c₀)).fderiv]
          simp
      rw [hScale β h0, abs_mul, abs_of_nonneg (mul_nonneg hδNN hc₀NN)]
      exact mul_le_of_le_one_right (mul_nonneg hδNN hc₀NN) ((hCoordYJet m a).2 β hβ hfa)
    have hSum := (hF'.add hU h0 m a hLin).congr hU h0 hWyEq
    refine hSum.mono le_rfl le_rfl ?_
    dsimp only [M_W]
    have h1 : δTld * c₀ ≤ 4 * B ^ 4 := hδc0.trans (by
      have hInv : (4 * B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 4])
    linarith
  have hWyyJet (m a : ℕ) (hm : m + 2 ≤ K) : HasSubJetAtZero U m a M_W (iterPartial WTld [true, true]) := by
    have hF' : HasSubJetAtZero U m a B (iterPartial FTld [true, true]) :=
      ⟨iterPartial_contDiffOn hU [true, true] (hFCD.of_le (by exact_mod_cast hm)), fun β hβ _ => by
        rw [← iterPartial_append]; exact hFJet (β ++ [true, true]) (by simp) (by simp; omega)⟩
    have hSum := (hF'.add hU h0 m a (HasSubJetAtZero.const hU h0 m a (δTld * c₀))).congr hU h0 hWyyEq
    refine hSum.mono le_rfl le_rfl ?_
    rw [abs_of_nonneg (mul_nonneg hδNN hc₀NN)]
    dsimp only [M_W]
    have h1 : δTld * c₀ ≤ 4 * B ^ 4 := hδc0.trans (by
      have hInv : (4 * B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 4])
    linarith
  have hWtJet (m a : ℕ) (hm : m + 1 ≤ K) : HasSubJetAtZero U m a M_W (iterPartial WTld [false]) := by
    have hF' : HasSubJetAtZero U m a B (iterPartial FTld [false]) :=
      ⟨iterPartial_contDiffOn hU [false] (hFCD.of_le (by exact_mod_cast hm)), fun β hβ _ => by
        rw [← iterPartial_append]; exact hFJet (β ++ [false]) (by simp) (by simp; omega)⟩
    have hLin : HasSubJetAtZero U m a (3 * δTld) (fun p : ℝ × ℝ => δTld * (c_b - p.1)) := by
      have hSub := (HasSubJetAtZero.const hU h0 m a c_b).sub hU h0 (hCoordTJet m a)
      have hC3 : |c_b| + 1 ≤ 3 := by linarith
      have hScale : ∀ (γ : List Bool), Set.EqOn (iterPartial (fun p : ℝ × ℝ => δTld * (c_b - p.1)) γ)
          (fun p => δTld * iterPartial (fun q : ℝ × ℝ => c_b - q.1) γ p) U := by
        intro γ; induction γ with
        | nil => exact Set.eqOn_refl _ _
        | cons b γ ih =>
          intro p hp
          have hEv := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) ih
          have hG := ((iterPartial_contDiffOn hU γ
            (((contDiff_const (c := c_b)).sub contDiff_fst).contDiffOn.of_le
              (by simp : ((1 + γ.length : ℕ) : WithTop ℕ∞) ≤ ⊤))).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
          dsimp only [iterPartial_cons]; rw [hEv.fderiv_eq, (hG.hasFDerivAt.const_mul δTld).fderiv]; simp
      refine ⟨contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_fst), fun β hβ hfa => ?_⟩
      rw [hScale β h0, abs_mul, abs_of_nonneg hδNN]
      exact (mul_le_mul_of_nonneg_left ((hSub.2 β hβ hfa).trans hC3) hδNN).trans_eq (by ring)
    have hSum := (hF'.add hU h0 m a hLin).congr hU h0 hWtEq
    refine hSum.mono le_rfl le_rfl ?_
    dsimp only [M_W]
    have h3 : 3 * δTld ≤ 4 * B ^ 4 := by
      have h1 : δTld ≤ 1 := hδHi.trans (div_le_one_of_le₀ (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 5]) (by positivity))
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 4]
    linarith
  have hBoolCount : ∀ l : List Bool, l.count false + l.count true = l.length := by
    intro l; induction l with
    | nil => simp
    | cons b l ih => cases b <;> simp <;> omega
  -- Step A: Prove `|iterPartial STld β 0| ≤ M_S a` for all `1 ≤ |β| < K`, `count false β ≤ a` by induction on `a`!
  have hSJetInd : ∀ (a : ℕ), ∀ β : List Bool, 1 ≤ β.length → β.length < K → β.count false ≤ a →
      |iterPartial STld β 0| ≤ M_S a := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro β hβ1 hβK hfa
      by_cases ha2 : β.count false ≤ 1
      · -- Base cases `a = 0` and `a = 1`: `STld` agrees with `WTld`!
        have hEqSW : iterPartial STld β 0 = iterPartial WTld β 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha2 with hc0 | hc1
          · have hP : β.Perm (List.replicate β.length true) := by
              rw [List.perm_iff_count]
              intro x; cases x
              · simp [hc0, List.count_replicate]
              · have hSum := hBoolCount β
                simp [List.count_replicate]; omega
            rw [iterPartial_perm hU hP (hSCD.of_le (by exact_mod_cast hβK.le)) h0,
              iterPartial_perm hU hP (hWCD.of_le (by exact_mod_cast hβK.le)) h0]
            change iterPartial STld (List.replicate β.length true) ((0 : ℝ), (0 : ℝ)) =
              iterPartial WTld (List.replicate β.length true) ((0 : ℝ), (0 : ℝ))
            rw [iterPartial_replicate_true hU β.length (hSCD.of_le (by exact_mod_cast hβK.le)) h0,
              iterPartial_replicate_true hU β.length (hWCD.of_le (by exact_mod_cast hβK.le)) h0]
            exact hMatch0 ⟨β.length, hβK⟩
          · have hP : β.Perm (List.replicate (β.length - 1) true ++ [false]) := by
              rw [List.perm_iff_count]
              intro x; cases x
              · simp [hc1, List.count_replicate]
              · have hSum := hBoolCount β
                simp [List.count_replicate]; omega
            have hLenEq : (List.replicate (β.length - 1) true ++ [false]).length = β.length := by simp; omega
            rw [iterPartial_perm hU hP (hSCD.of_le (by exact_mod_cast hβK.le)) h0,
              iterPartial_perm hU hP (hWCD.of_le (by exact_mod_cast hβK.le)) h0]
            change iterPartial STld (List.replicate (β.length - 1) true ++ [false]) ((0 : ℝ), (0 : ℝ)) =
              iterPartial WTld (List.replicate (β.length - 1) true ++ [false]) ((0 : ℝ), (0 : ℝ))
            rw [iterPartial_replicate_true_false hU (β.length - 1) (hSCD.of_le (by exact_mod_cast (show (β.length - 1) + 1 ≤ K by omega))) h0,
              iterPartial_replicate_true_false hU (β.length - 1) (hWCD.of_le (by exact_mod_cast (show (β.length - 1) + 1 ≤ K by omega))) h0]
            exact hMatch1 ⟨β.length - 1, by omega⟩
        rw [hEqSW]
        have hM0Le : M_W ≤ M_S a := by
          clear ih hfa; induction a with
          | zero => dsimp only [M_S]; exact le_rfl
          | succ k ihk => exact ihk.trans (hMSMono k)
        refine le_trans ?_ hM0Le
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha2 with hc0 | hc1
        · have hP : β.Perm (List.replicate (β.length - 1) true ++ [true]) := by
            rw [List.perm_iff_count]; intro x; cases x
            · simp [hc0, List.count_replicate]
            · have hSum := hBoolCount β
              simp [List.count_replicate]; omega
          rw [iterPartial_perm hU hP (hWCD.of_le (by exact_mod_cast hβK.le)) h0, iterPartial_append]
          exact (hWyJet (β.length - 1) a (by omega)).2 _ (by simp) (by simp [List.count_replicate])
        · have hP : β.Perm (List.replicate (β.length - 1) true ++ [false]) := by
            rw [List.perm_iff_count]; intro x; cases x
            · simp [hc1, List.count_replicate]
            · have hSum := hBoolCount β
              simp [List.count_replicate]; omega
          rw [iterPartial_perm hU hP (hWCD.of_le (by exact_mod_cast hβK.le)) h0, iterPartial_append]
          exact (hWtJet (β.length - 1) a (by omega)).2 _ (by simp) (by simp [List.count_replicate])
      · -- Inductive step `β.count false ≥ 2` (so `a ≥ 2`, `β.length ≥ 2`): use `STld_tt = -π² STld_y⁻⁴ STld_yy`!
        push_neg at ha2
        have haPos : 1 ≤ a := by omega
        let a_prev := a - 1
        have haEq : a = a_prev + 1 := by omega
        let β' : List Bool := List.replicate (β.count false - 2) false ++ List.replicate (β.count true) true
        have hP : β.Perm (β' ++ [false, false]) := by
          rw [List.perm_iff_count]; intro x; cases x <;> simp [β', List.count_replicate] <;> omega
        have hLenβ' : β'.length = β.length - 2 := by
          have hSum := hBoolCount β
          simp [β']; omega
        have hCntβ' : β'.count false ≤ a_prev := by simp [β', List.count_replicate]; omega
        rw [iterPartial_perm hU hP (hSCD.of_le (by exact_mod_cast hβK.le)) h0, iterPartial_append]
        have hSttEq : Set.EqOn (iterPartial STld [false, false])
            (fun p => -((Real.pi ^ 2) * (((iterPartial STld [true] p)⁻¹ * (iterPartial STld [true] p)⁻¹) *
              ((iterPartial STld [true] p)⁻¹ * (iterPartial STld [true] p)⁻¹)) * iterPartial STld [true, true] p)) U := by
          intro p hp; dsimp only
          rw [iterPartial_false_false_eq hU (hSCD.of_le (by norm_cast; omega)) hp,
            iterPartial_true_eq hU (hSCD.of_le (by norm_cast; omega)) hp,
            iterPartial_true_true_eq hU (hSCD.of_le (by norm_cast; omega)) hp]
          have hPDE := hSPDE p hp
          dsimp only [SatisfiesInverseHeightEquation] at hPDE
          have hNe : inverseHeightPartialY STld p ≠ 0 := by
            have := (hSLo p hp).1; linarith [show (0 : ℝ) < (4 * B)⁻¹ by positivity]
          have hPow4 : (inverseHeightPartialY STld p) ^ 4 =
              inverseHeightPartialY STld p * inverseHeightPartialY STld p *
              (inverseHeightPartialY STld p * inverseHeightPartialY STld p) := by ring
          have hInv4 : ((inverseHeightPartialY STld p)⁻¹ * (inverseHeightPartialY STld p)⁻¹) *
              ((inverseHeightPartialY STld p)⁻¹ * (inverseHeightPartialY STld p)⁻¹) =
              (inverseHeightPartialY STld p)⁻¹ ^ 4 := by ring
          rw [hInv4]; linarith
        rw [iterPartial_congr_of_eqOn hU hSttEq β' h0]
        have hSyJ : HasSubJetAtZero U β'.length a_prev (M_S a_prev) (iterPartial STld [true]) := by
          refine ⟨iterPartial_contDiffOn hU [true] (hSCD.of_le (by exact_mod_cast (show β'.length + 1 ≤ K by omega))), fun γ hγ hgc => ?_⟩
          rw [← iterPartial_append]
          exact ih a_prev (by omega) (γ ++ [true]) (by simp) (by simp; omega) (by simp; omega)
        have hSyyJ : HasSubJetAtZero U β'.length a_prev (M_S a_prev) (iterPartial STld [true, true]) := by
          refine ⟨iterPartial_contDiffOn hU [true, true] (hSCD.of_le (by exact_mod_cast (show β'.length + 2 ≤ K by omega))), fun γ hγ hgc => ?_⟩
          rw [← iterPartial_append]
          exact ih a_prev (by omega) (γ ++ [true, true]) (by simp) (by simp; omega) (by simp; omega)
        have hInvJ := (hSyJ.inv hU h0 β'.length a_prev (by positivity) (hMSPos a_prev).le hSyLo).mono
          le_rfl le_rfl (by
            have hMonoInv : ∀ n₁ n₂ : ℕ, n₁ ≤ n₂ → subInvConst (4 * B)⁻¹ (M_S a_prev) n₁ ≤
                subInvConst (4 * B)⁻¹ (M_S a_prev) n₂ := by
              intro n₁ n₂ hle; induction hle with
              | refl => exact le_rfl
              | step hle' ihs =>
                rename_i m
                refine ihs.trans ?_
                clear hSyJ hSyyJ ihs hle'
                induction m with
                | zero => dsimp only [subInvConst]; exact le_max_left _ _
                | succ m ihm =>
                  dsimp only [subInvConst]
                  refine max_le (le_max_left _ _) ?_
                  refine le_trans ?_ (le_max_right _ _)
                  have hKnn1 := subInvConst_nonneg (by positivity : (0 : ℝ) < (4 * B)⁻¹) (hMSPos a_prev).le m
                  have hKnn2 := subInvConst_nonneg (by positivity : (0 : ℝ) < (4 * B)⁻¹) (hMSPos a_prev).le (m + 1)
                  have hPowLe : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
                  have hProd1 : (2 : ℝ) ^ m * subInvConst (4 * B)⁻¹ (M_S a_prev) m ≤
                      (2 : ℝ) ^ (m + 1) * subInvConst (4 * B)⁻¹ (M_S a_prev) (m + 1) :=
                    mul_le_mul hPowLe ihm hKnn1 (by positivity)
                  have hProd2 : (2 : ℝ) ^ m * subInvConst (4 * B)⁻¹ (M_S a_prev) m * subInvConst (4 * B)⁻¹ (M_S a_prev) m ≤
                      (2 : ℝ) ^ (m + 1) * subInvConst (4 * B)⁻¹ (M_S a_prev) (m + 1) * subInvConst (4 * B)⁻¹ (M_S a_prev) (m + 1) :=
                    mul_le_mul hProd1 ihm hKnn1 (by positivity)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul hPowLe hProd2 (by positivity) (by positivity)) (hMSPos a_prev).le
            exact hMonoInv β'.length K (by omega))
        have hInvNN : 0 ≤ invS (M_S a_prev) := subInvConst_nonneg (by positivity) (hMSPos a_prev).le K
        have hInv2 := (hInvJ.mul hU h0 β'.length a_prev hInvNN hInvNN hInvJ).mono le_rfl le_rfl
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by omega : β'.length ≤ K)) hInvNN) hInvNN)
        have hInv4 := (hInv2.mul hU h0 β'.length a_prev (by positivity) (by positivity) hInv2).mono le_rfl le_rfl
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by omega : β'.length ≤ K)) (by positivity)) (by positivity))
        have hProd := (hInv4.mul hU h0 β'.length a_prev (by positivity) (hMSPos a_prev).le hSyyJ).mono le_rfl le_rfl
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by omega : β'.length ≤ K)) (by positivity)) (hMSPos a_prev).le)
        -- Scale by `-π²`!
        have hPiScale : ∀ (γ : List Bool) (g : ℝ × ℝ → ℝ), ContDiffOn ℝ γ.length g U →
            Set.EqOn (iterPartial (fun p => -(Real.pi ^ 2 * g p)) γ)
              (fun p => -(Real.pi ^ 2 * iterPartial g γ p)) U := by
          intro γ; induction γ with
          | nil => intro g _ _ _; rfl
          | cons b γ ihg =>
            intro g hg p hp
            have hg1 : ContDiffOn ℝ ((1 : ℕ) + (γ.length : ℕ)) g U :=
              hg.of_le (by exact_mod_cast (show 1 + γ.length ≤ (b :: γ).length by simp; omega))
            have hEv := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) (ihg g (hg.of_le (by exact_mod_cast (show γ.length ≤ (b :: γ).length by simp))))
            have hGD := ((iterPartial_contDiffOn hU γ hg1).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
            dsimp only [iterPartial_cons]
            rw [hEv.fderiv_eq,
              show (fun q : ℝ × ℝ => -(Real.pi ^ 2 * iterPartial g γ q)) = -(fun q => Real.pi ^ 2 * iterPartial g γ q) from rfl,
              (hGD.hasFDerivAt.const_mul (Real.pi ^ 2)).neg.fderiv]
            simp
        have hProdFn := hProd.1
        have hRes := hPiScale β' (fun p => (((iterPartial STld [true] p)⁻¹ * (iterPartial STld [true] p)⁻¹) *
            ((iterPartial STld [true] p)⁻¹ * (iterPartial STld [true] p)⁻¹)) * iterPartial STld [true, true] p) hProdFn h0
        have hRewrite : (fun p => -((Real.pi ^ 2) * (((iterPartial STld [true] p)⁻¹ * (iterPartial STld [true] p)⁻¹) *
            ((iterPartial STld [true] p)⁻¹ * (iterPartial STld [true] p)⁻¹)) * iterPartial STld [true, true] p)) =
            (fun p => -(Real.pi ^ 2 * ((((iterPartial STld [true] p)⁻¹ * (iterPartial STld [true] p)⁻¹) *
            ((iterPartial STld [true] p)⁻¹ * (iterPartial STld [true] p)⁻¹)) * iterPartial STld [true, true] p))) := by
          funext p; ring
        rw [hRewrite, hRes, abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos Real.pi_pos)]
        have hStep := mul_le_mul_of_nonneg_left (hProd.2 β' le_rfl hCntβ') (sq_nonneg Real.pi)
        rw [haEq]
        refine hStep.trans ?_
        calc Real.pi ^ 2 * ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * invS (M_S a_prev) * invS (M_S a_prev)) *
                ((2 : ℝ) ^ K * invS (M_S a_prev) * invS (M_S a_prev))) * M_S a_prev)
            = Real.pi ^ 2 * (2 : ℝ) ^ K * ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * invS (M_S a_prev) * invS (M_S a_prev)) *
                ((2 : ℝ) ^ K * invS (M_S a_prev) * invS (M_S a_prev))) * M_S a_prev := by ring
          _ ≤ M_S (a_prev + 1) := le_max_right _ _
  -- Step B: Prove `iterPartial DTld β 0 = 0` for `|β| ≤ 2` AND `|iterPartial DTld β 0| ≤ M_D a * δTld` for `|β| < K`!
  let DTld (p : ℝ × ℝ) : ℝ := STld p - WTld p
  have hDCD : ContDiffOn ℝ K DTld U := hSCD.sub hWCD
  -- Algebraic factorization of `DTld_tt` on `U`!
  let RTld₁ (p : ℝ × ℝ) : ℝ :=
    (Real.pi ^ 2 * c₀ * (((iterPartial WTld [true] p)⁻¹ * (iterPartial WTld [true] p)⁻¹) *
      ((iterPartial WTld [true] p)⁻¹ * (iterPartial WTld [true] p)⁻¹)) - 1) -
    Real.pi ^ 2 * iterPartial FTld [true, true] p *
      ((c₀ * p.2) * (iterPartial FTld [true] p + iterPartial WTld [true] p) *
        (iterPartial FTld [true] p * iterPartial FTld [true] p + iterPartial WTld [true] p * iterPartial WTld [true] p) *
        (((iterPartial FTld [true] p)⁻¹ * (iterPartial FTld [true] p)⁻¹) *
         ((iterPartial FTld [true] p)⁻¹ * (iterPartial FTld [true] p)⁻¹)) *
        (((iterPartial WTld [true] p)⁻¹ * (iterPartial WTld [true] p)⁻¹) *
         ((iterPartial WTld [true] p)⁻¹ * (iterPartial WTld [true] p)⁻¹)))
  let A₁ (p : ℝ × ℝ) : ℝ :=
    Real.pi ^ 2 * (((iterPartial STld [true] p)⁻¹ * (iterPartial STld [true] p)⁻¹) *
      ((iterPartial STld [true] p)⁻¹ * (iterPartial STld [true] p)⁻¹))
  let A₂ (p : ℝ × ℝ) : ℝ :=
    Real.pi ^ 2 * iterPartial WTld [true, true] p *
      ((iterPartial STld [true] p + iterPartial WTld [true] p) *
       (iterPartial STld [true] p * iterPartial STld [true] p + iterPartial WTld [true] p * iterPartial WTld [true] p) *
       (((iterPartial STld [true] p)⁻¹ * (iterPartial STld [true] p)⁻¹) *
        ((iterPartial STld [true] p)⁻¹ * (iterPartial STld [true] p)⁻¹)) *
       (((iterPartial WTld [true] p)⁻¹ * (iterPartial WTld [true] p)⁻¹) *
        ((iterPartial WTld [true] p)⁻¹ * (iterPartial WTld [true] p)⁻¹)))
  have hDttEq : Set.EqOn (iterPartial DTld [false, false])
      (fun p => -(A₁ p * iterPartial DTld [true, true] p) + A₂ p * iterPartial DTld [true] p - δTld * RTld₁ p) U := by
    intro p hp
    have hD2 : iterPartial DTld [false, false] p = iterPartial STld [false, false] p - iterPartial WTld [false, false] p := by
      rw [iterPartial_false_false_eq hU (hDCD.of_le (by norm_cast; omega)) hp,
        iterPartial_false_false_eq hU (hSCD.of_le (by norm_cast; omega)) hp,
        iterPartial_false_false_eq hU (hWCD.of_le (by norm_cast; omega)) hp]
      rcases p with ⟨τ, y⟩
      dsimp only [inverseHeightSecondT, DTld]
      have hOpenT : IsOpen {t : ℝ | (t, y) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
      have hEv1 : deriv (fun t => STld (t, y) - WTld (t, y)) =ᶠ[𝓝 τ]
          (fun t => deriv (fun s => STld (s, y)) t - deriv (fun s => WTld (s, y)) t) := by
        filter_upwards [hOpenT.mem_nhds hp] with t ht
        have hS1CD : ContDiffAt ℝ K (STld ∘ fun s : ℝ => (s, y)) t :=
          (hSCD.contDiffAt (hU.mem_nhds ht)).comp t (contDiffAt_id.prodMk contDiffAt_const)
        have hW1CD : ContDiffAt ℝ K (WTld ∘ fun s : ℝ => (s, y)) t :=
          (hWCD.contDiffAt (hU.mem_nhds ht)).comp t (contDiffAt_id.prodMk contDiffAt_const)
        have hS1 := (hS1CD.differentiableAt (by norm_cast <;> omega)).hasDerivAt
        have hW1 := (hW1CD.differentiableAt (by norm_cast <;> omega)).hasDerivAt
        exact (hS1.sub hW1).deriv
      rw [hEv1.deriv_eq]
      have hS2 : HasDerivAt (fun t => deriv (fun s => STld (s, y)) t) (deriv (fun t => deriv (fun s => STld (s, y)) t) τ) τ := by
        have hSlice : ContDiffOn ℝ 2 (fun s : ℝ => STld (s, y)) {s : ℝ | (s, y) ∈ U} :=
          (hSCD.of_le (m := 2) (by exact_mod_cast (show 2 ≤ K by omega))).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hs => hs
        have hCD : ContDiffAt ℝ 1 (deriv fun s => STld (s, y)) τ :=
          (hSlice.deriv_of_isOpen hOpenT (by norm_num)).contDiffAt (hOpenT.mem_nhds hp)
        exact (hCD.differentiableAt one_ne_zero).hasDerivAt
      have hW2 : HasDerivAt (fun t => deriv (fun s => WTld (s, y)) t) (deriv (fun t => deriv (fun s => WTld (s, y)) t) τ) τ := by
        have hSlice : ContDiffOn ℝ 2 (fun s : ℝ => WTld (s, y)) {s : ℝ | (s, y) ∈ U} :=
          (hWCD.of_le (m := 2) (by exact_mod_cast (show 2 ≤ K by omega))).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hs => hs
        have hCD : ContDiffAt ℝ 1 (deriv fun s => WTld (s, y)) τ :=
          (hSlice.deriv_of_isOpen hOpenT (by norm_num)).contDiffAt (hOpenT.mem_nhds hp)
        exact (hCD.differentiableAt one_ne_zero).hasDerivAt
      exact (hS2.sub hW2).deriv
    have hDy : iterPartial DTld [true] p = iterPartial STld [true] p - iterPartial WTld [true] p := by
      have hS1 := ((hSCD.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      have hW1 := ((hWCD.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      change fderiv ℝ (STld - WTld) p (0, 1) = _
      rw [(hS1.sub hW1).fderiv, ContinuousLinearMap.sub_apply]; rfl
    have hDyy : iterPartial DTld [true, true] p = iterPartial STld [true, true] p - iterPartial WTld [true, true] p := by
      have hEv : iterPartial DTld [true] =ᶠ[𝓝 p] (fun q => iterPartial STld [true] q - iterPartial WTld [true] q) := by
        filter_upwards [hU.mem_nhds hp] with q hq
        have hS1 := ((hSCD.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
        have hW1 := ((hWCD.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
        change fderiv ℝ (STld - WTld) q (0, 1) = _
        rw [(hS1.sub hW1).fderiv, ContinuousLinearMap.sub_apply]; rfl
      dsimp only [iterPartial_cons]
      rw [hEv.fderiv_eq]
      have hS1 := ((iterPartial_contDiffOn hU [true] (hSCD.of_le (m := (1 + 1 : ℕ)) (by exact_mod_cast (show 2 ≤ K by omega)))).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
      have hW1 := ((iterPartial_contDiffOn hU [true] (hWCD.of_le (m := (1 + 1 : ℕ)) (by exact_mod_cast (show 2 ≤ K by omega)))).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
      rw [show (fun q => iterPartial STld [true] q - iterPartial WTld [true] q) = iterPartial STld [true] - iterPartial WTld [true] from rfl,
        (hS1.hasFDerivAt.sub hW1.hasFDerivAt).fderiv, ContinuousLinearMap.sub_apply]
    -- Substitute `STld_tt`, `FTld_tt`, `WTld_tt = FTld_tt - δTld`, `WTld_y = FTld_y + δTld c₀ y`, `WTld_yy = FTld_yy + δTld c₀`:
    have hStt : iterPartial STld [false, false] p =
        -Real.pi ^ 2 * (iterPartial STld [true] p)⁻¹ ^ 4 * iterPartial STld [true, true] p := by
      rw [iterPartial_false_false_eq hU (hSCD.of_le (by norm_cast; omega)) hp,
        iterPartial_true_eq hU (hSCD.of_le (by norm_cast; omega)) hp,
        iterPartial_true_true_eq hU (hSCD.of_le (by norm_cast; omega)) hp]
      have h1 := hSPDE p hp; dsimp only [SatisfiesInverseHeightEquation] at h1
      linarith
    have hFtt : iterPartial FTld [false, false] p =
        -Real.pi ^ 2 * (iterPartial FTld [true] p)⁻¹ ^ 4 * iterPartial FTld [true, true] p := by
      rw [iterPartial_false_false_eq hU (hFCD.of_le (by norm_cast; omega)) hp,
        iterPartial_true_eq hU (hFCD.of_le (by norm_cast; omega)) hp,
        iterPartial_true_true_eq hU (hFCD.of_le (by norm_cast; omega)) hp]
      have h1 := hFPDE p hp; dsimp only [SatisfiesInverseHeightEquation] at h1
      linarith
    have hNeF : iterPartial FTld [true] p ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) (hFyLo p hp))
    have hNeW : iterPartial WTld [true] p ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) (hWyLo p hp))
    have hNeS : iterPartial STld [true] p ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) (hSyLo p hp))
    dsimp only
    rw [hD2, hDy, hDyy, hWttEq hp]; dsimp only
    rw [hStt, hFtt]
    have hWyy' := hWyyEq hp; dsimp only at hWyy'
    have hWy' := hWyEq hp; dsimp only at hWy'
    dsimp only [A₁, A₂, RTld₁]
    rw [hWyy']
    field_simp [hNeF, hNeW, hNeS]
    -- Use `hWy' : iterPartial WTld [true] p = iterPartial FTld [true] p + δTld * c₀ * p.2` to verify pure polynomial identity!
    linear_combination (Real.pi ^ 2 * iterPartial FTld [true, true] p * iterPartial STld [true] p ^ 4 *
      (iterPartial FTld [true] p + iterPartial WTld [true] p) *
      (iterPartial FTld [true] p ^ 2 + iterPartial WTld [true] p ^ 2)) * hWy'
  -- Helper: monotonicity of `subInvConst` in order `m`!
  have hSubInvMono : ∀ {δ M : ℝ}, 0 < δ → 0 ≤ M → ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ →
      subInvConst δ M n₁ ≤ subInvConst δ M n₂ := by
    intro δ M hδ hM n₁ n₂ hle
    induction hle with
    | refl => exact le_rfl
    | step hle' ih =>
      rename_i m
      refine ih.trans ?_
      clear ih hle'
      induction m with
      | zero => dsimp only [subInvConst]; exact le_max_left _ _
      | succ m ihm =>
        dsimp only [subInvConst]
        refine max_le (le_max_left _ _) ((le_trans ?_ (le_max_right _ _)))
        have hK1 := subInvConst_nonneg hδ hM m
        have hK2 := subInvConst_nonneg hδ hM (m + 1)
        have hP : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
        have hP1 : (2 : ℝ) ^ m * subInvConst δ M m ≤ (2 : ℝ) ^ (m + 1) * subInvConst δ M (m + 1) :=
          mul_le_mul hP ihm hK1 (by positivity)
        have hP2 : (2 : ℝ) ^ m * subInvConst δ M m * subInvConst δ M m ≤
            (2 : ℝ) ^ (m + 1) * subInvConst δ M (m + 1) * subInvConst δ M (m + 1) :=
          mul_le_mul hP1 ihm hK1 (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hP hP2 (by positivity) (by positivity)) hM
  -- Nonnegativity facts for `M_invF, M_inv4, M_invS, M_invS4, M_coeff1, M_coeff2, M_R1`:
  have hMinvFNN : 0 ≤ M_invF := subInvConst_nonneg (by positivity) hMWPos.le K
  have hMinv4NN : 0 ≤ M_inv4 := by dsimp only [M_inv4]; positivity
  have hMinvSNN : 0 ≤ M_invS := subInvConst_nonneg (by positivity) (hMSPos K).le K
  have hMinvS4NN : 0 ≤ M_invS4 := by dsimp only [M_invS4]; positivity
  have hMcoeff1NN : 0 ≤ M_coeff1 := by dsimp only [M_coeff1]; positivity
  have hMcoeff2NN : 0 ≤ M_coeff2 := by dsimp only [M_coeff2, M_S_all]; have := hMSPos K; positivity
  have hMR1NN : 0 ≤ M_R1 := by dsimp only [M_R1]; positivity
  -- `HasSubJetAtZero` bounds for `RTld₁`, `A₁`, `A₂` for all `m ≤ K - 2`!
  have hInv4Of (m a : ℕ) (hm : m ≤ K) {M : ℝ} (hM : 0 ≤ M) {g : ℝ × ℝ → ℝ}
      (hg : HasSubJetAtZero U m a M g) (hLo : ∀ p ∈ U, (4 * B)⁻¹ ≤ |g p|) :
      let Kinv := subInvConst (4 * B)⁻¹ M K
      HasSubJetAtZero U m a ((2 : ℝ) ^ K * ((2 : ℝ) ^ K * Kinv * Kinv) * ((2 : ℝ) ^ K * Kinv * Kinv))
        (fun p => ((g p)⁻¹ * (g p)⁻¹) * ((g p)⁻¹ * (g p)⁻¹)) := by
    intro Kinv
    have hKnn : 0 ≤ Kinv := subInvConst_nonneg (by positivity) hM K
    have h1 := (hg.inv hU h0 m a (by positivity) hM hLo).mono le_rfl le_rfl (hSubInvMono (by positivity) hM hm)
    have h2 := (h1.mul hU h0 m a hKnn hKnn h1).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) hKnn) hKnn)
    exact (h2.mul hU h0 m a (by positivity) (by positivity) h2).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (by positivity)) (by positivity))
  have hConstMulJet {m a : ℕ} {c M : ℝ} (hM : 0 ≤ M) {g : ℝ × ℝ → ℝ}
      (hg : HasSubJetAtZero U m a M g) :
      HasSubJetAtZero U m a (|c| * M) (fun p => c * g p) := by
    have hScale : ∀ (γ : List Bool), γ.length ≤ m →
        Set.EqOn (iterPartial (fun p => c * g p) γ) (fun p => c * iterPartial g γ p) U := by
      intro γ; induction γ with
      | nil => intro _ _ _; rfl
      | cons b γ ih =>
        intro hγ p hp
        have hEv := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) (ih (by simp at hγ; omega))
        have hg1 : ContDiffOn ℝ ((1 : ℕ) + (γ.length : ℕ)) g U :=
          hg.1.of_le (by exact_mod_cast (show 1 + γ.length ≤ m by simp at hγ; omega))
        have hGD := ((iterPartial_contDiffOn hU γ hg1).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
        dsimp only [iterPartial_cons]; rw [hEv.fderiv_eq, (hGD.hasFDerivAt.const_mul c).fderiv]; simp
    refine ⟨contDiffOn_const.mul hg.1, fun β hβ hfa => ?_⟩
    rw [hScale β hβ h0, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.2 β hβ hfa) (abs_nonneg c)
  have hR1Jet (m a : ℕ) (hm : m + 2 ≤ K) : HasSubJetAtZero U m a M_R1 RTld₁ := by
    have hmK : m ≤ K := by omega
    have hPow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hmK
    have hInvW := hInv4Of m a hmK hMWPos.le (hWyJet m a (by omega)) hWyLo
    have hInvF := hInv4Of m a hmK hMWPos.le (hFyJet m a (by omega)) hFyLo
    have hT1 : HasSubJetAtZero U m a (Real.pi ^ 2 * ((2 * B) ^ 4 / Real.pi ^ 2) * M_inv4 + 1)
        (fun p => Real.pi ^ 2 * c₀ * (((iterPartial WTld [true] p)⁻¹ * (iterPartial WTld [true] p)⁻¹) *
          ((iterPartial WTld [true] p)⁻¹ * (iterPartial WTld [true] p)⁻¹)) - 1) := by
      have hA := (hConstMulJet (c := Real.pi ^ 2 * c₀) hMinv4NN hInvW).sub hU h0
        (HasSubJetAtZero.const hU h0 m a 1)
      refine hA.mono le_rfl le_rfl ?_
      rw [abs_of_nonneg (by positivity), abs_one]
      have h1 : Real.pi ^ 2 * c₀ ≤ Real.pi ^ 2 * ((2 * B) ^ 4 / Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_left hc₀Hi (sq_nonneg _)
      nlinarith [hMinv4NN]
    have hC0Y : HasSubJetAtZero U m a ((2 * B) ^ 4 / Real.pi ^ 2) (fun p : ℝ × ℝ => c₀ * p.2) :=
      (hConstMulJet (c := c₀) zero_le_one (hCoordYJet m a)).mono le_rfl le_rfl
        (by rw [abs_of_nonneg hc₀NN, mul_one]; exact hc₀Hi)
    have hSumFW := (hFyJet m a (by omega)).add hU h0 m a (hWyJet m a (by omega))
    have hSqF := ((hFyJet m a (by omega)).mul hU h0 m a hMWPos.le hMWPos.le (hFyJet m a (by omega))).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hMWPos.le) hMWPos.le)
    have hSqW := ((hWyJet m a (by omega)).mul hU h0 m a hMWPos.le hMWPos.le (hWyJet m a (by omega))).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hMWPos.le) hMWPos.le)
    have hSqSum := hSqF.add hU h0 m a hSqW
    have hP1 := (hC0Y.mul hU h0 m a (by positivity) (by positivity) hSumFW).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) (by positivity))
    have hP2 := (hP1.mul hU h0 m a (by positivity) (by positivity) hSqSum).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) (by positivity))
    have hP3 := (hP2.mul hU h0 m a (by positivity) hMinv4NN hInvF).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) hMinv4NN)
    have hP4 := (hP3.mul hU h0 m a (by positivity) hMinv4NN hInvW).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) hMinv4NN)
    have hP5 := ((hFyyJet m a (by omega)).mul hU h0 m a hMWPos.le (by positivity) hP4).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hMWPos.le) (by positivity))
    have hT2 := (hConstMulJet (c := Real.pi ^ 2) (by positivity) hP5).mono le_rfl le_rfl (by
      rw [abs_of_pos (sq_pos_of_pos Real.pi_pos)])
    have hAll : HasSubJetAtZero U m a M_R1 _ :=
      (hT1.sub hU h0 hT2).mono le_rfl le_rfl (by dsimp only [M_R1, M_inv4, M_invF]; linarith)
    refine hAll.congr hU h0 fun p _ => by dsimp only [RTld₁]; ring
  have hSyJetAll (m a : ℕ) (hm : m + 1 < K) : HasSubJetAtZero U m a M_S_all (iterPartial STld [true]) := by
    refine ⟨iterPartial_contDiffOn hU [true] (hSCD.of_le (by exact_mod_cast (show m + 1 ≤ K by omega))), fun β hβ _ => ?_⟩
    rw [← iterPartial_append]
    exact hSJetInd K (β ++ [true]) (by simp) (by simp; omega)
      ((List.count_le_length).trans (by simp; omega))
  have hA1Jet (m a : ℕ) (hm : m + 2 ≤ K) : HasSubJetAtZero U m a M_coeff1 A₁ := by
    have hInvS := hInv4Of m a (by omega) (hMSPos K).le (hSyJetAll m a (by omega)) hSyLo
    exact (hConstMulJet (c := Real.pi ^ 2) hMinvS4NN hInvS).mono le_rfl le_rfl (by
      rw [abs_of_pos (sq_pos_of_pos Real.pi_pos)])
  have hA2Jet (m a : ℕ) (hm : m + 2 ≤ K) : HasSubJetAtZero U m a M_coeff2 A₂ := by
    have hmK : m ≤ K := by omega
    have hPow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hmK
    have hS0 := hSyJetAll m a (by omega)
    have hW0 := hWyJet m a (by omega)
    have hInvS := hInv4Of m a hmK (hMSPos K).le hS0 hSyLo
    have hInvW := hInv4Of m a hmK hMWPos.le hW0 hWyLo
    have hMSallNN : 0 ≤ M_S_all := (hMSPos K).le
    have hSumSW := hS0.add hU h0 m a hW0
    have hSqS := (hS0.mul hU h0 m a hMSallNN hMSallNN hS0).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hMSallNN) hMSallNN)
    have hSqW := (hW0.mul hU h0 m a hMWPos.le hMWPos.le hW0).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hMWPos.le) hMWPos.le)
    have hSqSum := hSqS.add hU h0 m a hSqW
    have hP1 := (hSumSW.mul hU h0 m a (by positivity) (by positivity) hSqSum).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) (by positivity))
    have hP2 := (hP1.mul hU h0 m a (by positivity) hMinvS4NN hInvS).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) hMinvS4NN)
    have hP3 := (hP2.mul hU h0 m a (by positivity) hMinv4NN hInvW).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) hMinv4NN)
    have hP4 := ((hWyyJet m a (by omega)).mul hU h0 m a hMWPos.le (by positivity) hP3).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hMWPos.le) (by positivity))
    have hAll : HasSubJetAtZero U m a M_coeff2 _ := (hConstMulJet (c := Real.pi ^ 2) (by positivity) hP4).mono le_rfl le_rfl (by
      rw [abs_of_pos (sq_pos_of_pos Real.pi_pos)])
    refine hAll.congr hU h0 fun p _ => by dsimp only [A₂]; ring
  -- Helper: `iterPartial DTld β 0 = 0` whenever `β.count false ≤ 1` and `β.length < K`!
  have hDZeroLow (β : List Bool) (hβK : β.length < K) (hfa : β.count false ≤ 1) :
      iterPartial DTld β 0 = 0 := by
    have hSubEq : iterPartial DTld β 0 = iterPartial STld β 0 - iterPartial WTld β 0 := by
      have hGen : ∀ (γ : List Bool), γ.length ≤ K →
          Set.EqOn (iterPartial DTld γ) (fun p => iterPartial STld γ p - iterPartial WTld γ p) U := by
        intro γ; induction γ with
        | nil => intro _ _ _; rfl
        | cons b γ ih =>
          intro hγ p hp
          have hEv := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) (ih (by simp at hγ; omega))
          have hS1 : ContDiffOn ℝ ((1 : ℕ) + (γ.length : ℕ)) STld U :=
            hSCD.of_le (by exact_mod_cast (show 1 + γ.length ≤ K by simp at hγ; omega))
          have hW1 : ContDiffOn ℝ ((1 : ℕ) + (γ.length : ℕ)) WTld U :=
            hWCD.of_le (by exact_mod_cast (show 1 + γ.length ≤ K by simp at hγ; omega))
          have hSD := ((iterPartial_contDiffOn hU γ hS1).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
          have hWD := ((iterPartial_contDiffOn hU γ hW1).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
          dsimp only [iterPartial_cons]
          rw [hEv.fderiv_eq,
            show (fun q => iterPartial STld γ q - iterPartial WTld γ q) = iterPartial STld γ - iterPartial WTld γ from rfl,
            (hSD.hasFDerivAt.sub hWD.hasFDerivAt).fderiv]
          rfl
      exact hGen β hβK.le h0
    rw [hSubEq, sub_eq_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfa with hc0 | hc1
    · have hP : β.Perm (List.replicate β.length true) := by
        rw [List.perm_iff_count]; intro x; cases x
        · simp [hc0, List.count_replicate]
        · have hSum := hBoolCount β
          simp [List.count_replicate]; omega
      rw [iterPartial_perm hU hP (hSCD.of_le (by exact_mod_cast hβK.le)) h0,
        iterPartial_perm hU hP (hWCD.of_le (by exact_mod_cast hβK.le)) h0]
      change iterPartial STld (List.replicate β.length true) ((0 : ℝ), (0 : ℝ)) =
        iterPartial WTld (List.replicate β.length true) ((0 : ℝ), (0 : ℝ))
      rw [iterPartial_replicate_true hU β.length (hSCD.of_le (by exact_mod_cast hβK.le)) h0,
        iterPartial_replicate_true hU β.length (hWCD.of_le (by exact_mod_cast hβK.le)) h0]
      exact hMatch0 ⟨β.length, hβK⟩
    · have hP : β.Perm (List.replicate (β.length - 1) true ++ [false]) := by
        rw [List.perm_iff_count]; intro x; cases x
        · simp [hc1, List.count_replicate]
        · have hSum := hBoolCount β
          simp [List.count_replicate]; omega
      rw [iterPartial_perm hU hP (hSCD.of_le (by exact_mod_cast hβK.le)) h0,
        iterPartial_perm hU hP (hWCD.of_le (by exact_mod_cast hβK.le)) h0]
      change iterPartial STld (List.replicate (β.length - 1) true ++ [false]) ((0 : ℝ), (0 : ℝ)) =
        iterPartial WTld (List.replicate (β.length - 1) true ++ [false]) ((0 : ℝ), (0 : ℝ))
      rw [iterPartial_replicate_true_false hU (β.length - 1) (hSCD.of_le (by exact_mod_cast (show (β.length - 1) + 1 ≤ K by omega))) h0,
        iterPartial_replicate_true_false hU (β.length - 1) (hWCD.of_le (by exact_mod_cast (show (β.length - 1) + 1 ≤ K by omega))) h0]
      exact hMatch1 ⟨β.length - 1, by omega⟩
  -- Check `iterPartial DTld β 0 = 0` for all `β.length ≤ 2`!
  have hDZero2 (β : List Bool) (hβ2 : β.length ≤ 2) : iterPartial DTld β 0 = 0 := by
    by_cases hfa : β.count false ≤ 1
    · exact hDZeroLow β (by omega) hfa
    · push_neg at hfa
      have hEqFF : β = [false, false] := by
        rcases β with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨_, _⟩⟩⟩
        · simp at hfa
        · cases b₁ <;> simp at hfa
        · cases b₁ <;> cases b₂ <;> simp at hfa ⊢
        · simp at hβ2
      rw [hEqFF, hDttEq h0]; dsimp only
      have hDy0 : iterPartial DTld [true] 0 = 0 := hDZeroLow [true] (by simp; omega) (by simp)
      have hDyy0 : iterPartial DTld [true, true] 0 = 0 := hDZeroLow [true, true] (by simp; omega) (by simp)
      have hR10 : RTld₁ 0 = 0 := by
        dsimp only [RTld₁]
        have hWy0 : iterPartial WTld [true] 0 = -c_y := by
          rw [hWyEq h0]; dsimp only
          rw [iterPartial_true_eq hU (hFCD.of_le (by norm_cast; omega)) h0]
          dsimp only [c_y]; simp
        rw [hWy0]
        dsimp only [c₀]; simp only [Prod.snd_zero, mul_zero, zero_mul, sub_zero]
        field_simp [hcyPos.ne', Real.pi_ne_zero]; ring
      rw [hDy0, hDyy0, hR10]; ring
  -- Induction on `a`: `|iterPartial DTld β 0| ≤ M_D a * δTld` for all `β.length < K`, `β.count false ≤ a`!
  have hDInd : ∀ (a : ℕ), ∀ β : List Bool, β.length < K → β.count false ≤ a →
      |iterPartial DTld β 0| ≤ M_D a * δTld := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro β hβK hfa
      by_cases ha2 : β.count false ≤ 1
      · rw [hDZeroLow β hβK ha2, abs_zero]
        exact mul_nonneg (hMDPos a).le hδNN
      · push_neg at ha2
        let a_prev := a - 1
        have haEq : a = a_prev + 1 := by omega
        let β' : List Bool := List.replicate (β.count false - 2) false ++ List.replicate (β.count true) true
        have hP : β.Perm (β' ++ [false, false]) := by
          rw [List.perm_iff_count]; intro x; cases x <;> simp [β', List.count_replicate] <;> omega
        have hLenβ' : β'.length = β.length - 2 := by
          have hSum := hBoolCount β
          simp [β']; omega
        have hCntβ' : β'.count false ≤ a_prev := by simp [β', List.count_replicate]; omega
        have hβ'K : β'.length + 2 ≤ K := by omega
        rw [iterPartial_perm hU hP (hDCD.of_le (by exact_mod_cast hβK.le)) h0, iterPartial_append,
          iterPartial_congr_of_eqOn hU hDttEq β' h0]
        have hDyJ : HasSubJetAtZero U β'.length a_prev (M_D a_prev * δTld) (iterPartial DTld [true]) := by
          refine ⟨iterPartial_contDiffOn hU [true] (hDCD.of_le (by exact_mod_cast (show β'.length + 1 ≤ K by omega))), fun γ hγ hgc => ?_⟩
          rw [← iterPartial_append]
          exact ih a_prev (by omega) (γ ++ [true]) (by simp; omega) (by simp; omega)
        have hDyyJ : HasSubJetAtZero U β'.length a_prev (M_D a_prev * δTld) (iterPartial DTld [true, true]) := by
          refine ⟨iterPartial_contDiffOn hU [true, true] (hDCD.of_le (by exact_mod_cast (show β'.length + 2 ≤ K by omega))), fun γ hγ hgc => ?_⟩
          rw [← iterPartial_append]
          exact ih a_prev (by omega) (γ ++ [true, true]) (by simp; omega) (by simp; omega)
        have hPow : (2 : ℝ) ^ β'.length ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
        have hT1 := (((hA1Jet β'.length a_prev hβ'K).mul hU h0 β'.length a_prev hMcoeff1NN
          (mul_nonneg (hMDPos a_prev).le hδNN) hDyyJ).neg hU h0 β'.length a_prev).mono le_rfl le_rfl
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hMcoeff1NN)
            (mul_nonneg (hMDPos a_prev).le hδNN))
        have hT2 := ((hA2Jet β'.length a_prev hβ'K).mul hU h0 β'.length a_prev hMcoeff2NN
          (mul_nonneg (hMDPos a_prev).le hδNN) hDyJ).mono le_rfl le_rfl
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hMcoeff2NN)
            (mul_nonneg (hMDPos a_prev).le hδNN))
        have hT3 := (hConstMulJet (c := δTld) hMR1NN (hR1Jet β'.length a_prev hβ'K)).mono le_rfl le_rfl
          (by rw [abs_of_nonneg hδNN, mul_comm])
        have hAll := (hT1.add hU h0 β'.length a_prev hT2).sub hU h0 hT3
        have hRes := hAll.2 β' le_rfl hCntβ'
        rw [haEq]
        refine hRes.trans ?_
        have hAlg : (2 : ℝ) ^ K * M_coeff1 * (M_D a_prev * δTld) + (2 : ℝ) ^ K * M_coeff2 * (M_D a_prev * δTld) +
            M_R1 * δTld = ((2 : ℝ) ^ K * M_coeff1 * M_D a_prev + (2 : ℝ) ^ K * M_coeff2 * M_D a_prev + M_R1) * δTld := by
          ring
        rw [hAlg]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδNN
  exact ⟨hDZero2, fun β hβK => hDInd K β hβK ((List.count_le_length).trans hβK.le)⟩

set_option maxHeartbeats 1600000 in
/-- **Main Export of `BridgeTileSupersolution.lean`:**
For any regularity bound `B ≥ 2`, there exist universal constants `c₀, r_t, r_y, C_S > 0` and
threshold `N₀ ≥ 2` (depending ONLY on `B`) such that for any `N ≥ N₀`, scale `L ∈ [B⁻¹, N^{1/4000}]`,
smooth inverse-height PDE solution `F` on an open set `Ω ⊇ [0, L⁻¹] × [a, b]` (`ContDiffOn ℝ 36 F Ω`,
`-F_y ∈ [B⁻¹, B]`, `‖iteratedFDeriv ℝ k F p‖ ≤ B * L^(k - 1)` for `1 ≤ k ≤ 36`), and any tile center
`(t₀, y₀) ∈ [0, L⁻¹] × [a, b]`, setting `δ = N^{-(91/100)} * L²`, `τ_tile = N^{-(3/100)} * L⁻¹`,
`c_y = -F_y(t₀, y₀)`, `σ_tile = (π / c_y²) * τ_tile`:
there exist a compactly supported positive probability density `ρ₀` on `[a_box, b_box]` and a smooth
subordinated inverse-height PDE solution `S` (with all outputs of
`exists_subordinated_inverseHeight_matching_cauchyJet 35`) such that:
1. `τ_tile ≤ (r_t / 4) * L⁻¹` and `σ_tile ≤ (r_y / 4) * L⁻¹`, AND
2. **Uniform tile approximation:** for all `(Δt, Δy)` with `|Δt| ≤ τ_tile`, `|Δy| ≤ σ_tile`, and
   `(t₀ + Δt, y₀ + Δy) ∈ Ω`:
   `|S (τs + Δt, y_star + Δy) - tileLocalSuper F L δ τ_tile c_y t₀ y₀ (t₀ + Δt, y₀ + Δy)| ≤ (1 / 100) * δ * τ_tile ^ 2`. -/
theorem exists_tile_subordinated_matching {B : ℝ} (hB : 2 ≤ B) :
    let K : ℕ := 35
    ∃ (c₀ r_t r_y C_S : ℝ) (N₀ : ℕ),
      0 < c₀ ∧ c₀ ≤ 1 / (8 * (2 * B)) ∧ 0 < r_t ∧ r_t ≤ c₀ / 2 ∧ 0 < r_y ∧ 0 < C_S ∧ 2 ≤ N₀ ∧
      ∀ {L a b t₀ y₀ : ℝ} {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} (N : ℕ),
        N₀ ≤ N →
        B⁻¹ ≤ L → L ≤ (N : ℝ) ^ ((1 : ℝ) / 4000) →
        IsOpen Ω → Icc (0 : ℝ) L⁻¹ ×ˢ Icc a b ⊆ Ω →
        t₀ ∈ Icc (0 : ℝ) L⁻¹ → y₀ ∈ Icc a b →
        ContDiffOn ℝ 36 F Ω →
        (∀ p ∈ Ω, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ Ω, B⁻¹ ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ B) →
        (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ Ω, ‖iteratedFDeriv ℝ k F p‖ ≤ B * L ^ (k - 1)) →
        let δ : ℝ := (N : ℝ) ^ (-(91 / 100 : ℝ)) * L ^ 2
        let τ_tile : ℝ := (N : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹
        let c_y : ℝ := -inverseHeightPartialY F (t₀, y₀)
        let σ_tile : ℝ := (Real.pi / c_y ^ 2) * τ_tile
        let W : ℝ × ℝ → ℝ := tileLocalSuper F L δ τ_tile c_y t₀ y₀
        let x_star : ℝ := W (t₀, y₀)
        let ρs : ℝ := c_y⁻¹
        let us : ℝ := -deriv (fun t : ℝ => W (t, y₀)) t₀
        let τs : ℝ := c₀ * L⁻¹
        let η : ℝ := Real.pi * τs * ρs
        let x_c : ℝ := x_star + τs * us
        let ws : ℂ := (x_c : ℂ) + (η : ℂ) * Complex.I
        τ_tile ≤ (r_t / 4) * L⁻¹ ∧ σ_tile ≤ (r_y / 4) * L⁻¹ ∧
        ∃ (ρ₀ : ℝ → ℝ) (a_box b_box : ℝ) (S : ℝ × ℝ → ℝ),
          a_box < x_c ∧ x_c < b_box ∧ b_box - a_box = ρs⁻¹ ∧
          ContinuousOn ρ₀ (Icc a_box b_box) ∧
          Measurable ρ₀ ∧
          (∀ ξ ∈ Icc a_box b_box, ρs / 2 ≤ ρ₀ ξ ∧ ρ₀ ξ ≤ 3 / 2 * ρs) ∧
          (∀ ξ, ξ ∉ Icc a_box b_box → ρ₀ ξ = 0) ∧
          (∫ ξ : ℝ, ρ₀ ξ = 1) ∧
          (let μ₀ : Measure ℝ := volume.withDensity (fun ξ => ENNReal.ofReal (ρ₀ ξ))
           IsProbabilityMeasure μ₀ ∧
           stieltjesTransform μ₀ ws = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I ∧
           (∀ w ∈ Metric.ball ws (η / 2), 0 < w.im ∧ τs * ‖deriv (stieltjesTransform μ₀) w‖ ≤ 1 / 4) ∧
           ∀ [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ ≠ 0) (hτsPos : 0 < τs),
             let y_star : ℝ := (semicircleFreeConvolutionMeasure μ₀ hμ₀ hτsPos).real (Ioi x_star)
             let Ω_S : Set (ℝ × ℝ) :=
               Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹) ×ˢ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹)
             S (τs, y_star) = x_star ∧
             ContDiffOn ℝ (⊤ : ℕ∞) S Ω_S ∧
             (∀ p ∈ Ω_S, (4 * B)⁻¹ ≤ -inverseHeightPartialY S p ∧ -inverseHeightPartialY S p ≤ 4 * B) ∧
             (∀ p ∈ Ω_S, ∀ (hp1 : 0 < p.1),
               (semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1).real (Ioi (S p)) = p.2) ∧
             (∀ (Δt Δy : ℝ), |Δt| ≤ (r_t / 4) * L⁻¹ → |Δy| ≤ (r_y / 4) * L⁻¹ →
               ∀ u ∈ Icc (0 : ℝ) 1,
                 |iteratedDeriv 1 (fun t : ℝ => S (τs + t * Δt, y_star + t * Δy)) u| ≤
                   C_S * L⁻¹ * (L * max |Δt| |Δy|)) ∧
             (∀ Δt Δy : ℝ, |Δt| ≤ τ_tile → |Δy| ≤ σ_tile →
               (∀ u ∈ Icc (0 : ℝ) 1, (t₀ + u * Δt, y₀ + u * Δy) ∈ Ω) →
               |S (τs + Δt, y_star + Δy) - W (t₀ + Δt, y₀ + Δy)| ≤ (1 / 100 : ℝ) * δ * τ_tile ^ 2)) := by
  intro K
  have hBPos : 0 < B := by linarith
  have h2B : 2 ≤ 2 * B := by linarith
  -- Obtain subordinated Cauchy-jet matching at parameter `2 * B` and order `K = 35`!
  obtain ⟨c₀, r_t, r_y, C_S, hc₀Pos, hc₀Le, hrtPos, hrtLe, hryPos, hCSPos, hSubMatch⟩ :=
    exists_subordinated_inverseHeight_matching_cauchyJet K (by omega) h2B
  obtain ⟨C_jet, hCjetPos, hUnitJet⟩ := unit_scale_tile_jet_error K (by omega) hB
  -- Choose threshold `N₀` depending ONLY on `(B, r_t, r_y, C_S, C_jet)`!
  let C_σ : ℝ := max 1 (Real.pi * B ^ 2)
  have hCσPos : 0 < C_σ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCσGe1 : 1 ≤ C_σ := le_max_left _ _
  let C_low : ℝ := (∑ k ∈ Finset.range K, ((2 * C_σ) ^ k * C_jet) / (k.factorial : ℝ)) * C_σ
  let C_rem : ℝ := ((C_S + (2 : ℝ) ^ K * (2 * B)) * C_σ ^ K) * B / (K.factorial : ℝ)
  let M_req : ℝ := max (max (max (4 / r_t) (4 * C_σ / r_y)) (max (200 * C_low + 1) (200 * C_rem + 1)))
    (max (32 * B ^ 5 + 1) (max (2 * C_σ) 2))
  have hMreqPos : 0 < M_req := by
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  -- Pick `N₀ : ℕ` so that `N₀ ≥ 2` and `N₀ ^ (3 / 100) ≥ M_req` (using `Nat.ceil (M_req ^ 40) + 2`)!
  let N₀ : ℕ := max 2 (Nat.ceil (M_req ^ (40 : ℕ)) + 1)
  have hN0Ge2 : 2 ≤ N₀ := le_max_left _ _
  refine ⟨c₀, r_t, r_y, C_S, N₀, hc₀Pos, hc₀Le, hrtPos, hrtLe, hryPos, hCSPos, hN0Ge2, ?_⟩
  intro L a b t₀ y₀ Ω F N hNN0 hL hLLe hΩOpen hRectΩ ht₀ hy₀ hFCD hFPDE hFSlope hFDeriv
  intro δ τ_tile c_y σ_tile W x_star ρs us τs η x_c ws
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hBPos) hL
  have hNPos : (0 : ℝ) < (N : ℝ) := by have : 2 ≤ N := hN0Ge2.trans hNN0; positivity
  have hNGe1 : (1 : ℝ) ≤ (N : ℝ) := by have : 2 ≤ N := hN0Ge2.trans hNN0; exact_mod_cast (by omega : 1 ≤ N)
  have hN_pow : M_req ≤ (N : ℝ) ^ ((3 : ℝ) / 100) := by
    have hM1 : 1 ≤ M_req :=
      le_trans (by norm_num) ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hNGeM40 : M_req ^ (40 : ℕ) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (M_req ^ (40 : ℕ)) ≤ N := (le_of_lt (Nat.lt_succ_self _)).trans
        ((le_max_right 2 _).trans hNN0)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hPow40 : (M_req ^ (40 : ℕ)) ^ ((3 : ℝ) / 100) ≤ (N : ℝ) ^ ((3 : ℝ) / 100) :=
      Real.rpow_le_rpow (by positivity) hNGeM40 (by norm_num)
    have hEq : (M_req ^ (40 : ℕ)) ^ ((3 : ℝ) / 100) = M_req ^ ((120 : ℝ) / 100) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMreqPos.le]; norm_num
    have hGeM : M_req ≤ M_req ^ ((120 : ℝ) / 100) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 : ℝ) ≤ 120 / 100)
    exact hGeM.trans (hEq ▸ hPow40)
  have hp0Ω : (t₀, y₀) ∈ Ω := hRectΩ ⟨ht₀, hy₀⟩
  have hcyLo : B⁻¹ ≤ c_y := (hFSlope (t₀, y₀) hp0Ω).1
  have hcyHi : c_y ≤ B := (hFSlope (t₀, y₀) hp0Ω).2
  have hcyPos : 0 < c_y := lt_of_lt_of_le (inv_pos.mpr hBPos) hcyLo
  have hσRatio : Real.pi / c_y ^ 2 ≤ C_σ := by
    have h1 : (B ^ 2)⁻¹ ≤ c_y ^ 2 := by rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hcyLo 2
    calc Real.pi / c_y ^ 2 ≤ Real.pi / (B ^ 2)⁻¹ :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h1
      _ = Real.pi * B ^ 2 := by rw [div_inv_eq_mul]
      _ ≤ C_σ := le_max_right _ _
  have hτN : (N : ℝ) ^ (-(3 / 100 : ℝ)) ≤ M_req⁻¹ := by
    rw [Real.rpow_neg hNPos.le]
    exact inv_anti₀ hMreqPos hN_pow
  have hτTileLe : τ_tile ≤ (r_t / 4) * L⁻¹ := by
    dsimp only [τ_tile]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hLPos.le)
    have h1 : 4 / r_t ≤ M_req := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    calc (N : ℝ) ^ (-(3 / 100 : ℝ)) ≤ M_req⁻¹ := hτN
      _ ≤ (4 / r_t)⁻¹ := inv_anti₀ (by positivity) h1
      _ = r_t / 4 := by field_simp [hrtPos.ne']
  have hσTileLe : σ_tile ≤ (r_y / 4) * L⁻¹ := by
    dsimp only [σ_tile, τ_tile]
    have h1 : 4 * C_σ / r_y ≤ M_req := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    calc (Real.pi / c_y ^ 2) * ((N : ℝ) ^ (-(3 / 100 : ℝ)) * L⁻¹)
        ≤ C_σ * (M_req⁻¹ * L⁻¹) :=
          mul_le_mul hσRatio (mul_le_mul_of_nonneg_right hτN (inv_nonneg.mpr hLPos.le)) (by positivity) hCσPos.le
      _ ≤ C_σ * ((4 * C_σ / r_y)⁻¹ * L⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h1) (inv_nonneg.mpr hLPos.le)) hCσPos.le
      _ = (r_y / 4) * L⁻¹ := by field_simp [hCσPos.ne', hryPos.ne', hLPos.ne']
  -- Size of unit-scale `δTld := δ * L⁻¹ = N^{-(91/100)} * L ≤ N^{-(91/100) + 1/4000} ≤ N^{-(3/100)} ≤ 1 / (32 * B^5)`!
  let δTld : ℝ := δ * L⁻¹
  have hδPos : 0 < δ := by dsimp only [δ]; positivity
  have hδTldPos : 0 < δTld := by dsimp only [δTld]; positivity
  have hδTldSmall : δTld ≤ 1 / (32 * B ^ 5) := by
    have h1 : δTld ≤ (N : ℝ) ^ (-(3 / 100 : ℝ)) := by
      dsimp only [δTld, δ]
      rw [show (N : ℝ) ^ (-(91 / 100 : ℝ)) * L ^ 2 * L⁻¹ = (N : ℝ) ^ (-(91 / 100 : ℝ)) * L by
        field_simp [hLPos.ne']]
      calc (N : ℝ) ^ (-(91 / 100 : ℝ)) * L
          ≤ (N : ℝ) ^ (-(91 / 100 : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4000) :=
            mul_le_mul_of_nonneg_left hLLe (Real.rpow_nonneg hNPos.le _)
        _ = (N : ℝ) ^ (-(91 / 100 : ℝ) + 1 / 4000) := (Real.rpow_add hNPos _ _).symm
        _ ≤ (N : ℝ) ^ (-(3 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hNGe1 (by norm_num)
    have h2 : 32 * B ^ 5 ≤ M_req :=
      (by linarith : 32 * B ^ 5 ≤ 32 * B ^ 5 + 1).trans ((le_max_left _ _).trans (le_max_right _ _))
    calc δTld ≤ (N : ℝ) ^ (-(3 / 100 : ℝ)) := h1
      _ ≤ M_req⁻¹ := hτN
      _ ≤ (32 * B ^ 5)⁻¹ := inv_anti₀ (by positivity) h2
      _ = 1 / (32 * B ^ 5) := (one_div _).symm
  -- Construct Cauchy `K`-jet `(w0_jet, w1_jet)` of `W` at `(t₀, y₀)` and verify bounds for `2 * B`!
  let w0_jet : Fin K → ℝ := fun j => iteratedDeriv j.val (fun y : ℝ => W (t₀, y)) y₀
  let w1_jet : Fin K → ℝ := fun j => iteratedDeriv j.val (fun y : ℝ => deriv (fun t : ℝ => W (t, y)) t₀) y₀
  have hWCD : ContDiffOn ℝ 36 W Ω := by
    have hPoly : ContDiff ℝ 36 (fun p : ℝ × ℝ =>
        δ * p.1 * (L⁻¹ - p.1) + (1 / 2 : ℝ) * δ * τ_tile ^ 2 +
          tileQuadTilt c_y δ τ_tile (p.1 - t₀) (p.2 - y₀)) := by
      unfold tileQuadTilt
      fun_prop
    exact (hFCD.add hPoly.contDiffOn).congr fun p _ => by
      dsimp only [W, tileLocalSuper, tileGlobalSuper]; ring
  have hw00 : w0_jet ⟨0, by omega⟩ = x_star := by simp [w0_jet, x_star]
  have hw01Eq : w0_jet ⟨1, by omega⟩ = -c_y := by
    dsimp only [w0_jet, c_y, inverseHeightPartialY]
    rw [iteratedDeriv_one]
    have hFD : HasDerivAt (fun y : ℝ => F (t₀, y)) (deriv (fun y : ℝ => F (t₀, y)) y₀) y₀ :=
      (((hFCD.contDiffAt (hΩOpen.mem_nhds hp0Ω)).comp y₀
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    have hQ : HasDerivAt (fun y : ℝ => δ * t₀ * (L⁻¹ - t₀) + (1 / 2 : ℝ) * δ * τ_tile ^ 2 +
        tileQuadTilt c_y δ τ_tile (t₀ - t₀) (y - y₀)) 0 y₀ := by
      have h1 := ((((hasDerivAt_const y₀ ((t₀ - t₀) ^ 2)).add
        ((((hasDerivAt_id' y₀).sub_const y₀).pow 2).const_mul (c_y ^ 4 / Real.pi ^ 2))).const_mul
        ((1 / 2 : ℝ) * δ)).sub_const ((1 / 4 : ℝ) * δ * τ_tile ^ 2)).const_add
        (δ * t₀ * (L⁻¹ - t₀) + (1 / 2 : ℝ) * δ * τ_tile ^ 2)
      convert h1 using 1
      · funext y
        simp only [tileQuadTilt, Pi.add_apply, Pi.pow_apply, sub_self, zero_pow, OfNat.ofNat_ne_zero, id_eq] <;> ring
      · norm_num
    have hW1 := hFD.add hQ
    have hFun : (fun y : ℝ => W (t₀, y)) = (fun y => F (t₀, y)) + fun y =>
        (δ * t₀ * (L⁻¹ - t₀) + (1 / 2 : ℝ) * δ * τ_tile ^ 2 + tileQuadTilt c_y δ τ_tile (t₀ - t₀) (y - y₀)) := by
      funext y; dsimp only [W, tileLocalSuper, tileGlobalSuper, Pi.add_apply]; ring
    rw [hFun, hW1.deriv, add_zero, neg_neg]
  have hw01Lo : (2 * B)⁻¹ ≤ -w0_jet ⟨1, by omega⟩ := by
    rw [hw01Eq, neg_neg]
    exact (inv_anti₀ hBPos (by linarith : B ≤ 2 * B)).trans hcyLo
  have hw01Hi : -w0_jet ⟨1, by omega⟩ ≤ 2 * B := by
    rw [hw01Eq, neg_neg]; linarith
  have hw0Bd (j : Fin K) (hj : 1 ≤ j.val) : |w0_jet j| ≤ (2 * B) * L ^ (j.val - 1) := by
    have hFDerivJ : |iteratedDeriv j.val (fun y : ℝ => F (t₀, y)) y₀| ≤ B * L ^ (j.val - 1) := by
      rw [← iterPartial_replicate_true hΩOpen j.val (hFCD.of_le (by norm_cast; omega)) hp0Ω]
      have hNorm := abs_iterPartial_le_norm_iteratedFDeriv hΩOpen (List.replicate j.val true)
        (hFCD.of_le (by norm_cast; simp; omega)) (t₀, y₀) hp0Ω
      rw [List.length_replicate] at hNorm
      exact hNorm.trans (hFDeriv j.val hj (by omega) (t₀, y₀) hp0Ω)
    -- `W(t₀, y) = F(t₀, y) + const + (1/2) δ (c_y⁴ / π²) (y - y₀)²`:
    let cQ : ℝ := (1 / 2 : ℝ) * δ * (c_y ^ 4 / Real.pi ^ 2)
    have hSplit : (fun y : ℝ => W (t₀, y)) = fun y : ℝ => F (t₀, y) +
        ((δ * t₀ * (L⁻¹ - t₀) + (1 / 4 : ℝ) * δ * τ_tile ^ 2) + cQ * (y - y₀) ^ 2) := by
      funext y; dsimp only [W, tileLocalSuper, tileGlobalSuper, tileQuadTilt, cQ]; ring
    have hFCDy : ContDiffAt ℝ j.val (fun y : ℝ => F (t₀, y)) y₀ :=
      ((hFCD.of_le (by norm_cast; omega)).contDiffAt (hΩOpen.mem_nhds hp0Ω)).comp y₀
        (contDiffAt_const.prodMk contDiffAt_id)
    have hQDeriv : |iteratedDeriv j.val (fun y : ℝ =>
        (δ * t₀ * (L⁻¹ - t₀) + (1 / 4 : ℝ) * δ * τ_tile ^ 2) + cQ * (y - y₀) ^ 2) y₀| ≤ B * L ^ (j.val - 1) := by
      rcases j with ⟨jv, hjv⟩
      dsimp only at hj ⊢
      match jv with
      | 0 => omega
      | 1 =>
        rw [iteratedDeriv_one]
        have hD : HasDerivAt (fun y : ℝ => (δ * t₀ * (L⁻¹ - t₀) + (1 / 4 : ℝ) * δ * τ_tile ^ 2) + cQ * (y - y₀) ^ 2)
            (cQ * (2 * (y₀ - y₀) ^ 1 * 1)) y₀ :=
          (((hasDerivAt_id' y₀).sub_const y₀).pow 2 |>.const_mul cQ).const_add _
        rw [hD.deriv]; simp [hBPos.le]
      | 2 =>
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hD1 : deriv (fun y : ℝ => (δ * t₀ * (L⁻¹ - t₀) + (1 / 4 : ℝ) * δ * τ_tile ^ 2) + cQ * (y - y₀) ^ 2) =
            fun y => 2 * cQ * (y - y₀) := by
          ext y
          have hD : HasDerivAt (fun z : ℝ => (δ * t₀ * (L⁻¹ - t₀) + (1 / 4 : ℝ) * δ * τ_tile ^ 2) + cQ * (z - y₀) ^ 2)
              (cQ * (2 * (y - y₀) ^ 1 * 1)) y :=
            (((hasDerivAt_id' y).sub_const y₀).pow 2 |>.const_mul cQ).const_add _
          rw [hD.deriv]; ring
        rw [hD1]
        have hD2 : HasDerivAt (fun y : ℝ => 2 * cQ * (y - y₀)) (2 * cQ * 1) y₀ :=
          ((hasDerivAt_id' y₀).sub_const y₀).const_mul (2 * cQ)
        rw [hD2.deriv, mul_one, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
        have h2cQ : |2 * cQ| = δ * (c_y ^ 4 / Real.pi ^ 2) := by
          rw [abs_of_nonneg (by dsimp only [cQ]; positivity)]; dsimp only [cQ]; ring
        rw [h2cQ]
        have hcB : c_y ^ 4 / Real.pi ^ 2 ≤ 2 * B ^ 4 := by
          have h1 : c_y ^ 4 / Real.pi ^ 2 ≤ B ^ 4 / Real.pi ^ 2 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hcyPos.le hcyHi 4) (sq_nonneg _)
          refine h1.trans ?_
          rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
          have hPi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          nlinarith [hPi2, pow_nonneg hBPos.le 4]
        calc δ * (c_y ^ 4 / Real.pi ^ 2) = δTld * L * (c_y ^ 4 / Real.pi ^ 2) := by
              dsimp only [δTld]; field_simp [hLPos.ne']
          _ ≤ (1 / (32 * B ^ 5)) * L * (2 * B ^ 4) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hδTldSmall hLPos.le) hcB (by positivity) (by positivity)
          _ = (1 / (16 * B)) * L := by field_simp [hBPos.ne']; ring
          _ ≤ B * L := mul_le_mul_of_nonneg_right (by
              rw [div_le_iff₀ (by positivity)]; nlinarith [hB]) hLPos.le
      | m' + 3 =>
        have hZero : iteratedDeriv (m' + 3) (fun y : ℝ =>
            (δ * t₀ * (L⁻¹ - t₀) + (1 / 4 : ℝ) * δ * τ_tile ^ 2) + cQ * (y - y₀) ^ 2) y₀ = 0 := by
          rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
          have hD1 : deriv (fun y : ℝ => (δ * t₀ * (L⁻¹ - t₀) + (1 / 4 : ℝ) * δ * τ_tile ^ 2) + cQ * (y - y₀) ^ 2) =
              fun y => 2 * cQ * (y - y₀) := by
            ext y
            have hD : HasDerivAt (fun z : ℝ => (δ * t₀ * (L⁻¹ - t₀) + (1 / 4 : ℝ) * δ * τ_tile ^ 2) + cQ * (z - y₀) ^ 2)
                (cQ * (2 * (y - y₀) ^ 1 * 1)) y :=
              (((hasDerivAt_id' y).sub_const y₀).pow 2 |>.const_mul cQ).const_add _
            rw [hD.deriv]; ring
          have hD2 : deriv (fun y : ℝ => 2 * cQ * (y - y₀)) = fun _ => 2 * cQ := by
            ext y
            have hD : HasDerivAt (fun z : ℝ => 2 * cQ * (z - y₀)) (2 * cQ * 1) y :=
              ((hasDerivAt_id' y).sub_const y₀).const_mul (2 * cQ)
            rw [hD.deriv, mul_one]
          have hD3 : deriv (fun _ : ℝ => 2 * cQ) = fun _ => 0 := by ext y; exact deriv_const y _
          rw [hD1, hD2, hD3]
          have hZ0 : ∀ (m : ℕ), iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) y₀ = 0 := by
            intro m; induction m with
            | zero => simp
            | succ k ihk =>
              rw [iteratedDeriv_succ', show deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext fun _ => deriv_const _ _]
              exact ihk
          exact hZ0 m'
        rw [hZero, abs_zero]; positivity
    -- Combine `iteratedDeriv j (F + Q) = iteratedDeriv j F + iteratedDeriv j Q`:
    have hQCDy : ContDiffAt ℝ j.val (fun y : ℝ =>
        (δ * t₀ * (L⁻¹ - t₀) + (1 / 4 : ℝ) * δ * τ_tile ^ 2) + cQ * (y - y₀) ^ 2) y₀ :=
      contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow 2))
    dsimp only [w0_jet]
    rw [hSplit, show (fun y : ℝ => F (t₀, y) +
        ((δ * t₀ * (L⁻¹ - t₀) + (1 / 4 : ℝ) * δ * τ_tile ^ 2) + cQ * (y - y₀) ^ 2)) =
        (fun y : ℝ => F (t₀, y)) + (fun y : ℝ => (δ * t₀ * (L⁻¹ - t₀) + (1 / 4 : ℝ) * δ * τ_tile ^ 2) + cQ * (y - y₀) ^ 2) from rfl,
      iteratedDeriv_add hFCDy hQCDy]
    calc |iteratedDeriv j.val (fun y => F (t₀, y)) y₀ + _|
        ≤ |iteratedDeriv j.val (fun y => F (t₀, y)) y₀| + |_| := abs_add_le _ _
      _ ≤ B * L ^ (j.val - 1) + B * L ^ (j.val - 1) := add_le_add hFDerivJ hQDeriv
      _ = 2 * B * L ^ (j.val - 1) := by ring
  have hw1Bd (j : Fin K) : |w1_jet j| ≤ (2 * B) * L ^ j.val := by
    have hFDerivJ : |iteratedDeriv j.val (fun y : ℝ => deriv (fun t : ℝ => F (t, y)) t₀) y₀| ≤ B * L ^ j.val := by
      rw [← iterPartial_replicate_true_false hΩOpen j.val (hFCD.of_le (by norm_cast; omega)) hp0Ω]
      have hNorm := abs_iterPartial_le_norm_iteratedFDeriv hΩOpen (List.replicate j.val true ++ [false])
        (hFCD.of_le (by norm_cast; simp; omega)) (t₀, y₀) hp0Ω
      rw [List.length_append, List.length_replicate, List.length_singleton] at hNorm
      simpa only [Nat.add_sub_cancel] using hNorm.trans (hFDeriv (j.val + 1) (by omega) (by omega) (t₀, y₀) hp0Ω)
    have hEvT : (fun y : ℝ => deriv (fun t : ℝ => W (t, y)) t₀) =ᶠ[𝓝 y₀]
        (fun y : ℝ => deriv (fun t : ℝ => F (t, y)) t₀ + δ * (L⁻¹ - 2 * t₀)) := by
      have hOpenY : IsOpen {y : ℝ | (t₀, y) ∈ Ω} := hΩOpen.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hOpenY.mem_nhds hp0Ω] with y hy
      have hFCDt : ContDiffAt ℝ 36 (fun t : ℝ => F (t, y)) t₀ :=
        (hFCD.contDiffAt (hΩOpen.mem_nhds hy)).comp t₀ (contDiffAt_id.prodMk contDiffAt_const)
      have hFD := (hFCDt.differentiableAt (by simp)).hasDerivAt
      have hQD : HasDerivAt (fun t : ℝ => δ * t * (L⁻¹ - t) + (1 / 2 : ℝ) * δ * τ_tile ^ 2 +
          tileQuadTilt c_y δ τ_tile (t - t₀) (y - y₀)) (δ * (L⁻¹ - 2 * t₀)) t₀ := by
        have h1 : HasDerivAt (fun t : ℝ => δ * t * (L⁻¹ - t)) (δ * (L⁻¹ - 2 * t₀)) t₀ :=
          (((hasDerivAt_id' t₀).const_mul δ).mul ((hasDerivAt_const t₀ L⁻¹).sub (hasDerivAt_id' t₀))).congr_deriv
            (by dsimp only [Pi.sub_apply]; ring)
        have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * δ * τ_tile ^ 2 +
            tileQuadTilt c_y δ τ_tile (t - t₀) (y - y₀)) 0 t₀ := by
          unfold tileQuadTilt
          exact ((((((hasDerivAt_id' t₀).sub_const t₀).pow 2).add_const _).const_mul ((1 / 2 : ℝ) * δ)).sub_const _).const_add _ |>.congr_deriv (by ring)
        have h12 := h1.add h2
        rw [add_zero] at h12
        simpa only [Pi.add_def, add_assoc] using h12
      have hFun : (fun t : ℝ => W (t, y)) = (fun t => F (t, y)) + fun t => (δ * t * (L⁻¹ - t) +
          (1 / 2 : ℝ) * δ * τ_tile ^ 2 + tileQuadTilt c_y δ τ_tile (t - t₀) (y - y₀)) := by
        funext t; dsimp only [W, tileLocalSuper, tileGlobalSuper, Pi.add_apply]; ring
      rw [hFun, (hFD.add hQD).deriv]
    dsimp only [w1_jet]
    rw [Filter.EventuallyEq.iteratedDeriv_eq j.val hEvT]
    rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero =>
      simp only [iteratedDeriv_zero, pow_zero, mul_one] at hFDerivJ ⊢
      have hShift : |δ * (L⁻¹ - 2 * t₀)| ≤ B := by
        have hAbsT : |L⁻¹ - 2 * t₀| ≤ L⁻¹ := abs_le.mpr ⟨by linarith [ht₀.1, ht₀.2], by linarith [ht₀.1, ht₀.2]⟩
        rw [abs_mul, abs_of_pos hδPos]
        calc δ * |L⁻¹ - 2 * t₀| ≤ δ * L⁻¹ := mul_le_mul_of_nonneg_left hAbsT hδPos.le
          _ = δTld := rfl
          _ ≤ 1 / (32 * B ^ 5) := hδTldSmall
          _ ≤ B := by rw [div_le_iff₀ (by positivity)]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 5, hB]
      calc |deriv (fun t => F (t, y₀)) t₀ + δ * (L⁻¹ - 2 * t₀)|
          ≤ |deriv (fun t => F (t, y₀)) t₀| + |δ * (L⁻¹ - 2 * t₀)| := abs_add_le _ _
        _ ≤ B + B := add_le_add hFDerivJ hShift
        _ = 2 * B := by ring
    | succ jv' =>
      rw [iteratedDeriv_succ', show deriv (fun y : ℝ => deriv (fun t => F (t, y)) t₀ + δ * (L⁻¹ - 2 * t₀)) =
          deriv (fun y : ℝ => deriv (fun t => F (t, y)) t₀) by ext y; exact deriv_add_const _]
      rw [← iteratedDeriv_succ']
      exact hFDerivJ.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hLPos.le _))
  have hw10 : |w1_jet ⟨0, by omega⟩| ≤ 2 * B := by
    simpa only [pow_zero, mul_one] using hw1Bd ⟨0, by omega⟩
  -- Invoke `exists_subordinated_inverseHeight_matching_cauchyJet`!
  have hρsMatch : (-w0_jet ⟨1, by omega⟩)⁻¹ = ρs := by rw [hw01Eq, neg_neg]
  have husMatch : -w1_jet ⟨0, by omega⟩ = us := by simp [w1_jet, us]
  obtain ⟨ρ₀, a_box, b_box, S, haLt, hLtB, hBoxLen, hρCont, hρMeas, hρBds, hρOut, hρInt1,
      hProb, hm0Ws, hBall0, hSRest⟩ :=
    hSubMatch (inv_anti₀ hBPos (by linarith : B ≤ 2 * B) |>.trans hL)
      w0_jet w1_jet hw00 hw01Lo hw01Hi hw10 hw0Bd hw1Bd
  simp only [hρsMatch, husMatch] at haLt hLtB hBoxLen hρBds hm0Ws hBall0 hSRest
  refine ⟨hτTileLe, hσTileLe, ρ₀, a_box, b_box, S, haLt, hLtB, hBoxLen, hρCont, hρMeas, hρBds,
    hρOut, hρInt1, hProb, hm0Ws, hBall0, ?_⟩
  intro _ hμ₀ hτsPos y_star Ω_S
  obtain ⟨_, _, hS0, hSCD, hSProp, hSMatch0, hSMatch1, hSRay⟩ := hSRest hμ₀ hτsPos
  refine ⟨hS0, hSCD, fun p hp => ?_, fun p hp hp1 => (hSProp p hp).2.2.2.2 hp1, fun Δt Δy hΔt hΔy u hu => ?_, ?_⟩
  · have ⟨_, _, hLo, hHi, _⟩ := hSProp p hp
    exact ⟨by simpa only [show 2 * (2 * B) = 4 * B by ring] using hLo,
           by simpa only [show 2 * (2 * B) = 4 * B by ring] using hHi⟩
  · simpa only [pow_one] using hSRay 1 le_rfl (by omega) Δt Δy hΔt hΔy u hu
  -- Final step: prove `|S (τs + Δt, y_star + Δy) - W (t₀ + Δt, y₀ + Δy)| ≤ (1 / 100) * δ * τ_tile^2`!
  intro Δt Δy hΔt hΔy hSegΩ
  -- Rescale to unit coordinates around `0`!
  let FTld (q : ℝ × ℝ) : ℝ := L * (F (t₀ + L⁻¹ * q.1, y₀ + L⁻¹ * q.2) - F (t₀, y₀))
  let STld (q : ℝ × ℝ) : ℝ := L * (S (τs + L⁻¹ * q.1, y_star + L⁻¹ * q.2) - x_star)
  let c_b : ℝ := 1 - 2 * L * t₀
  let WTld (q : ℝ × ℝ) : ℝ := FTld q + δTld * (0 + c_b * q.1 - (1 / 2 : ℝ) * q.1 ^ 2 +
    (1 / 2 : ℝ) * (c_y ^ 4 / Real.pi ^ 2) * q.2 ^ 2)
  have hWTldEq (q : ℝ × ℝ) : WTld q = L * (W (t₀ + L⁻¹ * q.1, y₀ + L⁻¹ * q.2) - x_star) := by
    dsimp only [WTld, FTld, W, x_star, tileLocalSuper, tileGlobalSuper, tileQuadTilt, δTld, c_b]
    field_simp [hLPos.ne']; ring
  -- Define open neighborhood `U` of `0` inside both rescaled `Ω` and rescaled `Ω_S` with `|q.2| ≤ 1`:
  let U_F : Set (ℝ × ℝ) := {q : ℝ × ℝ | (t₀ + L⁻¹ * q.1, y₀ + L⁻¹ * q.2) ∈ Ω}
  let U_S : Set (ℝ × ℝ) := Ioo (-r_t) r_t ×ˢ Ioo (-r_y) r_y
  let U : Set (ℝ × ℝ) := U_F ∩ U_S ∩ {q : ℝ × ℝ | |q.2| < 1}
  have hUOpen : IsOpen U :=
    ((hΩOpen.preimage ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
      (continuous_const.add (continuous_const.mul continuous_snd)))).inter
      (isOpen_Ioo.prod isOpen_Ioo)).inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have h0U : (0 : ℝ × ℝ) ∈ U :=
    ⟨⟨show (t₀ + L⁻¹ * (0 : ℝ), y₀ + L⁻¹ * (0 : ℝ)) ∈ Ω by simpa only [mul_zero, add_zero] using hp0Ω,
      ⟨⟨by simp [hrtPos], by simp [hrtPos]⟩, ⟨by simp [hryPos], by simp [hryPos]⟩⟩⟩, by simp⟩
  have hMapF (q : ℝ × ℝ) (hq : q ∈ U) : (t₀ + L⁻¹ * q.1, y₀ + L⁻¹ * q.2) ∈ Ω := hq.1.1
  have hMapS (q : ℝ × ℝ) (hq : q ∈ U) : (τs + L⁻¹ * q.1, y_star + L⁻¹ * q.2) ∈ Ω_S := by
    have h1 := hq.1.2
    exact ⟨⟨by nlinarith [h1.1.1, inv_pos.mpr hLPos], by nlinarith [h1.1.2, inv_pos.mpr hLPos]⟩,
           ⟨by nlinarith [h1.2.1, inv_pos.mpr hLPos], by nlinarith [h1.2.2, inv_pos.mpr hLPos]⟩⟩
  -- Helper: derivatives of `gTld(q) := L * (g (p₀ + L⁻¹ q) - c)` scale by `L ^ (1 - |β|)`!
  have hRescalePartial (g : ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ)) (hV : IsOpen V) (p₀ : ℝ × ℝ) (c : ℝ)
      (hMap : ∀ q ∈ U, (p₀.1 + L⁻¹ * q.1, p₀.2 + L⁻¹ * q.2) ∈ V) :
      ∀ (β : List Bool), ContDiffOn ℝ β.length g V →
        ∀ q ∈ U, iterPartial (fun r => L * (g (p₀.1 + L⁻¹ * r.1, p₀.2 + L⁻¹ * r.2) - c)) β q =
          (if β = [] then L * (g (p₀.1 + L⁻¹ * q.1, p₀.2 + L⁻¹ * q.2) - c)
           else L ^ (1 - (β.length : ℤ)) * iterPartial g β (p₀.1 + L⁻¹ * q.1, p₀.2 + L⁻¹ * q.2)) := by
    intro β
    induction β with
    | nil => intro _ _ _; rfl
    | cons b β ih =>
      intro hg q hq
      have hNe : (b :: β) ≠ [] := List.cons_ne_nil _ _
      rw [if_neg hNe]
      have hEv : iterPartial (fun r => L * (g (p₀.1 + L⁻¹ * r.1, p₀.2 + L⁻¹ * r.2) - c)) β =ᶠ[𝓝 q]
          (fun r => if β = [] then L * (g (p₀.1 + L⁻¹ * r.1, p₀.2 + L⁻¹ * r.2) - c)
            else L ^ (1 - (β.length : ℤ)) * iterPartial g β (p₀.1 + L⁻¹ * r.1, p₀.2 + L⁻¹ * r.2)) := by
        filter_upwards [hUOpen.mem_nhds hq] with r hr
        exact ih (hg.of_le (by norm_cast; simp)) r hr
      dsimp only [iterPartial_cons]
      rw [hEv.fderiv_eq]
      have hLin : HasFDerivAt (fun r : ℝ × ℝ => (p₀.1 + L⁻¹ * r.1, p₀.2 + L⁻¹ * r.2))
          ((L⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (L⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
        simpa only [zero_add, Pi.add_def] using
          ((hasFDerivAt_const p₀.1 q).add ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul L⁻¹)).prodMk
            ((hasFDerivAt_const p₀.2 q).add ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul L⁻¹))
      have hCDβ : ContDiffOn ℝ 1 (iterPartial g β) V := by
        have h1 : ContDiffOn ℝ ((1 : ℕ) + (β.length : ℕ)) g V :=
          hg.of_le (by exact_mod_cast (show 1 + β.length ≤ (b :: β).length by simp; omega))
        exact iterPartial_contDiffOn hV β h1
      have hFβ : HasFDerivAt (iterPartial g β) (fderiv ℝ (iterPartial g β) (p₀.1 + L⁻¹ * q.1, p₀.2 + L⁻¹ * q.2))
          (p₀.1 + L⁻¹ * q.1, p₀.2 + L⁻¹ * q.2) :=
        ((hCDβ.contDiffAt (hV.mem_nhds (hMap q hq))).differentiableAt (by simp)).hasFDerivAt
      have hComp := hFβ.comp q hLin
      cases β with
      | nil =>
        simp only [ite_true, List.length_cons, List.length_nil, zero_add, Nat.cast_one, sub_self, zpow_zero, one_mul]
        have hD := (hComp.sub_const c).const_mul L
        change fderiv ℝ (fun y => L * ((iterPartial g [] ∘ fun r => (p₀.1 + L⁻¹ * r.1, p₀.2 + L⁻¹ * r.2)) y - c)) q (partialVec b) = _
        rw [hD.fderiv]
        have hVec : ((L⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (L⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (partialVec b) =
            L⁻¹ • partialVec b := by cases b <;> ext <;> simp
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, hVec, map_smul, smul_eq_mul]
        field_simp [hLPos.ne']
      | cons b' β' =>
        simp only [List.cons_ne_nil, ite_false]
        have hD := hComp.const_mul (L ^ (1 - ((b' :: β').length : ℤ)))
        change fderiv ℝ (fun y => L ^ (1 - ((b' :: β').length : ℤ)) *
          (iterPartial g (b' :: β') ∘ fun r => (p₀.1 + L⁻¹ * r.1, p₀.2 + L⁻¹ * r.2)) y) q (partialVec b) = _
        rw [hD.fderiv]
        have hVec : ((L⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (L⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (partialVec b) =
            L⁻¹ • partialVec b := by cases b <;> ext <;> simp
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, hVec, map_smul, smul_eq_mul]
        have hZpow : L ^ (1 - ((b :: b' :: β').length : ℤ)) = L ^ (1 - ((b' :: β').length : ℤ)) * L⁻¹ := by
          rw [show (1 - ((b :: b' :: β').length : ℤ)) = (1 - ((b' :: β').length : ℤ)) + (-1 : ℤ) by simp; omega,
            zpow_add₀ hLPos.ne', zpow_neg_one]
        rw [hZpow]; ring
  -- Verify all hypotheses of `hUnitJet` for `FTld, STld, U`!
  have hFTldCD : ContDiffOn ℝ K FTld U := by
    intro q hq
    have hL1 : ContDiffAt ℝ K (fun r : ℝ × ℝ => (t₀ + L⁻¹ * r.1, y₀ + L⁻¹ * r.2)) q :=
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)).prodMk
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd))
    have hComp : ContDiffAt ℝ K (F ∘ fun r : ℝ × ℝ => (t₀ + L⁻¹ * r.1, y₀ + L⁻¹ * r.2)) q :=
      ((hFCD.of_le (by norm_cast)).contDiffAt (hΩOpen.mem_nhds (hMapF q hq))).comp q hL1
    exact (contDiffAt_const.mul (hComp.sub contDiffAt_const)).contDiffWithinAt
  have hSTldCD : ContDiffOn ℝ K STld U := by
    intro q hq
    have hL1 : ContDiffAt ℝ K (fun r : ℝ × ℝ => (τs + L⁻¹ * r.1, y_star + L⁻¹ * r.2)) q :=
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)).prodMk
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd))
    have hComp : ContDiffAt ℝ K (S ∘ fun r : ℝ × ℝ => (τs + L⁻¹ * r.1, y_star + L⁻¹ * r.2)) q :=
      ((hSCD.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hMapS q hq))).comp q hL1
    exact (contDiffAt_const.mul (hComp.sub contDiffAt_const)).contDiffWithinAt
  have hFTldPDE (q : ℝ × ℝ) (hq : q ∈ U) : SatisfiesInverseHeightEquation FTld q := by
    dsimp only [SatisfiesInverseHeightEquation]
    rw [← iterPartial_false_false_eq hUOpen (hFTldCD.of_le (by norm_cast)) hq,
      ← iterPartial_true_eq hUOpen (hFTldCD.of_le (by norm_cast)) hq,
      ← iterPartial_true_true_eq hUOpen (hFTldCD.of_le (by norm_cast)) hq]
    have hFF := hRescalePartial F Ω hΩOpen (t₀, y₀) (F (t₀, y₀)) hMapF [false, false] (hFCD.of_le (by norm_cast)) q hq
    have hT := hRescalePartial F Ω hΩOpen (t₀, y₀) (F (t₀, y₀)) hMapF [true] (hFCD.of_le (by norm_cast)) q hq
    have hTT := hRescalePartial F Ω hΩOpen (t₀, y₀) (F (t₀, y₀)) hMapF [true, true] (hFCD.of_le (by norm_cast)) q hq
    simp only [List.cons_ne_nil, ite_false, List.length_cons, List.length_nil] at hFF hT hTT
    rw [hFF, hT, hTT, iterPartial_false_false_eq hΩOpen (hFCD.of_le (by norm_cast)) (hMapF q hq),
      iterPartial_true_eq hΩOpen (hFCD.of_le (by norm_cast)) (hMapF q hq),
      iterPartial_true_true_eq hΩOpen (hFCD.of_le (by norm_cast)) (hMapF q hq)]
    have h1 := hFPDE _ (hMapF q hq); dsimp only [SatisfiesInverseHeightEquation] at h1
    have hZ0 : (L : ℝ) ^ (1 - ((0 + 1 : ℕ) : ℤ)) = 1 := by norm_num
    have hZ1 : (L : ℝ) ^ (1 - ((0 + 1 + 1 : ℕ) : ℤ)) = L⁻¹ := by norm_num
    rw [hZ0, hZ1, one_mul]
    linear_combination L⁻¹ * h1
  have hSTldPDE (q : ℝ × ℝ) (hq : q ∈ U) : SatisfiesInverseHeightEquation STld q := by
    dsimp only [SatisfiesInverseHeightEquation]
    rw [← iterPartial_false_false_eq hUOpen (hSTldCD.of_le (by norm_cast)) hq,
      ← iterPartial_true_eq hUOpen (hSTldCD.of_le (by norm_cast)) hq,
      ← iterPartial_true_true_eq hUOpen (hSTldCD.of_le (by norm_cast)) hq]
    have hFF := hRescalePartial S Ω_S (isOpen_Ioo.prod isOpen_Ioo) (τs, y_star) x_star hMapS [false, false]
      (hSCD.of_le (WithTop.coe_le_coe.mpr le_top)) q hq
    have hT := hRescalePartial S Ω_S (isOpen_Ioo.prod isOpen_Ioo) (τs, y_star) x_star hMapS [true]
      (hSCD.of_le (WithTop.coe_le_coe.mpr le_top)) q hq
    have hTT := hRescalePartial S Ω_S (isOpen_Ioo.prod isOpen_Ioo) (τs, y_star) x_star hMapS [true, true]
      (hSCD.of_le (WithTop.coe_le_coe.mpr le_top)) q hq
    simp only [List.cons_ne_nil, ite_false, List.length_cons, List.length_nil] at hFF hT hTT
    rw [hFF, hT, hTT, iterPartial_false_false_eq (isOpen_Ioo.prod isOpen_Ioo) (hSCD.of_le (WithTop.coe_le_coe.mpr le_top)) (hMapS q hq),
      iterPartial_true_eq (isOpen_Ioo.prod isOpen_Ioo) (hSCD.of_le (WithTop.coe_le_coe.mpr le_top)) (hMapS q hq),
      iterPartial_true_true_eq (isOpen_Ioo.prod isOpen_Ioo) (hSCD.of_le (WithTop.coe_le_coe.mpr le_top)) (hMapS q hq)]
    have h1 := (hSProp _ (hMapS q hq)).2.1; dsimp only [SatisfiesInverseHeightEquation] at h1
    have hZ0 : (L : ℝ) ^ (1 - ((0 + 1 : ℕ) : ℤ)) = 1 := by norm_num
    have hZ1 : (L : ℝ) ^ (1 - ((0 + 1 + 1 : ℕ) : ℤ)) = L⁻¹ := by norm_num
    rw [hZ0, hZ1, one_mul]
    linear_combination L⁻¹ * h1
  have hFTldSlope (q : ℝ × ℝ) (hq : q ∈ U) :
      (2 * B)⁻¹ ≤ -inverseHeightPartialY FTld q ∧ -inverseHeightPartialY FTld q ≤ 2 * B := by
    rw [← iterPartial_true_eq hUOpen (hFTldCD.of_le (by norm_cast)) hq]
    have hT := hRescalePartial F Ω hΩOpen (t₀, y₀) (F (t₀, y₀)) hMapF [true] (hFCD.of_le (by norm_cast)) q hq
    simp only [List.cons_ne_nil, ite_false, List.length_singleton, Nat.cast_one, sub_self, zpow_zero, one_mul] at hT
    rw [hT, iterPartial_true_eq hΩOpen (hFCD.of_le (by norm_cast)) (hMapF q hq)]
    have ⟨hLo, hHi⟩ := hFSlope _ (hMapF q hq)
    exact ⟨(inv_anti₀ hBPos (by linarith)).trans hLo, hHi.trans (by linarith)⟩
  have hSTldSlope (q : ℝ × ℝ) (hq : q ∈ U) :
      (4 * B)⁻¹ ≤ -inverseHeightPartialY STld q ∧ -inverseHeightPartialY STld q ≤ 4 * B := by
    rw [← iterPartial_true_eq hUOpen (hSTldCD.of_le (by norm_cast)) hq]
    have hT := hRescalePartial S Ω_S (isOpen_Ioo.prod isOpen_Ioo) (τs, y_star) x_star hMapS [true]
      (hSCD.of_le (WithTop.coe_le_coe.mpr le_top)) q hq
    simp only [List.cons_ne_nil, ite_false, List.length_singleton, Nat.cast_one, sub_self, zpow_zero, one_mul] at hT
    rw [hT, iterPartial_true_eq (isOpen_Ioo.prod isOpen_Ioo) (hSCD.of_le (WithTop.coe_le_coe.mpr le_top)) (hMapS q hq)]
    have ⟨_, _, hLo, hHi, _⟩ := hSProp _ (hMapS q hq)
    exact ⟨by simpa only [show 2 * (2 * B) = 4 * B by ring] using hLo,
           by simpa only [show 2 * (2 * B) = 4 * B by ring] using hHi⟩
  have hFTldJet (β : List Bool) (h1 : 1 ≤ β.length) (hK' : β.length ≤ K) : |iterPartial FTld β 0| ≤ B := by
    have hR := hRescalePartial F Ω hΩOpen (t₀, y₀) (F (t₀, y₀)) hMapF β (hFCD.of_le (by norm_cast; omega)) 0 h0U
    have hNe : β ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [if_neg hNe] at hR
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at hR
    rw [hR, abs_mul, abs_of_pos (zpow_pos hLPos _)]
    have hN1 := (abs_iterPartial_le_norm_iteratedFDeriv hΩOpen β (hFCD.of_le (by norm_cast; omega)) (t₀, y₀) hp0Ω).trans
      (hFDeriv β.length h1 (by omega) (t₀, y₀) hp0Ω)
    have hZpow : L ^ (1 - (β.length : ℤ)) * L ^ (β.length - 1) = 1 := by
      rw [← zpow_natCast L (β.length - 1), ← zpow_add₀ hLPos.ne']
      have h0 : (1 - (β.length : ℤ)) + ((β.length - 1 : ℕ) : ℤ) = 0 := by omega
      rw [h0, zpow_zero]
    calc L ^ (1 - (β.length : ℤ)) * |iterPartial F β (t₀, y₀)|
        ≤ L ^ (1 - (β.length : ℤ)) * (B * L ^ (β.length - 1)) :=
          mul_le_mul_of_nonneg_left hN1 (zpow_nonneg hLPos.le _)
      _ = B * (L ^ (1 - (β.length : ℤ)) * L ^ (β.length - 1)) := by ring
      _ = B := by rw [hZpow, mul_one]
  have hcyMatch : -inverseHeightPartialY FTld 0 = c_y := by
    rw [← iterPartial_true_eq hUOpen (hFTldCD.of_le (by norm_cast)) h0U]
    have hT := hRescalePartial F Ω hΩOpen (t₀, y₀) (F (t₀, y₀)) hMapF [true] (hFCD.of_le (by norm_cast)) 0 h0U
    simp only [List.cons_ne_nil, ite_false, List.length_singleton, Nat.cast_one, sub_self, zpow_zero, one_mul,
      Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at hT
    rw [hT, iterPartial_true_eq hΩOpen (hFCD.of_le (by norm_cast)) hp0Ω]
  have hcbBd : |c_b| ≤ 2 := by
    dsimp only [c_b]; rw [abs_le]
    have h1 : 0 ≤ L * t₀ := mul_nonneg hLPos.le ht₀.1
    have h2 : L * t₀ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ht₀.2 hLPos.le
      rwa [mul_inv_cancel₀ hLPos.ne'] at this
    exact ⟨by linarith, by linarith⟩
  -- Check Cauchy jet matching for `STld` and `WTld` at `0`:
  have hScaleIter1D : ∀ (n : ℕ) (f : ℝ → ℝ) (y : ℝ),
      iteratedDeriv n (fun z => f (y + L⁻¹ * z)) 0 = (L⁻¹) ^ n * iteratedDeriv n f y := by
    intro n; induction n with
    | zero => intro f y; simp
    | succ n ihn =>
      intro f y
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hD : deriv (fun z => f (y + L⁻¹ * z)) = fun z => L⁻¹ * deriv f (y + L⁻¹ * z) := by
        ext z
        have h1 := deriv_comp_mul_left L⁻¹ (fun w => f (y + w)) z
        rw [show (fun z => f (y + L⁻¹ * z)) = fun z => (fun w => f (y + w)) (L⁻¹ * z) from rfl, h1]
        congr 1
        have hShift := deriv_comp_const_add (f := f) y (L⁻¹ * z)
        exact hShift
      rw [hD]
      have hCmul : ∀ (m : ℕ) (g : ℝ → ℝ) (x : ℝ), iteratedDeriv m (fun z => L⁻¹ * g z) x = L⁻¹ * iteratedDeriv m g x := by
        intro m; induction m with
        | zero => intro g x; simp
        | succ m ihm =>
          intro g x; rw [iteratedDeriv_succ', iteratedDeriv_succ', show deriv (fun z => L⁻¹ * g z) =
            fun z => L⁻¹ * deriv g z by ext z; exact deriv_const_mul_field L⁻¹, ihm]
      rw [hCmul, ihn (deriv f) y, pow_succ]; ring
  have hMatch0Tld (j : Fin K) :
      iteratedDeriv j.val (fun y : ℝ => STld (0, y)) 0 = iteratedDeriv j.val (fun y : ℝ => WTld (0, y)) 0 := by
    have hCmul : ∀ (m : ℕ) (g : ℝ → ℝ) (x : ℝ), iteratedDeriv m (fun z => L * g z) x = L * iteratedDeriv m g x := by
      intro m; induction m with
      | zero => intro g x; simp
      | succ m ihm =>
        intro g x; rw [iteratedDeriv_succ', iteratedDeriv_succ', show deriv (fun z => L * g z) =
          fun z => L * deriv g z by ext z; exact deriv_const_mul_field L, ihm]
    have hSfun : (fun y : ℝ => STld (0, y)) = fun y => L * ((fun z => S (τs, z) - x_star) (y_star + L⁻¹ * y)) := by
      funext y; dsimp only [STld]; simp
    have hWfun : (fun y : ℝ => WTld (0, y)) = fun y => L * ((fun z => W (t₀, z) - x_star) (y₀ + L⁻¹ * y)) := by
      funext y; rw [hWTldEq]; simp
    rw [hSfun, hWfun, hCmul, hCmul]
    rw [hScaleIter1D j.val (fun z => S (τs, z) - x_star) y_star,
        hScaleIter1D j.val (fun z => W (t₀, z) - x_star) y₀]
    rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero =>
      have hW0 : W (t₀, y₀) = x_star := by simpa only [w0_jet, iteratedDeriv_zero] using hw00
      have hS0' : S (τs, y_star) = x_star := by
        simpa only [iteratedDeriv_zero, hw00] using hSMatch0 ⟨0, hjv⟩
      simp only [iteratedDeriv_zero, pow_zero, one_mul, hS0', hW0, sub_self]
    | succ jv' =>
      have hSubC : ∀ (g : ℝ → ℝ) (c y : ℝ), iteratedDeriv (jv' + 1) (fun z => g z - c) y = iteratedDeriv (jv' + 1) g y := by
        intro g c y; rw [iteratedDeriv_succ', iteratedDeriv_succ', show deriv (fun z => g z - c) = deriv g by
          ext z; exact deriv_sub_const c]
      rw [hSubC, hSubC]
      congr 2
      exact hSMatch0 ⟨jv' + 1, hjv⟩
  have hMatch1Tld (j : Fin K) :
      iteratedDeriv j.val (fun y : ℝ => deriv (fun t : ℝ => STld (t, y)) 0) 0 =
      iteratedDeriv j.val (fun y : ℝ => deriv (fun t : ℝ => WTld (t, y)) 0) 0 := by
    have hSfun : (fun y : ℝ => deriv (fun t : ℝ => STld (t, y)) 0) =
        fun y => (fun z => deriv (fun t => S (t, z)) τs) (y_star + L⁻¹ * y) := by
      funext y
      have h1 : (fun t : ℝ => STld (t, y)) = fun t => L * (S (τs + L⁻¹ * t, y_star + L⁻¹ * y) - x_star) := rfl
      rw [h1, deriv_const_mul_field]
      have h2 := deriv_comp_mul_left L⁻¹ (fun w => S (τs + w, y_star + L⁻¹ * y) - x_star) 0
      rw [show (fun t : ℝ => S (τs + L⁻¹ * t, y_star + L⁻¹ * y) - x_star) =
        fun t => (fun w => S (τs + w, y_star + L⁻¹ * y) - x_star) (L⁻¹ * t) from rfl, h2]
      rw [mul_zero, deriv_sub_const (f := fun w => S (τs + w, y_star + L⁻¹ * y)),
        deriv_comp_const_add (f := fun s => S (s, y_star + L⁻¹ * y)) τs 0, add_zero, smul_eq_mul]
      field_simp [hLPos.ne']
    have hWfun : (fun y : ℝ => deriv (fun t : ℝ => WTld (t, y)) 0) =
        fun y => (fun z => deriv (fun t => W (t, z)) t₀) (y₀ + L⁻¹ * y) := by
      funext y
      have h1 : (fun t : ℝ => WTld (t, y)) = fun t => L * (W (t₀ + L⁻¹ * t, y₀ + L⁻¹ * y) - x_star) := by
        funext t; exact hWTldEq (t, y)
      rw [h1, deriv_const_mul_field]
      have h2 := deriv_comp_mul_left L⁻¹ (fun w => W (t₀ + w, y₀ + L⁻¹ * y) - x_star) 0
      rw [show (fun t : ℝ => W (t₀ + L⁻¹ * t, y₀ + L⁻¹ * y) - x_star) =
        fun t => (fun w => W (t₀ + w, y₀ + L⁻¹ * y) - x_star) (L⁻¹ * t) from rfl, h2]
      rw [mul_zero, deriv_sub_const (f := fun w => W (t₀ + w, y₀ + L⁻¹ * y)),
        deriv_comp_const_add (f := fun s => W (s, y₀ + L⁻¹ * y)) t₀ 0, add_zero, smul_eq_mul]
      field_simp [hLPos.ne']
    rw [hSfun, hWfun,
        hScaleIter1D j.val (fun z => deriv (fun t => S (t, z)) τs) y_star,
        hScaleIter1D j.val (fun z => deriv (fun t => W (t, z)) t₀) y₀, hSMatch1 j]
  -- Apply `hUnitJet` to get exact jet vanishing for `|β| ≤ 2` and `O(δTld)` for `3 ≤ |β| < K`!
  obtain ⟨hDZero2, hDJetBd⟩ := hUnitJet hUOpen h0U hδTldPos.le hδTldSmall hcbBd hFTldCD hSTldCD
    hFTldPDE hSTldPDE hFTldSlope hSTldSlope (fun q hq => hq.2.le) hFTldJet
    (by simpa only [hcyMatch] using hMatch0Tld) (by simpa only [hcyMatch] using hMatch1Tld)
  simp only [hcyMatch] at hDZero2 hDJetBd
  -- Apply 1D Taylor expansion `real_taylor_bound_unit K` to `φ(u) := STld (u * Δs, u * Δv) - WTld (u * Δs, u * Δv)`!
  let Δs : ℝ := L * Δt
  let Δv : ℝ := L * Δy
  let τTld : ℝ := (N : ℝ) ^ (-(3 / 100 : ℝ))
  have hτTldPos : 0 < τTld := by dsimp only [τTld]; positivity
  have hΔsLe : |Δs| ≤ τTld := by
    dsimp only [Δs, τTld]; rw [abs_mul, abs_of_pos hLPos]
    calc L * |Δt| ≤ L * τ_tile := mul_le_mul_of_nonneg_left hΔt hLPos.le
      _ = τTld := by dsimp only [τ_tile, τTld]; field_simp [hLPos.ne']
  have hΔvLe : |Δv| ≤ C_σ * τTld := by
    dsimp only [Δv, τTld]; rw [abs_mul, abs_of_pos hLPos]
    calc L * |Δy| ≤ L * σ_tile := mul_le_mul_of_nonneg_left hΔy hLPos.le
      _ = (Real.pi / c_y ^ 2) * τTld := by dsimp only [σ_tile, τ_tile, τTld]; field_simp [hLPos.ne']
      _ ≤ C_σ * τTld := mul_le_mul_of_nonneg_right hσRatio hτTldPos.le
  have hMaxLe : max |Δs| |Δv| ≤ C_σ * τTld :=
    max_le (hΔsLe.trans (le_mul_of_one_le_left hτTldPos.le hCσGe1)) hΔvLe
  have hLineU : ∀ u ∈ Icc (0 : ℝ) 1, (u * Δs, u * Δv) ∈ U := fun u hu => by
    have hMap1 : (t₀ + L⁻¹ * (u * Δs), y₀ + L⁻¹ * (u * Δv)) = (t₀ + u * Δt, y₀ + u * Δy) := by
      dsimp only [Δs, Δv]; ext <;> field_simp [hLPos.ne']
    have h1 : (u * Δs, u * Δv) ∈ U_F := by
      show (t₀ + L⁻¹ * (u * Δs), y₀ + L⁻¹ * (u * Δv)) ∈ Ω
      rw [hMap1]; exact hSegΩ u hu
    have hUs : |u * Δs| < r_t := by
      rw [abs_mul, abs_of_nonneg hu.1]
      have hA : u * |Δs| ≤ |Δs| := mul_le_of_le_one_left (abs_nonneg _) hu.2
      have hB' : |Δs| ≤ r_t / 4 := by
        dsimp only [Δs]; rw [abs_mul, abs_of_pos hLPos]
        calc L * |Δt| ≤ L * ((r_t / 4) * L⁻¹) := mul_le_mul_of_nonneg_left (hΔt.trans hτTileLe) hLPos.le
          _ = r_t / 4 := by field_simp [hLPos.ne']
      linarith
    have hUv : |u * Δv| < r_y := by
      rw [abs_mul, abs_of_nonneg hu.1]
      have hA : u * |Δv| ≤ |Δv| := mul_le_of_le_one_left (abs_nonneg _) hu.2
      have hB' : |Δv| ≤ r_y / 4 := by
        dsimp only [Δv]; rw [abs_mul, abs_of_pos hLPos]
        calc L * |Δy| ≤ L * ((r_y / 4) * L⁻¹) := mul_le_mul_of_nonneg_left (hΔy.trans hσTileLe) hLPos.le
          _ = r_y / 4 := by field_simp [hLPos.ne']
      linarith
    have hU2 : |u * Δv| < 1 := by
      rw [abs_mul, abs_of_nonneg hu.1]
      have hA : u * |Δv| ≤ C_σ * τTld := (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hΔvLe
      have h2C : 2 * C_σ ≤ M_req := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have hHalf : C_σ * τTld ≤ 1 / 2 := by
        calc C_σ * τTld ≤ C_σ * M_req⁻¹ := mul_le_mul_of_nonneg_left hτN hCσPos.le
          _ ≤ C_σ * (2 * C_σ)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2C) hCσPos.le
          _ = 1 / 2 := by field_simp [hCσPos.ne']
      linarith
    exact ⟨⟨h1, ⟨abs_lt.mp hUs, abs_lt.mp hUv⟩⟩, hU2⟩
  let V_ray : Set ℝ := {u : ℝ | (u * Δs, u * Δv) ∈ U}
  have hVOpen : IsOpen V_ray :=
    hUOpen.preimage ((continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const))
  let DTld (q : ℝ × ℝ) : ℝ := STld q - WTld q
  let φ (u : ℝ) : ℝ := DTld (u * Δs, u * Δv)
  have hWTldCD : ContDiffOn ℝ K WTld U := by
    have hQ : ContDiff ℝ K (fun q : ℝ × ℝ => δTld * (0 + c_b * q.1 - (1 / 2 : ℝ) * q.1 ^ 2 +
        (1 / 2 : ℝ) * (c_y ^ 4 / Real.pi ^ 2) * q.2 ^ 2)) := by fun_prop
    exact hFTldCD.add hQ.contDiffOn
  have hDTldCD : ContDiffOn ℝ K DTld U := hSTldCD.sub hWTldCD
  have hφCD : ContDiffOn ℝ K φ V_ray := by
    intro u hu
    have hL1 : ContDiffAt ℝ K (fun s : ℝ => (s * Δs, s * Δv)) u :=
      (contDiffAt_id.mul contDiffAt_const).prodMk (contDiffAt_id.mul contDiffAt_const)
    have hC : ContDiffAt ℝ K (DTld ∘ fun s : ℝ => (s * Δs, s * Δv)) u :=
      (hDTldCD.contDiffAt (hUOpen.mem_nhds hu)).comp u hL1
    exact hC.contDiffWithinAt
  -- Bound the `K`-th derivative of `φ` uniformly on `[0, 1]` by `(C_S + 2^K * (2 * B)) * (C_σ * τTld)^K`:
  have hRemBd : ∀ u ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv K φ u| ≤ (C_S + (2 : ℝ) ^ K * (2 * B)) * (C_σ * τTld) ^ K := by
    intro u hu
    have hSubLin : ∀ (n : ℕ) (f₁ f₂ : ℝ → ℝ) (x : ℝ),
        ContDiffAt ℝ n f₁ x → ContDiffAt ℝ n f₂ x →
        iteratedDeriv n (fun s => f₁ s - f₂ s) x = iteratedDeriv n f₁ x - iteratedDeriv n f₂ x :=
      fun _ _ _ _ hf₁ hf₂ => iteratedDeriv_sub hf₁ hf₂
    have hL1 : ContDiffAt ℝ K (fun s : ℝ => (s * Δs, s * Δv)) u :=
      (contDiffAt_id.mul contDiffAt_const).prodMk (contDiffAt_id.mul contDiffAt_const)
    have hSφCD : ContDiffAt ℝ K (fun s : ℝ => STld (s * Δs, s * Δv)) u :=
      ContDiffAt.comp (g := STld) (f := fun s : ℝ => (s * Δs, s * Δv)) u
        (hSTldCD.contDiffAt (hUOpen.mem_nhds (hLineU u hu))) hL1
    have hWφCD : ContDiffAt ℝ K (fun s : ℝ => WTld (s * Δs, s * Δv)) u :=
      ContDiffAt.comp (g := WTld) (f := fun s : ℝ => (s * Δs, s * Δv)) u
        (hWTldCD.contDiffAt (hUOpen.mem_nhds (hLineU u hu))) hL1
    change |iteratedDeriv K (fun s => STld (s * Δs, s * Δv) - WTld (s * Δs, s * Δv)) u| ≤ _
    rw [hSubLin K (fun s => STld (s * Δs, s * Δv)) (fun s => WTld (s * Δs, s * Δv)) u hSφCD hWφCD]
    -- Bound `STld`-part using `hSRay K`!
    have hSBd : |iteratedDeriv K (fun s : ℝ => STld (s * Δs, s * Δv)) u| ≤ C_S * (C_σ * τTld) ^ K := by
      have hFun : (fun s : ℝ => STld (s * Δs, s * Δv)) =
          fun s => L * (S (τs + s * Δt, y_star + s * Δy) - x_star) := by
        funext s; dsimp only [STld, Δs, Δv]; congr 2 <;> field_simp [hLPos.ne']
      have hCmul : ∀ (m : ℕ) (g : ℝ → ℝ) (x : ℝ), iteratedDeriv m (fun s => L * g s) x = L * iteratedDeriv m g x := by
        intro m; induction m with
        | zero => intro _ _; simp
        | succ m ihm =>
          intro g x; rw [iteratedDeriv_succ', iteratedDeriv_succ',
            show deriv (fun s => L * g s) = fun s => L * deriv g s by ext s; exact deriv_const_mul_field L, ihm]
      have hSubC : iteratedDeriv K (fun s => S (τs + s * Δt, y_star + s * Δy) - x_star) u =
          iteratedDeriv K (fun s => S (τs + s * Δt, y_star + s * Δy)) u := by
        cases hKeq : K with
        | zero => omega
        | succ k' =>
          rw [iteratedDeriv_succ', iteratedDeriv_succ',
            show deriv (fun s => S (τs + s * Δt, y_star + s * Δy) - x_star) =
              deriv (fun s => S (τs + s * Δt, y_star + s * Δy)) by ext s; exact deriv_sub_const _]
      rw [hFun, hCmul, hSubC, abs_mul, abs_of_pos hLPos]
      have hRayK := hSRay K (by omega) le_rfl Δt Δy (hΔt.trans hτTileLe) (hΔy.trans hσTileLe) u hu
      have hMaxEq : L * max |Δt| |Δy| = max |Δs| |Δv| := by
        dsimp only [Δs, Δv]; rw [abs_mul, abs_mul, abs_of_pos hLPos, mul_max_of_nonneg _ _ hLPos.le]
      calc L * |iteratedDeriv K (fun t => S (τs + t * Δt, y_star + t * Δy)) u|
          ≤ L * (C_S * L⁻¹ * (L * max |Δt| |Δy|) ^ K) := mul_le_mul_of_nonneg_left hRayK hLPos.le
        _ = C_S * (max |Δs| |Δv|) ^ K := by rw [hMaxEq]; field_simp [hLPos.ne']
        _ ≤ C_S * (C_σ * τTld) ^ K :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hMaxLe K) hCSPos.le
    -- Bound `WTld`-part using `abs_iteratedDeriv_ray_le K` (`K = 35 ≥ 3`, so quadratic `Q` vanishes!)!
    have hWBd : |iteratedDeriv K (fun s : ℝ => WTld (s * Δs, s * Δv)) u| ≤ (2 : ℝ) ^ K * (2 * B) * (C_σ * τTld) ^ K := by
      have hPolyZero : ∀ (q : ℝ × ℝ), q ∈ U → ∀ (β : List Bool), β.length = K →
          iterPartial WTld β q = iterPartial FTld β q := by
        intro q hq β hβ
        -- Any derivative of order `K = 35 ≥ 3` kills the quadratic `Q`!
        let Q_sc (r : ℝ × ℝ) : ℝ := δTld * (0 + c_b * r.1 - (1 / 2 : ℝ) * r.1 ^ 2 +
          (1 / 2 : ℝ) * (c_y ^ 4 / Real.pi ^ 2) * r.2 ^ 2)
        have hQ3 : ∀ (γ : List Bool), 3 ≤ γ.length → Set.EqOn (iterPartial Q_sc γ) (fun _ => 0) U := by
          -- Every partial of order 3 of a degree-2 polynomial vanishes!
          intro γ hγ
          rcases γ with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, γ'⟩⟩⟩
          · simp at hγ
          · simp at hγ
          · simp at hγ
          · have hP : (b₁ :: b₂ :: b₃ :: γ').Perm (γ' ++ [b₁, b₂, b₃]) := by
              rw [List.perm_iff_count]; intro x; simp [List.count_cons, List.count_append]; ring
            have hQCD : ContDiff ℝ (b₁ :: b₂ :: b₃ :: γ').length Q_sc := by fun_prop
            intro r hr
            rw [iterPartial_perm hUOpen hP hQCD.contDiffOn hr, iterPartial_append]
            have hBase : Set.EqOn (iterPartial Q_sc [b₁, b₂, b₃]) (fun _ => 0) U := by
              have h1 (c : Bool) : Set.EqOn (iterPartial Q_sc [c])
                  (fun p => if c then δTld * (c_y ^ 4 / Real.pi ^ 2) * p.2 else δTld * (c_b - p.1)) U := fun p _ => by
                have hQ1 : HasFDerivAt Q_sc (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (δTld * (c_b - p.1)) +
                    ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (δTld * (c_y ^ 4 / Real.pi ^ 2) * p.2)) p := by
                  have hFst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
                  have hSnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
                  have ha := (((hasFDerivAt_const (0 : ℝ) p).add (hFst.const_mul c_b)).sub
                    ((hFst.pow 2).const_mul (1 / 2 : ℝ))).add
                    ((hSnd.pow 2).const_mul ((1 / 2 : ℝ) * (c_y ^ 4 / Real.pi ^ 2)))
                  have hb := ha.const_mul δTld
                  convert hb using 1
                  apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩; simp; ring
                dsimp only [iterPartial_cons, iterPartial_nil]
                rw [hQ1.fderiv]; cases c <;> simp
              have h2 (c₂ c₃ : Bool) : Set.EqOn (iterPartial Q_sc [c₂, c₃])
                  (fun _ => if c₃ then (if c₂ then δTld * (c_y ^ 4 / Real.pi ^ 2) else 0)
                            else (if c₂ then 0 else -δTld)) U := fun p hp => by
                have hEv := Filter.eventuallyEq_of_mem (hUOpen.mem_nhds hp) (h1 c₃)
                dsimp only [iterPartial_cons]; rw [hEv.fderiv_eq]
                cases c₃ with
                | true =>
                  have hD : HasFDerivAt (fun x : ℝ × ℝ => δTld * (c_y ^ 4 / Real.pi ^ 2) * x.2) _ p :=
                    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (δTld * (c_y ^ 4 / Real.pi ^ 2))
                  rw [show (fun x : ℝ × ℝ => if true then δTld * (c_y ^ 4 / Real.pi ^ 2) * x.2 else δTld * (c_b - x.1)) =
                    fun x => δTld * (c_y ^ 4 / Real.pi ^ 2) * x.2 by rfl, hD.fderiv]
                  cases c₂ <;> simp
                | false =>
                  have hD : HasFDerivAt (fun x : ℝ × ℝ => δTld * (c_b - x.1)) _ p :=
                    ((hasFDerivAt_const c_b p).sub (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))).const_mul δTld
                  rw [show (fun x : ℝ × ℝ => if false then δTld * (c_y ^ 4 / Real.pi ^ 2) * x.2 else δTld * (c_b - x.1)) =
                    fun x => δTld * (c_b - x.1) by rfl, hD.fderiv]
                  cases c₂ <;> simp
              intro p hp
              have hEv := Filter.eventuallyEq_of_mem (hUOpen.mem_nhds hp) (h2 b₂ b₃)
              dsimp only [iterPartial_cons]; rw [hEv.fderiv_eq, fderiv_const_apply]; simp
            rw [iterPartial_congr_of_eqOn hUOpen hBase γ' hr]
            have hAll0 : ∀ (δl : List Bool), Set.EqOn (iterPartial (fun _ : ℝ × ℝ => (0 : ℝ)) δl) (fun _ => 0) U := by
              intro δl; induction δl with
              | nil => exact Set.eqOn_refl _ _
              | cons e δl' ihδ =>
                intro p hp
                have hEv' := Filter.eventuallyEq_of_mem (hUOpen.mem_nhds hp) ihδ
                dsimp only [iterPartial_cons]; rw [hEv'.fderiv_eq, fderiv_const_apply]; simp
            exact hAll0 γ' hr
        have hAddP : ∀ (γ : List Bool), γ.length ≤ K →
            Set.EqOn (iterPartial WTld γ) (fun r => iterPartial FTld γ r + iterPartial Q_sc γ r) U := by
          intro γ; induction γ with
          | nil => intro _ _ _; rfl
          | cons b γ ih =>
            intro hγ r hr
            have hEv := Filter.eventuallyEq_of_mem (hUOpen.mem_nhds hr) (ih (by simp at hγ; omega))
            have hFTld1 : ContDiffOn ℝ ((1 : ℕ) + (γ.length : ℕ)) FTld U :=
              hFTldCD.of_le (by exact_mod_cast (show 1 + γ.length ≤ K by simp at hγ; omega))
            have hFD1 := ((iterPartial_contDiffOn hUOpen γ hFTld1).contDiffAt
              (hUOpen.mem_nhds hr)).differentiableAt one_ne_zero
            have hQ1 : ContDiffOn ℝ ((1 : ℕ) + (γ.length : ℕ)) Q_sc U :=
              (by fun_prop : ContDiff ℝ ⊤ Q_sc).contDiffOn.of_le le_top
            have hFD2 := ((iterPartial_contDiffOn hUOpen γ hQ1).contDiffAt
              (hUOpen.mem_nhds hr)).differentiableAt one_ne_zero
            dsimp only [iterPartial_cons]
            rw [hEv.fderiv_eq,
              show (fun r => iterPartial FTld γ r + iterPartial Q_sc γ r) = iterPartial FTld γ + iterPartial Q_sc γ from rfl,
              (hFD1.hasFDerivAt.add hFD2.hasFDerivAt).fderiv]
            rfl
        rw [hAddP β hβ.le hq]; dsimp only; rw [hQ3 β (by omega) hq, add_zero]
      have hWPartBd : ∀ β : List Bool, β.length = K → |iterPartial WTld β (u * Δs, u * Δv)| ≤ 2 * B := fun β hβ => by
        rw [hPolyZero _ (hLineU u hu) β hβ]
        have hR := hRescalePartial F Ω hΩOpen (t₀, y₀) (F (t₀, y₀)) hMapF β (hFCD.of_le (by norm_cast; omega)) _ (hLineU u hu)
        rw [if_neg (List.ne_nil_of_length_pos (by omega))] at hR
        rw [hR, abs_mul, abs_of_pos (zpow_pos hLPos _)]
        have hN1 := (abs_iterPartial_le_norm_iteratedFDeriv hΩOpen β (hFCD.of_le (by norm_cast; omega)) _
          (hMapF _ (hLineU u hu))).trans (hFDeriv β.length (by omega) (by omega) _ (hMapF _ (hLineU u hu)))
        have hZpow : L ^ (1 - (β.length : ℤ)) * L ^ (β.length - 1) = 1 := by
          rw [← zpow_natCast L (β.length - 1), ← zpow_add₀ hLPos.ne']
          have h0 : (1 - (β.length : ℤ)) + ((β.length - 1 : ℕ) : ℤ) = 0 := by omega
          rw [h0, zpow_zero]
        calc L ^ (1 - (β.length : ℤ)) * |iterPartial F β _|
            ≤ L ^ (1 - (β.length : ℤ)) * (B * L ^ (β.length - 1)) :=
              mul_le_mul_of_nonneg_left hN1 (zpow_nonneg hLPos.le _)
          _ = B := by rw [← mul_assoc, mul_comm (L ^ _), mul_assoc, hZpow, mul_one]
          _ ≤ 2 * B := by linarith
      have hRayW := abs_iteratedDeriv_ray_le K hUOpen (by positivity) (hLineU u hu) hWTldCD hWPartBd
      calc |iteratedDeriv K (fun s => WTld (s * Δs, s * Δv)) u|
          ≤ (2 * max |Δs| |Δv|) ^ K * (2 * B) := hRayW
        _ ≤ (2 * (C_σ * τTld)) ^ K * (2 * B) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hMaxLe (by norm_num)) K) (by positivity)
        _ = (2 : ℝ) ^ K * (2 * B) * (C_σ * τTld) ^ K := by rw [mul_pow]; ring
    calc |iteratedDeriv K (fun s => STld (s * Δs, s * Δv)) u - iteratedDeriv K (fun s => WTld (s * Δs, s * Δv)) u|
        ≤ |iteratedDeriv K (fun s => STld (s * Δs, s * Δv)) u| + |iteratedDeriv K (fun s => WTld (s * Δs, s * Δv)) u| :=
          abs_sub _ _
      _ ≤ C_S * (C_σ * τTld) ^ K + (2 : ℝ) ^ K * (2 * B) * (C_σ * τTld) ^ K := add_le_add hSBd hWBd
      _ = (C_S + (2 : ℝ) ^ K * (2 * B)) * (C_σ * τTld) ^ K := by ring
  -- Apply `real_taylor_bound_unit K` at `x = 1`!
  have hTay := real_taylor_bound_unit K hVOpen hLineU hφCD (by positivity) hRemBd 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_pow, mul_one] at hTay
  have hφ1 : φ 1 = L * (S (τs + Δt, y_star + Δy) - W (t₀ + Δt, y₀ + Δy)) := by
    dsimp only [φ, DTld, STld]
    rw [hWTldEq]
    have h1 : (τs + L⁻¹ * (1 * Δs), y_star + L⁻¹ * (1 * Δv)) = (τs + Δt, y_star + Δy) := by
      dsimp only [Δs, Δv]; ext <;> field_simp [hLPos.ne']
    have h2 : (t₀ + L⁻¹ * (1 * Δs), y₀ + L⁻¹ * (1 * Δv)) = (t₀ + Δt, y₀ + Δy) := by
      dsimp only [Δs, Δv]; ext <;> field_simp [hLPos.ne']
    rw [h1, h2]; ring
  -- Bound the Taylor sum `∑ k < K, |φ^{(k)}(0)| / k! ≤ C_low * δTld * τTld^3`!
  have hSumBd : |∑ k ∈ Finset.range K, iteratedDeriv k φ 0 / (k.factorial : ℝ)| ≤ C_low * δTld * τTld ^ 3 := by
    have hTerm (k : ℕ) (hk : k ∈ Finset.range K) :
        |iteratedDeriv k φ 0 / (k.factorial : ℝ)| ≤
          (((2 * C_σ) ^ k * C_jet) / (k.factorial : ℝ)) * C_σ * δTld * τTld ^ 3 := by
      have hkK : k < K := Finset.mem_range.mp hk
      have h0Ray : ((0 : ℝ) * Δs, (0 : ℝ) * Δv) ∈ U := by simpa only [zero_mul, Prod.zero_eq_mk] using h0U
      by_cases hk2 : k ≤ 2
      · have hZ := abs_iteratedDeriv_ray_le k hUOpen (Δt := Δs) (Δy := Δv) (g := DTld) (u := 0)
          le_rfl h0Ray (hDTldCD.of_le (by exact_mod_cast hkK.le)) fun β hβ => by
            simpa only [zero_mul, Prod.zero_eq_mk] using (show |iterPartial DTld β 0| ≤ 0 by rw [hDZero2 β (by omega), abs_zero])
        rw [mul_zero] at hZ
        have hEq0 : iteratedDeriv k φ 0 = 0 := abs_nonpos_iff.mp hZ
        rw [hEq0, zero_div, abs_zero]
        positivity
      · push_neg at hk2
        have hBdK := abs_iteratedDeriv_ray_le k hUOpen (Δt := Δs) (Δy := Δv) (g := DTld) (u := 0)
          (mul_nonneg hCjetPos.le hδTldPos.le) h0Ray (hDTldCD.of_le (by exact_mod_cast hkK.le)) fun β hβ => by
            simpa only [zero_mul, Prod.zero_eq_mk] using hDJetBd β (by omega)
        have hτTldLe1 : τTld ≤ 1 := hτN.trans (inv_le_one_of_one_le₀
          (le_trans (by norm_num) ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
        have hPow3 : τTld ^ k ≤ τTld ^ 3 := pow_le_pow_of_le_one hτTldPos.le hτTldLe1 (by omega)
        rw [abs_div, abs_of_pos (show (0 : ℝ) < (k.factorial : ℝ) by positivity)]
        calc |iteratedDeriv k φ 0| / (k.factorial : ℝ)
            ≤ ((2 * max |Δs| |Δv|) ^ k * (C_jet * δTld)) / (k.factorial : ℝ) :=
              div_le_div_of_nonneg_right hBdK (by positivity)
          _ ≤ ((2 * (C_σ * τTld)) ^ k * (C_jet * δTld)) / (k.factorial : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hMaxLe (by norm_num)) k) (by positivity))
                (by positivity)
          _ = (((2 * C_σ) ^ k * C_jet) / (k.factorial : ℝ)) * δTld * τTld ^ k := by
              rw [show 2 * (C_σ * τTld) = (2 * C_σ) * τTld by ring, mul_pow]; ring
          _ ≤ (((2 * C_σ) ^ k * C_jet) / (k.factorial : ℝ)) * (1 * δTld) * τTld ^ 3 := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hPow3 (by positivity)
          _ ≤ (((2 * C_σ) ^ k * C_jet) / (k.factorial : ℝ)) * C_σ * δTld * τTld ^ 3 := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hCσGe1) hδTldPos.le) (by positivity)
    calc |∑ k ∈ Finset.range K, iteratedDeriv k φ 0 / (k.factorial : ℝ)|
        ≤ ∑ k ∈ Finset.range K, |iteratedDeriv k φ 0 / (k.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, (((2 * C_σ) ^ k * C_jet) / (k.factorial : ℝ)) * C_σ * δTld * τTld ^ 3 :=
          Finset.sum_le_sum hTerm
      _ = C_low * δTld * τTld ^ 3 := by
          dsimp only [C_low]; rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  -- Combine `hTay` and `hSumBd`, then divide by `L` to conclude `|S - W| ≤ (1 / 100) * δ * τ_tile^2`!
  have hPhi1Bd : |φ 1| ≤ C_low * δTld * τTld ^ 3 + ((C_S + (2 : ℝ) ^ K * (2 * B)) * (C_σ * τTld) ^ K) / (K.factorial : ℝ) := by
    have h1 := abs_sub_abs_le_abs_sub (φ 1) (∑ k ∈ Finset.range K, iteratedDeriv k φ 0 / (k.factorial : ℝ))
    linarith [hTay, hSumBd]
  have hδτEq : L * (δ * τ_tile ^ 2) = δTld * τTld ^ 2 := by
    dsimp only [δTld, τTld, τ_tile, δ]; field_simp [hLPos.ne']
  have hPart1 : C_low * δTld * τTld ^ 3 ≤ (1 / 200 : ℝ) * (δTld * τTld ^ 2) := by
    have h1 : 200 * C_low ≤ M_req :=
      (by linarith : 200 * C_low ≤ 200 * C_low + 1).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    have hClowNN : 0 ≤ C_low := by
      dsimp only [C_low]
      exact mul_nonneg (Finset.sum_nonneg fun k _ => by positivity) hCσPos.le
    have hProd : C_low * τTld ≤ 1 / 200 := by
      by_cases hC0 : C_low = 0
      · rw [hC0, zero_mul]; norm_num
      · have hCpos : 0 < C_low := lt_of_le_of_ne hClowNN (Ne.symm hC0)
        calc C_low * τTld ≤ C_low * M_req⁻¹ := mul_le_mul_of_nonneg_left hτN hCpos.le
          _ ≤ C_low * (200 * C_low)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) hCpos.le
          _ = 1 / 200 := by field_simp [hCpos.ne']
    calc C_low * δTld * τTld ^ 3 = (C_low * τTld) * (δTld * τTld ^ 2) := by ring
      _ ≤ (1 / 200 : ℝ) * (δTld * τTld ^ 2) := mul_le_mul_of_nonneg_right hProd (by positivity)
  have hPart2 : ((C_S + (2 : ℝ) ^ K * (2 * B)) * (C_σ * τTld) ^ K) / (K.factorial : ℝ) ≤ (1 / 200 : ℝ) * (δTld * τTld ^ 2) := by
    -- Recall `K = 35`, `τTld^35 = N^{-105/100}`, `δTld * τTld^2 = L * N^{-97/100} ≥ B⁻¹ * N^{-97/100}`, so ratio `≤ B * N^{-8/100} ≤ B * τTld`!
    have hPowEq : τTld ^ K = (N : ℝ) ^ (-(105 / 100 : ℝ)) := by
      dsimp only [τTld, K]; rw [← Real.rpow_natCast, ← Real.rpow_mul hNPos.le]; norm_num
    have hRatio : (N : ℝ) ^ (-(105 / 100 : ℝ)) ≤ τTld * (N : ℝ) ^ (-(97 / 100 : ℝ)) := by
      dsimp only [τTld]; rw [← Real.rpow_add hNPos]
      exact Real.rpow_le_rpow_of_exponent_le hNGe1 (by norm_num)
    have hδτLo : B⁻¹ * (N : ℝ) ^ (-(97 / 100 : ℝ)) ≤ δTld * τTld ^ 2 := by
      have hEq1 : δTld * τTld ^ 2 = L * (N : ℝ) ^ (-(97 / 100 : ℝ)) := by
        dsimp only [δTld, δ, τTld]
        rw [show (N : ℝ) ^ (-(91 / 100 : ℝ)) * L ^ 2 * L⁻¹ * ((N : ℝ) ^ (-(3 / 100 : ℝ))) ^ (2 : ℕ) =
          L * ((N : ℝ) ^ (-(91 / 100 : ℝ)) * ((N : ℝ) ^ (-(3 / 100 : ℝ))) ^ (2 : ℕ)) by
            field_simp [hLPos.ne']]
        congr 1
        rw [← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 100 : ℝ))) 2, ← Real.rpow_mul hNPos.le, ← Real.rpow_add hNPos]
        norm_num
      rw [hEq1]
      exact mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hNPos.le _)
    have h1 : 200 * C_rem ≤ M_req :=
      (by linarith : 200 * C_rem ≤ 200 * C_rem + 1).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    have hCremPos : 0 < C_rem := by dsimp only [C_rem]; positivity
    have hCremSmall : C_rem * τTld ≤ 1 / 200 := by
      calc C_rem * τTld ≤ C_rem * M_req⁻¹ := mul_le_mul_of_nonneg_left hτN hCremPos.le
        _ ≤ C_rem * (200 * C_rem)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) hCremPos.le
        _ = 1 / 200 := by field_simp [hCremPos.ne']
    calc ((C_S + (2 : ℝ) ^ K * (2 * B)) * (C_σ * τTld) ^ K) / (K.factorial : ℝ)
        = (((C_S + (2 : ℝ) ^ K * (2 * B)) * C_σ ^ K) / (K.factorial : ℝ)) * τTld ^ K := by rw [mul_pow]; ring
      _ ≤ (((C_S + (2 : ℝ) ^ K * (2 * B)) * C_σ ^ K) / (K.factorial : ℝ)) * (τTld * (N : ℝ) ^ (-(97 / 100 : ℝ))) := by
          rw [hPowEq]; exact mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ = (C_rem * τTld) * (B⁻¹ * (N : ℝ) ^ (-(97 / 100 : ℝ))) := by
          dsimp only [C_rem]; field_simp [hBPos.ne']
      _ ≤ (1 / 200 : ℝ) * (δTld * τTld ^ 2) := mul_le_mul hCremSmall hδτLo (by positivity) (by norm_num)
  rw [hφ1, abs_mul, abs_of_pos hLPos] at hPhi1Bd
  have hFinalL : L * |S (τs + Δt, y_star + Δy) - W (t₀ + Δt, y₀ + Δy)| ≤ L * ((1 / 100 : ℝ) * δ * τ_tile ^ 2) := by
    calc L * |S (τs + Δt, y_star + Δy) - W (t₀ + Δt, y₀ + Δy)|
        ≤ (1 / 200 : ℝ) * (δTld * τTld ^ 2) + (1 / 200 : ℝ) * (δTld * τTld ^ 2) := hPhi1Bd.trans (add_le_add hPart1 hPart2)
      _ = (1 / 100 : ℝ) * (L * (δ * τ_tile ^ 2)) := by rw [← hδτEq]; ring
      _ = L * ((1 / 100 : ℝ) * δ * τ_tile ^ 2) := by ring
  exact le_of_mul_le_mul_left hFinalL hLPos

end

end AggarwalHuang
