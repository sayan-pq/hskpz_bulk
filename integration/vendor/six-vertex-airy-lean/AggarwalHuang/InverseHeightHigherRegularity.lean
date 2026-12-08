import AggarwalHuang.InverseHeightRegularity

/-!
# Higher Interior Regularity (`C^k` Bootstrap) for the Inverse-Height PDE

This module implements Pillar 1 Export #2 (`inverseHeight_interior_higher_regularity`):
every `C²` classical solution `F` of `SatisfiesInverseHeightEquation` on `Ω ⊇ closedBall p₀ r`
with `-F_y ∈ [c_lo, c_hi]` is automatically `C^k` on `Metric.ball p₀ (r / 2)` for every `k ≥ 2`,
with scale-invariant quantitative derivative bounds
`‖iteratedFDeriv ℝ k F p‖ ≤ C(c_lo, c_hi, k) * r ^ (1 - (k : ℤ))`
depending ONLY on `(c_lo, c_hi, k)` (completely independent of `‖F‖` and `‖F_t‖`).

## Architecture (Zero Faà di Bruno, Zero Binomial Sums)
1. **Hölder Jet Algebra (`IsHolderJet`)**: Define iterated coordinate partials `iterPartial g β`
   along `partialVec b ∈ {(1, 0), (0, 1)}` and `IsHolderJet U m α C g` (`ContDiffOn ℝ m g U`,
   uniform `C⁰` and `C^{0, α}` bounds on all `iterPartial g β` with `β.length ≤ m`). Closure under
   `const`, `add`, `sub`, `mul`, `inv`, `partial`, `mono_alpha`, `of_succ` is proved purely by
   first-order induction on `m`.
2. **`iteratedFDeriv` Comparison & Affine Scaling**: Elementary induction on `k` via
   `iteratedFDeriv_succ_apply_right` relates `‖iteratedFDeriv ℝ k g p‖ ≤ 2^k * M` to
   `iterPartial` bounds, proves affine invariance for `k ≥ 2`, and proves exact rescaling
   `iteratedFDeriv ℝ k (fun x => r⁻¹ * F (p₀ + r • x)) q = r^(k - 1) • iteratedFDeriv ℝ k F (p₀ + r • q)`.
3. **Differentiating Weak Divergence-Form PDEs (`weakDivElliptic_deriv_of_C2`)**: If `w ∈ C²`
   solves `div(diag(1, a) ∇w) = ∂_y f₂` with `a, f₂ ∈ C¹`, then `∂_b w` solves
   `div(diag(1, a) ∇(∂_b w)) = ∂_y (∂_b f₂ - (∂_b a) * w_y)` (by `ibp_ball_dir` + Schwarz).
4. **Recursive RHS (`rhsF2`) & Inductively Nested Concentric Balls `B_k`**: On
   `B_k = ball 0 (1/2 + (1/4) * (1/2)^k)`, induction `k → k + 1` applies `schauder_diffQuotient_C2_step`
   to every `iterPartial F₀ β` (`|β| = k + 1`) and `holder_global_of_local_and_bound`, upgrading
   `F₀` from `IsHolderJet B_k (k + 2) α_k` to `IsHolderJet B_{k+1} (k + 3) α_{k+1}`!
-/

namespace AggarwalHuang

open Set MeasureTheory Filter Finset
open scoped BigOperators Topology Real ENNReal

noncomputable section

/-! ### Part 1: Iterated Coordinate Partials and the `IsHolderJet` Algebra -/

/-- Coordinate unit vector in `ℝ × ℝ`: `false ↦ (1, 0)` (`t`-direction), `true ↦ (0, 1)` (`y`-direction). -/
def partialVec (b : Bool) : ℝ × ℝ :=
  if b then (0, 1) else (1, 0)

@[simp] lemma partialVec_false : partialVec false = ((1 : ℝ), (0 : ℝ)) := rfl
@[simp] lemma partialVec_true : partialVec true = ((0 : ℝ), (1 : ℝ)) := rfl

/-- Iterated coordinate partial derivative along `β : List Bool`, differentiating from the outside:
`iterPartial g [] = g`, `iterPartial g (b :: β) p = fderiv ℝ (iterPartial g β) p (partialVec b)`. -/
def iterPartial (g : ℝ × ℝ → ℝ) : List Bool → (ℝ × ℝ → ℝ)
  | [] => g
  | b :: β => fun p => fderiv ℝ (iterPartial g β) p (partialVec b)

@[simp] lemma iterPartial_nil (g : ℝ × ℝ → ℝ) : iterPartial g [] = g := rfl

@[simp] lemma iterPartial_cons (g : ℝ × ℝ → ℝ) (b : Bool) (β : List Bool) (p : ℝ × ℝ) :
    iterPartial g (b :: β) p = fderiv ℝ (iterPartial g β) p (partialVec b) := rfl

/-- Differentiating on the inside corresponds to appending on the right of the index list. -/
lemma iterPartial_fderiv (g : ℝ × ℝ → ℝ) (c : Bool) (β : List Bool) :
    iterPartial (fun q => fderiv ℝ g q (partialVec c)) β = iterPartial g (β ++ [c]) := by
  induction β with
  | nil => rfl
  | cons b β ih =>
    funext p
    simp only [iterPartial_cons, List.cons_append, ih]

/-- Functions agreeing on an open set `U` have identical `iterPartial` everywhere on `U`. -/
lemma iterPartial_congr_of_eqOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g₁ g₂ : ℝ × ℝ → ℝ}
    (hEq : Set.EqOn g₁ g₂ U) (β : List Bool) :
    Set.EqOn (iterPartial g₁ β) (iterPartial g₂ β) U := by
  induction β with
  | nil => exact hEq
  | cons b β ih =>
    intro p hp
    simp only [iterPartial_cons]
    have hEv : iterPartial g₁ β =ᶠ[𝓝 p] iterPartial g₂ β :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) ih
    rw [hEv.fderiv_eq]

/-- `IsHolderJet U m α C g` asserts that `g` is `C^m` on `U` and every iterated coordinate partial
`iterPartial g β` of order `β.length ≤ m` is bounded in sup-norm and `C^{0, α}` seminorm by `C`. -/
structure IsHolderJet (U : Set (ℝ × ℝ)) (m : ℕ) (α C : ℝ) (g : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ m g U
  bound : ∀ β : List Bool, β.length ≤ m → ∀ p ∈ U, |iterPartial g β p| ≤ C
  holder : ∀ β : List Bool, β.length ≤ m → ∀ p ∈ U, ∀ q ∈ U,
    |iterPartial g β p - iterPartial g β q| ≤ C * dist p q ^ α

lemma IsHolderJet.mono_const {U : Set (ℝ × ℝ)} {m : ℕ} {α C₁ C₂ : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsHolderJet U m α C₁ g) (hC : C₁ ≤ C₂) : IsHolderJet U m α C₂ g where
  contDiff := h.contDiff
  bound β hβ p hp := (h.bound β hβ p hp).trans hC
  holder β hβ p hp q hq := (h.holder β hβ p hp q hq).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg dist_nonneg _))

lemma IsHolderJet.mono_set {U V : Set (ℝ × ℝ)} {m : ℕ} {α C : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsHolderJet U m α C g) (hVU : V ⊆ U) : IsHolderJet V m α C g where
  contDiff := h.contDiff.mono hVU
  bound β hβ p hp := h.bound β hβ p (hVU hp)
  holder β hβ p hp q hq := h.holder β hβ p (hVU hp) q (hVU hq)

lemma IsHolderJet.mono_order {U : Set (ℝ × ℝ)} {m₁ m₂ : ℕ} {α C : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsHolderJet U m₂ α C g) (hm : m₁ ≤ m₂) : IsHolderJet U m₁ α C g where
  contDiff := h.contDiff.of_le (by exact_mod_cast hm)
  bound β hβ := h.bound β (hβ.trans hm)
  holder β hβ := h.holder β (hβ.trans hm)

lemma IsHolderJet.congr {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C : ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
    (h : IsHolderJet U m α C g₁) (hEq : Set.EqOn g₂ g₁ U) : IsHolderJet U m α C g₂ where
  contDiff := h.contDiff.congr hEq
  bound β hβ p hp := by
    rw [iterPartial_congr_of_eqOn hU hEq β hp]
    exact h.bound β hβ p hp
  holder β hβ p hp q hq := by
    rw [iterPartial_congr_of_eqOn hU hEq β hp, iterPartial_congr_of_eqOn hU hEq β hq]
    exact h.holder β hβ p hp q hq

lemma IsHolderJet.mono_alpha {U : Set (ℝ × ℝ)} {m : ℕ} {α₁ α₂ C D_U : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsHolderJet U m α₂ C g) (hC : 0 ≤ C) (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (hD : 1 ≤ D_U) (hDiam : ∀ p ∈ U, ∀ q ∈ U, dist p q ≤ D_U) :
    IsHolderJet U m α₁ (C * D_U ^ (α₂ - α₁)) g where
  contDiff := h.contDiff
  bound β hβ p hp := by
    have h1 : 1 ≤ D_U ^ (α₂ - α₁) := Real.one_le_rpow hD (sub_nonneg.mpr hα)
    calc |iterPartial g β p| ≤ C := h.bound β hβ p hp
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * D_U ^ (α₂ - α₁) := mul_le_mul_of_nonneg_left h1 hC
  holder β hβ p hp q hq := by
    have h1 := h.holder β hβ p hp q hq
    rcases dist_nonneg (x := p) (y := q) |>.eq_or_lt with hd0 | hdPos
    · rw [← hd0, Real.zero_rpow (hα₁.trans_le hα).ne', mul_zero] at h1
      rw [← hd0, Real.zero_rpow hα₁.ne', mul_zero]; exact h1
    · have hPow : dist p q ^ α₂ = dist p q ^ (α₂ - α₁) * dist p q ^ α₁ := by
        rw [← Real.rpow_add hdPos, sub_add_cancel]
      rw [hPow] at h1
      calc |iterPartial g β p - iterPartial g β q|
          ≤ C * (dist p q ^ (α₂ - α₁) * dist p q ^ α₁) := h1
        _ ≤ C * (D_U ^ (α₂ - α₁) * dist p q ^ α₁) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg (hDiam p hp q hq) (sub_nonneg.mpr hα))
              (Real.rpow_nonneg dist_nonneg _)) hC
        _ = (C * D_U ^ (α₂ - α₁)) * dist p q ^ α₁ := by ring

lemma IsHolderJet.partial {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsHolderJet U (m + 1) α C g) (c : Bool) :
    IsHolderJet U m α C (fun p => fderiv ℝ g p (partialVec c)) where
  contDiff := (h.contDiff.fderiv_of_isOpen hU (m := (m : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const
  bound β hβ p hp := by
    rw [iterPartial_fderiv]
    exact h.bound (β ++ [c]) (by simp <;> omega) p hp
  holder β hβ p hp q hq := by
    rw [iterPartial_fderiv]
    exact h.holder (β ++ [c]) (by simp <;> omega) p hp q hq

/-- Lifting `IsHolderJet` from order `m` on the two first partials `∂_t g, ∂_y g` to order `m + 1` on `g`. -/
lemma IsHolderJet.of_succ {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C₀ C₁ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg1 : ContDiffOn ℝ 1 g U)
    (hBd0 : ∀ p ∈ U, |g p| ≤ C₀)
    (hHold0 : ∀ p ∈ U, ∀ q ∈ U, |g p - g q| ≤ C₀ * dist p q ^ α)
    (ht : IsHolderJet U m α C₁ (fun p => fderiv ℝ g p (1, 0)))
    (hy : IsHolderJet U m α C₁ (fun p => fderiv ℝ g p (0, 1))) :
    IsHolderJet U (m + 1) α (max C₀ C₁) g := by
  have hCD : ContDiffOn ℝ (m + 1 : ℕ) g U := by
    have hSucc : ((m + 1 : ℕ) : WithTop ℕ∞) = ((m : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
    rw [hSucc, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨hg1.differentiableOn one_ne_zero, fun h => absurd h (by simp), ?_⟩
    have hEq : Set.EqOn (fderivWithin ℝ g U)
        (fun p => fderiv ℝ g p (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          fderiv ℝ g p (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) U := fun p hp => by
      rw [fderivWithin_of_isOpen hU hp]
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      have hLin := (fderiv ℝ g p).map_add (u • ((1 : ℝ), (0 : ℝ))) (v • ((0 : ℝ), (1 : ℝ)))
      rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul] at hLin
      have hVec : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hVec, hLin]; simp [mul_comm]
    exact ((ht.contDiff.smul contDiffOn_const).add (hy.contDiff.smul contDiffOn_const)).congr hEq
  refine ⟨hCD, fun β hβ p hp => ?_, fun β hβ p hp q hq => ?_⟩
  · refine List.reverseRecOn β (fun _ => (hBd0 p hp).trans (le_max_left _ _)) (fun β' c _ hLen => ?_) hβ
    rw [← iterPartial_fderiv]
    have hLen' : β'.length ≤ m := by simp at hLen; omega
    cases c
    · exact (ht.bound β' hLen' p hp).trans (le_max_right _ _)
    · exact (hy.bound β' hLen' p hp).trans (le_max_right _ _)
  · refine List.reverseRecOn β
      (fun _ => (hHold0 p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)))
      (fun β' c _ hLen => ?_) hβ
    rw [← iterPartial_fderiv]
    have hLen' : β'.length ≤ m := by simp at hLen; omega
    cases c
    · exact (ht.holder β' hLen' p hp q hq).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
    · exact (hy.holder β' hLen' p hp q hq).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

lemma IsHolderJet.const {U : Set (ℝ × ℝ)} (hU : IsOpen U) (m : ℕ) (α c : ℝ) :
    IsHolderJet U m α |c| (fun _ => c) := by
  induction m with
  | zero =>
    refine ⟨contDiffOn_const, fun β hβ _ _ => ?_, fun β hβ p _ q _ => ?_⟩
    · cases β with
      | nil => exact le_rfl
      | cons _ _ => simp at hβ
    · cases β with
      | nil => simp; exact mul_nonneg (abs_nonneg c) (Real.rpow_nonneg dist_nonneg _)
      | cons _ _ => simp at hβ
  | succ m ih =>
    have hZero : IsHolderJet U m α |c| (fun _ => (0 : ℝ)) := by
      have h0 : IsHolderJet U m α |0| (fun _ => (0 : ℝ)) := by
        clear ih
        induction m with
        | zero =>
          refine ⟨contDiffOn_const, fun β hβ _ _ => ?_, fun β hβ _ _ _ _ => ?_⟩
          · cases β with | nil => simp | cons _ _ => simp at hβ
          · cases β with | nil => simp | cons _ _ => simp at hβ
        | succ m' ih0 =>
          have hZ1 : Set.EqOn (fun p => fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) p (1, 0)) (fun _ => 0) U :=
            fun _ _ => by simp
          have hZ2 : Set.EqOn (fun p => fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) p (0, 1)) (fun _ => 0) U :=
            fun _ _ => by simp
          have h := IsHolderJet.of_succ hU contDiffOn_const (C₀ := (0 : ℝ)) (fun _ _ => by simp)
            (fun _ _ _ _ => by simp) (ih0.congr hU hZ1) (ih0.congr hU hZ2)
          simpa using h
      exact h0.mono_const (by simp)
    have hZ1 : Set.EqOn (fun p => fderiv ℝ (fun _ : ℝ × ℝ => c) p (1, 0)) (fun _ => 0) U := fun _ _ => by simp
    have hZ2 : Set.EqOn (fun p => fderiv ℝ (fun _ : ℝ × ℝ => c) p (0, 1)) (fun _ => 0) U := fun _ _ => by simp
    have h := IsHolderJet.of_succ hU contDiffOn_const (fun _ _ => le_rfl)
      (fun _ _ _ _ => by rw [sub_self, abs_zero]; exact mul_nonneg (abs_nonneg c) (Real.rpow_nonneg dist_nonneg _))
      (hZero.congr hU hZ1) (hZero.congr hU hZ2)
    simpa only [max_self] using h

lemma IsHolderJet.neg {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : IsHolderJet U m α C g) : IsHolderJet U m α C (fun p => -g p) := by
  induction m generalizing g with
  | zero =>
    refine ⟨hg.contDiff.neg, fun β hβ p hp => ?_, fun β hβ p hp q hq => ?_⟩
    · cases β with
      | nil => simpa [abs_neg] using hg.bound [] le_rfl p hp
      | cons _ _ => simp at hβ
    · cases β with
      | nil =>
        have hEq : -g p - -g q = -(g p - g q) := by ring
        rw [iterPartial_nil, hEq, abs_neg]; exact hg.holder [] le_rfl p hp q hq
      | cons _ _ => simp at hβ
  | succ m ih =>
    have hD (v : ℝ × ℝ) : Set.EqOn (fun p => fderiv ℝ (fun q => -g q) p v) (fun p => -fderiv ℝ g p v) U :=
      fun p hp => by
        have hd := ((hg.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
        change fderiv ℝ (-g) p v = _
        rw [hd.neg.fderiv, ContinuousLinearMap.neg_apply]
    have h := IsHolderJet.of_succ hU (hg.contDiff.neg.of_le (by norm_cast <;> omega))
      (fun p hp => by simpa [abs_neg] using hg.bound [] (Nat.zero_le _) p hp)
      (fun p hp q hq => by
        have hEq : -g p - -g q = -(g p - g q) := by ring
        rw [hEq, abs_neg]; exact hg.holder [] (Nat.zero_le _) p hp q hq)
      ((ih (hg.partial hU false)).congr hU (hD (1, 0)))
      ((ih (hg.partial hU true)).congr hU (hD (0, 1)))
    simpa only [max_self] using h

lemma IsHolderJet.const_mul {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C : ℝ} {g : ℝ × ℝ → ℝ}
    (a : ℝ) (hg : IsHolderJet U m α C g) : IsHolderJet U m α (|a| * C) (fun p => a * g p) := by
  induction m generalizing g with
  | zero =>
    refine ⟨contDiffOn_const.mul hg.contDiff, fun β hβ p hp => ?_, fun β hβ p hp q hq => ?_⟩
    · cases β with
      | nil =>
        rw [iterPartial_nil, abs_mul]
        exact mul_le_mul_of_nonneg_left (hg.bound [] le_rfl p hp) (abs_nonneg a)
      | cons _ _ => simp at hβ
    · cases β with
      | nil =>
        rw [iterPartial_nil, ← mul_sub, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hg.holder [] le_rfl p hp q hq) (abs_nonneg a)
      | cons _ _ => simp at hβ
  | succ m ih =>
    have hD (v : ℝ × ℝ) : Set.EqOn (fun p => fderiv ℝ (fun q => a * g q) p v) (fun p => a * fderiv ℝ g p v) U :=
      fun p hp => by
        have hd := ((hg.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
        dsimp only; rw [(hd.const_mul a).fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have h := IsHolderJet.of_succ hU ((contDiffOn_const.mul hg.contDiff).of_le (by norm_cast <;> omega))
      (fun p hp => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg.bound [] (Nat.zero_le _) p hp) (abs_nonneg a))
      (fun p hp q hq => by
        rw [← mul_sub, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hg.holder [] (Nat.zero_le _) p hp q hq) (abs_nonneg a))
      ((ih (hg.partial hU false)).congr hU (hD (1, 0)))
      ((ih (hg.partial hU true)).congr hU (hD (0, 1)))
    simpa only [max_self] using h

lemma IsHolderJet.add {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C₁ C₂ : ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
    (h₁ : IsHolderJet U m α C₁ g₁) (h₂ : IsHolderJet U m α C₂ g₂) :
    IsHolderJet U m α (C₁ + C₂) (fun p => g₁ p + g₂ p) := by
  induction m generalizing g₁ g₂ with
  | zero =>
    refine ⟨h₁.contDiff.add h₂.contDiff, fun β hβ p hp => ?_, fun β hβ p hp q hq => ?_⟩
    · cases β with
      | nil => exact (abs_add_le _ _).trans (add_le_add (h₁.bound [] le_rfl p hp) (h₂.bound [] le_rfl p hp))
      | cons _ _ => simp at hβ
    · cases β with
      | nil =>
        have hEq : g₁ p + g₂ p - (g₁ q + g₂ q) = (g₁ p - g₁ q) + (g₂ p - g₂ q) := by ring
        rw [iterPartial_nil, hEq]
        exact (abs_add_le _ _).trans ((add_le_add (h₁.holder [] le_rfl p hp q hq)
          (h₂.holder [] le_rfl p hp q hq)).trans_eq (by ring))
      | cons _ _ => simp at hβ
  | succ m ih =>
    have hD (v : ℝ × ℝ) : Set.EqOn (fun p => fderiv ℝ (fun q => g₁ q + g₂ q) p v)
        (fun p => fderiv ℝ g₁ p v + fderiv ℝ g₂ p v) U := fun p hp => by
      have hd1 := ((h₁.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      have hd2 := ((h₂.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      change fderiv ℝ (g₁ + g₂) p v = _
      rw [(hd1.add hd2).fderiv, ContinuousLinearMap.add_apply]
    have h := IsHolderJet.of_succ hU ((h₁.contDiff.add h₂.contDiff).of_le (by norm_cast <;> omega))
      (fun p hp => (abs_add_le _ _).trans (add_le_add (h₁.bound [] (Nat.zero_le _) p hp) (h₂.bound [] (Nat.zero_le _) p hp)))
      (fun p hp q hq => by
        have hEq : g₁ p + g₂ p - (g₁ q + g₂ q) = (g₁ p - g₁ q) + (g₂ p - g₂ q) := by ring
        rw [hEq]
        exact (abs_add_le _ _).trans ((add_le_add (h₁.holder [] (Nat.zero_le _) p hp q hq)
          (h₂.holder [] (Nat.zero_le _) p hp q hq)).trans_eq (by ring)))
      ((ih (h₁.partial hU false) (h₂.partial hU false)).congr hU (hD (1, 0)))
      ((ih (h₁.partial hU true) (h₂.partial hU true)).congr hU (hD (0, 1)))
    simpa only [max_self] using h

lemma IsHolderJet.sub {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C₁ C₂ : ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
    (h₁ : IsHolderJet U m α C₁ g₁) (h₂ : IsHolderJet U m α C₂ g₂) :
    IsHolderJet U m α (C₁ + C₂) (fun p => g₁ p - g₂ p) := by
  have h := h₁.add hU (h₂.neg hU)
  exact h.congr hU fun _ _ => sub_eq_add_neg _ _

/-- Multiplicative jet constant: explicit formula `2^(m + 1) * C₁ * C₂`! -/
lemma IsHolderJet.mul {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {g₁ g₂ : ℝ × ℝ → ℝ}
    (h₁ : IsHolderJet U m α C₁ g₁) (h₂ : IsHolderJet U m α C₂ g₂) :
    IsHolderJet U m α ((2 : ℝ) ^ (m + 1) * C₁ * C₂) (fun p => g₁ p * g₂ p) := by
  induction m generalizing g₁ g₂ with
  | zero =>
    refine ⟨h₁.contDiff.mul h₂.contDiff, fun β hβ p hp => ?_, fun β hβ p hp q hq => ?_⟩
    · cases β with
      | nil =>
        rw [iterPartial_nil, abs_mul]
        have h12 := mul_le_mul (h₁.bound [] le_rfl p hp) (h₂.bound [] le_rfl p hp) (abs_nonneg _) hC₁
        simp only [iterPartial_nil] at h12
        have hCC : 0 ≤ C₁ * C₂ := mul_nonneg hC₁ hC₂
        have hEq : (2 : ℝ) ^ (0 + 1) * C₁ * C₂ = 2 * (C₁ * C₂) := by ring
        rw [hEq]; linarith only [h12, hCC]
      | cons _ _ => simp at hβ
    · cases β with
      | nil =>
        rw [iterPartial_nil]
        have hEq : g₁ p * g₂ p - g₁ q * g₂ q = (g₁ p - g₁ q) * g₂ p + g₁ q * (g₂ p - g₂ q) := by ring
        rw [hEq]
        have hT := abs_add_le ((g₁ p - g₁ q) * g₂ p) (g₁ q * (g₂ p - g₂ q))
        rw [abs_mul, abs_mul] at hT
        have hA := mul_le_mul (h₁.holder [] le_rfl p hp q hq) (h₂.bound [] le_rfl p hp) (abs_nonneg _)
          (mul_nonneg hC₁ (Real.rpow_nonneg dist_nonneg _))
        have hB := mul_le_mul (h₁.bound [] le_rfl q hq) (h₂.holder [] le_rfl p hp q hq) (abs_nonneg _) hC₁
        simp only [iterPartial_nil] at hA hB
        calc |((g₁ p - g₁ q) * g₂ p) + g₁ q * (g₂ p - g₂ q)|
            ≤ (C₁ * dist p q ^ α) * C₂ + C₁ * (C₂ * dist p q ^ α) := by linarith only [hT, hA, hB]
          _ = (2 : ℝ) ^ (0 + 1) * C₁ * C₂ * dist p q ^ α := by ring
      | cons _ _ => simp at hβ
  | succ m ih =>
    have hD (v : ℝ × ℝ) : Set.EqOn (fun p => fderiv ℝ (fun q => g₁ q * g₂ q) p v)
        (fun p => fderiv ℝ g₁ p v * g₂ p + g₁ p * fderiv ℝ g₂ p v) U := fun p hp => by
      have hd1 := ((h₁.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      have hd2 := ((h₂.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      change fderiv ℝ (g₁ * g₂) p v = _
      rw [(hd1.mul hd2).fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    have hSide (b : Bool) :
        IsHolderJet U m α ((2 : ℝ) ^ (m + 2) * C₁ * C₂)
          (fun p => fderiv ℝ (fun q => g₁ q * g₂ q) p (partialVec b)) := by
      have hA := ih (h₁.partial hU b) (h₂.mono_order (Nat.le_succ m))
      have hB := ih (h₁.mono_order (Nat.le_succ m)) (h₂.partial hU b)
      have hSum := (hA.add hU hB).congr hU (hD (partialVec b))
      have hEqC : (2 : ℝ) ^ (m + 1) * C₁ * C₂ + (2 : ℝ) ^ (m + 1) * C₁ * C₂ = (2 : ℝ) ^ (m + 2) * C₁ * C₂ := by
        rw [pow_succ]; ring
      rwa [hEqC] at hSum
    have h0 := IsHolderJet.of_succ hU ((h₁.contDiff.mul h₂.contDiff).of_le (by norm_cast <;> omega))
      (C₀ := 2 * C₁ * C₂)
      (fun p hp => by
        rw [abs_mul]
        have h12 := mul_le_mul (h₁.bound [] (Nat.zero_le _) p hp) (h₂.bound [] (Nat.zero_le _) p hp) (abs_nonneg _) hC₁
        simp only [iterPartial_nil] at h12
        have hCC : 0 ≤ C₁ * C₂ := mul_nonneg hC₁ hC₂
        have hEq : 2 * C₁ * C₂ = 2 * (C₁ * C₂) := by ring
        rw [hEq]; linarith only [h12, hCC])
      (fun p hp q hq => by
        have hEq : g₁ p * g₂ p - g₁ q * g₂ q = (g₁ p - g₁ q) * g₂ p + g₁ q * (g₂ p - g₂ q) := by ring
        rw [hEq]
        have hT := abs_add_le ((g₁ p - g₁ q) * g₂ p) (g₁ q * (g₂ p - g₂ q))
        rw [abs_mul, abs_mul] at hT
        have hA := mul_le_mul (h₁.holder [] (Nat.zero_le _) p hp q hq) (h₂.bound [] (Nat.zero_le _) p hp)
          (abs_nonneg _) (mul_nonneg hC₁ (Real.rpow_nonneg dist_nonneg _))
        have hB := mul_le_mul (h₁.bound [] (Nat.zero_le _) q hq) (h₂.holder [] (Nat.zero_le _) p hp q hq)
          (abs_nonneg _) hC₁
        simp only [iterPartial_nil] at hA hB
        calc |((g₁ p - g₁ q) * g₂ p) + g₁ q * (g₂ p - g₂ q)|
            ≤ (C₁ * dist p q ^ α) * C₂ + C₁ * (C₂ * dist p q ^ α) := by linarith only [hT, hA, hB]
          _ = 2 * C₁ * C₂ * dist p q ^ α := by ring)
      (hSide false) (hSide true)
    refine h0.mono_const (max_le ?_ le_rfl)
    have hPowGe : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have hCC : 0 ≤ C₁ * C₂ := mul_nonneg hC₁ hC₂
    nlinarith only [hPowGe, hCC]

/-- Explicit recursive constant for `IsHolderJet.inv` depending ONLY on `(m, δ, C)`. -/
def invJetConst (δ C : ℝ) : ℕ → ℝ
  | 0 => max δ⁻¹ (δ⁻¹ ^ 2 * C)
  | m + 1 =>
    let K := invJetConst δ C m
    max (max δ⁻¹ (δ⁻¹ ^ 2 * C)) ((2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (m + 1) * K * K) * C)

lemma invJetConst_nonneg {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (m : ℕ) : 0 ≤ invJetConst δ C m := by
  cases m with
  | zero => exact le_trans (inv_pos.mpr hδ).le (le_max_left _ _)
  | succ m => exact le_trans (le_trans (inv_pos.mpr hδ).le (le_max_left _ _)) (le_max_left _ _)

lemma IsHolderJet.inv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) {g : ℝ × ℝ → ℝ}
    (hg : IsHolderJet U m α C g) (hLo : ∀ p ∈ U, δ ≤ |g p|) :
    IsHolderJet U m α (invJetConst δ C m) (fun p => (g p)⁻¹) := by
  have hNe (p : ℝ × ℝ) (hp : p ∈ U) : g p ≠ 0 := abs_pos.mp (hδ.trans_le (hLo p hp))
  have hInvBd (p : ℝ × ℝ) (hp : p ∈ U) : |(g p)⁻¹| ≤ δ⁻¹ := by
    rw [abs_inv]; exact inv_anti₀ hδ (hLo p hp)
  have hInvHold (p : ℝ × ℝ) (hp : p ∈ U) (q : ℝ × ℝ) (hq : q ∈ U) :
      |(g p)⁻¹ - (g q)⁻¹| ≤ (δ⁻¹ ^ 2 * C) * dist p q ^ α := by
    rw [inv_sub_inv (hNe p hp) (hNe q hq), abs_div, abs_mul, abs_sub_comm]
    have hDen : δ ^ 2 ≤ |g p| * |g q| := by
      rw [sq]; exact mul_le_mul (hLo p hp) (hLo q hq) hδ.le (hδ.le.trans (hLo p hp))
    calc |g p - g q| / (|g p| * |g q|)
        ≤ |g p - g q| / δ ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hδ 2) hDen
      _ = δ⁻¹ ^ 2 * |g p - g q| := by rw [inv_pow, div_eq_inv_mul]
      _ ≤ δ⁻¹ ^ 2 * (C * dist p q ^ α) := mul_le_mul_of_nonneg_left (hg.holder [] (Nat.zero_le _) p hp q hq) (by positivity)
      _ = (δ⁻¹ ^ 2 * C) * dist p q ^ α := by ring
  induction m with
  | zero =>
    refine ⟨hg.contDiff.inv hNe, fun β hβ p hp => ?_, fun β hβ p hp q hq => ?_⟩
    · cases β with
      | nil => exact (hInvBd p hp).trans (le_max_left _ _)
      | cons _ _ => simp at hβ
    · cases β with
      | nil =>
        exact (hInvHold p hp q hq).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
      | cons _ _ => simp at hβ
  | succ m ih =>
    have hIH := ih (hg.mono_order (Nat.le_succ m))
    have hKNN : 0 ≤ invJetConst δ C m := invJetConst_nonneg hδ hC m
    have hD (v : ℝ × ℝ) : Set.EqOn (fun p => fderiv ℝ (fun q => (g q)⁻¹) p v)
        (fun p => -(((g p)⁻¹ * (g p)⁻¹) * fderiv ℝ g p v)) U := fun p hp => by
      have hd := ((hg.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      have hI := (hasDerivAt_inv (hNe p hp)).hasFDerivAt.comp p hd
      change fderiv ℝ (Inv.inv ∘ g) p v = _
      rw [hI.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, sq, mul_inv]; ring
    have hSide (b : Bool) :
        IsHolderJet U m α ((2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (m + 1) * invJetConst δ C m * invJetConst δ C m) * C)
          (fun p => fderiv ℝ (fun q => (g q)⁻¹) p (partialVec b)) := by
      have hSq := hIH.mul hU hKNN hKNN hIH
      have hSqNN : 0 ≤ (2 : ℝ) ^ (m + 1) * invJetConst δ C m * invJetConst δ C m := by positivity
      have hProd := (hSq.mul hU hSqNN hC (hg.partial hU b)).neg hU
      exact hProd.congr hU (hD (partialVec b))
    exact IsHolderJet.of_succ hU ((hg.contDiff.inv hNe).of_le (by norm_cast <;> omega))
      (fun p hp => (hInvBd p hp).trans (le_max_left _ _))
      (fun p hp q hq => (hInvHold p hp q hq).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)))
      (hSide false) (hSide true)

/-! ### Part 2: `iteratedFDeriv` Norm Comparison, Affine Invariance, and Rescaling -/

/-- For any `C^k` function `g` on an open set `U`, if `|iterPartial g β p| ≤ M` for all `|β| = k`,
then `‖iteratedFDeriv ℝ k g p‖ ≤ 2^k * M`! -/
theorem norm_iteratedFDeriv_le_of_iterPartial {U : Set (ℝ × ℝ)} (hU : IsOpen U) {k : ℕ} {M : ℝ}
    (hM : 0 ≤ M) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ k g U)
    (hBd : ∀ β : List Bool, β.length = k → ∀ q ∈ U, |iterPartial g β q| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    ‖iteratedFDeriv ℝ k g p‖ ≤ (2 : ℝ) ^ k * M := by
  induction k generalizing g with
  | zero =>
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hBd [] rfl p hp
  | succ k ih =>
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
    rw [iteratedFDeriv_succ_apply_right, Real.norm_eq_abs]
    have hFderivCD : ContDiffAt ℝ k (fderiv ℝ g) p :=
      (hg.fderiv_of_isOpen hU (m := (k : ℕ∞)) (by norm_cast)).contDiffAt (hU.mem_nhds hp)
    have hEval (v : ℝ × ℝ) :
        (iteratedFDeriv ℝ k (fderiv ℝ g) p (Fin.init m)) v =
          iteratedFDeriv ℝ k (fun q => fderiv ℝ g q v) p (Fin.init m) := by
      have hComp := (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left hFderivCD (i := k) le_rfl
      have hAt := congr_arg (fun T => T (Fin.init m)) hComp
      simpa [ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_def] using hAt.symm
    let vL : ℝ × ℝ := m (Fin.last k)
    have hSplit : vL = vL.1 • ((1 : ℝ), (0 : ℝ)) + vL.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hLin : (iteratedFDeriv ℝ k (fderiv ℝ g) p (Fin.init m)) vL =
        vL.1 * iteratedFDeriv ℝ k (fun q => fderiv ℝ g q (1, 0)) p (Fin.init m) +
        vL.2 * iteratedFDeriv ℝ k (fun q => fderiv ℝ g q (0, 1)) p (Fin.init m) := by
      conv_lhs => rw [hSplit]
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
        smul_eq_mul, smul_eq_mul, hEval (1, 0), hEval (0, 1)]
    rw [hLin]
    have hC_t : ContDiffOn ℝ k (fun q => fderiv ℝ g q (1, 0)) U :=
      (hg.fderiv_of_isOpen hU (m := (k : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const
    have hC_y : ContDiffOn ℝ k (fun q => fderiv ℝ g q (0, 1)) U :=
      (hg.fderiv_of_isOpen hU (m := (k : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const
    have hB_t := ih hC_t (fun β hβ q hq => by
      rw [show (fun q => fderiv ℝ g q (1, 0)) = fun q => fderiv ℝ g q (partialVec false) from rfl, iterPartial_fderiv]
      exact hBd (β ++ [false]) (by simp [hβ]) q hq)
    have hB_y := ih hC_y (fun β hβ q hq => by
      rw [show (fun q => fderiv ℝ g q (0, 1)) = fun q => fderiv ℝ g q (partialVec true) from rfl, iterPartial_fderiv]
      exact hBd (β ++ [true]) (by simp [hβ]) q hq)
    have hAppT : |iteratedFDeriv ℝ k (fun q => fderiv ℝ g q (1, 0)) p (Fin.init m)| ≤
        (2 : ℝ) ^ k * M * ∏ i : Fin k, ‖Fin.init m i‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hB_t (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    have hAppY : |iteratedFDeriv ℝ k (fun q => fderiv ℝ g q (0, 1)) p (Fin.init m)| ≤
        (2 : ℝ) ^ k * M * ∏ i : Fin k, ‖Fin.init m i‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hB_y (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    have hv1 : |vL.1| ≤ ‖vL‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le vL
    have hv2 : |vL.2| ≤ ‖vL‖ := by
      rw [← Real.norm_eq_abs]; exact norm_snd_le vL
    have hProdSplit : (∏ i : Fin (k + 1), ‖m i‖) = (∏ i : Fin k, ‖Fin.init m i‖) * ‖vL‖ := by
      rw [Fin.prod_univ_castSucc]; rfl
    have hTri := abs_add_le
      (vL.1 * iteratedFDeriv ℝ k (fun q => fderiv ℝ g q (1, 0)) p (Fin.init m))
      (vL.2 * iteratedFDeriv ℝ k (fun q => fderiv ℝ g q (0, 1)) p (Fin.init m))
    rw [abs_mul, abs_mul] at hTri
    have hT1 := mul_le_mul hv1 hAppT (abs_nonneg _) (norm_nonneg _)
    have hT2 := mul_le_mul hv2 hAppY (abs_nonneg _) (norm_nonneg _)
    calc |vL.1 * iteratedFDeriv ℝ k (fun q => fderiv ℝ g q (1, 0)) p (Fin.init m) +
            vL.2 * iteratedFDeriv ℝ k (fun q => fderiv ℝ g q (0, 1)) p (Fin.init m)|
        ≤ ‖vL‖ * ((2 : ℝ) ^ k * M * ∏ i : Fin k, ‖Fin.init m i‖) +
          ‖vL‖ * ((2 : ℝ) ^ k * M * ∏ i : Fin k, ‖Fin.init m i‖) := by linarith only [hTri, hT1, hT2]
      _ = (2 : ℝ) ^ (k + 1) * M * ((∏ i : Fin k, ‖Fin.init m i‖) * ‖vL‖) := by rw [pow_succ]; ring
      _ = (2 : ℝ) ^ (k + 1) * M * ∏ i : Fin (k + 1), ‖m i‖ := by rw [hProdSplit]

/-- Subtracting an affine function `q ↦ c₀ + c₁ * q.1` does not change `iteratedFDeriv ℝ k` for `k ≥ 2`. -/
lemma iteratedFDeriv_sub_affine_eq {k : ℕ} (hk : 2 ≤ k) {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ k F p) (c₀ c₁ : ℝ) :
    iteratedFDeriv ℝ k (fun q => F q - c₀ - c₁ * q.1) p = iteratedFDeriv ℝ k F p := by
  let L : ℝ × ℝ → ℝ := fun q => c₀ + c₁ * q.1
  have hEq : (fun q => F q - c₀ - c₁ * q.1) = F + (-L) := funext fun q => by
    change F q - c₀ - c₁ * q.1 = F q + -(c₀ + c₁ * q.1); ring
  have hLCD : ContDiffAt ℝ k L p := contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)
  have hL0 : iteratedFDeriv ℝ k L p = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    ext v
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
    have hF1 : fderiv ℝ L = fun _ => c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      funext q
      have hd := (hasFDerivAt_const (𝕜 := ℝ) c₀ q).add ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul c₁)
      rw [zero_add] at hd
      exact hd.fderiv
    have hF2 : fderiv ℝ (fderiv ℝ L) = fun _ => 0 := by
      rw [hF1]; funext q; exact fderiv_const_apply _
    rw [hF2, iteratedFDeriv_fun_zero]; simp
  rw [hEq]
  ext v
  have hAdd := congr_arg (fun T => T v) (iteratedFDeriv_add_apply (𝕜 := ℝ) (i := k) hF hLCD.neg)
  have hNeg := congr_arg (fun T => T v) (iteratedFDeriv_neg_apply (𝕜 := ℝ) (i := k) (f := L) (x := p))
  change (iteratedFDeriv ℝ k (F + fun x => -L x) p) v = _
  rw [hAdd, ContinuousMultilinearMap.add_apply]
  change (iteratedFDeriv ℝ k F p) v + (iteratedFDeriv ℝ k (-L) p) v = _
  rw [hNeg, ContinuousMultilinearMap.neg_apply, hL0, ContinuousMultilinearMap.zero_apply, neg_zero, add_zero]

/-- Exact scaling law for `iteratedFDeriv ℝ k` under affine zoom `Φ(x) = p₀ + r • x`. -/
lemma iteratedFDeriv_comp_affine_scale {k : ℕ} {p₀ : ℝ × ℝ} {r : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ k F U) {q : ℝ × ℝ} (hq : p₀ + r • q ∈ U)
    (m : Fin k → ℝ × ℝ) :
    iteratedFDeriv ℝ k (fun x => F (p₀ + r • x)) q m =
      r ^ k * iteratedFDeriv ℝ k F (p₀ + r • q) m := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun x => p₀ + r • x
  have hΦCont : Continuous Φ := by unfold Φ; fun_prop
  have hΦCD : ContDiff ℝ (⊤ : ℕ∞) Φ := by unfold Φ; fun_prop
  have hΦFderiv (x : ℝ × ℝ) : HasFDerivAt Φ (r • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := by
    have hAdd := (hasFDerivAt_const (𝕜 := ℝ) p₀ x).add ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
    rwa [zero_add] at hAdd
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    have hPreOpen : IsOpen (Φ ⁻¹' U) := hU.preimage hΦCont
    have hCompCD : ContDiffOn ℝ (k + 1 : ℕ) (fun x => F (Φ x)) (Φ ⁻¹' U) :=
      hF.comp (hΦCD.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn fun _ hx => hx
    have hFD1 : ContDiffAt ℝ k (fderiv ℝ (fun x => F (Φ x))) q :=
      (hCompCD.fderiv_of_isOpen hPreOpen (m := (k : ℕ∞)) (by norm_cast)).contDiffAt (hPreOpen.mem_nhds hq)
    have hFD2 : ContDiffAt ℝ k (fderiv ℝ F) (Φ q) :=
      (hF.fderiv_of_isOpen hU (m := (k : ℕ∞)) (by norm_cast)).contDiffAt (hU.mem_nhds hq)
    let v : ℝ × ℝ := m (Fin.last k)
    have hEv1 : (iteratedFDeriv ℝ k (fderiv ℝ (fun x => F (Φ x))) q (Fin.init m)) v =
        iteratedFDeriv ℝ k (fun x => fderiv ℝ (fun y => F (Φ y)) x v) q (Fin.init m) := by
      have hC := (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left hFD1 (i := k) le_rfl
      simpa [Function.comp_def, ContinuousLinearMap.compContinuousMultilinearMap_coe] using (congr_arg (fun T => T (Fin.init m)) hC).symm
    have hEv2 : (iteratedFDeriv ℝ k (fderiv ℝ F) (Φ q) (Fin.init m)) v =
        iteratedFDeriv ℝ k (fun z => fderiv ℝ F z v) (Φ q) (Fin.init m) := by
      have hC := (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left hFD2 (i := k) le_rfl
      simpa [Function.comp_def, ContinuousLinearMap.compContinuousMultilinearMap_coe] using (congr_arg (fun T => T (Fin.init m)) hC).symm
    have hNear : (fun x => fderiv ℝ (fun y => F (Φ y)) x v) =ᶠ[𝓝 q]
        fun x => r * fderiv ℝ F (Φ x) v := by
      filter_upwards [hPreOpen.mem_nhds hq] with x hx
      have hd := ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      change fderiv ℝ (F ∘ Φ) x v = _
      rw [(hd.comp x (hΦFderiv x)).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.map_smul, smul_eq_mul]
    have hFvCD : ContDiffOn ℝ k (fun z => fderiv ℝ F z v) U :=
      (hF.fderiv_of_isOpen hU (m := (k : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const
    have hFvCompCD : ContDiffAt ℝ k (fun x => fderiv ℝ F (Φ x) v) q :=
      (hFvCD.comp (hΦCD.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn fun _ hx => hx).contDiffAt (hPreOpen.mem_nhds hq)
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right, hEv1, hEv2]
    rw [(hNear.iteratedFDeriv ℝ k).eq_of_nhds]
    have hSmul := congr_arg (fun T => T (Fin.init m))
      (iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := k) (a := r) hFvCompCD)
    change (iteratedFDeriv ℝ k (r • fun x => fderiv ℝ F (Φ x) v) q) (Fin.init m) = _
    rw [hSmul, ContinuousMultilinearMap.smul_apply, smul_eq_mul, ih hFvCD (Fin.init m), pow_succ']
    ring

/-! ### Part 3: Differentiating Weak Divergence-Form Equations & Recursive RHS `rhsF2` -/

set_option maxHeartbeats 800000 in
/-- Differentiating a weak divergence-form PDE in direction `b : Bool`:
if `w ∈ C²(Ω)` solves `div(diag(1, a) ∇w) = ∂_y f₂` on `Metric.ball p₀ r` (`closedBall p₀ r ⊆ Ω`)
with `a, f₂ ∈ C¹(Ω)`, then `w' := ∂_b w` solves
`div(diag(1, a) ∇w') = ∂_y (∂_b f₂ - (∂_b a) * w_y)` on `Metric.ball p₀ r`! -/
theorem weakDivElliptic_deriv_of_C2 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {p₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hClosSub : Metric.closedBall p₀ r ⊆ Ω)
    {a f₂ w : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a Ω) (hf₂ : ContDiffOn ℝ 1 f₂ Ω) (hw : ContDiffOn ℝ 2 w Ω)
    (hPDE : IsWeakDivEllipticRHS (Metric.ball p₀ r) a (fun _ => 0) f₂ w
      (fun p => fderiv ℝ w p (1, 0)) (fun p => fderiv ℝ w p (0, 1)))
    (b : Bool) :
    let w' : ℝ × ℝ → ℝ := fun p => fderiv ℝ w p (partialVec b)
    let f₂' : ℝ × ℝ → ℝ := fun p =>
      fderiv ℝ f₂ p (partialVec b) - fderiv ℝ a p (partialVec b) * fderiv ℝ w p (0, 1)
    IsWeakDivEllipticRHS (Metric.ball p₀ r) a (fun _ => 0) f₂' w'
      (fun p => fderiv ℝ w' p (1, 0)) (fun p => fderiv ℝ w' p (0, 1)) := by
  intro w' f₂'
  let e : ℝ × ℝ := partialVec b
  have hw'CD1 : ContDiffOn ℝ 1 w' Ω :=
    (hw.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hwtCD1 : ContDiffOn ℝ 1 (fun p => fderiv ℝ w p (1, 0)) Ω :=
    (hw.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hwyCD1 : ContDiffOn ℝ 1 (fun p => fderiv ℝ w p (0, 1)) Ω :=
    (hw.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hawyCD1 : ContDiffOn ℝ 1 (fun p => a p * fderiv ℝ w p (0, 1)) Ω := ha.mul hwyCD1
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
  have hSchwarzW (p : ℝ × ℝ) (hp : p ∈ Ω) (u v : ℝ × ℝ) :
      fderiv ℝ (fun q => fderiv ℝ w q u) p v = fderiv ℝ (fun q => fderiv ℝ w q v) p u := by
    have hSymm := (hw.contDiffAt (hΩ.mem_nhds hp)).isSymmSndFDerivAt (by norm_num)
    have hFD (v₁ v₂ : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ w q v₁) p v₂ = fderiv ℝ (fderiv ℝ w) p v₂ v₁ := by
      have h1 := ((hw.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero
      have h2 := ((ContinuousLinearMap.apply ℝ ℝ v₁).hasFDerivAt.comp p h1.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v₁) ∘ fderiv ℝ w) p v₂ = _
      rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [hFD u v, hFD v u]; exact hSymm v u
  have hTestDeriv {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ)
      (hSub : tsupport ψ ⊆ Metric.ball p₀ r) (v : ℝ × ℝ) :
      ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ ψ p v) ∧
      HasCompactSupport (fun p => fderiv ℝ ψ p v) ∧
      tsupport (fun p => fderiv ℝ ψ p v) ⊆ Metric.ball p₀ r := by
    refine ⟨(hψ.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))).clm_apply contDiff_const,
      (hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ v).map_zero, ?_⟩
    exact (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0])
      (isClosed_tsupport _)).trans ((tsupport_fderiv_subset ℝ).trans hSub)
  have hTestSymm {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (p : ℝ × ℝ) (u v : ℝ × ℝ) :
      fderiv ℝ (fun q => fderiv ℝ ψ q u) p v = fderiv ℝ (fun q => fderiv ℝ ψ q v) p u := by
    have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hSymm := (hψ2.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num)
    have hFD (v₁ v₂ : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ ψ q v₁) p v₂ = fderiv ℝ (fderiv ℝ ψ) p v₂ v₁ := by
      have h1 := ((hψ2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable one_ne_zero p).hasFDerivAt
      have h2 := ((ContinuousLinearMap.apply ℝ ℝ v₁).hasFDerivAt.comp p h1).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v₁) ∘ fderiv ℝ ψ) p v₂ = _
      rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [hFD u v, hFD v u]; exact hSymm v u
  have hIBP_b {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g Ω) {φ : ℝ × ℝ → ℝ}
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hComp : HasCompactSupport φ) (hSub : tsupport φ ⊆ Metric.ball p₀ r) :
      (∫ p : ℝ × ℝ, fderiv ℝ g p e * φ p) = -(∫ p : ℝ × ℝ, g p * fderiv ℝ φ p e) := by
    cases b
    · exact (ibp_ball_dir hΩ hr hClosSub hg hφ hComp hSub).1
    · exact (ibp_ball_dir hΩ hr hClosSub hg hφ hComp hSub).2
  have hw'tC : ContinuousOn (fun p => fderiv ℝ w' p (1, 0)) Ω :=
    (hw'CD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have hw'yC : ContinuousOn (fun p => fderiv ℝ w' p (0, 1)) Ω :=
    (hw'CD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  exact {
    w_memLp := hMemLpOfCont hw'CD1.continuousOn
    gt_memLp := hMemLpOfCont hw'tC
    gy_memLp := hMemLpOfCont hw'yC
    weak_dt := fun ψ hψ hComp hSub => (ibp_ball_dir hΩ hr hClosSub hw'CD1 hψ hComp hSub).1
    weak_dy := fun ψ hψ hComp hSub => (ibp_ball_dir hΩ hr hClosSub hw'CD1 hψ hComp hSub).2
    weak_pde := fun ψ hψ hComp hSub => by
      obtain ⟨hψeCD, hψeComp, hψeSub⟩ := hTestDeriv hψ hComp hSub e
      obtain ⟨hψtCD, hψtComp, hψtSub⟩ := hTestDeriv hψ hComp hSub (1, 0)
      obtain ⟨hψyCD, hψyComp, hψySub⟩ := hTestDeriv hψ hComp hSub (0, 1)
      have hBase := hPDE.weak_pde (fun p => fderiv ℝ ψ p e) hψeCD hψeComp hψeSub
      simp only [zero_mul, zero_add] at hBase ⊢
      -- Rewrite `∂_t (∂_e ψ) = ∂_e (∂_t ψ)` and `∂_y (∂_e ψ) = ∂_e (∂_y ψ)`:
      have hSymmL : (∫ p : ℝ × ℝ, (fderiv ℝ w p (1, 0) * fderiv ℝ (fun q => fderiv ℝ ψ q e) p (1, 0) +
          a p * fderiv ℝ w p (0, 1) * fderiv ℝ (fun q => fderiv ℝ ψ q e) p (0, 1))) =
          (∫ p : ℝ × ℝ, fderiv ℝ w p (1, 0) * fderiv ℝ (fun q => fderiv ℝ ψ q (1, 0)) p e) +
          (∫ p : ℝ × ℝ, (a p * fderiv ℝ w p (0, 1)) * fderiv ℝ (fun q => fderiv ℝ ψ q (0, 1)) p e) := by
        obtain ⟨hψteCD, hψteComp, hψteSub⟩ := hTestDeriv hψtCD hψtComp hψtSub e
        obtain ⟨hψyeCD, hψyeComp, hψyeSub⟩ := hTestDeriv hψyCD hψyComp hψySub e
        rw [← integral_add (hIntOfComp hwtCD1.continuousOn hψteCD.continuous hψteComp hψteSub)
          (hIntOfComp hawyCD1.continuousOn hψyeCD.continuous hψyeComp hψyeSub)]
        refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
        rw [hTestSymm hψ p e (1, 0), hTestSymm hψ p e (0, 1)]
      have hSymmR : (∫ p : ℝ × ℝ, f₂ p * fderiv ℝ (fun q => fderiv ℝ ψ q e) p (0, 1)) =
          ∫ p : ℝ × ℝ, f₂ p * fderiv ℝ (fun q => fderiv ℝ ψ q (0, 1)) p e :=
        congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [hTestSymm hψ p e (0, 1)])
      rw [hSymmL, hSymmR] at hBase
      -- Integrate each of the three terms by parts in direction `e`:
      have hI1 := hIBP_b hwtCD1 hψtCD hψtComp hψtSub
      have hI2 := hIBP_b hawyCD1 hψyCD hψyComp hψySub
      have hI3 := hIBP_b hf₂ hψyCD hψyComp hψySub
      -- Replace `∂_e(w_t)` by `w'_t` and `∂_e(a * w_y)` by `(∂_e a) * w_y + a * w'_y`:
      have hEq1 : (∫ p : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ w q (1, 0)) p e * fderiv ℝ ψ p (1, 0)) =
          ∫ p : ℝ × ℝ, fderiv ℝ w' p (1, 0) * fderiv ℝ ψ p (1, 0) := by
        refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
        by_cases hp : p ∈ Metric.ball p₀ r
        · rw [hSchwarzW p (hClosSub (Metric.ball_subset_closedBall hp)) (1, 0) e]
        · have h0 : fderiv ℝ ψ p (1, 0) = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (1, 0)) fun h => hp (hψtSub h)
          simp [h0]
      have hIntAy : Integrable (fun p => (a p * fderiv ℝ w' p (0, 1)) * fderiv ℝ ψ p (0, 1)) volume :=
        hIntOfComp (ha.continuousOn.mul hw'yC) hψyCD.continuous hψyComp hψySub
      have hIntDa : Integrable (fun p => (fderiv ℝ a p e * fderiv ℝ w p (0, 1)) * fderiv ℝ ψ p (0, 1)) volume :=
        hIntOfComp (((ha.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := e))).mul
          hwyCD1.continuousOn) hψyCD.continuous hψyComp hψySub
      have hIntDf2 : Integrable (fun p => fderiv ℝ f₂ p e * fderiv ℝ ψ p (0, 1)) volume :=
        hIntOfComp ((hf₂.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := e)))
          hψyCD.continuous hψyComp hψySub
      have hIntW't : Integrable (fun p => fderiv ℝ w' p (1, 0) * fderiv ℝ ψ p (1, 0)) volume :=
        hIntOfComp hw'tC hψtCD.continuous hψtComp hψtSub
      have hEq2 : (∫ p : ℝ × ℝ, fderiv ℝ (fun q => a q * fderiv ℝ w q (0, 1)) p e * fderiv ℝ ψ p (0, 1)) =
          (∫ p : ℝ × ℝ, (a p * fderiv ℝ w' p (0, 1)) * fderiv ℝ ψ p (0, 1)) +
          (∫ p : ℝ × ℝ, (fderiv ℝ a p e * fderiv ℝ w p (0, 1)) * fderiv ℝ ψ p (0, 1)) := by
        rw [← integral_add hIntAy hIntDa]
        refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
        by_cases hp : p ∈ Metric.ball p₀ r
        · have hpΩ := hClosSub (Metric.ball_subset_closedBall hp)
          have hda := ((ha.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt one_ne_zero).hasFDerivAt
          have hdwy := ((hwyCD1.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt one_ne_zero).hasFDerivAt
          have hProd : fderiv ℝ (fun q => a q * fderiv ℝ w q (0, 1)) p e =
              fderiv ℝ a p e * fderiv ℝ w p (0, 1) + a p * fderiv ℝ (fun q => fderiv ℝ w q (0, 1)) p e := by
            change fderiv ℝ (a * fun q => fderiv ℝ w q (0, 1)) p e = _
            rw [(hda.mul hdwy).fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
          rw [hProd, hSchwarzW p hpΩ (0, 1) e]; ring
        · have h0 : fderiv ℝ ψ p (0, 1) = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun h => hp (hψySub h)
          simp [h0]
      have hLHS : (∫ p : ℝ × ℝ, (fderiv ℝ w' p (1, 0) * fderiv ℝ ψ p (1, 0) +
          a p * fderiv ℝ w' p (0, 1) * fderiv ℝ ψ p (0, 1))) =
          (∫ p : ℝ × ℝ, fderiv ℝ w' p (1, 0) * fderiv ℝ ψ p (1, 0)) +
          (∫ p : ℝ × ℝ, (a p * fderiv ℝ w' p (0, 1)) * fderiv ℝ ψ p (0, 1)) :=
        integral_add hIntW't hIntAy
      have hRHS : (∫ p : ℝ × ℝ, f₂' p * fderiv ℝ ψ p (0, 1)) =
          (∫ p : ℝ × ℝ, fderiv ℝ f₂ p e * fderiv ℝ ψ p (0, 1)) -
          (∫ p : ℝ × ℝ, (fderiv ℝ a p e * fderiv ℝ w p (0, 1)) * fderiv ℝ ψ p (0, 1)) := by
        rw [← integral_sub hIntDf2 hIntDa]
        refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
        dsimp only [f₂', e]; ring
      rw [hLHS, hRHS]
      linarith only [hBase, hI1, hI2, hI3, hEq1, hEq2]
  }

/-- Explicit recursive RHS `f₂` for the divergence-form elliptic equation solved by `iterPartial F γ`:
- For `|γ| ≤ 1`: `rhsF2 a F γ = 0` (`F_t` and `F_y` solve the homogeneous equation).
- For `γ = b :: c :: β`: `rhsF2 a F (b :: c :: β) = ∂_b (rhsF2 a F (c :: β)) - (∂_b a) * ∂_y (iterPartial F (c :: β))`. -/
def rhsF2 (a F : ℝ × ℝ → ℝ) : List Bool → (ℝ × ℝ → ℝ)
  | [] => fun _ => 0
  | [_] => fun _ => 0
  | b :: c :: β => fun p =>
      fderiv ℝ (rhsF2 a F (c :: β)) p (partialVec b) -
        fderiv ℝ a p (partialVec b) * fderiv ℝ (iterPartial F (c :: β)) p (0, 1)

/-- Explicit uniform `IsHolderJet` bound constant for `rhsF2 a F γ` depending ONLY on
`(|γ|, m, C_a, C_F)`! -/
def rhsF2Bound (C_a C_F : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, m => rhsF2Bound C_a C_F (n + 1) (m + 1) + (2 : ℝ) ^ (m + 1) * C_a * C_F

lemma rhsF2Bound_nonneg {C_a C_F : ℝ} (hCa : 0 ≤ C_a) (hCF : 0 ≤ C_F) (n m : ℕ) :
    0 ≤ rhsF2Bound C_a C_F n m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih =>
    cases n with
    | zero => exact le_rfl
    | succ n' =>
      dsimp only [rhsF2Bound]
      exact add_nonneg (ih (m + 1)) (by positivity)

/-- Every iterated coordinate partial `iterPartial g δ` of an `IsHolderJet U (δ.length + n)`
function is `IsHolderJet U n` with the same constant `C`. -/
lemma IsHolderJet.of_iterPartial {U : Set (ℝ × ℝ)} (hU : IsOpen U) {α C : ℝ} {g : ℝ × ℝ → ℝ} :
    ∀ (δ : List Bool) (n : ℕ), IsHolderJet U (δ.length + n) α C g →
      IsHolderJet U n α C (iterPartial g δ)
  | [], _, h => by simpa using h
  | d :: δ, n, h => by
    have hEq : (d :: δ).length + n = δ.length + (n + 1) := by simp <;> omega
    rw [hEq] at h
    exact (IsHolderJet.of_iterPartial hU δ (n + 1) h).partial hU d

/-- `ContDiffOn` version of `IsHolderJet.of_iterPartial`. -/
lemma ContDiffOn.of_iterPartial {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g : ℝ × ℝ → ℝ} :
    ∀ (δ : List Bool) (n : ℕ), ContDiffOn ℝ (δ.length + n : ℕ) g U →
      ContDiffOn ℝ n (iterPartial g δ) U
  | [], _, h => by simpa using h
  | d :: δ, n, h => by
    have hEq : (d :: δ).length + n = δ.length + (n + 1) := by simp <;> omega
    rw [hEq] at h
    have hPrev := ContDiffOn.of_iterPartial hU δ (n + 1) h
    exact (hPrev.fderiv_of_isOpen hU (m := (n : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const

/-- Upgrading `IsHolderJet` order from `k + 1` to `k + 2` once every `k`-th partial is `IsHolderJet` of order `2`. -/
lemma IsHolderJet.lift_order_of_iterPartial {U : Set (ℝ × ℝ)} (hU : IsOpen U) {α C₀ C₁ : ℝ} :
    ∀ (k : ℕ) {g : ℝ × ℝ → ℝ},
      IsHolderJet U (k + 1) α C₀ g →
      (∀ β : List Bool, β.length = k → IsHolderJet U 2 α C₁ (iterPartial g β)) →
      IsHolderJet U (k + 2) α (max C₀ C₁) g
  | 0, g, _, hTop => (hTop [] rfl).mono_const (le_max_right C₀ C₁)
  | k + 1, g, hg, hTop => by
    have hSide (c : Bool) : IsHolderJet U (k + 2) α (max C₀ C₁) (fun p => fderiv ℝ g p (partialVec c)) := by
      refine IsHolderJet.lift_order_of_iterPartial hU k (hg.partial hU c) fun β hβ => ?_
      rw [iterPartial_fderiv]
      exact hTop (β ++ [c]) (by simp [hβ])
    have hRes := IsHolderJet.of_succ hU (hg.contDiff.of_le (by norm_cast <;> omega))
      (fun p hp => hg.bound [] (Nat.zero_le _) p hp)
      (fun p hp q hq => hg.holder [] (Nat.zero_le _) p hp q hq)
      (hSide false) (hSide true)
    refine hRes.mono_const (max_le (le_max_left _ _) le_rfl)

/-- Smoothness of `rhsF2 a F γ`: if `F ∈ C^{|γ| + m}` and `a ∈ C^{|γ| - 1 + m}` on open `U`,
then `rhsF2 a F γ ∈ C^m` on `U`. -/
lemma rhsF2_contDiffOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a F : ℝ × ℝ → ℝ} :
    ∀ (γ : List Bool) (m : ℕ), 1 ≤ γ.length →
      ContDiffOn ℝ (γ.length + m : ℕ) F U →
      ContDiffOn ℝ (γ.length - 1 + m : ℕ) a U →
      ContDiffOn ℝ m (rhsF2 a F γ) U
  | [], _, hLen, _, _ => absurd hLen (by simp)
  | [_], _, _, _, _ => contDiffOn_const
  | b :: c :: β, m, _, hF, ha => by
    have hEqF : (b :: c :: β).length + m = (c :: β).length + (m + 1) := by simp <;> omega
    have hF' : ContDiffOn ℝ ((c :: β).length + (m + 1) : ℕ) F U := by rwa [← hEqF]
    have ha' : ContDiffOn ℝ ((c :: β).length - 1 + (m + 1) : ℕ) a U :=
      ha.of_le (by norm_cast <;> simp <;> omega)
    have hRec := rhsF2_contDiffOn hU (c :: β) (m + 1) (by simp) hF' ha'
    have hT1 : ContDiffOn ℝ m (fun p => fderiv ℝ (rhsF2 a F (c :: β)) p (partialVec b)) U :=
      (hRec.fderiv_of_isOpen hU (m := (m : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const
    have ha1 : ContDiffOn ℝ (m + 1 : ℕ) a U := ha.of_le (by norm_cast <;> simp <;> omega)
    have hDa : ContDiffOn ℝ m (fun p => fderiv ℝ a p (partialVec b)) U :=
      (ha1.fderiv_of_isOpen hU (m := (m : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const
    have hEqT : (true :: c :: β).length + m = (b :: c :: β).length + m := by simp
    have hFw : ContDiffOn ℝ m (iterPartial F (true :: c :: β)) U :=
      ContDiffOn.of_iterPartial hU (true :: c :: β) m (by rwa [hEqT])
    exact hT1.sub (hDa.mul hFw)

/-- Regularity of `rhsF2 a F γ`: if `F` is `IsHolderJet U (γ.length + m)` and `a` is
`IsHolderJet U (γ.length - 1 + m)`, then `rhsF2 a F γ` is `IsHolderJet U m` with uniform bound
`rhsF2Bound C_a C_F γ.length m`! -/
theorem rhsF2_isHolderJet {U : Set (ℝ × ℝ)} (hU : IsOpen U) {α C_a C_F : ℝ}
    (hCa : 0 ≤ C_a) (hCF : 0 ≤ C_F) {a F : ℝ × ℝ → ℝ} :
    ∀ (γ : List Bool) (m : ℕ), 1 ≤ γ.length →
      IsHolderJet U (γ.length + m) α C_F F →
      IsHolderJet U (γ.length - 1 + m) α C_a a →
      IsHolderJet U m α (rhsF2Bound C_a C_F γ.length m) (rhsF2 a F γ)
  | [], _, hLen, _, _ => absurd hLen (by simp)
  | [_], m, _, _, _ => by
    simpa [rhsF2, rhsF2Bound] using IsHolderJet.const hU m α 0
  | b :: c :: β, m, _, hF, ha => by
    have hEqF : (b :: c :: β).length + m = (c :: β).length + (m + 1) := by simp <;> omega
    have hF' : IsHolderJet U ((c :: β).length + (m + 1)) α C_F F := by rwa [← hEqF]
    have ha' : IsHolderJet U ((c :: β).length - 1 + (m + 1)) α C_a a :=
      ha.mono_order (by simp <;> omega)
    have hRec := rhsF2_isHolderJet hU hCa hCF (c :: β) (m + 1) (by simp) hF' ha'
    have hT1 := hRec.partial hU b
    have ha1 : IsHolderJet U (m + 1) α C_a a := ha.mono_order (by simp <;> omega)
    have hDa := ha1.partial hU b
    have hEqT : (true :: c :: β).length + m = (b :: c :: β).length + m := by simp
    have hDyF : IsHolderJet U m α C_F (iterPartial F (true :: c :: β)) :=
      IsHolderJet.of_iterPartial hU (true :: c :: β) m (by rwa [hEqT])
    have hT2 := hDa.mul hU hCa hCF hDyF
    have hSub := hT1.sub hU hT2
    simpa only [rhsF2, rhsF2Bound, List.length_cons, partialVec_true,iterPartial] using hSub

/-- Weak divergence-form PDE for every iterated partial `iterPartial F γ` (`|γ| ≥ 1`) on `ball p₀ r`
when `F ∈ C^{|γ| + 1}(Ω)` solves `SatisfiesInverseHeightEquation` with `F_y < 0` on `Ω ⊇ closedBall p₀ r`. -/
theorem weakDivElliptic_iterPartial_rhsF2 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {p₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hClosSub : Metric.closedBall p₀ r ⊆ Ω)
    {F : ℝ × ℝ → ℝ} (hPDE : ∀ p ∈ Ω, SatisfiesInverseHeightEquation F p)
    (hFyNeg : ∀ p ∈ Ω, inverseHeightPartialY F p < 0) :
    let a : ℝ × ℝ → ℝ := fun p => Real.pi ^ 2 / (fderiv ℝ F p (0, 1)) ^ 4
    ∀ γ : List Bool, 1 ≤ γ.length → ContDiffOn ℝ (γ.length + 1 : ℕ) F Ω →
      IsWeakDivEllipticRHS (Metric.ball p₀ r) a (fun _ => 0) (rhsF2 a F γ)
        (iterPartial F γ)
        (fun p => fderiv ℝ (iterPartial F γ) p (1, 0))
        (fun p => fderiv ℝ (iterPartial F γ) p (0, 1)) := by
  intro a γ
  induction γ with
  | nil => intro hLen; exact absurd hLen (by simp)
  | cons b tail ih =>
    intro _ hF
    cases tail with
    | nil =>
      have hF2 : ContDiffOn ℝ 2 F Ω := by simpa using hF
      have hBase := inverseHeight_weakDivElliptic_of_C2 hΩ hr hClosSub hF2 hPDE hFyNeg
      cases b
      · exact hBase.2
      · exact hBase.1
    | cons c β =>
      have hPrevPDE := ih (by simp) (hF.of_le (by norm_cast <;> simp))
      have hF_y_eq (p : ℝ × ℝ) (hp : p ∈ Ω) : fderiv ℝ F p (0, 1) = inverseHeightPartialY F p :=
        (inverseHeightPartialY_eq_fderiv ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_cast <;> simp))).symm
      have haCD : ContDiffOn ℝ ((c :: β).length + 1 : ℕ) a Ω := by
        have hFyCD : ContDiffOn ℝ ((c :: β).length + 1 : ℕ) (fun p => fderiv ℝ F p (0, 1)) Ω :=
          (hF.fderiv_of_isOpen hΩ (m := (((c :: β).length + 1 : ℕ) : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const
        exact contDiffOn_const.div (hFyCD.pow 4) fun p hp =>
          pow_ne_zero 4 (by rw [hF_y_eq p hp]; exact (hFyNeg p hp).ne)
      have haCD1 : ContDiffOn ℝ 1 a Ω := haCD.of_le (by norm_cast)
      have hEq2 : (b :: c :: β).length + 1 = (c :: β).length + 2 := by simp
      have hF2' : ContDiffOn ℝ ((c :: β).length + 2 : ℕ) F Ω := by rwa [← hEq2]
      have hf₂CD1 : ContDiffOn ℝ 1 (rhsF2 a F (c :: β)) Ω :=
        rhsF2_contDiffOn hΩ (c :: β) 1 (by simp) (hF2'.of_le (by norm_cast <;> omega))
          (haCD.of_le (by norm_cast <;> simp))
      have hwCD2 : ContDiffOn ℝ 2 (iterPartial F (c :: β)) Ω :=
        ContDiffOn.of_iterPartial hΩ (c :: β) 2 hF2'
      exact weakDivElliptic_deriv_of_C2 hΩ hr hClosSub haCD1 hf₂CD1 hwCD2 hPrevPDE b

/-! ### Part 4: Interior `C^k` Bootstrap on Unit Ball and Arbitrary Balls -/

/-- Helper: Lipschitz bound from bounded gradient on a ball (via 1D FTC along the connecting segment). -/
lemma abs_sub_le_of_grad_bound_ball {p₀ : ℝ × ℝ} {R M : ℝ} (hM : 0 ≤ M)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Metric.ball p₀ R))
    (hGrad : ∀ q ∈ Metric.ball p₀ R, |fderiv ℝ g q (1, 0)| ≤ M ∧ |fderiv ℝ g q (0, 1)| ≤ M)
    {p q : ℝ × ℝ} (hp : p ∈ Metric.ball p₀ R) (hq : q ∈ Metric.ball p₀ R) :
    |g p - g q| ≤ 2 * M * dist p q := by
  let seg (s : ℝ) : ℝ × ℝ := q + s • (p - q)
  have hSegIn (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : seg s ∈ Metric.ball p₀ R := by
    have hConv := convex_ball p₀ R
    have hEq : seg s = (1 - s) • q + s • p := by
      dsimp only [seg]; ext <;> simp <;> ring
    rw [hEq]
    exact hConv hq hp (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hDer (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun τ => g (seg τ)) (fderiv ℝ g (seg s) (p - q)) s := by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hd1 := ((hg.contDiffAt (Metric.isOpen_ball.mem_nhds (hSegIn s hs))).differentiableAt one_ne_zero).hasFDerivAt
    have hd2 : HasDerivAt seg (p - q) s := by
      have h := (hasDerivAt_id s).smul_const (p - q) |>.const_add q
      simpa [seg] using h
    exact hd1.comp_hasDerivAt s hd2
  have hCont : ContinuousOn (fun s => fderiv ℝ g (seg s) (p - q)) (Icc 0 1) := by
    have hFDCont : ContinuousOn (fun x => fderiv ℝ g x (p - q)) (Metric.ball p₀ R) :=
      (hg.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply (continuousOn_const (c := p - q))
    have hSegCont : ContinuousOn seg (Icc 0 1) :=
      (continuous_const.add ((continuous_id : Continuous (fun s : ℝ => s)).smul continuous_const)).continuousOn
    exact hFDCont.comp hSegCont hSegIn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hDer
    (hCont.intervalIntegrable_of_Icc zero_le_one)
  have hSeg1 : seg 1 = p := by dsimp only [seg]; ext <;> simp
  have hSeg0 : seg 0 = q := by dsimp only [seg]; ext <;> simp
  rw [hSeg1, hSeg0] at hFTC
  rw [← hFTC]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  have hPt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |fderiv ℝ g (seg s) (p - q)| ≤ 2 * M * dist p q := by
    have hSplit : p - q = (p.1 - q.1) • ((1 : ℝ), (0 : ℝ)) + (p.2 - q.2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hSplit, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
      smul_eq_mul, smul_eq_mul]
    have hT := abs_add_le ((p.1 - q.1) * fderiv ℝ g (seg s) (1, 0)) ((p.2 - q.2) * fderiv ℝ g (seg s) (0, 1))
    rw [abs_mul, abs_mul] at hT
    have hD1 : |p.1 - q.1| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hD2 : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have hG := hGrad (seg s) (hSegIn s hs)
    have hA := mul_le_mul hD1 hG.1 (abs_nonneg _) dist_nonneg
    have hB := mul_le_mul hD2 hG.2 (abs_nonneg _) dist_nonneg
    linarith only [hT, hA, hB]
  have hMono := intervalIntegral.integral_mono_on zero_le_one
    (hCont.intervalIntegrable_of_Icc zero_le_one).abs
    (intervalIntegrable_const (μ := volume) (c := 2 * M * dist p q)) hPt
  simpa using hMono

set_option maxHeartbeats 800000 in
/-- **Unit-Ball Higher Interior Regularity (`C^{k+2, α_k}` Jet Induction)**:
for every `k : ℕ`, there is a constant `M_k > 0` depending ONLY on `(c_lo, c_hi, k)` such that
for every `C²` inverse-height solution `F` on `Ω ⊇ closedBall 0 1` with `-F_y ∈ [c_lo, c_hi]`,
its affine normalization `F₀(p) = F(p) - F(0) - F_t(0) * p.1` satisfies
`IsHolderJet (Metric.ball 0 (1/2 + (1/4) * (1/2)^k)) (k + 2) (α₀ / 2^(k + 1)) M_k F₀`! -/
theorem inverseHeight_unitBall_normalized_holderJet {c_lo c_hi : ℝ}
    (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) :
    let lam : ℝ := Real.pi ^ 2 / c_hi ^ 4
    let Lam : ℝ := Real.pi ^ 2 / c_lo ^ 4
    let α₀ : ℝ := widmanExp lam Lam
    ∀ k : ℕ, ∃ M : ℝ, 0 < M ∧
      ∀ {Ω : Set (ℝ × ℝ)}, IsOpen Ω → Metric.closedBall (0 : ℝ × ℝ) 1 ⊆ Ω →
        ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 F Ω →
          (∀ p ∈ Ω, SatisfiesInverseHeightEquation F p) →
          (∀ p ∈ Ω, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
          let F₀ : ℝ × ℝ → ℝ := fun p => F p - F 0 - fderiv ℝ F 0 (1, 0) * p.1
          IsHolderJet (Metric.ball (0 : ℝ × ℝ) (1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k))
            (k + 2) (α₀ / (2 : ℝ) ^ (k + 1)) M F₀ := by
  intro lam Lam α₀
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  have hlamPos : 0 < lam := by dsimp only [lam]; positivity
  have hLamGe : lam ≤ Lam := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hclo.le hchi 4)
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlamPos
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  obtain ⟨C_y, hCyPos, hFyUnit⟩ := inverseHeight_unitBall_Fy_C1_holder_bound hclo hchi
  -- Widman exponent bounds `0 < α₀ ≤ 1 / 2`:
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
  -- Helper: from `IsHolderJet U (n + 1) α M F₀` and `-F₀_y ∈ [c_lo, c_hi]`, derive `IsHolderJet U n α C_a a`!
  let aJetConst (M : ℝ) (n : ℕ) : ℝ :=
    Real.pi ^ 2 * invJetConst (c_lo ^ 4) ((2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (n + 1) * M * M) * ((2 : ℝ) ^ (n + 1) * M * M)) n
  have haJetConstNN {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : 0 ≤ aJetConst M n := by
    dsimp only [aJetConst]
    exact mul_nonneg (by positivity) (invJetConst_nonneg (pow_pos hclo 4) (by positivity) n)
  have hJetOfA {U : Set (ℝ × ℝ)} (hU : IsOpen U) {n : ℕ} {α M : ℝ} (hM : 0 ≤ M)
      {F₀ : ℝ × ℝ → ℝ} (hF₀ : IsHolderJet U (n + 1) α M F₀)
      (hFyLo : ∀ p ∈ U, c_lo ≤ -fderiv ℝ F₀ p (0, 1)) :
      IsHolderJet U n α (aJetConst M n) (fun p => Real.pi ^ 2 / (fderiv ℝ F₀ p (0, 1)) ^ 4) := by
    have hFy := hF₀.partial hU true
    have hFy2 := hFy.mul hU hM hM hFy
    have hM2NN : 0 ≤ (2 : ℝ) ^ (n + 1) * M * M := by positivity
    have hFy4 := hFy2.mul hU hM2NN hM2NN hFy2
    have hEq4 : Set.EqOn (fun p => (fderiv ℝ F₀ p (0, 1)) ^ 4)
        (fun p => (fderiv ℝ F₀ p (0, 1) * fderiv ℝ F₀ p (0, 1)) * (fderiv ℝ F₀ p (0, 1) * fderiv ℝ F₀ p (0, 1))) U :=
      fun _ _ => by ring
    have hFy4' := hFy4.congr hU hEq4
    have hLo4 : ∀ p ∈ U, c_lo ^ 4 ≤ |(fderiv ℝ F₀ p (0, 1)) ^ 4| := fun p hp => by
      rw [abs_pow, ← abs_neg]
      exact pow_le_pow_left₀ hclo.le ((hFyLo p hp).trans (le_abs_self _)) 4
    have hInv := hFy4'.inv hU (pow_pos hclo 4) (by positivity) hLo4
    have hScaled := hInv.const_mul hU (Real.pi ^ 2)
    rw [abs_of_pos (by positivity : 0 < Real.pi ^ 2)] at hScaled
    exact hScaled.congr hU fun _ _ => div_eq_mul_inv _ _
  -- Helper: `F₀` inherits `ContDiffOn ℝ 2`, `SatisfiesInverseHeightEquation`, and `-F₀_y ∈ [c_lo, c_hi]` from `F`:
  have hNormProps {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hClosSub : Metric.closedBall (0 : ℝ × ℝ) 1 ⊆ Ω)
      {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
      (hPDE : ∀ p ∈ Ω, SatisfiesInverseHeightEquation F p)
      (hFyB : ∀ p ∈ Ω, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) :
      let F₀ : ℝ × ℝ → ℝ := fun p => F p - F 0 - fderiv ℝ F 0 (1, 0) * p.1
      ContDiffOn ℝ 2 F₀ Ω ∧
      (∀ p ∈ Ω, SatisfiesInverseHeightEquation F₀ p) ∧
      (∀ p ∈ Ω, c_lo ≤ -inverseHeightPartialY F₀ p ∧ -inverseHeightPartialY F₀ p ≤ c_hi) ∧
      F₀ 0 = 0 ∧ fderiv ℝ F₀ 0 (1, 0) = 0 ∧
      (∀ p ∈ Ω, fderiv ℝ F₀ p (0, 1) = fderiv ℝ F p (0, 1)) := by
    intro F₀
    let c₀ : ℝ := F 0
    let c₁ : ℝ := fderiv ℝ F 0 (1, 0)
    have hF₀CD : ContDiffOn ℝ 2 F₀ Ω :=
      (hF.sub contDiffOn_const).sub (contDiffOn_const.mul contDiffOn_fst)
    have hF₀Fderiv (p : ℝ × ℝ) (hp : p ∈ Ω) (v : ℝ × ℝ) :
        fderiv ℝ F₀ p v = fderiv ℝ F p v - c₁ * v.1 := by
      have hdF := ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
      have hdL : HasFDerivAt (fun q : ℝ × ℝ => c₀ + c₁ * q.1) (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        have h := (hasFDerivAt_const (𝕜 := ℝ) c₀ p).add ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul c₁)
        rwa [zero_add] at h
      have hEq : F₀ = F - fun q : ℝ × ℝ => c₀ + c₁ * q.1 := funext fun q => by
        change F q - c₀ - c₁ * q.1 = F q - (c₀ + c₁ * q.1); ring
      rw [hEq, (hdF.sub hdL).fderiv, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul]
    have hPyEq (p : ℝ × ℝ) (hp : p ∈ Ω) : inverseHeightPartialY F₀ p = inverseHeightPartialY F p := by
      rw [inverseHeightPartialY_eq_fderiv ((hF₀CD.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)),
        inverseHeightPartialY_eq_fderiv ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)),
        hF₀Fderiv p hp (0, 1)]; ring
    have hSecEq (p : ℝ × ℝ) (hp : p ∈ Ω) :
        inverseHeightSecondT F₀ p = inverseHeightSecondT F p ∧
        inverseHeightSecondY F₀ p = inverseHeightSecondY F p := by
      constructor
      · unfold inverseHeightSecondT
        have h1 : deriv (fun s => F₀ (s, p.2)) =ᶠ[𝓝 p.1] fun t => deriv (fun s => F (s, p.2)) t - c₁ := by
          filter_upwards [(hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with t ht
          have hdF := (((hF.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t p.2))
          have hdSub : HasDerivAt (fun s => F₀ (s, p.2)) (fderiv ℝ F (t, p.2) (1, 0) - c₁) t := by
            have h := (hdF.sub (hasDerivAt_const t c₀)).sub ((hasDerivAt_id t).const_mul c₁)
            simpa [F₀,c₀,c₁,Function.comp_def,Pi.sub_def] using h
          exact hdSub.deriv.trans (congr_arg (· - c₁) hdF.deriv.symm)
        rw [h1.deriv_eq]; exact deriv_sub_const c₁
      · unfold inverseHeightSecondY
        have h1 : (fun y => F₀ (p.1, y)) = fun y => F (p.1, y) - (c₀ + c₁ * p.1) := funext fun y => by
          dsimp only [F₀, c₀, c₁]; ring
        rw [h1]
        have hD1 : deriv (fun y => F (p.1, y) - (c₀ + c₁ * p.1)) = deriv (fun y => F (p.1, y)) :=
          funext fun y => deriv_sub_const _
        rw [hD1]
    have h0Ω : (0 : ℝ × ℝ) ∈ Ω := hClosSub (Metric.mem_closedBall_self zero_le_one)
    refine ⟨hF₀CD, fun p hp => ?_, fun p hp => by rw [hPyEq p hp]; exact hFyB p hp, ?_, ?_, fun p hp => ?_⟩
    · unfold SatisfiesInverseHeightEquation
      rw [(hSecEq p hp).1, (hSecEq p hp).2, hPyEq p hp]; exact hPDE p hp
    · dsimp only [F₀]; simp
    · rw [hF₀Fderiv 0 h0Ω (1, 0)]; dsimp only [c₁]; ring
    · rw [hF₀Fderiv p hp (0, 1)]; ring
  -- Now prove the theorem by induction on `k : ℕ`!
  intro k
  induction k with
  | zero =>
    -- Base case `k = 0`: `B_0 = Metric.ball 0 (3 / 4)`, `α_0 = α₀ / 2`.
    let C_y1 : ℝ := max (max c_hi C_y) (C_y * (2 : ℝ) ^ (α₀ / 2))
    have hCy1Pos : 0 < C_y1 := lt_of_lt_of_le (lt_of_lt_of_le hchiPos (le_max_left _ _)) (le_max_left _ _)
    let C_a0 : ℝ := max Lam (4 * Real.pi ^ 2 * c_hi ^ 3 / c_lo ^ 8 * C_y1)
    have hCa0NN : 0 ≤ C_a0 := le_trans (hlamPos.le.trans hLamGe) (le_max_left _ _)
    let C_d2 : ℝ := max C_y1 (2 * C_a0 * C_y1)
    have hCd2Pos : 0 < C_d2 := lt_of_lt_of_le hCy1Pos (le_max_left _ _)
    let C_t0 : ℝ := max (2 * C_d2 * (3 / 4 : ℝ)) (2 * C_d2 * (2 : ℝ) ^ (1 - α₀ / 2))
    let C_t1 : ℝ := max C_t0 C_d2
    have hCt1Pos : 0 < C_t1 := lt_of_lt_of_le hCd2Pos (le_max_right _ _)
    let C_g1 : ℝ := max C_t1 C_y1
    have hCg1Pos : 0 < C_g1 := lt_of_lt_of_le hCt1Pos (le_max_left _ _)
    let C_f0 : ℝ := max (2 * C_g1 * (3 / 4 : ℝ)) (2 * C_g1 * (2 : ℝ) ^ (1 - α₀ / 2))
    let M₀ : ℝ := max C_f0 C_g1
    have hM₀Pos : 0 < M₀ := lt_of_lt_of_le hCg1Pos (le_max_right _ _)
    refine ⟨M₀, hM₀Pos, fun {Ω} hΩ hClosSub {F} hF hPDE hFyB => ?_⟩
    intro F₀
    obtain ⟨hF₀CD, hF₀PDE, hF₀FyB, hF₀0, hF₀t0, _⟩ := hNormProps hΩ hClosSub hF hPDE hFyB
    obtain ⟨hFySup, hFyHold⟩ := hFyUnit hΩ hClosSub hF₀CD hF₀PDE hF₀FyB
    rw [show (1 / 2 : ℝ) + 1 / 4 * (1 / 2 : ℝ) ^ 0 = 3 / 4 by norm_num,
      show (2 : ℝ) ^ (0 + 1) = 2 by norm_num]
    let B0 : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) (3 / 4)
    have hB0Sub13 : B0 ⊆ Metric.ball (0 : ℝ × ℝ) (13 / 16) := Metric.ball_subset_ball (by norm_num)
    have hB0SubΩ : B0 ⊆ Ω := (Metric.ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans
      (Metric.ball_subset_closedBall.trans hClosSub)
    have hDiamB0 {p q : ℝ × ℝ} (hp : p ∈ B0) (hq : q ∈ B0) : dist p q ≤ 2 := by
      rw [Metric.mem_ball] at hp hq; linarith only [dist_triangle_right p q 0, hp, hq]
    have hPowDown {d γ₁ γ₂ : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
        d ^ γ₂ ≤ (2 : ℝ) ^ (γ₂ - γ₁) * d ^ γ₁ := by
      rcases hd0.eq_or_lt with rfl | hdPos
      · rw [Real.zero_rpow (hγ₁.trans_le hγ).ne', Real.zero_rpow hγ₁.ne', mul_zero]
      · rw [show d ^ γ₂ = d ^ (γ₂ - γ₁) * d ^ γ₁ by rw [← Real.rpow_add hdPos, sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd0 hd2 (sub_nonneg.mpr hγ)) (Real.rpow_nonneg hd0 _)
    let F₀_t : ℝ × ℝ → ℝ := fun p => fderiv ℝ F₀ p (1, 0)
    let F₀_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ F₀ p (0, 1)
    have hFtCD1 : ContDiffOn ℝ 1 F₀_t Ω := (hF₀CD.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    have hFyCD1 : ContDiffOn ℝ 1 F₀_y Ω := (hF₀CD.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
    -- 1. `IsHolderJet B0 1 (α₀ / 2) C_y1 F₀_y`:
    have hJetFy : IsHolderJet B0 1 (α₀ / 2) C_y1 F₀_y := by
      have hSideT : IsHolderJet B0 0 (α₀ / 2) C_y (fun p => fderiv ℝ F₀_y p (1, 0)) := by
        refine ⟨contDiffOn_zero.mpr (((hFyCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
            (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).mono hB0SubΩ),
          fun β hβ p hp => ?_, fun β hβ p hp q hq => ?_⟩
        · cases β with | nil => exact (hFySup p (hB0Sub13 hp)).2.1 | cons _ _ => simp at hβ
        · cases β with | nil => exact (hFyHold p (hB0Sub13 hp) q (hB0Sub13 hq)).2.1 | cons _ _ => simp at hβ
      have hSideY : IsHolderJet B0 0 (α₀ / 2) C_y (fun p => fderiv ℝ F₀_y p (0, 1)) := by
        refine ⟨contDiffOn_zero.mpr (((hFyCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
            (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).mono hB0SubΩ),
          fun β hβ p hp => ?_, fun β hβ p hp q hq => ?_⟩
        · cases β with | nil => exact (hFySup p (hB0Sub13 hp)).2.2 | cons _ _ => simp at hβ
        · cases β with | nil => exact (hFyHold p (hB0Sub13 hp) q (hB0Sub13 hq)).2.2 | cons _ _ => simp at hβ
      have hHoldFy (p : ℝ × ℝ) (hp : p ∈ B0) (q : ℝ × ℝ) (hq : q ∈ B0) :
          |F₀_y p - F₀_y q| ≤ C_y1 * dist p q ^ (α₀ / 2) := by
        have h1 := (hFyHold p (hB0Sub13 hp) q (hB0Sub13 hq)).1
        have h2 := hPowDown dist_nonneg (hDiamB0 hp hq) (half_pos hα₀Pos) (by linarith only [hα₀Pos] : α₀ / 2 ≤ α₀)
        rw [show α₀ - α₀ / 2 = α₀ / 2 by ring] at h2
        calc |F₀_y p - F₀_y q| ≤ C_y * dist p q ^ α₀ := h1
          _ ≤ C_y * ((2 : ℝ) ^ (α₀ / 2) * dist p q ^ (α₀ / 2)) := mul_le_mul_of_nonneg_left h2 hCyPos.le
          _ = (C_y * (2 : ℝ) ^ (α₀ / 2)) * dist p q ^ (α₀ / 2) := by ring
          _ ≤ C_y1 * dist p q ^ (α₀ / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
      have h0 := IsHolderJet.of_succ Metric.isOpen_ball (hFyCD1.mono hB0SubΩ)
        (C₀ := C_y1) (C₁ := C_y)
        (fun p hp => (hFySup p (hB0Sub13 hp)).1.trans ((le_max_left c_hi C_y).trans (le_max_left _ _)))
        hHoldFy hSideT hSideY
      exact h0.mono_const (max_le le_rfl ((le_max_right c_hi C_y).trans (le_max_left _ _)))
    -- 2. `IsHolderJet B0 0 (α₀ / 2) C_a0 a`:
    have hFyEq (p : ℝ × ℝ) (hp : p ∈ Ω) : F₀_y p = inverseHeightPartialY F₀ p :=
      (inverseHeightPartialY_eq_fderiv ((hF₀CD.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num))).symm
    let a : ℝ × ℝ → ℝ := fun p => Real.pi ^ 2 / (F₀_y p) ^ 4
    have hJetA0 : IsHolderJet B0 0 (α₀ / 2) C_a0 a := by
      have haCont : ContinuousOn a B0 := by
        have hDen : ContinuousOn (fun p => F₀_y p ^ 4) B0 := (hFyCD1.continuousOn.mono hB0SubΩ).pow 4
        have hNZ : ∀ p ∈ B0, F₀_y p ^ (4:ℕ) ≠ 0 := by
          intro p hp
          apply pow_ne_zero
          rw [hFyEq p (hB0SubΩ hp)]
          linarith only [(hF₀FyB p (hB0SubΩ hp)).1, hclo]
        have h := (continuousOn_const (c := Real.pi^2)).div hDen hNZ
        exact h
      refine ⟨contDiffOn_zero.mpr haCont, fun β hβ p hp => ?_, fun β hβ p hp q hq => ?_⟩
      · cases β with
        | nil =>
          have hpΩ := hB0SubΩ hp
          have h1 : c_lo ≤ -F₀_y p := by rw [hFyEq p hpΩ]; exact (hF₀FyB p hpΩ).1
          have hPos : 0 < a p := div_pos (by positivity) (by rw [show (F₀_y p) ^ 4 = (-F₀_y p) ^ 4 by ring]; exact pow_pos (hclo.trans_le h1) 4)
          rw [iterPartial_nil, abs_of_pos hPos]
          have hLe : a p ≤ Lam := by
            dsimp only [a, Lam]; rw [show (F₀_y p) ^ 4 = (-F₀_y p) ^ 4 by ring]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hclo.le h1 4)
          exact hLe.trans (le_max_left _ _)
        | cons _ _ => simp at hβ
      · cases β with
        | nil =>
          have hpΩ := hB0SubΩ hp; have hqΩ := hB0SubΩ hq
          have hLip := abs_piSq_div_pow4_sub_le (c_hi := c_hi) (p := F₀_y p) (q := F₀_y q) hclo
            (by rw [hFyEq p hpΩ]; exact (hF₀FyB p hpΩ).1) (by rw [hFyEq p hpΩ]; exact (hF₀FyB p hpΩ).2)
            (by rw [hFyEq q hqΩ]; exact (hF₀FyB q hqΩ).1) (by rw [hFyEq q hqΩ]; exact (hF₀FyB q hqΩ).2)
          calc |a p - a q| ≤ 4 * Real.pi ^ 2 * c_hi ^ 3 / c_lo ^ 8 * |F₀_y p - F₀_y q| := hLip
            _ ≤ 4 * Real.pi ^ 2 * c_hi ^ 3 / c_lo ^ 8 * (C_y1 * dist p q ^ (α₀ / 2)) :=
              mul_le_mul_of_nonneg_left (hJetFy.holder [] (Nat.zero_le _) p hp q hq) (by positivity)
            _ = (4 * Real.pi ^ 2 * c_hi ^ 3 / c_lo ^ 8 * C_y1) * dist p q ^ (α₀ / 2) := by ring
            _ ≤ C_a0 * dist p q ^ (α₀ / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
        | cons _ _ => simp at hβ
    -- 3. `IsHolderJet B0 1 (α₀ / 2) C_t1 F₀_t`:
    have hFtyEq : Set.EqOn (fun p => fderiv ℝ F₀_t p (0, 1)) (fun p => fderiv ℝ F₀_y p (1, 0)) B0 := fun p hp => by
      have hpΩ := hB0SubΩ hp
      have hSymm := (hF₀CD.contDiffAt (hΩ.mem_nhds hpΩ)).isSymmSndFDerivAt (by norm_num)
      have hFD (u v : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ F₀ q u) p v = fderiv ℝ (fderiv ℝ F₀) p v u := by
        have h1 := ((hF₀CD.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt one_ne_zero
        have h2 := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp p h1.hasFDerivAt).fderiv
        change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ F₀) p v = _
        rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      dsimp only [F₀_t, F₀_y]; rw [hFD (1, 0) (0, 1), hFD (0, 1) (1, 0)]; exact hSymm (0, 1) (1, 0)
    have hFttEq : Set.EqOn (fun p => fderiv ℝ F₀_t p (1, 0)) (fun p => -(a p * fderiv ℝ F₀_y p (0, 1))) B0 := fun p hp => by
      have hpΩ := hB0SubΩ hp
      have hSecT : fderiv ℝ F₀_t p (1, 0) = inverseHeightSecondT F₀ p := by
        have hNear : deriv (fun s => F₀ (s, p.2)) =ᶠ[𝓝 p.1] fun t => fderiv ℝ F₀ (t, p.2) (1, 0) := by
          filter_upwards [(hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hpΩ] with t ht
          exact ((((hF₀CD.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t p.2))).deriv
        unfold inverseHeightSecondT; rw [hNear.deriv_eq]
        exact ((((hFtCD1.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv.symm
      have hSecY : fderiv ℝ F₀_y p (0, 1) = inverseHeightSecondY F₀ p := by
        have hNear : deriv (fun s => F₀ (p.1, s)) =ᶠ[𝓝 p.2] fun y => fderiv ℝ F₀ (p.1, y) (0, 1) := by
          filter_upwards [(hΩ.preimage (continuous_const.prodMk continuous_id)).mem_nhds hpΩ] with y hy
          exact ((((hF₀CD.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt y
            ((hasDerivAt_const y p.1).prodMk (hasDerivAt_id y))).deriv
        unfold inverseHeightSecondY; rw [hNear.deriv_eq]
        exact ((((hFyCD1.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm
      have hP := hF₀PDE p hpΩ
      unfold SatisfiesInverseHeightEquation at hP
      dsimp only
      rw [hSecT, hSecY]; dsimp only [a]; rw [hFyEq p hpΩ, div_eq_mul_inv, ← inv_pow]
      linarith only [hP]
    have hJetFty : IsHolderJet B0 0 (α₀ / 2) C_d2 (fun p => fderiv ℝ F₀_t p (0, 1)) :=
      ((hJetFy.partial Metric.isOpen_ball false).congr Metric.isOpen_ball hFtyEq).mono_const (le_max_left _ _)
    have hJetFtt : IsHolderJet B0 0 (α₀ / 2) C_d2 (fun p => fderiv ℝ F₀_t p (1, 0)) := by
      have hProd := (hJetA0.mul Metric.isOpen_ball hCa0NN hCy1Pos.le (hJetFy.partial Metric.isOpen_ball true)).neg Metric.isOpen_ball
      have hC : (2 : ℝ) ^ (0 + 1) * C_a0 * C_y1 = 2 * C_a0 * C_y1 := by ring
      rw [hC] at hProd
      exact (hProd.congr Metric.isOpen_ball hFttEq).mono_const (le_max_right _ _)
    have hFtLip {p q : ℝ × ℝ} (hp : p ∈ B0) (hq : q ∈ B0) : |F₀_t p - F₀_t q| ≤ 2 * C_d2 * dist p q :=
      abs_sub_le_of_grad_bound_ball hCd2Pos.le (hFtCD1.mono hB0SubΩ)
        (fun x hx => ⟨hJetFtt.bound [] le_rfl x hx, hJetFty.bound [] le_rfl x hx⟩) hp hq
    have h0B0 : (0 : ℝ × ℝ) ∈ B0 := Metric.mem_ball_self (by norm_num)
    have hJetFt : IsHolderJet B0 1 (α₀ / 2) C_t1 F₀_t := by
      refine IsHolderJet.of_succ Metric.isOpen_ball (hFtCD1.mono hB0SubΩ) (C₀ := C_t0) (C₁ := C_d2)
        (fun p hp => ?_) (fun p hp q hq => ?_) hJetFtt hJetFty
      · have h1 := hFtLip hp h0B0
        dsimp only [F₀_t] at h1 ⊢; rw [hF₀t0, sub_zero] at h1
        rw [Metric.mem_ball] at hp
        exact (h1.trans (mul_le_mul_of_nonneg_left hp.le (by positivity))).trans (le_max_left _ _)
      · have h1 := hFtLip hp hq
        have h2 := hPowDown dist_nonneg (hDiamB0 hp hq) (half_pos hα₀Pos) (by linarith only [hα₀Bounds.2] : α₀ / 2 ≤ 1)
        rw [Real.rpow_one] at h2
        calc |F₀_t p - F₀_t q| ≤ 2 * C_d2 * dist p q := h1
          _ ≤ 2 * C_d2 * ((2 : ℝ) ^ (1 - α₀ / 2) * dist p q ^ (α₀ / 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 * C_d2 * (2 : ℝ) ^ (1 - α₀ / 2)) * dist p q ^ (α₀ / 2) := by ring
          _ ≤ C_t0 * dist p q ^ (α₀ / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
    -- 4. Combine `F₀_t` and `F₀_y` via `IsHolderJet.of_succ` to get `IsHolderJet B0 2 (α₀ / 2) M₀ F₀`!
    have hF₀Lip {p q : ℝ × ℝ} (hp : p ∈ B0) (hq : q ∈ B0) : |F₀ p - F₀ q| ≤ 2 * C_g1 * dist p q :=
      abs_sub_le_of_grad_bound_ball hCg1Pos.le ((hF₀CD.of_le (by norm_num)).mono hB0SubΩ)
        (fun x hx => ⟨(hJetFt.bound [] (Nat.zero_le _) x hx).trans (le_max_left _ _),
          (hJetFy.bound [] (Nat.zero_le _) x hx).trans (le_max_right _ _)⟩) hp hq
    exact IsHolderJet.of_succ Metric.isOpen_ball ((hF₀CD.of_le (by norm_num)).mono hB0SubΩ)
      (C₀ := C_f0) (C₁ := C_g1)
      (fun p hp => by
        have h1 := hF₀Lip hp h0B0
        have hF0Zero : F₀ 0 = 0 := hF₀0
        rw [hF0Zero, sub_zero] at h1; rw [Metric.mem_ball] at hp
        exact (h1.trans (mul_le_mul_of_nonneg_left hp.le (by positivity))).trans (le_max_left _ _))
      (fun p hp q hq => by
        have h1 := hF₀Lip hp hq
        have h2 := hPowDown dist_nonneg (hDiamB0 hp hq) (half_pos hα₀Pos) (by linarith only [hα₀Bounds.2] : α₀ / 2 ≤ 1)
        rw [Real.rpow_one] at h2
        calc |F₀ p - F₀ q| ≤ 2 * C_g1 * dist p q := h1
          _ ≤ 2 * C_g1 * ((2 : ℝ) ^ (1 - α₀ / 2) * dist p q ^ (α₀ / 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 * C_g1 * (2 : ℝ) ^ (1 - α₀ / 2)) * dist p q ^ (α₀ / 2) := by ring
          _ ≤ C_f0 * dist p q ^ (α₀ / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
      (hJetFt.mono_const (le_max_left _ _)) (hJetFy.mono_const (le_max_right _ _))
  | succ k ih =>
    -- Inductive step `k → k + 1`:
    obtain ⟨M_k, hMkPos, hPrev⟩ := ih
    let r_k : ℝ := 1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k
    let r_next : ℝ := 1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
    let r_mid : ℝ := (r_k + r_next) / 2
    let δ_k : ℝ := (r_k - r_next) / 4
    have hδPos : 0 < δ_k := by
      dsimp only [δ_k, r_k, r_next]
      have hPowPos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      rw [pow_succ]; linarith only [hPowPos]
    let α_k : ℝ := α₀ / (2 : ℝ) ^ (k + 1)
    let α_next : ℝ := α₀ / (2 : ℝ) ^ (k + 2)
    have hαkPos : 0 < α_k := by dsimp only [α_k]; positivity
    have hαkLt2 : α_k < 2 := by
      have hGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      have h1 : α_k ≤ α₀ := div_le_self hα₀Pos.le hGe1
      linarith only [h1, hα₀Bounds.2]
    have hαNextEq : α_next = α_k / 2 := by dsimp only [α_next, α_k]; rw [pow_succ, div_div]
    have hαNextPos : 0 < α_next := by rw [hαNextEq]; exact half_pos hαkPos
    -- Explicit Schauder constants on every ball `closedBall q δ_k ⊆ B_k` (`q ∈ B_{k+1}`):
    let C_ak : ℝ := aJetConst M_k (k + 1)
    have hCakNN : 0 ≤ C_ak := haJetConstNN hMkPos.le (k + 1)
    let R_k : ℝ := rhsF2Bound C_ak M_k (k + 1) 1
    have hRkNN : 0 ≤ R_k := rhsF2Bound_nonneg hCakNN hMkPos.le (k + 1) 1
    let H_rhs : ℝ := R_k + C_ak * M_k + C_ak * M_k
    let E_dq : ℝ := (80 * max 1 Lam / min 1 lam) * 16 * M_k ^ 2 +
      (4 * (1 + lam⁻¹) / min 1 lam) * ((1 / 4 : ℝ) * δ_k ^ 2 * (R_k ^ 2 + (R_k + C_ak * M_k) ^ 2))
    let C_S : ℝ := schauderConst lam Lam α_k C_ak H_rhs (δ_k / 8) E_dq
    let C_top_hold : ℝ := max C_S (2 * C_S / (δ_k / 4) ^ α_next)
    let C_down : ℝ := M_k * (2 : ℝ) ^ (α_k - α_next)
    let C_top : ℝ := max C_down (max C_S C_top_hold)
    let M_next : ℝ := max C_down C_top
    have hCdownPos : 0 < C_down := mul_pos hMkPos (by positivity)
    have hMnextPos : 0 < M_next := lt_of_lt_of_le hCdownPos (le_max_left _ _)
    refine ⟨M_next, hMnextPos, fun {Ω} hΩ hClosSub {F} hF hPDE hFyB => ?_⟩
    intro F₀
    obtain ⟨hF₀CD, hF₀PDE, hF₀FyB, _, _, _⟩ := hNormProps hΩ hClosSub hF hPDE hFyB
    have hJetPrev : IsHolderJet (Metric.ball (0 : ℝ × ℝ) r_k) (k + 2) α_k M_k F₀ :=
      hPrev hΩ hClosSub hF hPDE hFyB
    let B_k : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) r_k
    let B_next : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) r_next
    have hrkLe1 : r_k ≤ 1 := by
      dsimp only [r_k]
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith only [h1]
    have hBkSubΩ : B_k ⊆ Ω := (Metric.ball_subset_ball hrkLe1).trans (Metric.ball_subset_closedBall.trans hClosSub)
    have hBnextSubMid : Metric.closedBall (0 : ℝ × ℝ) r_mid ⊆ B_k := fun q hq => by
      rw [Metric.mem_closedBall] at hq; rw [Metric.mem_ball]
      have hrLt : r_next < r_k := by dsimp only [δ_k] at hδPos; linarith only [hδPos]
      have hrMidLt : r_mid < r_k := by dsimp only [r_mid]; linarith only [hrLt]
      exact hq.trans_lt hrMidLt
    have hBnextSubMidOpen : B_next ⊆ Metric.ball (0 : ℝ × ℝ) r_mid :=
      Metric.ball_subset_ball (by
        have hrLt : r_next < r_k := by dsimp only [δ_k] at hδPos; linarith only [hδPos]
        dsimp only [r_mid]; linarith only [hrLt])
    have hPadMid (q : ℝ × ℝ) (hq : q ∈ B_next) : Metric.closedBall q δ_k ⊆ Metric.ball (0 : ℝ × ℝ) r_mid := fun x hx => by
      rw [Metric.mem_ball] at hq ⊢; rw [Metric.mem_closedBall] at hx
      have hrLt : r_next < r_k := by dsimp only [δ_k] at hδPos; linarith only [hδPos]
      calc dist x 0 ≤ dist x q + dist q 0 := dist_triangle _ _ _
        _ < δ_k + r_next := add_lt_add_of_le_of_lt hx hq
        _ ≤ r_mid := by dsimp only [r_mid, δ_k]; linarith only [hrLt]
    have hBmidPos : 0 < r_mid := by
      dsimp only [r_mid, r_k, r_next]
      have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith only [h1, h2]
    let a : ℝ × ℝ → ℝ := fun p => Real.pi ^ 2 / (fderiv ℝ F₀ p (0, 1)) ^ 4
    have hFyEq (p : ℝ × ℝ) (hp : p ∈ Ω) : fderiv ℝ F₀ p (0, 1) = inverseHeightPartialY F₀ p :=
      (inverseHeightPartialY_eq_fderiv ((hF₀CD.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num))).symm
    have hJetA : IsHolderJet B_k (k + 1) α_k C_ak a :=
      hJetOfA Metric.isOpen_ball hMkPos.le hJetPrev fun p hp => by
        rw [hFyEq p (hBkSubΩ hp)]; exact (hF₀FyB p (hBkSubΩ hp)).1
    have hJetA1 : IsHolderJet B_k 1 α_k C_ak a := hJetA.mono_order (by omega)
    have haGe (p : ℝ × ℝ) (hp : p ∈ B_k) : lam ≤ a p := by
      have hpΩ := hBkSubΩ hp
      dsimp only [a, lam]; rw [show (fderiv ℝ F₀ p (0, 1)) ^ 4 = (-fderiv ℝ F₀ p (0, 1)) ^ 4 by ring, hFyEq p hpΩ]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (hclo.trans_le (hF₀FyB p hpΩ).1) 4)
        (pow_le_pow_left₀ (hclo.trans_le (hF₀FyB p hpΩ).1).le (hF₀FyB p hpΩ).2 4)
    have haLe (p : ℝ × ℝ) (hp : p ∈ B_k) : a p ≤ Lam := by
      have hpΩ := hBkSubΩ hp
      dsimp only [a, Lam]; rw [show (fderiv ℝ F₀ p (0, 1)) ^ 4 = (-fderiv ℝ F₀ p (0, 1)) ^ 4 by ring, hFyEq p hpΩ]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hclo.le (hF₀FyB p hpΩ).1 4)
    have hDiamBnext : ∀ p ∈ B_next, ∀ q ∈ B_next, dist p q ≤ 2 := fun p hp q hq => by
      have h1 : r_next ≤ 1 := by
        dsimp only [r_next]; have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k + 1); linarith only [this]
      rw [Metric.mem_ball] at hp hq; linarith only [dist_triangle_right p q 0, hp, hq, h1]
    have hJetPrevDown : IsHolderJet B_next (k + 2) α_next C_down F₀ :=
      (hJetPrev.mono_set (hBnextSubMidOpen.trans (Metric.ball_subset_closedBall.trans hBnextSubMid))).mono_alpha
        hMkPos.le hαNextPos (by rw [hαNextEq]; linarith only [hαkPos]) (by norm_num) hDiamBnext
    -- Apply `schauder_diffQuotient_C2_step` to every `w = iterPartial F₀ β` with `β.length = k + 1`!
    refine IsHolderJet.lift_order_of_iterPartial Metric.isOpen_ball (k + 1) hJetPrevDown fun β hβ => ?_
    let w : ℝ × ℝ → ℝ := iterPartial F₀ β
    let f₂ : ℝ × ℝ → ℝ := rhsF2 a F₀ β
    have hJetW : IsHolderJet B_k 1 α_k M_k w :=
      IsHolderJet.of_iterPartial Metric.isOpen_ball β 1 (by rwa [hβ])
    have hJetF2 : IsHolderJet B_k 1 α_k R_k f₂ := by
      have hEqA : β.length - 1 + 1 = k + 1 := by omega
      have h1 := rhsF2_isHolderJet Metric.isOpen_ball hCakNN hMkPos.le β 1 (by omega)
        (by rwa [hβ]) (by rwa [hEqA])
      simpa only [hβ] using h1
    have hPDE_w : IsWeakDivEllipticRHS (Metric.ball (0 : ℝ × ℝ) r_mid) a (fun _ => 0) f₂ w
        (fun p => fderiv ℝ w p (1, 0)) (fun p => fderiv ℝ w p (0, 1)) := by
      have h1 := weakDivElliptic_iterPartial_rhsF2 Metric.isOpen_ball hBmidPos hBnextSubMid
        (fun p hp => hF₀PDE p (hBkSubΩ hp))
        (fun p hp => by linarith only [(hF₀FyB p (hBkSubΩ hp)).1, hclo])
        β (by omega) (by rw [hβ]; exact hJetPrev.contDiff)
      exact h1
    have hBmidSubBk : Metric.ball (0 : ℝ × ℝ) r_mid ⊆ B_k := Metric.ball_subset_closedBall.trans hBnextSubMid
    -- Run `schauder_diffQuotient_C2_step` centered at every `q ∈ B_next`!
    have hLocalStep (q : ℝ × ℝ) (hq : q ∈ B_next) :=
      schauder_diffQuotient_C2_step Metric.isOpen_ball hδPos hlamPos hLamGe hαkPos hαkLt2
        hCakNN hCakNN hCakNN hRkNN hRkNN hMkPos.le hMkPos.le (hPadMid q hq)
        (hJetA1.contDiff.mono hBmidSubBk) contDiffOn_const (hJetF2.contDiff.mono hBmidSubBk)
        (hJetW.contDiff.mono hBmidSubBk)
        (fun p hp => haGe p (hBmidSubBk hp)) (fun p hp => haLe p (hBmidSubBk hp))
        (fun p hp p' hp' => hJetA1.holder [] (Nat.zero_le _) p (hBmidSubBk hp) p' (hBmidSubBk hp'))
        (fun p hp => ⟨hJetA1.bound [false] le_rfl p (hBmidSubBk hp), hJetA1.bound [true] le_rfl p (hBmidSubBk hp)⟩)
        (fun p hp p' hp' => ⟨hJetA1.holder [false] le_rfl p (hBmidSubBk hp) p' (hBmidSubBk hp'),
          hJetA1.holder [true] le_rfl p (hBmidSubBk hp) p' (hBmidSubBk hp')⟩)
        (fun _ _ => ⟨by simp [hRkNN], by simp [hRkNN]⟩)
        (fun _ _ _ _ => ⟨by simp; positivity, by simp; positivity⟩)
        (fun p hp => ⟨hJetF2.bound [false] le_rfl p (hBmidSubBk hp), hJetF2.bound [true] le_rfl p (hBmidSubBk hp)⟩)
        (fun p hp p' hp' => ⟨hJetF2.holder [false] le_rfl p (hBmidSubBk hp) p' (hBmidSubBk hp'),
          hJetF2.holder [true] le_rfl p (hBmidSubBk hp) p' (hBmidSubBk hp')⟩)
        (fun p hp => ⟨hJetW.bound [false] le_rfl p (hBmidSubBk hp), hJetW.bound [true] le_rfl p (hBmidSubBk hp)⟩)
        (fun p hp p' hp' => ⟨hJetW.holder [false] le_rfl p (hBmidSubBk hp) p' (hBmidSubBk hp'),
          hJetW.holder [true] le_rfl p (hBmidSubBk hp) p' (hBmidSubBk hp')⟩)
        hPDE_w
    -- Assemble global `ContDiffOn ℝ 1` + global `C^{0, α_next}` bounds on `w_t` and `w_y` on `B_next`!
    have hCSNN : 0 ≤ C_S := (hLocalStep 0 (Metric.mem_ball_self (by dsimp only [r_next]; positivity))).1
    have hSideJet (b : Bool) : IsHolderJet B_next 1 α_next C_top (fun p => fderiv ℝ w p (partialVec b)) := by
      let wb : ℝ × ℝ → ℝ := fun p => fderiv ℝ w p (partialVec b)
      have hwbCD1 : ContDiffOn ℝ 1 wb B_next := fun q hq => by
        have hL := hLocalStep q hq
        have hAt : ContDiffAt ℝ 1 wb q := by
          cases b
          · exact hL.2.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδPos)))
          · exact hL.2.2.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδPos)))
        exact hAt.contDiffWithinAt
      have hDirSup (c : Bool) (q : ℝ × ℝ) (hq : q ∈ B_next) :
          |fderiv ℝ wb q (partialVec c)| ≤ C_S := by
        have hL := (hLocalStep q hq).2.2.2.2.1 q (Metric.mem_ball_self (half_pos hδPos))
        cases b <;> cases c
        · exact hL.1
        · exact hL.2.1
        · exact hL.2.2.1
        · exact hL.2.2.2
      have hDirHoldLoc (c : Bool) (p : ℝ × ℝ) (hp : p ∈ B_next) (q : ℝ × ℝ) (hq : q ∈ B_next)
          (hD : dist p q ≤ δ_k / 4) :
          |fderiv ℝ wb p (partialVec c) - fderiv ℝ wb q (partialVec c)| ≤ C_S * dist p q ^ α_next := by
        have hqIn : q ∈ Metric.ball p (δ_k / 2) := by
          rw [Metric.mem_ball, dist_comm]; linarith only [hD, hδPos]
        have hL := (hLocalStep p hp).2.2.2.2.2 p (Metric.mem_ball_self (half_pos hδPos)) q hqIn
        rw [← hαNextEq] at hL
        cases b <;> cases c
        · exact hL.1
        · exact hL.2.1
        · exact hL.2.2.1
        · exact hL.2.2.2
      have hDirHold (c : Bool) (p : ℝ × ℝ) (hp : p ∈ B_next) (q : ℝ × ℝ) (hq : q ∈ B_next) :
          |fderiv ℝ wb p (partialVec c) - fderiv ℝ wb q (partialVec c)| ≤ C_top_hold * dist p q ^ α_next :=
        holder_global_of_local_and_bound (by positivity : 0 < δ_k / 4) hαNextPos hCSNN hCSNN
          (hDirSup c) (hDirHoldLoc c) p hp q hq
      have hDirJet (c : Bool) : IsHolderJet B_next 0 α_next (max C_S C_top_hold) (fun p => fderiv ℝ wb p (partialVec c)) := by
        refine ⟨contDiffOn_zero.mpr ((hwbCD1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply
            (continuousOn_const (c := partialVec c))), fun δ hδ p hp => ?_, fun δ hδ p hp q hq => ?_⟩
        · cases δ with
          | nil => exact (hDirSup c p hp).trans (le_max_left _ _)
          | cons _ _ => simp at hδ
        · cases δ with
          | nil =>
            exact (hDirHold c p hp q hq).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
          | cons _ _ => simp at hδ
      have hwbBase : IsHolderJet B_next 1 α_next C_down w :=
        IsHolderJet.of_iterPartial Metric.isOpen_ball β 1 (by rwa [hβ])
      have hwb0 := hwbBase.partial Metric.isOpen_ball b
      exact IsHolderJet.of_succ Metric.isOpen_ball hwbCD1
        (C₀ := C_down) (C₁ := max C_S C_top_hold)
        (fun p hp => hwb0.bound [] (Nat.zero_le _) p hp)
        (fun p hp q hq => hwb0.holder [] (Nat.zero_le _) p hp q hq)
        (hDirJet false) (hDirJet true)
    have hJetWDown : IsHolderJet B_next 1 α_next C_down w :=
      IsHolderJet.of_iterPartial Metric.isOpen_ball β 1 (by rwa [hβ])
    have hRes := IsHolderJet.of_succ Metric.isOpen_ball hJetWDown.contDiff
      (C₀ := C_down) (C₁ := C_top)
      (fun p hp => hJetWDown.bound [] (Nat.zero_le _) p hp)
      (fun p hp q hq => hJetWDown.holder [] (Nat.zero_le _) p hp q hq)
      (hSideJet false) (hSideJet true)
    exact hRes.mono_const (max_le (le_max_left _ _) le_rfl)

set_option maxHeartbeats 600000 in
/-- **Pillar 1 Export #2 (`inverseHeight_interior_higher_regularity`)**:
for any `0 < c_lo ≤ c_hi` and every `k ≥ 2`, there exists a universal constant `C(c_lo, c_hi, k) > 0`
such that any `C²` classical solution `F` of `SatisfiesInverseHeightEquation` on `Ω ⊇ closedBall p₀ r`
with `-F_y ∈ [c_lo, c_hi]` is automatically `C^k` on `Metric.ball p₀ (r / 2)` and satisfies the
scale-invariant quantitative estimate
`‖iteratedFDeriv ℝ k F p‖ ≤ C * r ^ (1 - (k : ℤ))`
for all `p ∈ Metric.ball p₀ (r / 2)`! -/
theorem inverseHeight_interior_higher_regularity {c_lo c_hi : ℝ}
    (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set (ℝ × ℝ)}, IsOpen Ω →
      ∀ {p₀ : ℝ × ℝ} {r : ℝ}, 0 < r → Metric.closedBall p₀ r ⊆ Ω →
        ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 F Ω →
          (∀ p ∈ Ω, SatisfiesInverseHeightEquation F p) →
          (∀ p ∈ Ω, c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi) →
          ContDiffOn ℝ k F (Metric.ball p₀ (r / 2)) ∧
          ∀ p ∈ Metric.ball p₀ (r / 2), ‖iteratedFDeriv ℝ k F p‖ ≤ C * r ^ (1 - (k : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨M, hMPos, hUnit⟩ := inverseHeight_unitBall_normalized_holderJet hclo hchi m
  refine ⟨(2 : ℝ) ^ (m + 2) * M, by positivity, fun {Ω} hΩ {p₀ r} hr hClosSub {F} hF hPDE hFyB => ?_⟩
  -- Rescale `F_s(x) = r⁻¹ * F (p₀ + r • x)` to `closedBall 0 1 ⊆ Ω_s`:
  let Φ (x : ℝ × ℝ) : ℝ × ℝ := p₀ + r • x
  let Φinv (p : ℝ × ℝ) : ℝ × ℝ := r⁻¹ • (p - p₀)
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
  have hΦCDTop : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => p₀ + r • x)
    fun_prop
  have hΦinvCDTop : ContDiff ℝ (⊤ : ℕ∞) Φinv := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => r⁻¹ • (x - p₀))
    fun_prop
  have hΦCD2 : ContDiff ℝ 2 Φ := hΦCDTop.of_le (WithTop.coe_le_coe.mpr le_top)
  have hF_sCD : ContDiffOn ℝ 2 F_s Ω_s := contDiffOn_const.mul (hF.comp hΦCD2.contDiffOn fun _ hx => hx)
  have hFD (x : ℝ × ℝ) (hx : x ∈ Ω_s) : fderiv ℝ F_s x = fderiv ℝ F (Φ x) := by
    have h1 := ((hF.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt Φ (r • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := by
      have hAdd := (hasFDerivAt_const (𝕜 := ℝ) p₀ x).add ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
      rwa [zero_add] at hAdd
    have h3 := ((h1.comp x h2).const_mul r⁻¹).fderiv
    change fderiv ℝ (fun y => r⁻¹ * (F ∘ Φ) y) x = _
    rw [h3]; apply ContinuousLinearMap.ext; intro v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.map_smul, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hPy (x : ℝ × ℝ) (hx : x ∈ Ω_s) : inverseHeightPartialY F_s x = inverseHeightPartialY F (Φ x) := by
    rw [inverseHeightPartialY_eq_fderiv ((hF_sCD.contDiffAt (hΩ_sOpen.mem_nhds hx)).differentiableAt (by norm_num)),
      inverseHeightPartialY_eq_fderiv ((hF.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)), hFD x hx]
  have hF1t : ContDiffOn ℝ 1 (fun y => fderiv ℝ F y (1, 0)) Ω :=
    (hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hF1y : ContDiffOn ℝ 1 (fun y => fderiv ℝ F y (0, 1)) Ω :=
    (hF.fderiv_of_isOpen hΩ (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffOn_const
  have hSecT (x : ℝ × ℝ) (hx : x ∈ Ω_s) : inverseHeightSecondT F_s x = r * inverseHeightSecondT F (Φ x) := by
    have hNear1 : deriv (fun s => F_s (s, x.2)) =ᶠ[𝓝 x.1] fun t => fderiv ℝ F (Φ (t, x.2)) (1, 0) := by
      filter_upwards [(hΩ_sOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hx] with t ht
      have hd := ((hF_sCD.contDiffAt (hΩ_sOpen.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt
      exact ((hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x.2))).deriv).trans
        (by rw [hFD _ ht])
    have hNear2 : deriv (fun s => F (s, (Φ x).2)) =ᶠ[𝓝 (Φ x).1] fun t => fderiv ℝ F (t, (Φ x).2) (1, 0) := by
      filter_upwards [(hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hx] with t ht
      have hd := ((hF.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt
      exact (hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (Φ x).2))).deriv
    unfold inverseHeightSecondT; rw [hNear1.deriv_eq, hNear2.deriv_eq]
    have hd1 := ((hF1t.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hd2 : HasDerivAt (fun s : ℝ => Φ (s, x.2)) (r • ((1 : ℝ), (0 : ℝ))) x.1 := by
      have h : (fun s : ℝ => Φ (s, x.2)) = fun s => (p₀.1 + r * s, p₀.2 + r * x.2) := funext fun s => by
        dsimp only [Φ]; ext <;> simp
      rw [h]
      have hd1' : HasDerivAt (fun s : ℝ => p₀.1 + r * s) r x.1 := by
        simpa using ((hasDerivAt_id x.1).const_mul r).const_add p₀.1
      convert hd1'.prodMk (hasDerivAt_const x.1 (p₀.2 + r * x.2)) using 1; ext <;> simp
    have hL := (hd1.comp_hasDerivAt x.1 hd2).deriv
    rw [ContinuousLinearMap.map_smul, smul_eq_mul] at hL
    have hR := (hd1.comp_hasDerivAt (Φ x).1 ((hasDerivAt_id (Φ x).1).prodMk (hasDerivAt_const (Φ x).1 (Φ x).2))).deriv
    exact hL.trans (congr_arg (r * ·) hR.symm)
  have hSecY (x : ℝ × ℝ) (hx : x ∈ Ω_s) : inverseHeightSecondY F_s x = r * inverseHeightSecondY F (Φ x) := by
    have hNear1 : deriv (fun s => F_s (x.1, s)) =ᶠ[𝓝 x.2] fun y => fderiv ℝ F (Φ (x.1, y)) (0, 1) := by
      filter_upwards [(hΩ_sOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hx] with y hy
      have hd := ((hF_sCD.contDiffAt (hΩ_sOpen.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      have hLine : HasDerivAt (fun s : ℝ => (x.1, s)) (0, 1) y :=
        (hasDerivAt_const y x.1).prodMk (hasDerivAt_id' y)
      have hD := (hd.comp_hasDerivAt y hLine).deriv
      exact hD.trans (congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T (0, 1)) (hFD _ hy))
    have hNear2 : deriv (fun s => F ((Φ x).1, s)) =ᶠ[𝓝 (Φ x).2] fun y => fderiv ℝ F ((Φ x).1, y) (0, 1) := by
      filter_upwards [(hΩ.preimage (continuous_const.prodMk continuous_id)).mem_nhds hx] with y hy
      have hd := ((hF.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      exact (hd.comp_hasDerivAt y ((hasDerivAt_const y (Φ x).1).prodMk (hasDerivAt_id y))).deriv
    unfold inverseHeightSecondY; rw [hNear1.deriv_eq, hNear2.deriv_eq]
    have hd1 := ((hF1y.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hd2 : HasDerivAt (fun s : ℝ => Φ (x.1, s)) (r • ((0 : ℝ), (1 : ℝ))) x.2 := by
      have h : (fun s : ℝ => Φ (x.1, s)) = fun s => (p₀.1 + r * x.1, p₀.2 + r * s) := funext fun s => by
        dsimp only [Φ]; ext <;> simp
      rw [h]
      have hd2' : HasDerivAt (fun s : ℝ => p₀.2 + r * s) r x.2 := by
        simpa using ((hasDerivAt_id x.2).const_mul r).const_add p₀.2
      convert (hasDerivAt_const x.2 (p₀.1 + r * x.1)).prodMk hd2' using 1; ext <;> simp
    have hL := (hd1.comp_hasDerivAt x.2 hd2).deriv
    rw [ContinuousLinearMap.map_smul, smul_eq_mul] at hL
    have hR := (hd1.comp_hasDerivAt (Φ x).2 ((hasDerivAt_const (Φ x).2 (Φ x).1).prodMk (hasDerivAt_id (Φ x).2))).deriv
    exact hL.trans (congr_arg (r * ·) hR.symm)
  have hF_sPDE (x : ℝ × ℝ) (hx : x ∈ Ω_s) : SatisfiesInverseHeightEquation F_s x := by
    unfold SatisfiesInverseHeightEquation
    rw [hSecT x hx, hPy x hx, hSecY x hx, ← mul_assoc, mul_comm (Real.pi ^ 2 * _), mul_assoc, ← mul_add,
      hPDE (Φ x) hx, mul_zero]
  have hF_sFyB (x : ℝ × ℝ) (hx : x ∈ Ω_s) : c_lo ≤ -inverseHeightPartialY F_s x ∧ -inverseHeightPartialY F_s x ≤ c_hi := by
    rw [hPy x hx]; exact hFyB (Φ x) hx
  -- Invoke the unit-ball `IsHolderJet` theorem!
  have hJet := hUnit hΩ_sOpen hClos_s hF_sCD hF_sPDE hF_sFyB
  let F₀ : ℝ × ℝ → ℝ := fun x => F_s x - F_s 0 - fderiv ℝ F_s 0 (1, 0) * x.1
  have hHalfSub : Metric.ball (0 : ℝ × ℝ) (1 / 2) ⊆
      Metric.ball (0 : ℝ × ℝ) (1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m) := by
    refine Metric.ball_subset_ball ?_
    have hP : (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
    linarith only [hP]
  have hF₀CD : ContDiffOn ℝ (m + 2 : ℕ) F₀ (Metric.ball (0 : ℝ × ℝ) (1 / 2)) := hJet.contDiff.mono hHalfSub
  have hF_sCDk : ContDiffOn ℝ (m + 2 : ℕ) F_s (Metric.ball (0 : ℝ × ℝ) (1 / 2)) := by
    have hEq : Set.EqOn F_s (fun x => F₀ x + F_s 0 + fderiv ℝ F_s 0 (1, 0) * x.1) (Metric.ball (0 : ℝ × ℝ) (1 / 2)) :=
      fun x _ => by dsimp only [F₀]; ring
    exact ((hF₀CD.add contDiffOn_const).add (contDiffOn_const.mul contDiffOn_fst)).congr hEq
  have hMapIn (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ (r / 2)) : Φinv p ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [Φinv]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    rw [Metric.mem_ball, dist_eq_norm] at hp
    calc r⁻¹ * ‖p - p₀‖ < r⁻¹ * (r / 2) := mul_lt_mul_of_pos_left hp (inv_pos.mpr hr)
      _ = 1 / 2 := by field_simp [hr.ne']
  have hΦΦinv (p : ℝ × ℝ) : Φ (Φinv p) = p := by
    dsimp only [Φ, Φinv]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hFCDk : ContDiffOn ℝ (m + 2 : ℕ) F (Metric.ball p₀ (r / 2)) := by
    have hEq : Set.EqOn F (fun p => r * F_s (Φinv p)) (Metric.ball p₀ (r / 2)) := fun p _ => by
      dsimp only [F_s]; rw [hΦΦinv p, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    have hΦinvCDk : ContDiff ℝ (m + 2 : ℕ) Φinv := hΦinvCDTop.of_le (WithTop.coe_le_coe.mpr le_top)
    exact (contDiffOn_const.mul (hF_sCDk.comp hΦinvCDk.contDiffOn hMapIn)).congr hEq
  refine ⟨hFCDk, fun p hp => ?_⟩
  let q : ℝ × ℝ := Φinv p
  have hq : q ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2) := hMapIn p hp
  have hF₀Norm : ‖iteratedFDeriv ℝ (m + 2) F₀ q‖ ≤ (2 : ℝ) ^ (m + 2) * M :=
    norm_iteratedFDeriv_le_of_iterPartial Metric.isOpen_ball hMPos.le hF₀CD
      (fun β hβ x hx => hJet.bound β (by omega) x (hHalfSub hx)) hq
  have hF_sEqF₀ : iteratedFDeriv ℝ (m + 2) F₀ q = iteratedFDeriv ℝ (m + 2) F_s q :=
    iteratedFDeriv_sub_affine_eq (by omega) (hF_sCDk.contDiffAt (Metric.isOpen_ball.mem_nhds hq)) _ _
  have hF_sScale : iteratedFDeriv ℝ (m + 2) F_s q = (r ^ ((m + 2 : ℕ) - 1 : ℤ)) • iteratedFDeriv ℝ (m + 2) F p := by
    ext v
    have hCompCD : ContDiffAt ℝ (m + 2 : ℕ) (fun x => F (Φ x)) q :=
      (hFCDk.comp (hΦCDTop.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
        (fun x hx => by
          rw [Metric.mem_ball, dist_eq_norm, show Φ x - p₀ = r • x by dsimp only [Φ]; abel,
            norm_smul, Real.norm_eq_abs, abs_of_pos hr]
          rw [Metric.mem_ball, dist_zero_right] at hx
          nlinarith only [hx, hr])).contDiffAt (Metric.isOpen_ball.mem_nhds hq)
    have hSmul := congr_arg (fun T => T v)
      (iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := m + 2) (a := r⁻¹) hCompCD)
    change (iteratedFDeriv ℝ (m + 2) (r⁻¹ • fun x => F (Φ x)) q) v = _
    have hqEq : p₀ + r • q = p := hΦΦinv p
    rw [hSmul, ContinuousMultilinearMap.smul_apply, smul_eq_mul,
      iteratedFDeriv_comp_affine_scale Metric.isOpen_ball hFCDk (by rw [hqEq]; exact hp) v, hqEq]
    simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul]
    have hPow : r⁻¹ * r ^ (m + 2) = r ^ ((m + 2 : ℕ) - 1 : ℤ) := by
      have h1 : ((m + 2 : ℕ) - 1 : ℤ) = ((m + 1 : ℕ) : ℤ) := by omega
      rw [h1, zpow_natCast, pow_succ', ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    rw [← mul_assoc, hPow]
  rw [hF_sEqF₀, hF_sScale, norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos hr _)] at hF₀Norm
  have hMul := mul_le_mul_of_nonneg_right hF₀Norm (zpow_nonneg hr.le (1 - ((m + 2 : ℕ) : ℤ)))
  refine le_trans ?_ (hMul.trans_eq (by ring))
  have hInv : r ^ ((m + 2 : ℕ) - 1 : ℤ) * ‖iteratedFDeriv ℝ (m + 2) F p‖ * r ^ (1 - ((m + 2 : ℕ) : ℤ)) =
      ‖iteratedFDeriv ℝ (m + 2) F p‖ := by
    rw [mul_comm (r ^ _), mul_assoc, ← zpow_add₀ hr.ne', show ((m + 2 : ℕ) - 1 : ℤ) + (1 - (m + 2 : ℕ)) = 0 by ring,
      zpow_zero, mul_one]
  rw [hInv]

end

end AggarwalHuang

