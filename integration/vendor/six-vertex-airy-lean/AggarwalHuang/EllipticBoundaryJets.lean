import AggarwalHuang.InverseHeightHigherRegularity

/-!
# Tangential `y`-Jets, Partial `t`-Order Jets, and Closed-Box `ContDiffOn` Extension

This helper module provides the three pure-analysis algebraic engines used by
`InverseHeightBoundaryRegularity.lean`:
1. **`IsTangentialJet U m α C g`**: pure tangential `y`-derivative Hölder jet algebra (`iterY g j`),
   closed under `const`, `of_y_only`, `t_sq`, `neg`, `const_mul`, `add`, `sub`, `mul`, `pow`, `inv`,
   `even_of_odd`, and `odd_of_even_zero`. Never differentiates in `t`.
2. **`IsPartialTJet U K n α C f`** + **Schwarz permutation `iterPartial_comm_of_contDiffOn`**:
   mixed partial Hölder jet algebra filtering by total order `≤ K` and number of `t`-derivatives
   `≤ n`, closed under `const`, `neg`, `const_mul`, `add`, `mul`, `pow`, `inv`.
3. **Closed-Box Extension (`contDiffOn_closedBox_of_holder_openBox`)**:
   extends any function `F ∈ C⁰(Icc a₁ a₂ ×ˢ Icc b₁ b₂) ∩ C^K(Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)` whose
   iterated coordinate partials of order `≤ K` are bounded and `C^{0, α}` on the open box to
   `ContDiffOn ℝ K F (Icc a₁ a₂ ×ˢ Icc b₁ b₂)` with `‖iteratedFDerivWithin ℝ k F _ p‖ ≤ 2 ^ k * M`.
-/

namespace AggarwalHuang

open Set MeasureTheory Filter Finset
open scoped BigOperators Topology Real ENNReal

noncomputable section

/-! ### Part 1: Pure Tangential `y`-Derivative Jet Algebra (`IsTangentialJet`) -/

/-- Iterated pure `y`-derivative of `g : ℝ × ℝ → ℝ`: `iterY g 0 = g`,
`iterY g (j + 1) p = deriv (fun s => iterY g j (p.1, s)) p.2`. -/
def iterY (g : ℝ × ℝ → ℝ) : ℕ → (ℝ × ℝ → ℝ)
  | 0 => g
  | j + 1 => fun p => deriv (fun s => iterY g j (p.1, s)) p.2

@[simp] lemma iterY_zero (g : ℝ × ℝ → ℝ) : iterY g 0 = g := rfl

@[simp] lemma iterY_succ (g : ℝ × ℝ → ℝ) (j : ℕ) (p : ℝ × ℝ) :
    iterY g (j + 1) p = deriv (fun s => iterY g j (p.1, s)) p.2 := rfl

lemma iterY_succ_shift (g : ℝ × ℝ → ℝ) (j : ℕ) :
    iterY (iterY g 1) j = iterY g (j + 1) := by
  induction j with
  | zero => rfl
  | succ k ih =>
    funext p
    simp only [iterY_succ, ih]

lemma iterY_congr_of_eqOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g₁ g₂ : ℝ × ℝ → ℝ}
    (hEq : Set.EqOn g₁ g₂ U) (j : ℕ) :
    Set.EqOn (iterY g₁ j) (iterY g₂ j) U := by
  induction j with
  | zero => exact hEq
  | succ k ih =>
    intro p hp
    simp only [iterY_succ]
    have hOpen : IsOpen ((fun s : ℝ => (p.1, s)) ⁻¹' U) := hU.preimage (continuous_const.prodMk continuous_id)
    have hEv : (fun s => iterY g₁ k (p.1, s)) =ᶠ[𝓝 p.2] (fun s => iterY g₂ k (p.1, s)) :=
      Filter.eventuallyEq_of_mem (hOpen.mem_nhds hp) fun s hs => ih hs
    exact hEv.deriv_eq

/-- `IsTangentialJet U m α C g` asserts that on `U`, `g` has iterated tangential `y`-derivatives
`iterY g j` (`j ≤ m`) via `HasDerivAt`, all uniformly bounded in sup-norm and `C^{0, α}` seminorm
by `C` (with ZERO `t`-differentiability required). -/
structure IsTangentialJet (U : Set (ℝ × ℝ)) (m : ℕ) (α C : ℝ) (g : ℝ × ℝ → ℝ) : Prop where
  hasDeriv : ∀ j < m, ∀ p ∈ U, HasDerivAt (fun s => iterY g j (p.1, s)) (iterY g (j + 1) p) p.2
  bound : ∀ j ≤ m, ∀ p ∈ U, |iterY g j p| ≤ C
  holder : ∀ j ≤ m, ∀ p ∈ U, ∀ q ∈ U, |iterY g j p - iterY g j q| ≤ C * dist p q ^ α

lemma continuousOn_of_holder {U : Set (ℝ × ℝ)} {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    {g : ℝ × ℝ → ℝ} (hH : ∀ p ∈ U, ∀ q ∈ U, |g p - g q| ≤ C * dist p q ^ α) :
    ContinuousOn g U := fun p hp => by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let δ : ℝ := (ε / (2 * (C + 1))) ^ (α⁻¹)
  refine ⟨δ, Real.rpow_pos_of_pos (by positivity) _, fun q hq hDist => ?_⟩
  rw [Real.dist_eq]
  have h1 := hH q hq p hp
  have hPow : dist q p ^ α < ε / (2 * (C + 1)) := by
    have hLt := Real.rpow_lt_rpow dist_nonneg hDist hα
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at hLt
  have h2 : C * dist q p ^ α ≤ (C + 1) * (ε / (2 * (C + 1))) :=
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) (Real.rpow_nonneg (dist_nonneg (x := q) (y := p)) α)).trans
      (mul_le_mul_of_nonneg_left hPow.le (by positivity : 0 ≤ C + 1))
  have h3 : (C + 1) * (ε / (2 * (C + 1))) = ε / 2 := by field_simp [(by positivity : (C + 1) ≠ 0)]
  linarith only [h1, h2, h3, hε]

lemma IsTangentialJet.continuousOn {U : Set (ℝ × ℝ)} {m : ℕ} {α C : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsTangentialJet U m α C g) (hα : 0 < α) (hC : 0 ≤ C) {j : ℕ} (hj : j ≤ m) :
    ContinuousOn (iterY g j) U :=
  continuousOn_of_holder hα hC (h.holder j hj)

lemma IsTangentialJet.mono_const {U : Set (ℝ × ℝ)} {m : ℕ} {α C₁ C₂ : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsTangentialJet U m α C₁ g) (hC : C₁ ≤ C₂) : IsTangentialJet U m α C₂ g where
  hasDeriv := h.hasDeriv
  bound j hj p hp := (h.bound j hj p hp).trans hC
  holder j hj p hp q hq := (h.holder j hj p hp q hq).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg dist_nonneg _))

lemma IsTangentialJet.mono_set {U V : Set (ℝ × ℝ)} {m : ℕ} {α C : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsTangentialJet U m α C g) (hVU : V ⊆ U) : IsTangentialJet V m α C g where
  hasDeriv j hj p hp := h.hasDeriv j hj p (hVU hp)
  bound j hj p hp := h.bound j hj p (hVU hp)
  holder j hj p hp q hq := h.holder j hj p (hVU hp) q (hVU hq)

lemma IsTangentialJet.mono_order {U : Set (ℝ × ℝ)} {m₁ m₂ : ℕ} {α C : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsTangentialJet U m₂ α C g) (hm : m₁ ≤ m₂) : IsTangentialJet U m₁ α C g where
  hasDeriv j hj := h.hasDeriv j (lt_of_lt_of_le hj hm)
  bound j hj := h.bound j (hj.trans hm)
  holder j hj := h.holder j (hj.trans hm)

lemma IsTangentialJet.congr {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C : ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
    (h : IsTangentialJet U m α C g₁) (hEq : Set.EqOn g₂ g₁ U) : IsTangentialJet U m α C g₂ where
  hasDeriv j hj p hp := by
    have hOpen : IsOpen ((fun s : ℝ => (p.1, s)) ⁻¹' U) := hU.preimage (continuous_const.prodMk continuous_id)
    have hEv : (fun s => iterY g₂ j (p.1, s)) =ᶠ[𝓝 p.2] (fun s => iterY g₁ j (p.1, s)) :=
      Filter.eventuallyEq_of_mem (hOpen.mem_nhds hp) fun s hs => iterY_congr_of_eqOn hU hEq j hs
    rw [iterY_congr_of_eqOn hU hEq (j + 1) hp]
    exact (h.hasDeriv j hj p hp).congr_of_eventuallyEq hEv
  bound j hj p hp := by
    rw [iterY_congr_of_eqOn hU hEq j hp]; exact h.bound j hj p hp
  holder j hj p hp q hq := by
    rw [iterY_congr_of_eqOn hU hEq j hp, iterY_congr_of_eqOn hU hEq j hq]; exact h.holder j hj p hp q hq

lemma IsTangentialJet.mono_alpha {U : Set (ℝ × ℝ)} {m : ℕ} {α₁ α₂ C D_U : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsTangentialJet U m α₂ C g) (hC : 0 ≤ C) (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (hD : 1 ≤ D_U) (hDiam : ∀ p ∈ U, ∀ q ∈ U, dist p q ≤ D_U) :
    IsTangentialJet U m α₁ (C * D_U ^ (α₂ - α₁)) g where
  hasDeriv := h.hasDeriv
  bound j hj p hp := by
    have h1 : 1 ≤ D_U ^ (α₂ - α₁) := Real.one_le_rpow hD (sub_nonneg.mpr hα)
    calc |iterY g j p| ≤ C := h.bound j hj p hp
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * D_U ^ (α₂ - α₁) := mul_le_mul_of_nonneg_left h1 hC
  holder j hj p hp q hq := by
    have h1 := h.holder j hj p hp q hq
    rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with hd0 | hdPos
    · rw [← hd0, Real.zero_rpow (hα₁.trans_le hα).ne', mul_zero] at h1
      rw [← hd0, Real.zero_rpow hα₁.ne', mul_zero]; exact h1
    · have hPow : dist p q ^ α₂ = dist p q ^ (α₂ - α₁) * dist p q ^ α₁ := by
        rw [← Real.rpow_add hdPos, sub_add_cancel]
      rw [hPow] at h1
      calc |iterY g j p - iterY g j q|
          ≤ C * (dist p q ^ (α₂ - α₁) * dist p q ^ α₁) := h1
        _ ≤ C * (D_U ^ (α₂ - α₁) * dist p q ^ α₁) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg (hDiam p hp q hq) (sub_nonneg.mpr hα))
              (Real.rpow_nonneg dist_nonneg _)) hC
        _ = (C * D_U ^ (α₂ - α₁)) * dist p q ^ α₁ := by ring

lemma IsTangentialJet.derivY {U : Set (ℝ × ℝ)} {m : ℕ} {α C : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsTangentialJet U (m + 1) α C g) :
    IsTangentialJet U m α C (iterY g 1) where
  hasDeriv j hj p hp := by
    simpa only [iterY_succ_shift] using h.hasDeriv (j + 1) (by omega) p hp
  bound j hj p hp := by
    simpa only [iterY_succ_shift] using h.bound (j + 1) (by omega) p hp
  holder j hj p hp q hq := by
    simpa only [iterY_succ_shift] using h.holder (j + 1) (by omega) p hp q hq

lemma IsTangentialJet.of_succ {U : Set (ℝ × ℝ)} {m : ℕ} {α C₀ C₁ : ℝ} {g g_y : ℝ × ℝ → ℝ}
    (hDeriv : ∀ p ∈ U, HasDerivAt (fun s => g (p.1, s)) (g_y p) p.2)
    (hBd0 : ∀ p ∈ U, |g p| ≤ C₀)
    (hHold0 : ∀ p ∈ U, ∀ q ∈ U, |g p - g q| ≤ C₀ * dist p q ^ α)
    (hU : IsOpen U)
    (hJetY : IsTangentialJet U m α C₁ g_y) :
    IsTangentialJet U (m + 1) α (max C₀ C₁) g := by
  have hEq1 : Set.EqOn (iterY g 1) g_y U := fun p hp => (hDeriv p hp).deriv
  have hJet1 : IsTangentialJet U m α C₁ (iterY g 1) := hJetY.congr hU hEq1
  refine ⟨fun j hj p hp => ?_, fun j hj p hp => ?_, fun j hj p hp q hq => ?_⟩
  · cases j with
    | zero => simpa only [iterY_zero, hEq1 hp] using hDeriv p hp
    | succ k => simpa only [iterY_succ_shift] using hJet1.hasDeriv k (by omega) p hp
  · cases j with
    | zero => exact (hBd0 p hp).trans (le_max_left _ _)
    | succ k =>
      have h1 : |iterY (iterY g 1) k p| ≤ C₁ := hJet1.bound k (by omega) p hp
      rw [iterY_succ_shift] at h1
      exact h1.trans (le_max_right _ _)
  · cases j with
    | zero => exact (hHold0 p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    | succ k =>
      have h1 : |iterY (iterY g 1) k p - iterY (iterY g 1) k q| ≤ C₁ * dist p q ^ α := hJet1.holder k (by omega) p hp q hq
      rw [iterY_succ_shift] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

lemma IsTangentialJet.const {U : Set (ℝ × ℝ)} (hU : IsOpen U) (m : ℕ) {α : ℝ} (c : ℝ) :
    IsTangentialJet U m α |c| (fun _ => c) := by
  have h0 (n : ℕ) : IsTangentialJet U n α 0 (fun _ => (0 : ℝ)) := by
    induction n with
    | zero =>
      refine ⟨fun j hj => by omega, fun j hj p _ => by
        have : j = 0 := by omega
        subst this; simp, fun j hj p _ q _ => by
        have : j = 0 := by omega
        subst this; simp⟩
    | succ r ihr =>
      simpa [max_self] using IsTangentialJet.of_succ (C₀ := 0) (g := fun _ => (0 : ℝ)) (g_y := fun _ => (0 : ℝ))
        (fun p _ => hasDerivAt_const p.2 (0 : ℝ)) (fun _ _ => by simp) (fun _ _ _ _ => by simp) hU ihr
  cases m with
  | zero =>
    refine ⟨fun j hj => by omega, fun j hj p _ => by
      have : j = 0 := by omega
      subst this; exact le_rfl, fun j hj p _ q _ => by
      have : j = 0 := by omega
      subst this; simp; positivity⟩
  | succ k =>
    have hLift := IsTangentialJet.of_succ (C₀ := |c|) (g := fun _ => c) (g_y := fun _ => (0 : ℝ))
      (fun p _ => hasDerivAt_const p.2 c) (fun _ _ => le_rfl) (fun _ _ _ _ => by simp; positivity) hU (h0 k)
    exact hLift.mono_const (max_le le_rfl (abs_nonneg c))

lemma IsTangentialJet.neg {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C : ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsTangentialJet U m α C g) : IsTangentialJet U m α C (fun p => -g p) := by
  induction m generalizing g with
  | zero =>
    refine ⟨fun j hj => by omega, fun j hj p hp => by
      have : j = 0 := by omega
      subst this; simpa using h.bound 0 le_rfl p hp, fun j hj p hp q hq => by
      have : j = 0 := by omega
      subst this
      simpa only [iterY_zero, show -g p - -g q = -(g p - g q) by ring, abs_neg] using h.holder 0 le_rfl p hp q hq⟩
  | succ k ih =>
    have hLift := IsTangentialJet.of_succ (C₀ := C) (g := fun p => -g p) (g_y := fun p => -iterY g 1 p)
      (fun p hp => by simpa only [iterY_zero, zero_add, Pi.neg_def] using (h.hasDeriv 0 (by omega) p hp).neg)
      (fun p hp => by simpa using h.bound 0 (by omega) p hp)
      (fun p hp q hq => by
        simpa only [show -g p - -g q = -(g p - g q) by ring, abs_neg, iterY_zero] using h.holder 0 (by omega) p hp q hq)
      hU (ih h.derivY)
    exact hLift.mono_const (max_le le_rfl le_rfl)

lemma IsTangentialJet.const_mul {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C : ℝ} (c : ℝ) {g : ℝ × ℝ → ℝ}
    (h : IsTangentialJet U m α C g) : IsTangentialJet U m α (|c| * C) (fun p => c * g p) := by
  induction m generalizing g with
  | zero =>
    refine ⟨fun j hj => by omega, fun j hj p hp => by
      have : j = 0 := by omega
      subst this; rw [iterY_zero, abs_mul]; exact mul_le_mul_of_nonneg_left (h.bound 0 le_rfl p hp) (abs_nonneg c),
      fun j hj p hp q hq => by
      have : j = 0 := by omega
      subst this
      rw [iterY_zero, show c * g p - c * g q = c * (g p - g q) by ring, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.holder 0 le_rfl p hp q hq) (abs_nonneg c)⟩
  | succ k ih =>
    have hLift := IsTangentialJet.of_succ (C₀ := |c| * C) (g := fun p => c * g p) (g_y := fun p => c * iterY g 1 p)
      (fun p hp => by simpa only [iterY_zero] using (h.hasDeriv 0 (by omega) p hp).const_mul c)
      (fun p hp => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bound 0 (by omega) p hp) (abs_nonneg c))
      (fun p hp q hq => by
        rw [show c * g p - c * g q = c * (g p - g q) by ring, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h.holder 0 (by omega) p hp q hq) (abs_nonneg c))
      hU (ih h.derivY)
    exact hLift.mono_const (max_le le_rfl le_rfl)

lemma IsTangentialJet.add {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C₁ C₂ : ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
    (h₁ : IsTangentialJet U m α C₁ g₁) (h₂ : IsTangentialJet U m α C₂ g₂) :
    IsTangentialJet U m α (C₁ + C₂) (fun p => g₁ p + g₂ p) := by
  induction m generalizing g₁ g₂ with
  | zero =>
    refine ⟨fun j hj => by omega, fun j hj p hp => by
      have : j = 0 := by omega
      subst this; exact (abs_add_le _ _).trans (add_le_add (h₁.bound 0 le_rfl p hp) (h₂.bound 0 le_rfl p hp)),
      fun j hj p hp q hq => by
      have : j = 0 := by omega
      subst this
      rw [iterY_zero, show (g₁ p + g₂ p) - (g₁ q + g₂ q) = (g₁ p - g₁ q) + (g₂ p - g₂ q) by ring, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (h₁.holder 0 le_rfl p hp q hq) (h₂.holder 0 le_rfl p hp q hq))⟩
  | succ k ih =>
    have hLift := IsTangentialJet.of_succ (C₀ := C₁ + C₂)
      (g := fun p => g₁ p + g₂ p) (g_y := fun p => iterY g₁ 1 p + iterY g₂ 1 p)
      (fun p hp => by simpa only [iterY_zero, zero_add, Pi.add_def] using (h₁.hasDeriv 0 (by omega) p hp).add (h₂.hasDeriv 0 (by omega) p hp))
      (fun p hp => (abs_add_le _ _).trans (add_le_add (h₁.bound 0 (by omega) p hp) (h₂.bound 0 (by omega) p hp)))
      (fun p hp q hq => by
        rw [show (g₁ p + g₂ p) - (g₁ q + g₂ q) = (g₁ p - g₁ q) + (g₂ p - g₂ q) by ring, add_mul]
        exact (abs_add_le _ _).trans (add_le_add (h₁.holder 0 (by omega) p hp q hq) (h₂.holder 0 (by omega) p hp q hq)))
      hU (ih h₁.derivY h₂.derivY)
    exact hLift.mono_const (max_le le_rfl le_rfl)

lemma IsTangentialJet.sub {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C₁ C₂ : ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
    (h₁ : IsTangentialJet U m α C₁ g₁) (h₂ : IsTangentialJet U m α C₂ g₂) :
    IsTangentialJet U m α (C₁ + C₂) (fun p => g₁ p - g₂ p) :=
  (h₁.add hU (h₂.neg hU)).congr hU fun _ _ => by ring

lemma IsTangentialJet.mul {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {g₁ g₂ : ℝ × ℝ → ℝ} (h₁ : IsTangentialJet U m α C₁ g₁) (h₂ : IsTangentialJet U m α C₂ g₂) :
    IsTangentialJet U m α ((2 : ℝ) ^ (m + 1) * C₁ * C₂) (fun p => g₁ p * g₂ p) := by
  induction m generalizing g₁ g₂ with
  | zero =>
    refine ⟨fun j hj => by omega, fun j hj p hp => by
      have : j = 0 := by omega
      subst this; rw [iterY_zero, abs_mul]
      have h1 := mul_le_mul (h₁.bound 0 le_rfl p hp) (h₂.bound 0 le_rfl p hp) (abs_nonneg _) hC₁
      simp only [iterY_zero] at h1
      have hP : (2 : ℝ) ^ (0 + 1) * C₁ * C₂ = 2 * (C₁ * C₂) := by ring
      linarith only [h1, hP, mul_nonneg hC₁ hC₂],
      fun j hj p hp q hq => by
      have : j = 0 := by omega
      subst this
      rw [iterY_zero, show g₁ p * g₂ p - g₁ q * g₂ q = g₁ p * (g₂ p - g₂ q) + (g₁ p - g₁ q) * g₂ q by ring]
      have hT := abs_add_le (g₁ p * (g₂ p - g₂ q)) ((g₁ p - g₁ q) * g₂ q)
      rw [abs_mul, abs_mul] at hT
      have hA := mul_le_mul (h₁.bound 0 le_rfl p hp) (h₂.holder 0 le_rfl p hp q hq) (abs_nonneg _) hC₁
      have hB := mul_le_mul (h₁.holder 0 le_rfl p hp q hq) (h₂.bound 0 le_rfl q hq) (abs_nonneg _)
        (mul_nonneg hC₁ (Real.rpow_nonneg dist_nonneg _))
      simp only [iterY_zero] at hA hB
      have hP : (2 : ℝ) ^ (0 + 1) * C₁ * C₂ * dist p q ^ α = C₁ * (C₂ * dist p q ^ α) + (C₁ * dist p q ^ α) * C₂ := by ring
      linarith only [hT, hA, hB, hP]⟩
  | succ k ih =>
    have hJetA := ih h₁.derivY (h₂.mono_order (Nat.le_succ k))
    have hJetB := ih (h₁.mono_order (Nat.le_succ k)) h₂.derivY
    have hJetSum := hJetA.add hU hJetB
    have hLift := IsTangentialJet.of_succ (C₀ := (2 : ℝ) ^ (k + 1 + 1) * C₁ * C₂)
      (g := fun p => g₁ p * g₂ p) (g_y := fun p => iterY g₁ 1 p * g₂ p + g₁ p * iterY g₂ 1 p)
      (fun p hp => by simpa only [iterY_zero, zero_add, Pi.mul_def, Prod.mk.eta] using (h₁.hasDeriv 0 (by omega) p hp).mul (h₂.hasDeriv 0 (by omega) p hp))
      (fun p hp => by
        rw [abs_mul]
        have h1 := mul_le_mul (h₁.bound 0 (by omega) p hp) (h₂.bound 0 (by omega) p hp) (abs_nonneg _) hC₁
        simp only [iterY_zero] at h1
        have hGe : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1 + 1) := one_le_pow₀ one_le_two
        nlinarith only [h1, hGe, mul_nonneg hC₁ hC₂])
      (fun p hp q hq => by
        rw [show g₁ p * g₂ p - g₁ q * g₂ q = g₁ p * (g₂ p - g₂ q) + (g₁ p - g₁ q) * g₂ q by ring]
        have hT := abs_add_le (g₁ p * (g₂ p - g₂ q)) ((g₁ p - g₁ q) * g₂ q)
        rw [abs_mul, abs_mul] at hT
        have hA := mul_le_mul (h₁.bound 0 (by omega) p hp) (h₂.holder 0 (by omega) p hp q hq) (abs_nonneg _) hC₁
        have hB := mul_le_mul (h₁.holder 0 (by omega) p hp q hq) (h₂.bound 0 (by omega) q hq) (abs_nonneg _)
          (mul_nonneg hC₁ (Real.rpow_nonneg dist_nonneg _))
        simp only [iterY_zero] at hA hB
        have hGe2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1 + 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (k + 1 + 1) := pow_le_pow_right₀ one_le_two (by omega)
        have hNN : 0 ≤ C₁ * C₂ * dist p q ^ α := mul_nonneg (mul_nonneg hC₁ hC₂) (Real.rpow_nonneg dist_nonneg _)
        have hP : C₁ * (C₂ * dist p q ^ α) + (C₁ * dist p q ^ α) * C₂ = 2 * (C₁ * C₂ * dist p q ^ α) := by ring
        have hQ : (2 : ℝ) ^ (k + 1 + 1) * C₁ * C₂ * dist p q ^ α = (2 : ℝ) ^ (k + 1 + 1) * (C₁ * C₂ * dist p q ^ α) := by ring
        nlinarith only [hT, hA, hB, hGe2, hNN, hP, hQ])
      hU hJetSum
    refine hLift.mono_const (max_le le_rfl ?_)
    have hEq : (2 : ℝ) ^ (k + 1) * C₁ * C₂ + (2 : ℝ) ^ (k + 1) * C₁ * C₂ = (2 : ℝ) ^ (k + 1 + 1) * C₁ * C₂ := by
      rw [pow_succ]; ring
    exact hEq.le

lemma IsTangentialJet.pow {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C : ℝ} (hC : 0 ≤ C)
    {g : ℝ × ℝ → ℝ} (h : IsTangentialJet U m α C g) (n : ℕ) :
    ∃ C' ≥ 0, IsTangentialJet U m α C' (fun p => (g p) ^ n) := by
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    simpa only [pow_zero, abs_one] using IsTangentialJet.const hU m (α := α) (1 : ℝ)
  | succ r ih =>
    obtain ⟨C_r, hCrNN, hJetR⟩ := ih
    refine ⟨(2 : ℝ) ^ (m + 1) * C_r * C, by positivity, ?_⟩
    exact (hJetR.mul hU hCrNN hC h).congr hU fun p _ => pow_succ (g p) r

lemma IsTangentialJet.inv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) {g : ℝ × ℝ → ℝ}
    (h : IsTangentialJet U m α C g) (hLo : ∀ p ∈ U, c ≤ |g p|) :
    ∃ C' ≥ 0, IsTangentialJet U m α C' (fun p => (g p)⁻¹) := by
  induction m with
  | zero =>
    let C' : ℝ := max c⁻¹ (c⁻¹ ^ 2 * C)
    refine ⟨C', by positivity, fun j hj => by omega, fun j hj p hp => ?_, fun j hj p hp q hq => ?_⟩
    · have : j = 0 := by omega
      subst this; rw [iterY_zero, abs_inv]
      exact (inv_anti₀ hc (hLo p hp)).trans (le_max_left _ _)
    · have : j = 0 := by omega
      subst this; rw [iterY_zero]
      have hgp : g p ≠ 0 := abs_pos.mp (hc.trans_le (hLo p hp))
      have hgq : g q ≠ 0 := abs_pos.mp (hc.trans_le (hLo q hq))
      rw [inv_sub_inv hgp hgq, abs_div, abs_mul, abs_sub_comm]
      have hDen : c ^ 2 ≤ |g p| * |g q| := by
        rw [sq]; exact mul_le_mul (hLo p hp) (hLo q hq) hc.le (abs_nonneg _)
      have h1 : |g p - g q| / (|g p| * |g q|) ≤ (C * dist p q ^ α) / c ^ 2 :=
        div_le_div₀ (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)) (h.holder 0 le_rfl p hp q hq) (sq_pos_of_pos hc) hDen
      refine h1.trans ?_
      rw [div_eq_mul_inv, ← inv_pow, mul_comm (C * _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
  | succ k ih =>
    obtain ⟨C_k, hCkNN, hJetInvK⟩ := ih (h.mono_order (Nat.le_succ k))
    have hJetSq := hJetInvK.mul hU hCkNN hCkNN hJetInvK
    have hJetProd := (hJetSq.mul hU (by positivity) hC h.derivY).neg hU
    have hDeriv (p : ℝ × ℝ) (hp : p ∈ U) :
        HasDerivAt (fun s => (g (p.1, s))⁻¹) (-(((g p)⁻¹ * (g p)⁻¹) * iterY g 1 p)) p.2 := by
      have hNe : g p ≠ 0 := abs_pos.mp (hc.trans_le (hLo p hp))
      have h1 := (h.hasDeriv 0 (by omega) p hp).inv hNe
      simp only [iterY_zero] at h1
      convert h1 using 1; field_simp [hNe]
    let C₀ : ℝ := max c⁻¹ (c⁻¹ ^ 2 * C)
    have hLift := IsTangentialJet.of_succ (C₀ := C₀) hDeriv
      (fun p hp => by
        change |(g p)⁻¹| ≤ C₀
        rw [abs_inv]
        exact (inv_anti₀ hc (hLo p hp)).trans (le_max_left _ _))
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
    exact ⟨_, le_max_of_le_left (by dsimp only [C₀]; positivity), hLift⟩

private lemma contDiffOn_iteratedDeriv_of_isOpen {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    {n : ℕ} (hf : ContDiffOn ℝ n f s) (j : ℕ) (hj : j ≤ n) :
    ContDiffOn ℝ (n - j : ℕ) (iteratedDeriv j f) s := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    have hPrev := ih (by omega)
    have hCast : ((n - (k + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((n - k : ℕ) : WithTop ℕ∞) := by
      norm_cast; omega
    simpa only [iteratedDeriv_succ] using hPrev.deriv_of_isOpen hs hCast

/-- Any `C^{m+1}` 1D function `f : ℝ → ℝ` with bounded `|iteratedDeriv j f| ≤ B` (`j ≤ m + 1`)
on `(y₁, y₂)` lifts to a tangential jet `IsTangentialJet U m α C (fun p => f p.2)` on any bounded
open `U ⊆ ℝ ×ˢ Ioo y₁ y₂`! -/
lemma IsTangentialJet.of_y_only {U : Set (ℝ × ℝ)} {y₁ y₂ α B D_U : ℝ}
    (hα : 0 < α) (hαLe : α ≤ 1) (hB : 0 ≤ B) (hD : 1 ≤ D_U)
    (hSubY : ∀ p ∈ U, p.2 ∈ Ioo y₁ y₂)
    (hDiam : ∀ p ∈ U, ∀ q ∈ U, dist p q ≤ D_U)
    {m : ℕ} {f : ℝ → ℝ}
    (hfCD : ContDiffOn ℝ (m + 1 : ℕ) f (Ioo y₁ y₂))
    (hfBd : ∀ j ≤ m + 1, ∀ y ∈ Ioo y₁ y₂, |iteratedDeriv j f y| ≤ B) :
    IsTangentialJet U m α (B * D_U ^ (1 - α)) (fun p => f p.2) := by
  have h1D_eq (j : ℕ) (p : ℝ × ℝ) : iterY (fun q => f q.2) j p = iteratedDeriv j f p.2 := by
    induction j generalizing p with
    | zero => simp [iterY, iteratedDeriv_zero]
    | succ k ih =>
      simp only [iterY_succ, iteratedDeriv_succ]
      exact congr_arg (fun h => deriv h p.2) (funext fun s => ih (p.1, s))
  refine ⟨fun j hj p hp => ?_, fun j hj p hp => ?_, fun j hj p hp q hq => ?_⟩
  · have hEqF : (fun s => iterY (fun q => f q.2) j (p.1, s)) = iteratedDeriv j f := funext fun s => h1D_eq j (p.1, s)
    rw [hEqF, h1D_eq (j + 1) p, iteratedDeriv_succ]
    have hCD1 : ContDiffOn ℝ 1 (iteratedDeriv j f) (Ioo y₁ y₂) :=
      (contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo hfCD j (by omega)).of_le (by norm_cast <;> omega)
    have hDiff : DifferentiableAt ℝ (iteratedDeriv j f) p.2 :=
      (hCD1.contDiffAt (isOpen_Ioo.mem_nhds (hSubY p hp))).differentiableAt one_ne_zero
    exact hDiff.hasDerivAt
  · rw [h1D_eq j p]
    have h1 : 1 ≤ D_U ^ (1 - α) := Real.one_le_rpow hD (sub_nonneg.mpr hαLe)
    calc |iteratedDeriv j f p.2| ≤ B := hfBd j (by omega) p.2 (hSubY p hp)
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * D_U ^ (1 - α) := mul_le_mul_of_nonneg_left h1 hB
  · rw [h1D_eq j p, h1D_eq j q]
    -- 1D MVT on `iteratedDeriv j f` between `p.2` and `q.2`:
    have hLip : |iteratedDeriv j f p.2 - iteratedDeriv j f q.2| ≤ B * |p.2 - q.2| := by
      have hCD1 : ContDiffOn ℝ 1 (iteratedDeriv j f) (Ioo y₁ y₂) :=
        (contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo hfCD j (by omega)).of_le (by norm_cast <;> omega)
      have hCD0 : ContDiffOn ℝ 0 (iteratedDeriv (j + 1) f) (Ioo y₁ y₂) :=
        (contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo hfCD (j + 1) (by omega)).of_le (by norm_cast <;> omega)
      have hSeg (s : ℝ) (hs : s ∈ Set.uIcc q.2 p.2) : s ∈ Ioo y₁ y₂ := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(hSubY q hq).1.trans_le h1, h2.trans_lt (hSubY p hp).2⟩
        · exact ⟨(hSubY p hp).1.trans_le h1, h2.trans_lt (hSubY q hq).2⟩
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q.2) (b := p.2)
        (f := iteratedDeriv j f) (f' := iteratedDeriv (j + 1) f)
        (fun s hs => by
          rw [iteratedDeriv_succ]
          exact ((hCD1.contDiffAt (isOpen_Ioo.mem_nhds (hSeg s hs))).differentiableAt one_ne_zero).hasDerivAt)
        ((hCD0.continuousOn.mono hSeg).intervalIntegrable)
      rw [← hFTC]
      rcases le_total q.2 p.2 with hqp | hpq
      · refine (intervalIntegral.abs_integral_le_integral_abs hqp).trans ?_
        have hI : IntervalIntegrable (fun s => |iteratedDeriv (j + 1) f s|) volume q.2 p.2 :=
          (hCD0.continuousOn.abs.mono
            (fun s hs => hSeg s (by rw [Set.uIcc_of_le hqp]; exact hs))).intervalIntegrable_of_Icc hqp
        have hM := intervalIntegral.integral_mono_on hqp hI (intervalIntegrable_const (μ := volume) (c := B))
          fun s hs => hfBd (j + 1) (by omega) s (hSeg s (by rw [Set.uIcc_of_le hqp]; exact hs))
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hM
        rwa [abs_of_nonneg (sub_nonneg.mpr hqp)]
      · rw [intervalIntegral.integral_symm, abs_neg]
        refine (intervalIntegral.abs_integral_le_integral_abs hpq).trans ?_
        have hI : IntervalIntegrable (fun s => |iteratedDeriv (j + 1) f s|) volume p.2 q.2 :=
          (hCD0.continuousOn.abs.mono
            (fun s hs => hSeg s (by rw [Set.uIcc_of_ge hpq]; exact hs))).intervalIntegrable_of_Icc hpq
        have hM := intervalIntegral.integral_mono_on hpq hI (intervalIntegrable_const (μ := volume) (c := B))
          fun s hs => hfBd (j + 1) (by omega) s (hSeg s (by rw [Set.uIcc_of_ge hpq]; exact hs))
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hM
        rwa [abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub]
    have hDistY : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have hDist1 : dist p q ≤ D_U ^ (1 - α) * dist p q ^ α := by
      rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with hd0 | hdPos
      · rw [← hd0, Real.zero_rpow hα.ne', mul_zero]
      · calc dist p q = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ = dist p q ^ (1 - α) * dist p q ^ α := by rw [← Real.rpow_add hdPos, sub_add_cancel]
          _ ≤ D_U ^ (1 - α) * dist p q ^ α :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg (hDiam p hp q hq) (sub_nonneg.mpr hαLe))
              (Real.rpow_nonneg dist_nonneg _)
    calc |iteratedDeriv j f p.2 - iteratedDeriv j f q.2|
        ≤ B * |p.2 - q.2| := hLip
      _ ≤ B * dist p q := mul_le_mul_of_nonneg_left hDistY hB
      _ ≤ B * (D_U ^ (1 - α) * dist p q ^ α) := mul_le_mul_of_nonneg_left hDist1 hB
      _ = (B * D_U ^ (1 - α)) * dist p q ^ α := by ring

/-- `(1/2) * t ^ 2` is a tangential jet of ANY order `m` on any bounded set `U ⊆ closedBall 0 R`! -/
lemma IsTangentialJet.t_sq {U : Set (ℝ × ℝ)} {R α D_U : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hαLe : α ≤ 1)
    (hD : 1 ≤ D_U) (hBd : ∀ p ∈ U, |p.1| ≤ R) (hDiam : ∀ p ∈ U, ∀ q ∈ U, dist p q ≤ D_U) (m : ℕ) :
    IsTangentialJet U m α (max (R ^ 2 / 2) (R * D_U ^ (1 - α))) (fun p => (1 / 2 : ℝ) * p.1 ^ 2) := by
  have hIterZero (j : ℕ) (hj : 0 < j) (p : ℝ × ℝ) : iterY (fun q => (1 / 2 : ℝ) * q.1 ^ 2) j p = 0 := by
    cases j with
    | zero => omega
    | succ k =>
      clear hj
      induction k generalizing p with
      | zero => simp [iterY, deriv_const]
      | succ r ihr =>
        change deriv (fun s => iterY (fun q => (1 / 2 : ℝ) * q.1 ^ 2) (r + 1) (p.1, s)) p.2 = 0
        rw [show (fun s => iterY (fun q => (1 / 2 : ℝ) * q.1 ^ 2) (r + 1) (p.1, s)) = fun _ => (0 : ℝ) from funext fun s => ihr (p.1, s)]
        exact deriv_const p.2 (0 : ℝ)
  refine ⟨fun j _ p _ => ?_, fun j _ p hp => ?_, fun j _ p hp q hq => ?_⟩
  · cases j with
    | zero => simpa only [iterY_zero, hIterZero 1 one_pos p] using hasDerivAt_const p.2 ((1 / 2 : ℝ) * p.1 ^ 2)
    | succ k =>
      have hF : (fun s => iterY (fun q => (1 / 2 : ℝ) * q.1 ^ 2) (k + 1) (p.1, s)) = fun _ => (0 : ℝ) :=
        funext fun s => hIterZero (k + 1) (Nat.succ_pos k) (p.1, s)
      rw [hF, hIterZero (k + 2) (Nat.succ_pos _) p]
      exact hasDerivAt_const p.2 (0 : ℝ)
  · cases j with
    | zero =>
      rw [iterY_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
      have hSq : |p.1| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hBd p hp) 2
      have h1 : (1 / 2 : ℝ) * |p.1| ^ 2 ≤ R ^ 2 / 2 := by linarith only [hSq]
      exact h1.trans (le_max_left _ _)
    | succ k =>
      rw [hIterZero (k + 1) (Nat.succ_pos k) p, abs_zero]
      exact le_max_of_le_left (by positivity)
  · cases j with
    | zero =>
      rw [iterY_zero, show (1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * q.1 ^ 2 = (1 / 2 : ℝ) * (p.1 + q.1) * (p.1 - q.1) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hSum : |p.1 + q.1| ≤ 2 * R := (abs_add_le p.1 q.1).trans (by linarith only [hBd p hp, hBd q hq])
      have hDiff : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hLip : (1 / 2 : ℝ) * |p.1 + q.1| * |p.1 - q.1| ≤ R * dist p q := by
        have h1 : (1 / 2 : ℝ) * |p.1 + q.1| ≤ R := by linarith only [hSum]
        exact mul_le_mul h1 hDiff (abs_nonneg _) hR
      have hDist1 : dist p q ≤ D_U ^ (1 - α) * dist p q ^ α := by
        rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with hd0 | hdPos
        · rw [← hd0, Real.zero_rpow hα.ne', mul_zero]
        · calc dist p q = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ = dist p q ^ (1 - α) * dist p q ^ α := by rw [← Real.rpow_add hdPos, sub_add_cancel]
            _ ≤ D_U ^ (1 - α) * dist p q ^ α :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg (hDiam p hp q hq) (sub_nonneg.mpr hαLe))
                (Real.rpow_nonneg dist_nonneg _)
      calc (1 / 2 : ℝ) * |p.1 + q.1| * |p.1 - q.1| ≤ R * dist p q := hLip
        _ ≤ R * (D_U ^ (1 - α) * dist p q ^ α) := mul_le_mul_of_nonneg_left hDist1 hR
        _ = (R * D_U ^ (1 - α)) * dist p q ^ α := by ring
        _ ≤ max (R ^ 2 / 2) (R * D_U ^ (1 - α)) * dist p q ^ α :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
    | succ k =>
      rw [hIterZero (k + 1) (Nat.succ_pos k) p, hIterZero (k + 1) (Nat.succ_pos k) q, sub_self, abs_zero]
      exact mul_nonneg (le_max_of_le_left (by positivity)) (Real.rpow_nonneg dist_nonneg _)

/-- Every tangential `y`-derivative `iterY g j` of a `t`-odd function `g` is `t`-odd, and
`g_abs(t, y) := if 0 ≤ t then g(t, y) else -g(t, y)` inherits `IsTangentialJet` with the SAME constant `C`! -/
lemma IsTangentialJet.even_of_odd {U : Set (ℝ × ℝ)} {m : ℕ} {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hSymm : ∀ p ∈ U, (-p.1, p.2) ∈ U)
    {g : ℝ × ℝ → ℝ} (hOdd : ∀ p, g (-p.1, p.2) = -g p)
    (hJet : IsTangentialJet U m α C g) :
    (∀ j p, iterY g j (-p.1, p.2) = -iterY g j p) ∧
    IsTangentialJet U m α C (fun p => if 0 ≤ p.1 then g p else -g p) := by
  have hIterOdd (j : ℕ) (p : ℝ × ℝ) : iterY g j (-p.1, p.2) = -iterY g j p := by
    induction j generalizing p with
    | zero => exact hOdd p
    | succ k ih =>
      simp only [iterY_succ]
      rw [show (fun s => iterY g k (-p.1, s)) = -(fun s => iterY g k (p.1, s)) from funext fun s => ih (p.1, s),
        deriv.neg]
  let g_abs : ℝ × ℝ → ℝ := fun p => if 0 ≤ p.1 then g p else -g p
  have hIterAbs (j : ℕ) (p : ℝ × ℝ) : iterY g_abs j p = if 0 ≤ p.1 then iterY g j p else -iterY g j p := by
    induction j generalizing p with
    | zero => rfl
    | succ k ih =>
      simp only [iterY_succ]
      split_ifs with hp
      · rw [show (fun s => iterY g_abs k (p.1, s)) = fun s => iterY g k (p.1, s) from funext fun s => by rw [ih (p.1, s), if_pos hp]]
      · rw [show (fun s => iterY g_abs k (p.1, s)) = -(fun s => iterY g k (p.1, s)) from funext fun s => by rw [ih (p.1, s), if_neg hp]; rfl,
          deriv.neg]
  have hEqEven (j : ℕ) (p : ℝ × ℝ) : iterY g_abs j p = iterY g j (|p.1|, p.2) := by
    rw [hIterAbs j p]
    split_ifs with hp
    · rw [abs_of_nonneg hp]
    · rw [abs_of_neg (lt_of_not_ge hp), hIterOdd j p]
  refine ⟨hIterOdd, fun j hj p hp => ?_, fun j hj p hp => ?_, fun j hj p hp q hq => ?_⟩
  · rw [hIterAbs (j + 1) p]
    split_ifs with hpP
    · have hF : (fun s => iterY g_abs j (p.1, s)) = fun s => iterY g j (p.1, s) := funext fun s => by rw [hIterAbs j (p.1, s), if_pos hpP]
      rw [hF]; exact hJet.hasDeriv j hj p hp
    · have hF : (fun s => iterY g_abs j (p.1, s)) = fun s => -iterY g j (p.1, s) := funext fun s => by rw [hIterAbs j (p.1, s), if_neg hpP]
      rw [hF]; exact (hJet.hasDeriv j hj p hp).neg
  · rw [hIterAbs j p]
    split_ifs <;> [exact hJet.bound j hj p hp; (rw [abs_neg]; exact hJet.bound j hj p hp)]
  · rw [hEqEven j p, hEqEven j q]
    have hp' : (|p.1|, p.2) ∈ U := by
      rcases le_total 0 p.1 with h | h <;> [simpa [abs_of_nonneg h] using hp; simpa [abs_of_nonpos h] using hSymm p hp]
    have hq' : (|q.1|, q.2) ∈ U := by
      rcases le_total 0 q.1 with h | h <;> [simpa [abs_of_nonneg h] using hq; simpa [abs_of_nonpos h] using hSymm q hq]
    have hDist : dist (|p.1|, p.2) (|q.1|, q.2) ≤ dist p q := by
      simp only [Prod.dist_eq, Real.dist_eq]
      exact max_le_max (abs_abs_sub_abs_le_abs_sub p.1 q.1) le_rfl
    exact (hJet.holder j hj _ hp' _ hq').trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDist hα) hC)

/-- Every tangential `y`-derivative `iterY g j` of a `t`-even function `g` vanishing at `{t = 0}`
also vanishes at `{t = 0}`, and `g_odd(t, y) := if 0 ≤ t then g(t, y) else -g(t, y)` inherits
`IsTangentialJet` with constant `2 * C`! -/
lemma IsTangentialJet.odd_of_even_zero {U : Set (ℝ × ℝ)} (hU : IsOpen U) {m : ℕ} {α C : ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hSymm : ∀ p ∈ U, (-p.1, p.2) ∈ U)
    (hZeroIn : ∀ p ∈ U, (0, p.2) ∈ U)
    {g : ℝ × ℝ → ℝ} (hEven : ∀ p ∈ U, g (-p.1, p.2) = g p)
    (hZero : ∀ y, (0, y) ∈ U → g (0, y) = 0)
    (hJet : IsTangentialJet U m α C g) :
    IsTangentialJet U m α (2 * C) (fun p => if 0 ≤ p.1 then g p else -g p) := by
  let g_odd : ℝ × ℝ → ℝ := fun p => if 0 ≤ p.1 then g p else -g p
  have hIterZero (j : ℕ) (hj : j ≤ m) : ∀ y, (0, y) ∈ U → iterY g j (0, y) = 0 := by
    induction j with
    | zero => exact hZero
    | succ k ih =>
      intro y hy
      simp only [iterY_succ]
      have hOpen : IsOpen ((fun s : ℝ => ((0 : ℝ), s)) ⁻¹' U) := hU.preimage (continuous_const.prodMk continuous_id)
      have hEv : (fun s => iterY g k (0, s)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hOpen.mem_nhds hy) fun s hs => ih (by omega) s hs
      rw [hEv.deriv_eq]; exact deriv_const y (0 : ℝ)
  have hIterEven (j : ℕ) (hj : j ≤ m) : ∀ p ∈ U, iterY g j (-p.1, p.2) = iterY g j p := by
    induction j with
    | zero => exact hEven
    | succ k ih =>
      intro p hp
      simp only [iterY_succ]
      have hOpen : IsOpen ((fun s : ℝ => (p.1, s)) ⁻¹' U) := hU.preimage (continuous_const.prodMk continuous_id)
      have hEv : (fun s => iterY g k (-p.1, s)) =ᶠ[𝓝 p.2] fun s => iterY g k (p.1, s) :=
        Filter.eventuallyEq_of_mem (hOpen.mem_nhds hp) fun s hs => ih (by omega) (p.1, s) hs
      exact hEv.deriv_eq
  have hIterOdd (j : ℕ) (p : ℝ × ℝ) : iterY g_odd j p = if 0 ≤ p.1 then iterY g j p else -iterY g j p := by
    induction j generalizing p with
    | zero => rfl
    | succ k ih =>
      simp only [iterY_succ]
      split_ifs with hp
      · rw [show (fun s => iterY g_odd k (p.1, s)) = fun s => iterY g k (p.1, s) from funext fun s => by rw [ih (p.1, s), if_pos hp]]
      · rw [show (fun s => iterY g_odd k (p.1, s)) = -(fun s => iterY g k (p.1, s)) from funext fun s => by rw [ih (p.1, s), if_neg hp]; rfl,
          deriv.neg]
  refine ⟨fun j hj p hp => ?_, fun j hj p hp => ?_, fun j hj p hp q hq => ?_⟩
  · rw [hIterOdd (j + 1) p]
    split_ifs with hpP
    · rw [show (fun s => iterY g_odd j (p.1, s)) = fun s => iterY g j (p.1, s) from funext fun s => by rw [hIterOdd j (p.1, s), if_pos hpP]]
      exact hJet.hasDeriv j hj p hp
    · rw [show (fun s => iterY g_odd j (p.1, s)) = fun s => -iterY g j (p.1, s) from funext fun s => by rw [hIterOdd j (p.1, s), if_neg hpP]]
      exact (hJet.hasDeriv j hj p hp).neg
  · rw [hIterOdd j p]
    split_ifs
    · linarith only [hJet.bound j hj p hp, hC]
    · rw [abs_neg]; linarith only [hJet.bound j hj p hp, hC]
  · -- Match `oddRefl (iterY g j)` on `U` using `hIterEven`:
    have hEqOdd (x : ℝ × ℝ) (hx : x ∈ U) : iterY g_odd j x = if 0 ≤ x.1 then iterY g j x else -iterY g j (-x.1, x.2) := by
      rw [hIterOdd j x]
      split_ifs with hxP
      · rfl
      · rw [hIterEven j hj x hx]
    rw [hEqOdd p hp, hEqOdd q hq]
    -- Apply the exact `oddRefl_holder` split:
    rcases le_total 0 p.1 with hpP | hpN
    · rcases le_total 0 q.1 with hqP | hqN
      · rw [if_pos hpP, if_pos hqP]
        have h1 := hJet.holder j hj p hp q hq
        nlinarith only [h1, mul_nonneg hC (Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) α)]
      · have hEqQ : (if 0 ≤ q.1 then iterY g j q else -iterY g j (-q.1, q.2)) = -iterY g j (-q.1, q.2) := by
          split_ifs with hq0
          · have hqEq : q = (0, q.2) := by ext <;> [linarith only [hqN, hq0]; rfl]
            rw [hqEq, neg_zero, hIterZero j hj q.2 (hqEq ▸ hq), neg_zero]
          · rfl
        rw [if_pos hpP, hEqQ, sub_neg_eq_add]
        have h1 : |iterY g j p| ≤ C * dist p (0, p.2) ^ α := by
          simpa [hIterZero j hj p.2 (hZeroIn p hp)] using hJet.holder j hj p hp (0, p.2) (hZeroIn p hp)
        have h2 : |iterY g j (-q.1, q.2)| ≤ C * dist (-q.1, q.2) (0, q.2) ^ α := by
          simpa [hIterZero j hj q.2 (hZeroIn q hq)] using hJet.holder j hj (-q.1, q.2) (hSymm q hq) (0, q.2) (hZeroIn q hq)
        have hd1 : dist p (0, p.2) ≤ dist p q := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
            sub_zero, sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg hpP]
          exact (show p.1 ≤ |p.1 - q.1| by rw [abs_of_nonneg (by linarith only [hpP, hqN])]; linarith only [hqN]).trans (le_max_left _ _)
        have hd2 : dist (-q.1, q.2) (0, q.2) ≤ dist p q := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
            sub_zero, sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg (by linarith only [hqN])]
          exact (show -q.1 ≤ |p.1 - q.1| by rw [abs_of_nonneg (by linarith only [hpP, hqN])]; linarith only [hpP]).trans (le_max_left _ _)
        have hT := abs_add_le (iterY g j p) (iterY g j (-q.1, q.2))
        have hA := h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd1 hα) hC)
        have hB := h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd2 hα) hC)
        linarith only [hT, hA, hB]
    · rcases le_total 0 q.1 with hqP | hqN
      · rw [abs_sub_comm, dist_comm]
        have hEqP : (if 0 ≤ p.1 then iterY g j p else -iterY g j (-p.1, p.2)) = -iterY g j (-p.1, p.2) := by
          split_ifs with hp0
          · have hpEq : p = (0, p.2) := by ext <;> [linarith only [hpN, hp0]; rfl]
            rw [hpEq, neg_zero, hIterZero j hj p.2 (hpEq ▸ hp), neg_zero]
          · rfl
        rw [if_pos hqP, hEqP, sub_neg_eq_add]
        have h1 : |iterY g j q| ≤ C * dist q (0, q.2) ^ α := by
          simpa [hIterZero j hj q.2 (hZeroIn q hq)] using hJet.holder j hj q hq (0, q.2) (hZeroIn q hq)
        have h2 : |iterY g j (-p.1, p.2)| ≤ C * dist (-p.1, p.2) (0, p.2) ^ α := by
          simpa [hIterZero j hj p.2 (hZeroIn p hp)] using hJet.holder j hj (-p.1, p.2) (hSymm p hp) (0, p.2) (hZeroIn p hp)
        have hd1 : dist q (0, q.2) ≤ dist q p := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
            sub_zero, sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg hqP]
          exact (show q.1 ≤ |q.1 - p.1| by rw [abs_of_nonneg (by linarith only [hqP, hpN])]; linarith only [hpN]).trans (le_max_left _ _)
        have hd2 : dist (-p.1, p.2) (0, p.2) ≤ dist q p := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
            sub_zero, sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg (by linarith only [hpN])]
          exact (show -p.1 ≤ |q.1 - p.1| by rw [abs_of_nonneg (by linarith only [hqP, hpN])]; linarith only [hqP]).trans (le_max_left _ _)
        have hT := abs_add_le (iterY g j q) (iterY g j (-p.1, p.2))
        have hA := h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd1 hα) hC)
        have hB := h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd2 hα) hC)
        linarith only [hT, hA, hB]
      · have hEqP : (if 0 ≤ p.1 then iterY g j p else -iterY g j (-p.1, p.2)) = -iterY g j (-p.1, p.2) := by
          split_ifs with hp0
          · have hpEq : p = (0, p.2) := by ext <;> [linarith only [hpN, hp0]; rfl]
            rw [hpEq, neg_zero, hIterZero j hj p.2 (hpEq ▸ hp), neg_zero]
          · rfl
        have hEqQ : (if 0 ≤ q.1 then iterY g j q else -iterY g j (-q.1, q.2)) = -iterY g j (-q.1, q.2) := by
          split_ifs with hq0
          · have hqEq : q = (0, q.2) := by ext <;> [linarith only [hqN, hq0]; rfl]
            rw [hqEq, neg_zero, hIterZero j hj q.2 (hqEq ▸ hq), neg_zero]
          · rfl
        rw [hEqP, hEqQ, show -iterY g j (-p.1, p.2) - -iterY g j (-q.1, q.2) =
          -(iterY g j (-p.1, p.2) - iterY g j (-q.1, q.2)) by ring, abs_neg]
        have hD : dist (-p.1, p.2) (-q.1, q.2) = dist p q := by
          simp only [Prod.dist_eq, Real.dist_eq, show -p.1 - -q.1 = -(p.1 - q.1) by ring, abs_neg]
        have h1 := hJet.holder j hj (-p.1, p.2) (hSymm p hp) (-q.1, q.2) (hSymm q hq)
        rw [hD] at h1
        nlinarith only [h1, mul_nonneg hC (Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) α)]

/-! ### Part 2: Schwarz Commutation for `iterPartial` and Partial `t`-Order Jet Algebra (`IsPartialTJet`) -/

private lemma list_bool_count_false_add_true (β : List Bool) :
    β.count false + β.count true = β.length := by
  induction β with
  | nil => simp
  | cons d δ ih => cases d <;> simp <;> omega

/-- Adjacent Schwarz swap for `iterPartial` on a `C^K` function on an open set `U`. -/
lemma iterPartial_swap_cons {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ K f U) (b₁ b₂ : Bool) (γ : List Bool) (hLen : γ.length + 2 ≤ K) :
    Set.EqOn (iterPartial f (b₁ :: b₂ :: γ)) (iterPartial f (b₂ :: b₁ :: γ)) U := by
  have hCD (β : List Bool) (hβ : β.length ≤ K) : ContDiffOn ℝ (K - β.length : ℕ) (iterPartial f β) U := by
    induction β with
    | nil => simpa using hf
    | cons d η ihη =>
      simp only [List.length_cons] at hβ ⊢
      have hPrev := ihη (by omega)
      have hCast : ((K - (η.length + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((K - η.length : ℕ) : WithTop ℕ∞) := by
        norm_cast; omega
      exact (hPrev.fderiv_of_isOpen hU hCast).clm_apply contDiffOn_const
  have hγCD : ContDiffOn ℝ 2 (iterPartial f γ) U :=
    (hCD γ (by omega)).of_le (by norm_cast <;> omega)
  intro p hp
  simp only [iterPartial_cons]
  have hSymm := (hγCD.contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by norm_num)
  have hFD (v₁ v₂ : ℝ × ℝ) :
      fderiv ℝ (fun q => fderiv ℝ (iterPartial f γ) q v₁) p v₂ =
      fderiv ℝ (fderiv ℝ (iterPartial f γ)) p v₂ v₁ := by
    have h1 := ((hγCD.fderiv_of_isOpen hU (m := (1 : ℕ∞)) (by norm_num)).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ v₁).hasFDerivAt.comp p h1.hasFDerivAt).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v₁) ∘ fderiv ℝ (iterPartial f γ)) p v₂ = _
    rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hEqB (b : Bool) : iterPartial f (b :: γ) = fun q => fderiv ℝ (iterPartial f γ) q (partialVec b) := rfl
  rw [hEqB b₂, hEqB b₁, hFD (partialVec b₂) (partialVec b₁), hFD (partialVec b₁) (partialVec b₂)]
  exact hSymm (partialVec b₁) (partialVec b₂)

/-- Canonical normal form of `iterPartial f β`: every `β : List Bool` of length `≤ K` agrees on
open `U` with `List.replicate (β.count false) false ++ List.replicate (β.count true) true`! -/
lemma iterPartial_eq_canonical {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ K f U) (β : List Bool) (hLen : β.length ≤ K) :
    Set.EqOn (iterPartial f β)
      (iterPartial f (List.replicate (β.count false) false ++ List.replicate (β.count true) true)) U := by
  -- Bubble-sort a single `true` past `n` copies of `false`:
  have hBubble (n : ℕ) (γ : List Bool) (hL : n + 1 + γ.length ≤ K) :
      Set.EqOn (iterPartial f (true :: (List.replicate n false ++ γ)))
        (iterPartial f (List.replicate n false ++ (true :: γ))) U := by
    induction n with
    | zero => intro p _; rfl
    | succ r ihr =>
      simp only [List.replicate_succ, List.cons_append]
      have h1 := iterPartial_swap_cons hU hf true false (List.replicate r false ++ γ)
        (by simp; omega)
      have h2 := ihr (by omega)
      have h3 : Set.EqOn (iterPartial f (false :: true :: (List.replicate r false ++ γ)))
          (iterPartial f (false :: (List.replicate r false ++ (true :: γ)))) U := by
        intro p hp
        simp only [iterPartial_cons]
        have hFE := (Filter.eventuallyEq_of_mem (hU.mem_nhds hp) h2).fderiv_eq (𝕜 := ℝ)
        rw [hFE]
      exact h1.trans h3
  induction β with
  | nil => intro p _; rfl
  | cons b γ ih =>
    have hIH := ih (by simp at hLen; omega)
    have hCons : Set.EqOn (iterPartial f (b :: γ))
        (iterPartial f (b :: (List.replicate (γ.count false) false ++ List.replicate (γ.count true) true))) U := by
      intro p hp; simp only [iterPartial_cons]
      have hFE := (Filter.eventuallyEq_of_mem (hU.mem_nhds hp) hIH).fderiv_eq (𝕜 := ℝ)
      rw [hFE]
    cases b
    · -- `b = false`:
      simpa [List.replicate_succ] using hCons
    · -- `b = true`:
      have hCountSum := list_bool_count_false_add_true γ
      have hB := hBubble (γ.count false) (List.replicate (γ.count true) true) (by simp at hLen ⊢; omega)
      have hRe : List.replicate (γ.count false) false ++ true :: List.replicate (γ.count true) true =
          List.replicate ((true :: γ).count false) false ++ List.replicate ((true :: γ).count true) true := by
        simp [List.replicate_succ]
      rw [hRe] at hB
      exact hCons.trans hB

/-- Full Schwarz commutation for `iterPartial` on open `U`: any two `β₁, β₂` of the same length `≤ K`
and same count of `false` yield identical partials on `U`! -/
lemma iterPartial_comm_of_contDiffOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ K f U) {β₁ β₂ : List Bool} (hLen1 : β₁.length ≤ K)
    (hEqLen : β₁.length = β₂.length) (hEqF : β₁.count false = β₂.count false) :
    Set.EqOn (iterPartial f β₁) (iterPartial f β₂) U := by
  have hEqT : β₁.count true = β₂.count true := by
    have h1 := list_bool_count_false_add_true β₁
    have h2 := list_bool_count_false_add_true β₂
    omega
  have h1 := iterPartial_eq_canonical hU hf β₁ hLen1
  have h2 := iterPartial_eq_canonical hU hf β₂ (hEqLen ▸ hLen1)
  rw [hEqF, hEqT] at h1
  exact h1.trans h2.symm

/-- `IsPartialTJet U K n α C f` asserts that `f` is `C^K` on `U` and every mixed partial
`iterPartial f β` of total order `β.length ≤ K` and `t`-order `β.count false ≤ n` is bounded
in sup-norm and `C^{0, α}` seminorm by `C`. -/
structure IsPartialTJet (U : Set (ℝ × ℝ)) (K n : ℕ) (α C : ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ K f U
  bound : ∀ β : List Bool, β.length ≤ K → β.count false ≤ n → ∀ p ∈ U, |iterPartial f β p| ≤ C
  holder : ∀ β : List Bool, β.length ≤ K → β.count false ≤ n → ∀ p ∈ U, ∀ q ∈ U,
    |iterPartial f β p - iterPartial f β q| ≤ C * dist p q ^ α

lemma IsPartialTJet.mono_const {U : Set (ℝ × ℝ)} {K n : ℕ} {α C₁ C₂ : ℝ} {f : ℝ × ℝ → ℝ}
    (h : IsPartialTJet U K n α C₁ f) (hC : C₁ ≤ C₂) : IsPartialTJet U K n α C₂ f where
  contDiff := h.contDiff
  bound β hL hN p hp := (h.bound β hL hN p hp).trans hC
  holder β hL hN p hp q hq := (h.holder β hL hN p hp q hq).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg dist_nonneg _))

lemma IsPartialTJet.mono_order {U : Set (ℝ × ℝ)} {K₁ K₂ n : ℕ} {α C : ℝ} {f : ℝ × ℝ → ℝ}
    (h : IsPartialTJet U K₂ n α C f) (hK : K₁ ≤ K₂) : IsPartialTJet U K₁ n α C f where
  contDiff := h.contDiff.of_le (by exact_mod_cast hK)
  bound β hL hN := h.bound β (hL.trans hK) hN
  holder β hL hN := h.holder β (hL.trans hK) hN

lemma IsPartialTJet.mono_n {U : Set (ℝ × ℝ)} {K n₁ n₂ : ℕ} {α C : ℝ} {f : ℝ × ℝ → ℝ}
    (h : IsPartialTJet U K n₂ α C f) (hn : n₁ ≤ n₂) : IsPartialTJet U K n₁ α C f where
  contDiff := h.contDiff
  bound β hL hN := h.bound β hL (hN.trans hn)
  holder β hL hN := h.holder β hL (hN.trans hn)

lemma IsPartialTJet.congr {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K n : ℕ} {α C : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (h : IsPartialTJet U K n α C f₁) (hEq : Set.EqOn f₂ f₁ U) : IsPartialTJet U K n α C f₂ where
  contDiff := h.contDiff.congr hEq
  bound β hL hN p hp := by rw [iterPartial_congr_of_eqOn hU hEq β hp]; exact h.bound β hL hN p hp
  holder β hL hN p hp q hq := by
    rw [iterPartial_congr_of_eqOn hU hEq β hp, iterPartial_congr_of_eqOn hU hEq β hq]; exact h.holder β hL hN p hp q hq

lemma IsPartialTJet.partial_true {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K n : ℕ} {α C : ℝ} {f : ℝ × ℝ → ℝ}
    (h : IsPartialTJet U (K + 1) n α C f) :
    IsPartialTJet U K n α C (fun p => fderiv ℝ f p (0, 1)) where
  contDiff := (h.contDiff.fderiv_of_isOpen hU (m := (K : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const
  bound β hL hN p hp := by
    have hEq := iterPartial_fderiv f true β
    have h1 := congr_fun hEq p; simp only [partialVec_true] at h1; rw [h1]
    exact h.bound (β ++ [true]) (by simp; omega) (by simp [List.count_append]; omega) p hp
  holder β hL hN p hp q hq := by
    have hEq := iterPartial_fderiv f true β
    have h1 := congr_fun hEq p; have h2 := congr_fun hEq q; simp only [partialVec_true] at h1 h2; rw [h1, h2]
    exact h.holder (β ++ [true]) (by simp; omega) (by simp [List.count_append]; omega) p hp q hq

lemma IsPartialTJet.partial_false {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K n : ℕ} {α C : ℝ} {f : ℝ × ℝ → ℝ}
    (h : IsPartialTJet U (K + 1) (n + 1) α C f) :
    IsPartialTJet U K n α C (fun p => fderiv ℝ f p (1, 0)) where
  contDiff := (h.contDiff.fderiv_of_isOpen hU (m := (K : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const
  bound β hL hN p hp := by
    have hEq := iterPartial_fderiv f false β
    have h1 := congr_fun hEq p; simp only [partialVec_false] at h1; rw [h1]
    exact h.bound (β ++ [false]) (by simp; omega) (by simp [List.count_append]; omega) p hp
  holder β hL hN p hp q hq := by
    have hEq := iterPartial_fderiv f false β
    have h1 := congr_fun hEq p; have h2 := congr_fun hEq q; simp only [partialVec_false] at h1 h2; rw [h1, h2]
    exact h.holder (β ++ [false]) (by simp; omega) (by simp [List.count_append]; omega) p hp q hq

lemma IsPartialTJet.of_succ {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K n : ℕ} {α C₀ C₁ : ℝ} {f : ℝ × ℝ → ℝ}
    (hfCD : ContDiffOn ℝ (K + 1 : ℕ) f U)
    (hBd0 : ∀ p ∈ U, |f p| ≤ C₀)
    (hHold0 : ∀ p ∈ U, ∀ q ∈ U, |f p - f q| ≤ C₀ * dist p q ^ α)
    (hy : IsPartialTJet U K n α C₁ (fun p => fderiv ℝ f p (0, 1)))
    (ht : ∀ (m : ℕ), n = m + 1 → IsPartialTJet U K m α C₁ (fun p => fderiv ℝ f p (1, 0))) :
    IsPartialTJet U (K + 1) n α (max C₀ C₁) f where
  contDiff := hfCD
  bound β hL hN p hp := by
    cases β with
    | nil => exact (hBd0 p hp).trans (le_max_left _ _)
    | cons b γ =>
      have hCountF : (b :: γ).count false = (γ ++ [b]).count false := by
        cases b <;> simp [List.count_append, add_comm]
      have hEqComm := iterPartial_comm_of_contDiffOn hU hfCD hL (by simp) hCountF hp
      rw [hEqComm, ← iterPartial_fderiv]
      cases b
      · cases n with
        | zero => simp at hN
        | succ m =>
          have h1 := (ht m rfl).bound γ (by simp at hL; omega) (by simp at hN; omega) p hp
          exact h1.trans (le_max_right _ _)
      · have h1 := hy.bound γ (by simp at hL; omega) (by simp at hN; omega) p hp
        exact h1.trans (le_max_right _ _)
  holder β hL hN p hp q hq := by
    cases β with
    | nil => exact (hHold0 p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    | cons b γ =>
      have hCountF : (b :: γ).count false = (γ ++ [b]).count false := by
        cases b <;> simp [List.count_append, add_comm]
      rw [iterPartial_comm_of_contDiffOn hU hfCD hL (by simp) hCountF hp,
        iterPartial_comm_of_contDiffOn hU hfCD hL (by simp) hCountF hq, ← iterPartial_fderiv]
      cases b
      · cases n with
        | zero => simp at hN
        | succ m =>
          have h1 := (ht m rfl).holder γ (by simp at hL; omega) (by simp at hN; omega) p hp q hq
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
      · have h1 := hy.holder γ (by simp at hL; omega) (by simp at hN; omega) p hp q hq
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

lemma IsPartialTJet.const {U : Set (ℝ × ℝ)} (hU : IsOpen U) (K n : ℕ) {α : ℝ} (c : ℝ) :
    IsPartialTJet U K n α |c| (fun _ => c) := by
  have h1 := IsHolderJet.const hU K (α := α) c
  exact ⟨h1.contDiff, fun β hL _ => h1.bound β hL, fun β hL _ => h1.holder β hL⟩

lemma IsPartialTJet.neg {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K n : ℕ} {α C : ℝ} {f : ℝ × ℝ → ℝ}
    (h : IsPartialTJet U K n α C f) : IsPartialTJet U K n α C (fun p => -f p) := by
  induction K generalizing f n with
  | zero =>
    refine ⟨h.contDiff.neg, fun β hL hN p hp => by
      cases β with
      | nil => simpa using h.bound [] le_rfl hN p hp
      | cons _ _ => simp at hL,
      fun β hL hN p hp q hq => by
      cases β with
      | nil => simpa only [iterPartial_nil, show -f p - -f q = -(f p - f q) by ring, abs_neg] using h.holder [] le_rfl hN p hp q hq
      | cons _ _ => simp at hL⟩
  | succ k ih =>
    have hNegFD (v : ℝ × ℝ) : Set.EqOn (fun p => fderiv ℝ (fun q => -f q) p v) (fun p => -(fderiv ℝ f p v)) U := fun p hp => by
      have hd := ((h.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      change fderiv ℝ (-f) p v = _
      rw [hd.neg.fderiv]; simp
    have hLift := IsPartialTJet.of_succ hU (C₀ := C) h.contDiff.neg
      (fun p hp => by simpa using h.bound [] (by simp) (by simp) p hp)
      (fun p hp q hq => by simpa only [show -f p - -f q = -(f p - f q) by ring, abs_neg, iterPartial_nil] using h.holder [] (by simp) (by simp) p hp q hq)
      ((ih (h.partial_true hU)).congr hU (hNegFD (0, 1)))
      (fun m hm => by subst hm; exact (ih (h.partial_false hU)).congr hU (hNegFD (1, 0)))
    exact hLift.mono_const (max_le le_rfl le_rfl)

lemma IsPartialTJet.const_mul {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K n : ℕ} {α C : ℝ} (c : ℝ) {f : ℝ × ℝ → ℝ}
    (h : IsPartialTJet U K n α C f) : IsPartialTJet U K n α (|c| * C) (fun p => c * f p) := by
  induction K generalizing f n with
  | zero =>
    refine ⟨contDiffOn_const.mul h.contDiff, fun β hL hN p hp => by
      cases β with
      | nil => rw [iterPartial_nil, abs_mul]; exact mul_le_mul_of_nonneg_left (h.bound [] le_rfl hN p hp) (abs_nonneg c)
      | cons _ _ => simp at hL,
      fun β hL hN p hp q hq => by
      cases β with
      | nil =>
        rw [iterPartial_nil, show c * f p - c * f q = c * (f p - f q) by ring, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h.holder [] le_rfl hN p hp q hq) (abs_nonneg c)
      | cons _ _ => simp at hL⟩
  | succ k ih =>
    have hMulFD (v : ℝ × ℝ) : Set.EqOn (fun p => fderiv ℝ (fun q => c * f q) p v) (fun p => c * fderiv ℝ f p v) U := fun p hp => by
      have hd := ((h.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      dsimp only
      rw [(hd.const_mul c).fderiv]; simp
    have hLift := IsPartialTJet.of_succ hU (C₀ := |c| * C) (contDiffOn_const.mul h.contDiff)
      (fun p hp => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bound [] (by simp) (by simp) p hp) (abs_nonneg c))
      (fun p hp q hq => by
        rw [show c * f p - c * f q = c * (f p - f q) by ring, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h.holder [] (by simp) (by simp) p hp q hq) (abs_nonneg c))
      ((ih (h.partial_true hU)).congr hU (hMulFD (0, 1)))
      (fun m hm => by subst hm; exact (ih (h.partial_false hU)).congr hU (hMulFD (1, 0)))
    exact hLift.mono_const (max_le le_rfl le_rfl)

lemma IsPartialTJet.add {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K n : ℕ} {α C₁ C₂ : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (h₁ : IsPartialTJet U K n α C₁ f₁) (h₂ : IsPartialTJet U K n α C₂ f₂) :
    IsPartialTJet U K n α (C₁ + C₂) (fun p => f₁ p + f₂ p) := by
  induction K generalizing f₁ f₂ n with
  | zero =>
    refine ⟨h₁.contDiff.add h₂.contDiff, fun β hL hN p hp => by
      cases β with
      | nil => exact (abs_add_le _ _).trans (add_le_add (h₁.bound [] le_rfl hN p hp) (h₂.bound [] le_rfl hN p hp))
      | cons _ _ => simp at hL,
      fun β hL hN p hp q hq => by
      cases β with
      | nil =>
        rw [iterPartial_nil, show (f₁ p + f₂ p) - (f₁ q + f₂ q) = (f₁ p - f₁ q) + (f₂ p - f₂ q) by ring, add_mul]
        exact (abs_add_le _ _).trans (add_le_add (h₁.holder [] le_rfl hN p hp q hq) (h₂.holder [] le_rfl hN p hp q hq))
      | cons _ _ => simp at hL⟩
  | succ k ih =>
    have hAddFD (v : ℝ × ℝ) : Set.EqOn (fun p => fderiv ℝ (fun q => f₁ q + f₂ q) p v)
        (fun p => fderiv ℝ f₁ p v + fderiv ℝ f₂ p v) U := fun p hp => by
      have hd1 := ((h₁.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      have hd2 := ((h₂.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      change fderiv ℝ (f₁ + f₂) p v = _; rw [(hd1.add hd2).fderiv]; simp
    have hLift := IsPartialTJet.of_succ hU (C₀ := C₁ + C₂) (h₁.contDiff.add h₂.contDiff)
      (fun p hp => (abs_add_le _ _).trans (add_le_add (h₁.bound [] (by simp) (by simp) p hp) (h₂.bound [] (by simp) (by simp) p hp)))
      (fun p hp q hq => by
        rw [show (f₁ p + f₂ p) - (f₁ q + f₂ q) = (f₁ p - f₁ q) + (f₂ p - f₂ q) by ring, add_mul]
        exact (abs_add_le _ _).trans (add_le_add (h₁.holder [] (by simp) (by simp) p hp q hq) (h₂.holder [] (by simp) (by simp) p hp q hq)))
      ((ih (h₁.partial_true hU) (h₂.partial_true hU)).congr hU (hAddFD (0, 1)))
      (fun m hm => by subst hm; exact (ih (h₁.partial_false hU) (h₂.partial_false hU)).congr hU (hAddFD (1, 0)))
    exact hLift.mono_const (max_le le_rfl le_rfl)

lemma IsPartialTJet.mul {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K n : ℕ} {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {f₁ f₂ : ℝ × ℝ → ℝ} (h₁ : IsPartialTJet U K n α C₁ f₁) (h₂ : IsPartialTJet U K n α C₂ f₂) :
    IsPartialTJet U K n α ((2 : ℝ) ^ (K + 1) * C₁ * C₂) (fun p => f₁ p * f₂ p) := by
  induction K generalizing f₁ f₂ n with
  | zero =>
    refine ⟨h₁.contDiff.mul h₂.contDiff, fun β hL hN p hp => by
      cases β with
      | nil =>
        rw [iterPartial_nil, abs_mul]
        have h1 := mul_le_mul (h₁.bound [] le_rfl hN p hp) (h₂.bound [] le_rfl hN p hp) (abs_nonneg _) hC₁
        simp only [iterPartial_nil] at h1
        have hP : (2 : ℝ) ^ (0 + 1) * C₁ * C₂ = 2 * (C₁ * C₂) := by ring
        linarith only [h1, hP, mul_nonneg hC₁ hC₂]
      | cons _ _ => simp at hL,
      fun β hL hN p hp q hq => by
      cases β with
      | nil =>
        rw [iterPartial_nil, show f₁ p * f₂ p - f₁ q * f₂ q = f₁ p * (f₂ p - f₂ q) + (f₁ p - f₁ q) * f₂ q by ring]
        have hT := abs_add_le (f₁ p * (f₂ p - f₂ q)) ((f₁ p - f₁ q) * f₂ q)
        rw [abs_mul, abs_mul] at hT
        have hA := mul_le_mul (h₁.bound [] le_rfl hN p hp) (h₂.holder [] le_rfl hN p hp q hq) (abs_nonneg _) hC₁
        have hB := mul_le_mul (h₁.holder [] le_rfl hN p hp q hq) (h₂.bound [] le_rfl hN q hq) (abs_nonneg _)
          (mul_nonneg hC₁ (Real.rpow_nonneg dist_nonneg _))
        simp only [iterPartial_nil] at hA hB
        have hP : (2 : ℝ) ^ (0 + 1) * C₁ * C₂ * dist p q ^ α = C₁ * (C₂ * dist p q ^ α) + (C₁ * dist p q ^ α) * C₂ := by ring
        linarith only [hT, hA, hB, hP]
      | cons _ _ => simp at hL⟩
  | succ k ih =>
    have hMulFD (v : ℝ × ℝ) : Set.EqOn (fun p => fderiv ℝ (fun q => f₁ q * f₂ q) p v)
        (fun p => f₁ p * fderiv ℝ f₂ p v + fderiv ℝ f₁ p v * f₂ p) U := fun p hp => by
      have hd1 := ((h₁.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      have hd2 := ((h₂.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      change fderiv ℝ (f₁ * f₂) p v = _; rw [(hd1.mul hd2).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    have hPowEq : (2 : ℝ) ^ (k + 1) * C₁ * C₂ + (2 : ℝ) ^ (k + 1) * C₁ * C₂ = (2 : ℝ) ^ (k + 1 + 1) * C₁ * C₂ := by
      rw [pow_succ]; ring
    have hJetY := ((ih (h₁.mono_order (Nat.le_succ k)) (h₂.partial_true hU)).add hU
      (ih (h₁.partial_true hU) (h₂.mono_order (Nat.le_succ k)))).congr hU (hMulFD (0, 1))
    have hLift := IsPartialTJet.of_succ hU (C₀ := (2 : ℝ) ^ (k + 1 + 1) * C₁ * C₂) (h₁.contDiff.mul h₂.contDiff)
      (fun p hp => by
        rw [abs_mul]
        have h1 := mul_le_mul (h₁.bound [] (by simp) (by simp) p hp) (h₂.bound [] (by simp) (by simp) p hp) (abs_nonneg _) hC₁
        simp only [iterPartial_nil] at h1
        have hGe : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1 + 1) := one_le_pow₀ one_le_two
        nlinarith only [h1, hGe, mul_nonneg hC₁ hC₂])
      (fun p hp q hq => by
        rw [show f₁ p * f₂ p - f₁ q * f₂ q = f₁ p * (f₂ p - f₂ q) + (f₁ p - f₁ q) * f₂ q by ring]
        have hT := abs_add_le (f₁ p * (f₂ p - f₂ q)) ((f₁ p - f₁ q) * f₂ q)
        rw [abs_mul, abs_mul] at hT
        have hA := mul_le_mul (h₁.bound [] (by simp) (by simp) p hp) (h₂.holder [] (by simp) (by simp) p hp q hq) (abs_nonneg _) hC₁
        have hB := mul_le_mul (h₁.holder [] (by simp) (by simp) p hp q hq) (h₂.bound [] (by simp) (by simp) q hq) (abs_nonneg _)
          (mul_nonneg hC₁ (Real.rpow_nonneg dist_nonneg _))
        simp only [iterPartial_nil] at hA hB
        have hGe2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1 + 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (k + 1 + 1) := pow_le_pow_right₀ one_le_two (by omega)
        have hNN : 0 ≤ C₁ * C₂ * dist p q ^ α := mul_nonneg (mul_nonneg hC₁ hC₂) (Real.rpow_nonneg dist_nonneg _)
        have hP : C₁ * (C₂ * dist p q ^ α) + (C₁ * dist p q ^ α) * C₂ = 2 * (C₁ * C₂ * dist p q ^ α) := by ring
        have hQ : (2 : ℝ) ^ (k + 1 + 1) * C₁ * C₂ * dist p q ^ α = (2 : ℝ) ^ (k + 1 + 1) * (C₁ * C₂ * dist p q ^ α) := by ring
        nlinarith only [hT, hA, hB, hGe2, hNN, hP, hQ])
      (hJetY.mono_const hPowEq.le)
      (fun m hm => by
        subst hm
        have hJetT := ((ih ((h₁.mono_order (Nat.le_succ k)).mono_n (Nat.le_succ m)) (h₂.partial_false hU)).add hU
          (ih (h₁.partial_false hU) ((h₂.mono_order (Nat.le_succ k)).mono_n (Nat.le_succ m)))).congr hU (hMulFD (1, 0))
        exact hJetT.mono_const hPowEq.le)
    exact hLift.mono_const (max_le le_rfl le_rfl)

lemma IsPartialTJet.pow {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K n : ℕ} {α C : ℝ} (hC : 0 ≤ C)
    {f : ℝ × ℝ → ℝ} (h : IsPartialTJet U K n α C f) (r : ℕ) :
    ∃ C' ≥ 0, IsPartialTJet U K n α C' (fun p => (f p) ^ r) := by
  induction r with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    simpa only [pow_zero, abs_one] using IsPartialTJet.const hU K n (α := α) (1 : ℝ)
  | succ j ih =>
    obtain ⟨C_j, hCjNN, hJetJ⟩ := ih
    refine ⟨(2 : ℝ) ^ (K + 1) * C_j * C, by positivity, ?_⟩
    exact (hJetJ.mul hU hCjNN hC h).congr hU fun p _ => pow_succ (f p) j

lemma IsPartialTJet.inv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {K n : ℕ} {α C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) {f : ℝ × ℝ → ℝ}
    (h : IsPartialTJet U K n α C f) (hLo : ∀ p ∈ U, c ≤ |f p|) :
    ∃ C' ≥ 0, IsPartialTJet U K n α C' (fun p => (f p)⁻¹) := by
  induction K generalizing n with
  | zero =>
    let C' : ℝ := max c⁻¹ (c⁻¹ ^ 2 * C)
    refine ⟨C', by positivity, h.contDiff.inv fun p hp => abs_pos.mp (hc.trans_le (hLo p hp)),
      fun β hL _ p hp => ?_, fun β hL _ p hp q hq => ?_⟩
    · cases β with
      | nil => rw [iterPartial_nil, abs_inv]; exact (inv_anti₀ hc (hLo p hp)).trans (le_max_left _ _)
      | cons _ _ => simp at hL
    · cases β with
      | nil =>
        rw [iterPartial_nil]
        have hfp : f p ≠ 0 := abs_pos.mp (hc.trans_le (hLo p hp))
        have hfq : f q ≠ 0 := abs_pos.mp (hc.trans_le (hLo q hq))
        change |(f p)⁻¹ - (f q)⁻¹| ≤ _
        rw [inv_sub_inv hfp hfq, abs_div, abs_mul, abs_sub_comm]
        have hDen : c ^ 2 ≤ |f p| * |f q| := by rw [sq]; exact mul_le_mul (hLo p hp) (hLo q hq) hc.le (abs_nonneg _)
        have h1 : |f p - f q| / (|f p| * |f q|) ≤ (C * dist p q ^ α) / c ^ 2 :=
          div_le_div₀ (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)) (h.holder [] le_rfl (by simp) p hp q hq) (sq_pos_of_pos hc) hDen
        refine h1.trans ?_
        rw [div_eq_mul_inv, ← inv_pow, mul_comm (C * _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
      | cons _ _ => simp at hL
  | succ k ih =>
    obtain ⟨C_k, hCkNN, hJetInvK⟩ := ih (n := n) (h.mono_order (Nat.le_succ k))
    have hInvFD (v : ℝ × ℝ) : Set.EqOn (fun p => fderiv ℝ (fun q => (f q)⁻¹) p v)
        (fun p => -(((f p)⁻¹ * (f p)⁻¹) * fderiv ℝ f p v)) U := fun p hp => by
      have hNe : f p ≠ 0 := abs_pos.mp (hc.trans_le (hLo p hp))
      have hd := ((h.contDiff.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
      have hInv := ((hasDerivAt_inv hNe).hasFDerivAt.comp p hd).fderiv
      dsimp only
      change fderiv ℝ (Inv.inv ∘ f) p v = _
      rw [hInv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp [hNe]
    have hJetSq := hJetInvK.mul hU hCkNN hCkNN hJetInvK
    have hJetY := ((hJetSq.mul hU (by positivity) hC (h.partial_true hU)).neg hU).congr hU (hInvFD (0, 1))
    let C₁ : ℝ := (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * C_k * C_k) * C
    let C₀ : ℝ := max c⁻¹ (c⁻¹ ^ 2 * C)
    have hLift := IsPartialTJet.of_succ hU (C₀ := C₀) (h.contDiff.inv fun p hp => abs_pos.mp (hc.trans_le (hLo p hp)))
      (fun p hp => by
        change |(f p)⁻¹| ≤ C₀
        rw [abs_inv]
        exact (inv_anti₀ hc (hLo p hp)).trans (le_max_left _ _))
      (fun p hp q hq => by
        have hfp : f p ≠ 0 := abs_pos.mp (hc.trans_le (hLo p hp))
        have hfq : f q ≠ 0 := abs_pos.mp (hc.trans_le (hLo q hq))
        change |(f p)⁻¹ - (f q)⁻¹| ≤ _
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
    exact ⟨max C₀ C₁, le_max_of_le_left (by positivity), hLift⟩

/-! ### Part 3: Closed-Box `ContDiffOn` Extension From Bounded Hölder Partials on an Open Box -/

lemma uniqueDiffOn_Icc_prod_Icc {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    UniqueDiffOn ℝ (Icc a₁ a₂ ×ˢ Icc b₁ b₂) :=
  (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc hb)

/-- Every bounded `C^{0, α}` function `g` on an open box `O := Ioo a₁ a₂ ×ˢ Ioo b₁ b₂` extends
uniquely to a bounded `C^{0, α}` (hence continuous) function `G` on the closed box `S := Icc a₁ a₂ ×ˢ Icc b₁ b₂`! -/
lemma exists_extend_closedBox_of_holder_openBox {a₁ a₂ b₁ b₂ α M H : ℝ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hα : 0 < α) (hM : 0 ≤ M) (hH : 0 ≤ H)
    {g : ℝ × ℝ → ℝ}
    (hgBd : ∀ p ∈ Ioo a₁ a₂ ×ˢ Ioo b₁ b₂, |g p| ≤ M)
    (hgHold : ∀ p ∈ Ioo a₁ a₂ ×ˢ Ioo b₁ b₂, ∀ q ∈ Ioo a₁ a₂ ×ˢ Ioo b₁ b₂, |g p - g q| ≤ H * dist p q ^ α) :
    ∃ G : ℝ × ℝ → ℝ,
      Set.EqOn G g (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂) ∧
      ContinuousOn G (Icc a₁ a₂ ×ˢ Icc b₁ b₂) ∧
      (∀ p ∈ Icc a₁ a₂ ×ˢ Icc b₁ b₂, |G p| ≤ M) ∧
      (∀ p ∈ Icc a₁ a₂ ×ˢ Icc b₁ b₂, ∀ q ∈ Icc a₁ a₂ ×ˢ Icc b₁ b₂, |G p - G q| ≤ H * dist p q ^ α) := by
  let O : Set (ℝ × ℝ) := Ioo a₁ a₂ ×ˢ Ioo b₁ b₂
  let S : Set (ℝ × ℝ) := Icc a₁ a₂ ×ˢ Icc b₁ b₂
  -- Explicit interior contraction `φ n p ∈ O` converging to `p` for every `p ∈ S`!
  let c : ℝ × ℝ := ((a₁ + a₂) / 2, (b₁ + b₂) / 2)
  have hcInO : c ∈ O := ⟨⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩,
    ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩⟩
  let φ (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
    ((1 - 1 / ((n + 2 : ℕ) : ℝ)) * p.1 + (1 / ((n + 2 : ℕ) : ℝ)) * c.1,
     (1 - 1 / ((n + 2 : ℕ) : ℝ)) * p.2 + (1 / ((n + 2 : ℕ) : ℝ)) * c.2)
  have hφInO (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ S) : φ n p ∈ O := by
    have hP : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
    have hLt1 : 1 / ((n + 2 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < n + 2)
    have h1m : 0 < 1 - 1 / ((n + 2 : ℕ) : ℝ) := sub_pos.mpr hLt1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [φ] <;> nlinarith only [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hcInO.1.1, hcInO.1.2, hcInO.2.1, hcInO.2.2, hP, h1m]
  have hφTend (p : ℝ × ℝ) : Tendsto (fun n => φ n p) atTop (𝓝 p) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n + 2 : ℕ) : ℝ)) * p.1 + (1 / ((n + 2 : ℕ) : ℝ)) * c.1) atTop (𝓝 p.1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const p.1).add (h0.mul_const c.1)
    have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n + 2 : ℕ) : ℝ)) * p.2 + (1 / ((n + 2 : ℕ) : ℝ)) * c.2) atTop (𝓝 p.2) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const p.2).add (h0.mul_const c.2)
    exact h1.prodMk_nhds h2
  -- For every `p ∈ S`, `n ↦ g (φ n p)` is Cauchy, hence converges to `G p := limUnder atTop (fun n => g (φ n p))`!
  have hConv (p : ℝ × ℝ) (hp : p ∈ S) : ∃ y : ℝ, Tendsto (fun n => g (φ n p)) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := (ε / (2 * (H + 1))) ^ (α⁻¹)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hφTend p)) (δ / 2) (half_pos (Real.rpow_pos_of_pos (by positivity) _))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hDist : dist (φ m p) (φ n p) < δ :=
      (dist_triangle_right (φ m p) (φ n p) p).trans_lt (by linarith only [hN m hm, hN n hn])
    have hPow : dist (φ m p) (φ n p) ^ α < ε / (2 * (H + 1)) := by
      have hLt := Real.rpow_lt_rpow dist_nonneg hDist hα
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at hLt
    have h1 := hgHold _ (hφInO m hp) _ (hφInO n hp)
    have h2 : H * dist (φ m p) (φ n p) ^ α ≤ (H + 1) * (ε / (2 * (H + 1))) :=
      (mul_le_mul_of_nonneg_right (by linarith : H ≤ H + 1) (Real.rpow_nonneg dist_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hPow.le (by positivity : 0 ≤ H + 1))
    have h3 : (H + 1) * (ε / (2 * (H + 1))) = ε / 2 := by field_simp [(by positivity : (H + 1) ≠ 0)]
    linarith only [h1, h2, h3, hε]
  let G : ℝ × ℝ → ℝ := fun p => if hp : p ∈ S then (hConv p hp).choose else 0
  have hGTend (p : ℝ × ℝ) (hp : p ∈ S) : Tendsto (fun n => g (φ n p)) atTop (𝓝 (G p)) := by
    dsimp only [G]; rw [dif_pos hp]; exact (hConv p hp).choose_spec
  have hGHold : ∀ p ∈ S, ∀ q ∈ S, |G p - G q| ≤ H * dist p q ^ α := fun p hp q hq => by
    have hL : Tendsto (fun n => |g (φ n p) - g (φ n q)|) atTop (𝓝 |G p - G q|) :=
      continuous_abs.continuousAt.tendsto.comp ((hGTend p hp).sub (hGTend q hq))
    have hR : Tendsto (fun n => H * dist (φ n p) (φ n q) ^ α) atTop (𝓝 (H * dist p q ^ α)) :=
      ((Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp ((hφTend p).dist (hφTend q))).const_mul H
    exact le_of_tendsto_of_tendsto' hL hR fun n => hgHold _ (hφInO n hp) _ (hφInO n hq)
  refine ⟨G, fun p hp => ?_, continuousOn_of_holder hα hH hGHold, fun p hp => ?_, hGHold⟩
  · have hpS : p ∈ S := prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self hp
    have hContO : ContinuousAt g p :=
      (continuousOn_of_holder hα hH hgHold).continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
    exact tendsto_nhds_unique (hGTend p hpS) (hContO.tendsto.comp (hφTend p))
  · exact le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp (hGTend p hp)) fun n => hgBd _ (hφInO n hp)

set_option maxHeartbeats 600000 in
/-- **Closed-Box `ContDiffOn` Extension Theorem (`contDiffOn_closedBox_of_holder_openBox`)**:
if `F` is continuous on `S := Icc a₁ a₂ ×ˢ Icc b₁ b₂`, `ContDiffOn ℝ K F O` on the open box
`O := Ioo a₁ a₂ ×ˢ Ioo b₁ b₂`, and every `iterPartial F β` (`β.length ≤ K`) is uniformly bounded
by `M` and `C^{0, α}` (constant `H`) on `O`, then `ContDiffOn ℝ K F S` and
`∀ k ≤ K, ∀ p ∈ S, ‖iteratedFDerivWithin ℝ k F S p‖ ≤ (2 : ℝ) ^ k * M`! -/
theorem contDiffOn_closedBox_of_holder_openBox {a₁ a₂ b₁ b₂ α M H : ℝ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hα : 0 < α) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (K : ℕ) {F : ℝ × ℝ → ℝ}
    (hFCont : ContinuousOn F (Icc a₁ a₂ ×ˢ Icc b₁ b₂))
    (hFCD : ContDiffOn ℝ K F (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂))
    (hFBd : ∀ β : List Bool, β.length ≤ K → ∀ p ∈ Ioo a₁ a₂ ×ˢ Ioo b₁ b₂, |iterPartial F β p| ≤ M)
    (hFHold : ∀ β : List Bool, β.length ≤ K → ∀ p ∈ Ioo a₁ a₂ ×ˢ Ioo b₁ b₂, ∀ q ∈ Ioo a₁ a₂ ×ˢ Ioo b₁ b₂,
      |iterPartial F β p - iterPartial F β q| ≤ H * dist p q ^ α) :
    ContDiffOn ℝ K F (Icc a₁ a₂ ×ˢ Icc b₁ b₂) ∧
    (∀ k ≤ K, ∀ p ∈ Icc a₁ a₂ ×ˢ Icc b₁ b₂, ‖iteratedFDerivWithin ℝ k F (Icc a₁ a₂ ×ˢ Icc b₁ b₂) p‖ ≤ (2 : ℝ) ^ k * M) := by
  let O : Set (ℝ × ℝ) := Ioo a₁ a₂ ×ˢ Ioo b₁ b₂
  let S : Set (ℝ × ℝ) := Icc a₁ a₂ ×ˢ Icc b₁ b₂
  have hOOpen : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hOSubS : O ⊆ S := prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hUniqS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc_prod_Icc ha hb
  -- Step 1: Prove `ContDiffOn ℝ K F S` by induction on `K`!
  have hCD_S : ∀ (m : ℕ) {f : ℝ × ℝ → ℝ},
      ContinuousOn f S → ContDiffOn ℝ m f O →
      (∀ β : List Bool, β.length ≤ m → ∀ p ∈ O, |iterPartial f β p| ≤ M) →
      (∀ β : List Bool, β.length ≤ m → ∀ p ∈ O, ∀ q ∈ O, |iterPartial f β p - iterPartial f β q| ≤ H * dist p q ^ α) →
      ContDiffOn ℝ m f S := by
    intro m
    induction m with
    | zero => intro f hfC _ _ _; exact contDiffOn_zero.mpr hfC
    | succ r ih =>
      intro f hfC hfCD hfBd hfHold
      -- Extend `∂_t f` and `∂_y f` from `O` to continuous functions `G_t, G_y` on `S`:
      obtain ⟨G_t, hGtEq, hGtCont, hGtBd, hGtHold⟩ :=
        exists_extend_closedBox_of_holder_openBox ha hb hα hM hH
          (fun p hp => hfBd [false] (by simp) p hp) (fun p hp q hq => hfHold [false] (by simp) p hp q hq)
      obtain ⟨G_y, hGyEq, hGyCont, hGyBd, hGyHold⟩ :=
        exists_extend_closedBox_of_holder_openBox ha hb hα hM hH
          (fun p hp => hfBd [true] (by simp) p hp) (fun p hp q hq => hfHold [true] (by simp) p hp q hq)
      -- By IH, `G_t` and `G_y` are `ContDiffOn ℝ r · S`!
      have hGtCD_O : ContDiffOn ℝ r G_t O :=
        ((hfCD.fderiv_of_isOpen hOOpen (m := (r : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const).congr hGtEq
      have hGyCD_O : ContDiffOn ℝ r G_y O :=
        ((hfCD.fderiv_of_isOpen hOOpen (m := (r : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const).congr hGyEq
      have hGtCD_S : ContDiffOn ℝ r G_t S := ih hGtCont hGtCD_O
        (fun β hβ p hp => by
          rw [iterPartial_congr_of_eqOn hOOpen hGtEq β hp]
          have h1 := congr_fun (iterPartial_fderiv f false β) p; simp only [partialVec_false] at h1
          change |iterPartial (fun q => fderiv ℝ f q (1, 0)) β p| ≤ M
          rw [h1]
          exact hfBd (β ++ [false]) (by simp; omega) p hp)
        (fun β hβ p hp q hq => by
          rw [iterPartial_congr_of_eqOn hOOpen hGtEq β hp, iterPartial_congr_of_eqOn hOOpen hGtEq β hq]
          have h1 := congr_fun (iterPartial_fderiv f false β) p
          have h2 := congr_fun (iterPartial_fderiv f false β) q
          simp only [partialVec_false] at h1 h2
          change |iterPartial (fun q => fderiv ℝ f q (1, 0)) β p - iterPartial (fun q => fderiv ℝ f q (1, 0)) β q| ≤ _
          rw [h1, h2]
          exact hfHold (β ++ [false]) (by simp; omega) p hp q hq)
      have hGyCD_S : ContDiffOn ℝ r G_y S := ih hGyCont hGyCD_O
        (fun β hβ p hp => by
          rw [iterPartial_congr_of_eqOn hOOpen hGyEq β hp]
          have h1 := congr_fun (iterPartial_fderiv f true β) p; simp only [partialVec_true] at h1
          change |iterPartial (fun q => fderiv ℝ f q (0, 1)) β p| ≤ M
          rw [h1]
          exact hfBd (β ++ [true]) (by simp; omega) p hp)
        (fun β hβ p hp q hq => by
          rw [iterPartial_congr_of_eqOn hOOpen hGyEq β hp, iterPartial_congr_of_eqOn hOOpen hGyEq β hq]
          have h1 := congr_fun (iterPartial_fderiv f true β) p
          have h2 := congr_fun (iterPartial_fderiv f true β) q
          simp only [partialVec_true] at h1 h2
          change |iterPartial (fun q => fderiv ℝ f q (0, 1)) β p - iterPartial (fun q => fderiv ℝ f q (0, 1)) β q| ≤ _
          rw [h1, h2]
          exact hfHold (β ++ [true]) (by simp; omega) p hp q hq)
      -- Prove `HasFDerivWithinAt f (G_t p • fst + G_y p • snd) S p` for every `p ∈ S` via 2D closed-box FTC!
      let L (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
        G_t p • ContinuousLinearMap.fst ℝ ℝ ℝ + G_y p • ContinuousLinearMap.snd ℝ ℝ ℝ
      have hFTC_S (p q : ℝ × ℝ) (hp : p ∈ S) (hq : q ∈ S) :
          f q - f p = ∫ s in (0 : ℝ)..1,
            (G_t (p + s • (q - p)) * (q.1 - p.1) + G_y (p + s • (q - p)) * (q.2 - p.2)) := by
        let c : ℝ × ℝ := ((a₁ + a₂) / 2, (b₁ + b₂) / 2)
        have hcO : c ∈ O := ⟨⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩,
          ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩⟩
        let φ (n : ℕ) (x : ℝ × ℝ) : ℝ × ℝ :=
          ((1 - 1 / ((n + 2 : ℕ) : ℝ)) * x.1 + (1 / ((n + 2 : ℕ) : ℝ)) * c.1,
           (1 - 1 / ((n + 2 : ℕ) : ℝ)) * x.2 + (1 / ((n + 2 : ℕ) : ℝ)) * c.2)
        have hφInO (n : ℕ) {x : ℝ × ℝ} (hx : x ∈ S) : φ n x ∈ O := by
          have hP : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
          have hLt1 : 1 / ((n + 2 : ℕ) : ℝ) < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < n + 2)
          have h1m : 0 < 1 - 1 / ((n + 2 : ℕ) : ℝ) := sub_pos.mpr hLt1
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [φ] <;> nlinarith only [hx.1.1, hx.1.2, hx.2.1, hx.2.2, hcO.1.1, hcO.1.2, hcO.2.1, hcO.2.2, hP, h1m]
        have hφTend (x : ℝ × ℝ) : Tendsto (fun n => φ n x) atTop (𝓝 x) := by
          have h0 : Tendsto (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
          have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n + 2 : ℕ) : ℝ)) * x.1 + (1 / ((n + 2 : ℕ) : ℝ)) * c.1) atTop (𝓝 x.1) := by
            simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const x.1).add (h0.mul_const c.1)
          have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n + 2 : ℕ) : ℝ)) * x.2 + (1 / ((n + 2 : ℕ) : ℝ)) * c.2) atTop (𝓝 x.2) := by
            simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const x.2).add (h0.mul_const c.2)
          exact h1.prodMk_nhds h2
        have hSegO (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : φ n p + s • (φ n q - φ n p) ∈ O := by
          have hpO := hφInO n hp; have hqO := hφInO n hq
          have h1 : (φ n p + s • (φ n q - φ n p)).1 = (1 - s) * (φ n p).1 + s * (φ n q).1 := by simp; ring
          have h2 : (φ n p + s • (φ n q - φ n p)).2 = (1 - s) * (φ n p).2 + s * (φ n q).2 := by simp; ring
          rw [Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo, h1, h2]
          rcases hs.1.eq_or_lt with rfl | hsPos
          · simpa [O] using hpO
          · rcases hs.2.eq_or_lt with rfl | hsLt1
            · simpa [O] using hqO
            · exact ⟨⟨by nlinarith only [hpO.1.1, hqO.1.1, hsPos, hsLt1], by nlinarith only [hpO.1.2, hqO.1.2, hsPos, hsLt1]⟩,
                ⟨by nlinarith only [hpO.2.1, hqO.2.1, hsPos, hsLt1], by nlinarith only [hpO.2.2, hqO.2.2, hsPos, hsLt1]⟩⟩
        have hSegS (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : p + s • (q - p) ∈ S := by
          have h1 : (p + s • (q - p)).1 = (1 - s) * p.1 + s * q.1 := by simp; ring
          have h2 : (p + s • (q - p)).2 = (1 - s) * p.2 + s * q.2 := by simp; ring
          rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc, h1, h2]
          exact ⟨⟨by nlinarith only [hp.1.1, hq.1.1, hs.1, hs.2], by nlinarith only [hp.1.2, hq.1.2, hs.1, hs.2]⟩,
            ⟨by nlinarith only [hp.2.1, hq.2.1, hs.1, hs.2], by nlinarith only [hp.2.2, hq.2.2, hs.1, hs.2]⟩⟩
        have hFTC_n (n : ℕ) :
            f (φ n q) - f (φ n p) = ∫ s in (0 : ℝ)..1,
              (G_t (φ n p + s • (φ n q - φ n p)) * ((φ n q).1 - (φ n p).1) +
               G_y (φ n p + s • (φ n q - φ n p)) * ((φ n q).2 - (φ n p).2)) := by
          symm
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
            (f := fun s => f (φ n p + s • (φ n q - φ n p))) (fun s hs => ?_) ?_ |>.trans (by simp)
          · rw [Set.uIcc_of_le zero_le_one] at hs
            have hMem := hSegO n s hs
            have h1 := ((hfCD.contDiffAt (hOOpen.mem_nhds hMem)).differentiableAt (by norm_cast <;> omega)).hasFDerivAt
            have h2 : HasDerivAt (fun τ : ℝ => φ n p + τ • (φ n q - φ n p)) (φ n q - φ n p) s := by
              simpa using ((hasDerivAt_id s).smul_const (φ n q - φ n p)).const_add (φ n p)
            have hC := h1.comp_hasDerivAt s h2
            convert hC using 1
            · rfl
            rw [hGtEq hMem, hGyEq hMem]
            have hDecomp : φ n q - φ n p = ((φ n q).1 - (φ n p).1) • ((1 : ℝ), (0 : ℝ)) +
                ((φ n q).2 - (φ n p).2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
            have hFD_eval : fderiv ℝ f (φ n p + s • (φ n q - φ n p)) (φ n q - φ n p) =
                ((φ n q).1 - (φ n p).1) * fderiv ℝ f (φ n p + s • (φ n q - φ n p)) (1, 0) +
                ((φ n q).2 - (φ n p).2) * fderiv ℝ f (φ n p + s • (φ n q - φ n p)) (0, 1) := by
              have h := congr_arg (fderiv ℝ f (φ n p + s • (φ n q - φ n p))) hDecomp
              rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
            rw [hFD_eval]
            simp only [iterPartial_cons, iterPartial_nil, partialVec_false, partialVec_true]; ring
          · have hCont : ContinuousOn
                (fun s : ℝ => G_t (φ n p + s • (φ n q - φ n p)) * ((φ n q).1 - (φ n p).1) +
                  G_y (φ n p + s • (φ n q - φ n p)) * ((φ n q).2 - (φ n p).2)) (Icc 0 1) :=
              ((hGtCont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
                (fun s hs => hOSubS (hSegO n s hs))).mul continuousOn_const).add
              ((hGyCont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
                (fun s hs => hOSubS (hSegO n s hs))).mul continuousOn_const)
            exact hCont.intervalIntegrable_of_Icc zero_le_one
        have hLimL : Tendsto (fun n => f (φ n q) - f (φ n p)) atTop (𝓝 (f q - f p)) := by
          have h1 : Tendsto (fun n => f (φ n q)) atTop (𝓝 (f q)) :=
            (hfC q hq).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hφTend q)
              (Eventually.of_forall fun n => hOSubS (hφInO n hq)))
          have h2 : Tendsto (fun n => f (φ n p)) atTop (𝓝 (f p)) :=
            (hfC p hp).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hφTend p)
              (Eventually.of_forall fun n => hOSubS (hφInO n hp)))
          exact h1.sub h2
        have hLimR : Tendsto (fun n => ∫ s in (0 : ℝ)..1,
              (G_t (φ n p + s • (φ n q - φ n p)) * ((φ n q).1 - (φ n p).1) +
               G_y (φ n p + s • (φ n q - φ n p)) * ((φ n q).2 - (φ n p).2))) atTop
            (𝓝 (∫ s in (0 : ℝ)..1, (G_t (p + s • (q - p)) * (q.1 - p.1) + G_y (p + s • (q - p)) * (q.2 - p.2)))) := by
          simp_rw [intervalIntegral.integral_of_le zero_le_one]
          have hDom : IntegrableOn (fun _ : ℝ => 2 * M * ((a₂ - a₁) + (b₂ - b₁))) (Ioc 0 1) :=
            integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
          refine tendsto_integral_of_dominated_convergence (fun _ => 2 * M * ((a₂ - a₁) + (b₂ - b₁)))
            (fun n => ((((hGtCont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
                (fun s hs => hOSubS (hSegO n s (Ioc_subset_Icc_self hs)))).mul continuousOn_const).add
              ((hGyCont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
                (fun s hs => hOSubS (hSegO n s (Ioc_subset_Icc_self hs)))).mul continuousOn_const)).aestronglyMeasurable
                  measurableSet_Ioc)) hDom (fun n => ?_) ?_
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hMem := hOSubS (hSegO n s (Ioc_subset_Icc_self hs))
            have hpO := hφInO n hp; have hqO := hφInO n hq
            have hdx : |(φ n q).1 - (φ n p).1| ≤ a₂ - a₁ :=
              abs_le.mpr ⟨by linarith [hpO.1.1, hpO.1.2, hqO.1.1, hqO.1.2], by linarith [hpO.1.1, hpO.1.2, hqO.1.1, hqO.1.2]⟩
            have hdy : |(φ n q).2 - (φ n p).2| ≤ b₂ - b₁ :=
              abs_le.mpr ⟨by linarith [hpO.2.1, hpO.2.2, hqO.2.1, hqO.2.2], by linarith [hpO.2.1, hpO.2.2, hqO.2.1, hqO.2.2]⟩
            rw [Real.norm_eq_abs]
            have hT := abs_add_le (G_t (φ n p + s • (φ n q - φ n p)) * ((φ n q).1 - (φ n p).1))
              (G_y (φ n p + s • (φ n q - φ n p)) * ((φ n q).2 - (φ n p).2))
            rw [abs_mul, abs_mul] at hT
            have hA := mul_le_mul (hGtBd _ hMem) hdx (abs_nonneg _) hM
            have hB := mul_le_mul (hGyBd _ hMem) hdy (abs_nonneg _) hM
            nlinarith only [hT, hA, hB, hM, sub_pos.mpr ha, sub_pos.mpr hb]
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hPtTend : Tendsto (fun n => φ n p + s • (φ n q - φ n p)) atTop (𝓝 (p + s • (q - p))) :=
              (hφTend p).add (((hφTend q).sub (hφTend p)).const_smul s)
            have hPtIn : Tendsto (fun n => φ n p + s • (φ n q - φ n p)) atTop (𝓝[S] (p + s • (q - p))) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hPtTend
                (Eventually.of_forall fun n => hOSubS (hSegO n s (Ioc_subset_Icc_self hs)))
            have h1 := ((hGtCont _ (hSegS s (Ioc_subset_Icc_self hs))).tendsto.comp hPtIn).mul
              ((continuous_fst.continuousAt.tendsto.comp (hφTend q)).sub (continuous_fst.continuousAt.tendsto.comp (hφTend p)))
            have h2 := ((hGyCont _ (hSegS s (Ioc_subset_Icc_self hs))).tendsto.comp hPtIn).mul
              ((continuous_snd.continuousAt.tendsto.comp (hφTend q)).sub (continuous_snd.continuousAt.tendsto.comp (hφTend p)))
            exact h1.add h2
        simp_rw [hFTC_n] at hLimL
        exact tendsto_nhds_unique hLimL hLimR
      have hFD_S (p : ℝ × ℝ) (hp : p ∈ S) : HasFDerivWithinAt f (L p) S p := by
        rw [hasFDerivWithinAt_iff_isLittleOTVS, Asymptotics.isLittleOTVS_iff_isLittleO, Asymptotics.isLittleO_iff]
        intro c hc
        let δ : ℝ := (c / (4 * (H + 1))) ^ (α⁻¹)
        filter_upwards [inter_mem_nhdsWithin S (Metric.ball_mem_nhds p (Real.rpow_pos_of_pos (by positivity) _ : 0 < δ))] with q ⟨hqS, hqBall⟩
        rw [Real.norm_eq_abs, hFTC_S p q hp hqS]
        have hLp : L p (q - p) = ∫ _s in (0 : ℝ)..1, (G_t p * (q.1 - p.1) + G_y p * (q.2 - p.2)) := by
          simp [L]
        rw [hLp]
        have hSegS (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : p + s • (q - p) ∈ S := by
          have h1 : (p + s • (q - p)).1 = (1 - s) * p.1 + s * q.1 := by simp; ring
          have h2 : (p + s • (q - p)).2 = (1 - s) * p.2 + s * q.2 := by simp; ring
          rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc, h1, h2]
          exact ⟨⟨by nlinarith only [hp.1.1, hqS.1.1, hs.1, hs.2], by nlinarith only [hp.1.2, hqS.1.2, hs.1, hs.2]⟩,
            ⟨by nlinarith only [hp.2.1, hqS.2.1, hs.1, hs.2], by nlinarith only [hp.2.2, hqS.2.2, hs.1, hs.2]⟩⟩
        have hI1 : IntervalIntegrable (fun s => G_t (p + s • (q - p)) * (q.1 - p.1) + G_y (p + s • (q - p)) * (q.2 - p.2)) volume 0 1 :=
          (((hGtCont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hSegS).mul continuousOn_const).add
            ((hGyCont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hSegS).mul continuousOn_const)).intervalIntegrable_of_Icc zero_le_one
        rw [← intervalIntegral.integral_sub hI1 (intervalIntegrable_const (c := G_t p * (q.1 - p.1) + G_y p * (q.2 - p.2)))]
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        have hDistLt : dist q p < δ := Metric.mem_ball.mp hqBall
        have hPow : dist q p ^ α < c / (4 * (H + 1)) := by
          have hLt := Real.rpow_lt_rpow dist_nonneg hDistLt hα
          rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at hLt
        have hMono := intervalIntegral.integral_mono_on zero_le_one
          (hI1.sub (intervalIntegrable_const (c := G_t p * (q.1 - p.1) + G_y p * (q.2 - p.2)))).abs
          (intervalIntegrable_const (μ := volume) (c := c * ‖q - p‖)) fun s hs => by
            rw [show (G_t (p + s • (q - p)) * (q.1 - p.1) + G_y (p + s • (q - p)) * (q.2 - p.2)) -
                (G_t p * (q.1 - p.1) + G_y p * (q.2 - p.2)) =
                (G_t (p + s • (q - p)) - G_t p) * (q.1 - p.1) + (G_y (p + s • (q - p)) - G_y p) * (q.2 - p.2) by ring]
            have hT := abs_add_le ((G_t (p + s • (q - p)) - G_t p) * (q.1 - p.1))
              ((G_y (p + s • (q - p)) - G_y p) * (q.2 - p.2))
            rw [abs_mul, abs_mul] at hT
            have hdSeg : dist (p + s • (q - p)) p ≤ dist q p := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, ← dist_eq_norm]
              exact (mul_le_mul_of_nonneg_right hs.2 dist_nonneg).trans_eq (one_mul _)
            have hdt : |G_t (p + s • (q - p)) - G_t p| ≤ H * dist q p ^ α :=
              (hGtHold _ (hSegS s hs) p hp).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdSeg hα.le) hH)
            have hdy : |G_y (p + s • (q - p)) - G_y p| ≤ H * dist q p ^ α :=
              (hGyHold _ (hSegS s hs) p hp).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdSeg hα.le) hH)
            have hdx : |q.1 - p.1| ≤ ‖q - p‖ := by
              rw [Prod.norm_def]; exact le_max_left _ _
            have hdy' : |q.2 - p.2| ≤ ‖q - p‖ := by
              rw [Prod.norm_def]; exact le_max_right _ _
            have hA := mul_le_mul hdt hdx (abs_nonneg _) (mul_nonneg hH (Real.rpow_nonneg dist_nonneg _))
            have hB := mul_le_mul hdy hdy' (abs_nonneg _) (mul_nonneg hH (Real.rpow_nonneg dist_nonneg _))
            have h2H : 2 * (H * dist q p ^ α) ≤ c := by
              have h1 : H * dist q p ^ α ≤ (H + 1) * (c / (4 * (H + 1))) :=
                (mul_le_mul_of_nonneg_right (by linarith : H ≤ H + 1) (Real.rpow_nonneg dist_nonneg _)).trans
                  (mul_le_mul_of_nonneg_left hPow.le (by positivity : 0 ≤ H + 1))
              have h2 : (H + 1) * (c / (4 * (H + 1))) = c / 4 := by field_simp [(by positivity : (H + 1) ≠ 0)]
              linarith only [h1, h2, hc]
            have hTot : 2 * (H * dist q p ^ α) * ‖q - p‖ ≤ c * ‖q - p‖ :=
              mul_le_mul_of_nonneg_right h2H (norm_nonneg _)
            linarith only [hT, hA, hB, hTot]
        simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hMono
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hUniqS]
      refine ⟨fun p hp => (hFD_S p hp).differentiableWithinAt, ?_, ?_⟩
      · exact by simp
      · have hEqFD : Set.EqOn (fderivWithin ℝ f S) L S := fun p hp => (hFD_S p hp).fderivWithin (hUniqS p hp)
        refine ((hGtCD_S.smul contDiffOn_const).add (hGyCD_S.smul contDiffOn_const)).congr hEqFD
  have hFCD_S : ContDiffOn ℝ K F S := hCD_S K hFCont hFCD hFBd hFHold
  refine ⟨hFCD_S, fun k hk p hp => ?_⟩
  -- Step 2: Extend `‖iteratedFDerivWithin ℝ k F S p‖ ≤ 2^k * M` from dense `O` to `S` by continuity!
  let c : ℝ × ℝ := ((a₁ + a₂) / 2, (b₁ + b₂) / 2)
  have hcO : c ∈ O := ⟨⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩,
    ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩⟩
  let φ (n : ℕ) (x : ℝ × ℝ) : ℝ × ℝ :=
    ((1 - 1 / ((n + 2 : ℕ) : ℝ)) * x.1 + (1 / ((n + 2 : ℕ) : ℝ)) * c.1,
     (1 - 1 / ((n + 2 : ℕ) : ℝ)) * x.2 + (1 / ((n + 2 : ℕ) : ℝ)) * c.2)
  have hφInO (n : ℕ) : φ n p ∈ O := by
    have hP : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
    have hLt1 : 1 / ((n + 2 : ℕ) : ℝ) < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < n + 2)
    have h1m : 0 < 1 - 1 / ((n + 2 : ℕ) : ℝ) := sub_pos.mpr hLt1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [φ] <;> nlinarith only [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hcO.1.1, hcO.1.2, hcO.2.1, hcO.2.2, hP, h1m]
  have hφTend : Tendsto (fun n => φ n p) atTop (𝓝[S] p) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n + 2 : ℕ) : ℝ)) * p.1 + (1 / ((n + 2 : ℕ) : ℝ)) * c.1) atTop (𝓝 p.1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const p.1).add (h0.mul_const c.1)
    have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n + 2 : ℕ) : ℝ)) * p.2 + (1 / ((n + 2 : ℕ) : ℝ)) * c.2) atTop (𝓝 p.2) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const p.2).add (h0.mul_const c.2)
    have hT : Tendsto (fun n => φ n p) atTop (𝓝 p) := h1.prodMk_nhds h2
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hT (Eventually.of_forall fun n => hOSubS (hφInO n))
  have hContNorm : ContinuousOn (fun q => ‖iteratedFDerivWithin ℝ k F S q‖) S :=
    (hFCD_S.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hUniqS).norm
  have hLim : Tendsto (fun n => ‖iteratedFDerivWithin ℝ k F S (φ n p)‖) atTop (𝓝 ‖iteratedFDerivWithin ℝ k F S p‖) :=
    (hContNorm p hp).tendsto.comp hφTend
  refine le_of_tendsto' hLim fun n => ?_
  have hEq : iteratedFDerivWithin ℝ k F S (φ n p) = iteratedFDeriv ℝ k F (φ n p) :=
    iteratedFDerivWithin_eq_iteratedFDeriv hUniqS (hFCD_S.contDiffAt (Filter.mem_of_superset (hOOpen.mem_nhds (hφInO n)) hOSubS) |>.of_le (by exact_mod_cast hk)) (hOSubS (hφInO n))
  rw [hEq]
  exact norm_iteratedFDeriv_le_of_iterPartial hOOpen hM (hFCD.of_le (by exact_mod_cast hk))
    (fun β hβ q hq => hFBd β (by omega) q hq) (hφInO n)

end

end AggarwalHuang
