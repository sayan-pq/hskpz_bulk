import SixVertexJams.Bridge

open scoped BigOperators

namespace SixVertexJams.Gibbs

noncomputable section

/-- Normalize a finite weight on the given set of states. For a probability
law the weights are nonnegative and their sum over `states` is positive. -/
def probabilityOn {Ω : Type*} (states : Finset Ω) (w : Ω → ℝ)
    (event : Ω → Prop) [DecidablePred event] : ℝ :=
  (∑ x ∈ states.filter event, w x) / ∑ x ∈ states, w x

/-- A positive total weight lets restriction to a set of states be written
as the usual ratio for conditioning, on any fiber with positive weight. -/
theorem probabilityOn_filter_eq {Ω : Type*} (states : Finset Ω) (w : Ω → ℝ)
    (condition event : Ω → Prop) [DecidablePred condition] [DecidablePred event]
    (hPartition : 0 < ∑ x ∈ states, w x) :
    probabilityOn (states.filter condition) w event =
      probabilityOn states w (fun x => condition x ∧ event x) /
        probabilityOn states w condition := by
  simp only [probabilityOn, Finset.filter_filter, div_div_div_cancel_right₀ (ne_of_gt hPartition)]

/-- The exterior fiber of a finite model under a fixed observation. -/
def fiber {Ω Exterior : Type*} [Fintype Ω] [DecidableEq Exterior]
    (projection : Ω → Exterior) (ext : Exterior) : Finset Ω :=
  Finset.univ.filter (fun x => projection x = ext)

@[simp] theorem mem_fiber {Ω Exterior : Type*} [Fintype Ω] [DecidableEq Exterior]
    (projection : Ω → Exterior) (ext : Exterior) (x : Ω) :
    x ∈ fiber projection ext ↔ projection x = ext := by
  simp [fiber]

/-- Sum the factors of a finite bijection in which an exterior term is constant. -/
theorem sum_eq_of_factorization {Ω Inside : Type*} {outer : Finset Ω} {inner : Finset Inside}
    (replace : ↥outer ≃ ↥inner) (globalWeight : Ω → ℝ) (insideWeight : Inside → ℝ)
    (scale : ℝ) (hWeight : ∀ x : ↥outer, globalWeight x = scale * insideWeight (replace x)) :
    (∑ x ∈ outer, globalWeight x) = scale * ∑ y ∈ inner, insideWeight y := by
  calc
    _ = ∑ x : ↥outer, globalWeight x := (Finset.sum_attach outer globalWeight).symm
    _ = ∑ y : ↥inner, scale * insideWeight y := Fintype.sum_equiv replace _ _ hWeight
    _ = _ := by rw [Finset.mul_sum, ← Finset.sum_attach inner (fun y => scale * insideWeight y)]; rfl

/-- A compatible-fiber bijection and a positive exterior factor identify the
conditional law of the resampled states. -/
theorem probabilityOn_eq_of_factorization {Ω Inside : Type*}
    {outer : Finset Ω} {inner : Finset Inside} (replace : ↥outer ≃ ↥inner)
    (globalWeight : Ω → ℝ) (insideWeight : Inside → ℝ) {scale : ℝ} (hScale : 0 < scale)
    (hWeight : ∀ x : ↥outer, globalWeight x = scale * insideWeight (replace x))
    (event : Ω → Prop) (insideEvent : Inside → Prop)
    [DecidablePred event] [DecidablePred insideEvent]
    (hEvent : ∀ x : ↥outer, event x ↔ insideEvent (replace x)) :
    probabilityOn outer globalWeight event = probabilityOn inner insideWeight insideEvent := by
  have hNumerator := sum_eq_of_factorization replace
    (fun x => if event x then globalWeight x else 0)
    (fun y => if insideEvent y then insideWeight y else 0) scale (by
      intro x
      by_cases hx : event x
      · simpa only [if_pos hx, if_pos ((hEvent x).mp hx)] using hWeight x
      · simp only [if_neg hx, if_neg (mt (hEvent x).mpr hx), mul_zero])
  simp only [probabilityOn, Finset.sum_filter, hNumerator,
    sum_eq_of_factorization replace globalWeight insideWeight scale hWeight,
    mul_div_mul_left _ _ (ne_of_gt hScale)]

/-- Adding zero-weight states to the compatible fiber does not affect its law. -/
theorem probabilityOn_eq_of_support {Ω : Type*} {small large : Finset Ω}
    (hSubset : small ⊆ large) (w : Ω → ℝ) (hZero : ∀ x ∈ large, x ∉ small → w x = 0)
    (event : Ω → Prop) [DecidablePred event] :
    probabilityOn small w event = probabilityOn large w event := by
  unfold probabilityOn
  have hFiltered : small.filter event ⊆ large.filter event := by
    intro x hx
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hSubset hx, he⟩
  rw [Finset.sum_subset hSubset hZero, Finset.sum_subset hFiltered]
  intro x hLarge hSmall
  obtain ⟨hx, he⟩ := Finset.mem_filter.mp hLarge
  exact hZero x hx (fun hs => hSmall (Finset.mem_filter.mpr ⟨hs, he⟩))

/-- The row-bridge arrays compatible with prescribed exterior data. -/
def compatibleArrays {m n B : ℕ} (origin : ℤ) (D : RowBridge.Data m n B) :
    Finset (RowBridge.Array m n B) := by
  classical
  exact Finset.univ.filter (RowBridge.Allowed origin D)

@[simp] theorem mem_compatibleArrays {m n B : ℕ} (origin : ℤ) (D : RowBridge.Data m n B)
    (x : RowBridge.Array m n B) : x ∈ compatibleArrays origin D ↔ RowBridge.Allowed origin D x := by
  classical
  simp [compatibleArrays]

/-- A compatible array fiber can be normalized over all arrays since the
row-bridge weight vanishes on incompatible states. -/
theorem probabilityOn_compatibleArrays {m n B : ℕ} (W : Weights) (origin : ℤ)
    (D : RowBridge.Data m n B) (event : RowBridge.Array m n B → Prop) [DecidablePred event] :
    probabilityOn (compatibleArrays origin D) (RowBridge.weight W origin D) event =
      RowBridge.eventProbability W origin D event := by
  apply probabilityOn_eq_of_support (Finset.subset_univ _)
  intro x _ hx
  refine le_antisymm (le_of_not_gt ?_) (RowBridge.weight_nonneg W origin D x)
  exact fun h => hx ((mem_compatibleArrays origin D x).mpr ((RowBridge.weight_pos_iff W origin D x).mp h))

/-- The finite conditional row-bridge principle. The exterior-to-interior
bijection and the factorization of the original model remain hypotheses. -/
theorem conditional_eq_rowBridge {Ω Exterior : Type*} [Fintype Ω] [DecidableEq Exterior]
    {m n B : ℕ} (projection : Ω → Exterior) (ext : Exterior)
    (globalWeight : Ω → ℝ) (W : Weights) (origin : ℤ) (D : RowBridge.Data m n B)
    (replace : ↥(fiber projection ext) ≃ ↥(compatibleArrays origin D))
    {scale : ℝ} (hScale : 0 < scale)
    (hWeight : ∀ x : ↥(fiber projection ext), globalWeight x = scale * RowBridge.weight W origin D (replace x))
    (event : Ω → Prop) (insideEvent : RowBridge.Array m n B → Prop)
    [DecidablePred event] [DecidablePred insideEvent]
    (hEvent : ∀ x : ↥(fiber projection ext), event x ↔ insideEvent (replace x)) :
    probabilityOn (fiber projection ext) globalWeight event =
      RowBridge.eventProbability W origin D insideEvent :=
  (probabilityOn_eq_of_factorization replace globalWeight (RowBridge.weight W origin D)
    hScale hWeight event insideEvent hEvent).trans (probabilityOn_compatibleArrays W origin D insideEvent)

/-- The choice of an interval is determined by that interval's exterior on
the event that it is chosen. The type of the exterior may depend on the interval. -/
def IsStoppingDomain {Ω Domain : Type*} {Exterior : Domain → Type*}
    (projection : (d : Domain) → Ω → Exterior d) (choose : Ω → Domain) : Prop :=
  ∀ d ⦃x y⦄, projection d x = projection d y → (choose x = d ↔ choose y = d)

/-- The set of states with both a given exterior and a chosen interval. -/
def stoppedFiber {Ω Domain : Type*} [Fintype Ω] [DecidableEq Domain]
    {Exterior : Domain → Type*} [∀ d, DecidableEq (Exterior d)]
    (projection : (d : Domain) → Ω → Exterior d) (choose : Ω → Domain)
    (d : Domain) (ext : Exterior d) : Finset Ω :=
  (fiber (projection d) ext).filter (fun x => choose x = d)

/-- On a realized stopping-domain fiber, conditioning on the interval adds
no restriction beyond the exterior. -/
theorem stoppedFiber_eq_fiber {Ω Domain : Type*} [Fintype Ω] [DecidableEq Domain]
    {Exterior : Domain → Type*} [∀ d, DecidableEq (Exterior d)]
    {projection : (d : Domain) → Ω → Exterior d} {choose : Ω → Domain}
    (hStopping : IsStoppingDomain projection choose) {d : Domain} {ext : Exterior d}
    {x : Ω} (hExt : projection d x = ext) (hChoose : choose x = d) :
    stoppedFiber projection choose d ext = fiber (projection d) ext := by
  ext y
  simp only [stoppedFiber, Finset.mem_filter, mem_fiber]
  exact ⟨And.left, fun hy => ⟨hy, (hStopping d (hy.trans hExt.symm)).mpr hChoose⟩⟩

/-- The first hit of a test in a finite ordered window. -/
def firstHit {Row : Type*} [LinearOrder Row] (window : Finset Row)
    (test : Row → Prop) [DecidablePred test] : Option Row :=
  if hs : (window.filter test).Nonempty then some ((window.filter test).min' hs) else none

theorem firstHit_eq_some_iff {Row : Type*} [LinearOrder Row] (window : Finset Row)
    (test : Row → Prop) [DecidablePred test] (s : Row) : firstHit window test = some s ↔
      s ∈ window ∧ test s ∧ ∀ t ∈ window, t < s → ¬test t := by
  by_cases hNonempty : (window.filter test).Nonempty
  · have hMin := Finset.min'_mem (window.filter test) hNonempty
    simp only [firstHit, dif_pos hNonempty, Option.some.injEq]
    constructor
    · rintro rfl
      obtain ⟨hWindow, hTest⟩ := Finset.mem_filter.mp hMin
      refine ⟨hWindow, hTest, fun t ht hlt hp => ?_⟩
      exact (not_lt_of_ge (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨ht, hp⟩))) hlt
    · rintro ⟨hWindow, hTest, hBefore⟩
      apply le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hWindow, hTest⟩))
      obtain ⟨hMinWindow, hMinTest⟩ := Finset.mem_filter.mp hMin
      exact le_of_not_gt fun hlt => hBefore _ hMinWindow hlt hMinTest
  · simp only [firstHit, dif_neg hNonempty, reduceCtorEq, false_iff]
    rintro ⟨hWindow, hTest, _⟩
    exact hNonempty ⟨s, Finset.mem_filter.mpr ⟨hWindow, hTest⟩⟩

/-- Once a hit is realized, changes after that row cannot change the scan. -/
theorem firstHit_eq_of_agrees {Row : Type*} [LinearOrder Row] (window : Finset Row)
    {test test' : Row → Prop} [DecidablePred test] [DecidablePred test'] {s : Row}
    (hHit : firstHit window test = some s) (hAgree : ∀ t, t ≤ s → (test t ↔ test' t)) :
    firstHit window test' = some s := by
  obtain ⟨hWindow, hTest, hBefore⟩ := (firstHit_eq_some_iff window test s).mp hHit
  exact (firstHit_eq_some_iff window test' s).mpr ⟨hWindow, (hAgree s le_rfl).mp hTest,
    fun t ht hlt hp => hBefore t ht hlt ((hAgree t hlt.le).mpr hp)⟩

/-- Scan the left window in increasing row order and the right window in
decreasing order. The interval exists when both windows have a hit. -/
def inwardScan (left right : Finset ℕ) (test : ℕ → Prop) [decTest : DecidablePred test] : Option (ℕ × ℕ) :=
  match firstHit left test, @firstHit ℕᵒᵈ _ right test decTest with
  | some s, some t => some (s, t)
  | _, _ => none

/-- A realized inward scan is determined by the test at the boundaries and
outside the open interval that it selects. -/
theorem inwardScan_eq_of_agrees (left right : Finset ℕ) {test test' : ℕ → Prop}
    [decTest : DecidablePred test] [decTest' : DecidablePred test'] {s t : ℕ}
    (hScan : inwardScan left right test = some (s, t))
    (hAgree : ∀ r, r ≤ s ∨ t ≤ r → (test r ↔ test' r)) :
    inwardScan left right test' = some (s, t) := by
  cases hLeft : firstHit left test <;> cases hRight : @firstHit ℕᵒᵈ _ right test decTest <;>
    simp [inwardScan, hLeft, hRight] at hScan
  obtain ⟨rfl, rfl⟩ := hScan
  have hLeft' := firstHit_eq_of_agrees left hLeft (fun r hr => hAgree r (Or.inl hr))
  have hRight' := @firstHit_eq_of_agrees ℕᵒᵈ _ right test test' decTest decTest' _ hRight (fun r hr => hAgree r (Or.inr hr))
  simp [inwardScan, hLeft', hRight']

/-- The finite stopping-domain resampling rule under the same factorization
hypotheses as on a fixed interval. -/
theorem stoppedConditional_eq_rowBridge {Ω Domain : Type*} [Fintype Ω] [DecidableEq Domain]
    {Exterior : Domain → Type*} [∀ d, DecidableEq (Exterior d)]
    {projection : (d : Domain) → Ω → Exterior d} {choose : Ω → Domain}
    (hStopping : IsStoppingDomain projection choose) {d : Domain} {ext : Exterior d}
    {x : Ω} (hExt : projection d x = ext) (hChoose : choose x = d)
    {m n B : ℕ} (globalWeight : Ω → ℝ) (W : Weights) (origin : ℤ) (D : RowBridge.Data m n B)
    (replace : ↥(fiber (projection d) ext) ≃ ↥(compatibleArrays origin D))
    {scale : ℝ} (hScale : 0 < scale)
    (hWeight : ∀ x : ↥(fiber (projection d) ext), globalWeight x = scale * RowBridge.weight W origin D (replace x))
    (event : Ω → Prop) (insideEvent : RowBridge.Array m n B → Prop)
    [DecidablePred event] [DecidablePred insideEvent]
    (hEvent : ∀ x : ↥(fiber (projection d) ext), event x ↔ insideEvent (replace x)) :
    probabilityOn (stoppedFiber projection choose d ext) globalWeight event =
      RowBridge.eventProbability W origin D insideEvent := by
  rw [stoppedFiber_eq_fiber hStopping hExt hChoose]
  exact conditional_eq_rowBridge (projection d) ext globalWeight W origin D replace hScale hWeight event insideEvent hEvent

end

end SixVertexJams.Gibbs
