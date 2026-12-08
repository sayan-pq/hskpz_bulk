import SixVertexJams.ProbeGeometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Contact marks and the finite rejection transform

The contact marks in Definition 2.4 are integrated out exactly. The
conditioned walk is fixed throughout; the finite tail transform is also
valid for any finite law on walks.
-/

namespace SixVertexJams.Probe

open scoped BigOperators

private def bernoulliMark (η : ℝ) (b : Bool) : ℝ := if b then η else 1 - η

/-- Product mass of the independent vertex marks. -/
noncomputable def markMass {ι : Type*} [Fintype ι] (η : ℝ) (mark : ι → Bool) : ℝ :=
  ∏ i, bernoulliMark η (mark i)

theorem markMass_nonneg {ι : Type*} [Fintype ι] {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (mark : ι → Bool) : 0 ≤ markMass η mark := by
  apply Finset.prod_nonneg
  intro i _
  cases mark i <;> simp [bernoulliMark, h₀, sub_nonneg.mpr h₁]

theorem sum_markMass {ι : Type*} [Fintype ι] [DecidableEq ι] (η : ℝ) :
    ∑ mark : ι → Bool, markMass η mark = 1 := by
  classical
  unfold markMass
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => by simp [bernoulliMark]

/-- A specified finite set is entirely open with probability `η ^ card`. -/
theorem sum_markMass_all_open {ι : Type*} [Fintype ι] [DecidableEq ι] (η : ℝ) (sites : Finset ι) :
    (∑ mark : ι → Bool, if ∀ i ∈ sites, mark i = true then markMass η mark else 0) =
      η ^ sites.card := by
  classical
  let w (i : ι) (b : Bool) := if i ∈ sites ∧ b = false then 0 else bernoulliMark η b
  have hProduct (mark : ι → Bool) :
      (if ∀ i ∈ sites, mark i = true then markMass η mark else 0) = ∏ i, w i (mark i) := by
    split_ifs with hOpen
    · unfold markMass
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ sites
      · simp [w, hOpen i hi, hi]
      · simp [w, hi]
    · push_neg at hOpen
      obtain ⟨i, hi, hFalse⟩ := hOpen
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [w, hi, hFalse]
  simp_rw [hProduct]
  rw [← Fintype.prod_sum]
  have hSum (i : ι) : ∑ b : Bool, w i b = if i ∈ sites then η else 1 := by
    by_cases hi : i ∈ sites <;> simp [w, hi, bernoulliMark]
  simp_rw [hSum]
  rw [← Finset.prod_filter]
  simp

/-- The set of contact vertices of a probe in a fixed walk realization. -/
def contactSites {N : ℕ} (σ : Configuration N) (walk : Walk N) (l : ℕ) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter fun i => Contact σ walk l i.1 i.2

/-- Inserting an admissible probe multiplies the normalized weight by
its isolated weight and the contact factor for each shared vertex. -/
theorem merged_grid_weight {N : ℕ} (σ : Configuration N) (walk : Walk N) (l : ℕ)
    (h : Admissible σ walk l) (W : Weights) :
    (∏ i : Fin N × Fin N,
      (merge (σ.val.occupation i.1 i.2) (walk.occupation l i.1 i.2)).weight W / W.a) =
    (∏ i : Fin N × Fin N, (σ.val.occupation i.1 i.2).weight W / W.a) *
    (∏ i : Fin N × Fin N, (walk.occupation l i.1 i.2).weight W / W.a) *
    W.contactFactor ^ (contactSites σ walk l).card := by
  have hVertex (i : Fin N × Fin N) :=
    merged_weight W σ walk l i.1 i.2 (h.compatible i.1 i.2)
  simp_rw [hVertex]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter]
  simp [contactSites]

/-- The conditional acceptance probability in Definition 2.4. -/
noncomputable def acceptanceMass {N : ℕ} (σ : Configuration N) (walk : Walk N)
    (l : ℕ) (η : ℝ) : ℝ := by
  classical
  exact ∑ mark : (Fin N × Fin N) → Bool,
    if Accepted σ walk l (fun r c => mark (r, c)) then markMass η mark else 0

theorem acceptanceMass_eq_of_admissible {N : ℕ} (σ : Configuration N) (walk : Walk N)
    (l : ℕ) (η : ℝ) (h : Admissible σ walk l) :
    acceptanceMass σ walk l η = η ^ (contactSites σ walk l).card := by
  classical
  rw [← sum_markMass_all_open η (contactSites σ walk l)]
  refine Finset.sum_congr rfl fun mark _ => ?_
  have he : Accepted σ walk l (fun r c => mark (r, c)) ↔
      ∀ i ∈ contactSites σ walk l, mark i = true :=
    ⟨fun hA i hi => hA.2 i.1 i.2 (Finset.mem_filter.mp hi).2,
      fun hOpen => ⟨h, fun r c hContact =>
        hOpen (r, c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hContact⟩)⟩⟩
  simp only [he]

theorem acceptanceMass_eq_zero_of_not_admissible {N : ℕ} (σ : Configuration N) (walk : Walk N)
    (l : ℕ) (η : ℝ) (h : ¬ Admissible σ walk l) : acceptanceMass σ walk l η = 0 := by
  classical
  simp [acceptanceMass, Accepted, h]

theorem firstRejection_le_width {n : ℕ} (σ : Configuration (n + 1))
    (walk : Walk (n + 1)) (mark : Fin (n + 1) → Fin (n + 1) → Bool) :
    firstRejection σ walk mark ≤ n + 1 := by
  have hb := (firstContact_bounds σ walk).2
  have hd := (firstRejection_bounds σ walk mark).2
  omega

/-- Equation (2.12) after averaging over the contact marks, for each
fixed realization of the walk. -/
theorem rejection_transform_marks {n : ℕ} (σ : Configuration (n + 1))
    (walk : Walk (n + 1)) (η q : ℝ) :
    (∑ mark : (Fin (n + 1) × Fin (n + 1)) → Bool,
      markMass η mark * q ^ firstRejection σ walk (fun r c => mark (r, c))) =
    1 - (1 - q) * ∑ l ∈ Finset.range (n + 1), q ^ l * acceptanceMass σ walk l η := by
  classical
  rw [finite_tail_transform (markMass η) (sum_markMass η)
    (fun mark => firstRejection σ walk (fun r c => mark (r, c))) (n + 1)
    (fun mark => firstRejection_le_width σ walk (fun r c => mark (r, c))) q]
  simp only [acceptanceMass, accepted_iff_lt_firstRejection]

/-- Equation (2.12) for an arbitrary finite law of the walk. -/
theorem rejection_transform_finite_walk {n : ℕ} (σ : Configuration (n + 1))
    {Ω : Type*} [Fintype Ω] (walk : Ω → Walk (n + 1))
    (p : Ω → ℝ) (hp : ∑ ω, p ω = 1) (η q : ℝ) :
    (∑ ω, p ω * ∑ mark : (Fin (n + 1) × Fin (n + 1)) → Bool,
      markMass η mark * q ^ firstRejection σ (walk ω) (fun r c => mark (r, c))) =
    1 - (1 - q) * ∑ l ∈ Finset.range (n + 1),
      q ^ l * ∑ ω, p ω * acceptanceMass σ (walk ω) l η := by
  classical
  simp_rw [rejection_transform_marks, mul_sub, mul_one, mul_left_comm (p _) (1 - q)]
  rw [Finset.sum_sub_distrib, hp, ← Finset.mul_sum]
  congr 2
  simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (p _ * q ^ _) _]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

end SixVertexJams.Probe
