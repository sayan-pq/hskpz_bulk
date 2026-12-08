import SixVertexJams.YangBaxter

/-!
# Finite transfer products

A transfer product sums the weights over its internal edge occupations.
The local crossing relation can therefore be moved across any number of
columns while preserving the two horizontal boundary occupations.
-/

namespace SixVertexJams.Transfer

open scoped BigOperators

noncomputable section

abbrev Kernel (ι : Type*) := ι → ι → ℝ

def compose {ι : Type*} [Fintype ι] (A B : Kernel ι) : Kernel ι :=
  fun i o => ∑ m, A i m * B m o

def identity {ι : Type*} [DecidableEq ι] : Kernel ι :=
  fun i o => if i = o then 1 else 0

theorem compose_assoc {ι : Type*} [Fintype ι] (A B C : Kernel ι) :
    compose (compose A B) C = compose A (compose B C) := by
  funext i o
  simp_rw [compose, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => mul_assoc _ _ _

@[simp] theorem identity_compose {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Kernel ι) :
    compose identity A = A := by
  funext i o
  simp [compose, identity]

@[simp] theorem compose_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Kernel ι) :
    compose A identity = A := by
  funext i o
  simp [compose, identity]

def chain {ι : Type*} [Fintype ι] [DecidableEq ι] :
    {N : ℕ} → (Fin N → Kernel ι) → Kernel ι
  | 0, _ => identity
  | _ + 1, F => compose (F 0) (chain fun j => F j.succ)

@[simp] theorem chain_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Fin 0 → Kernel ι) : chain F = identity := rfl

@[simp] theorem chain_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (F : Fin (N + 1) → Kernel ι) :
    chain F = compose (F 0) (chain fun j => F j.succ) := rfl

/-- A trace after its fixed first edge, indexed by steps rather than cuts. -/
def pathSum {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (F : Fin N → Kernel ι) :
    Kernel ι := fun i o =>
  ∑ p : Fin N → ι, if Fin.cons (α := fun _ => ι) i p (Fin.last N) = o then
    ∏ j : Fin N, F j (Fin.cons (α := fun _ => ι) i p j.castSucc) (p j)
  else 0

private def headTail (ι : Type*) (N : ℕ) : (Fin (N + 1) → ι) ≃ ι × (Fin N → ι) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cons (α := fun _ => ι) p.1 p.2
  left_inv f := by
    funext j
    cases j using Fin.cases <;> simp
  right_inv p := by cases p; rfl

theorem chain_eq_pathSum {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (F : Fin N → Kernel ι) : chain F = pathSum F := by
  induction N with
  | zero =>
    funext i o
    haveI : Unique (Fin 0 → ι) := ⟨⟨fun j => Fin.elim0 j⟩, fun f => funext fun j => Fin.elim0 j⟩
    simp [pathSum, identity, show Fin.last 0 = 0 from rfl]
  | succ N ih =>
    funext i o
    rw [chain_succ, ih]
    unfold compose pathSum
    simp_rw [Finset.mul_sum]
    let g (p : ι × (Fin N → ι)) :=
      F 0 i p.1 *
        (if Fin.cons (α := fun _ => ι) p.1 p.2 (Fin.last N) = o then
          ∏ j : Fin N, F j.succ (Fin.cons (α := fun _ => ι) p.1 p.2 j.castSucc) (p.2 j)
        else 0)
    change (∑ m, ∑ t, g (m,t)) = _
    rw [← Fintype.sum_prod_type g]
    apply Fintype.sum_equiv (headTail ι N).symm
    rintro ⟨m,t⟩
    change g (m,t) = if Fin.cons (α := fun _ => ι) i (Fin.cons (α := fun _ => ι) m t) (Fin.last (N + 1)) = o then
      ∏ j : Fin (N + 1), F j (Fin.cons (α := fun _ => ι) i (Fin.cons (α := fun _ => ι) m t) j.castSucc) (Fin.cons (α := fun _ => ι) m t j)
      else 0
    rw [Fin.prod_univ_succ]
    have hl : Fin.last (N + 1) = (Fin.last N).succ := rfl
    have hc (j : Fin N) : j.succ.castSucc = j.castSucc.succ := rfl
    change _ = if Fin.cons (α := fun _ => ι) i (Fin.cons (α := fun _ => ι) m t) (Fin.last (N + 1)) = o then
      F 0 i m * ∏ j : Fin N, F j.succ
        (Fin.cons (α := fun _ => ι) i (Fin.cons (α := fun _ => ι) m t) j.succ.castSucc) (Fin.cons (α := fun _ => ι) m t j.succ) else 0
    simp only [hl, Fin.cons_succ, hc]
    unfold g
    split_ifs <;> simp_all

/-- Propagate a local intertwiner across a chain with a fixed state space. -/
theorem chain_intertwining {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (C : Kernel ι) (A B : Fin N → Kernel ι)
    (h : ∀ i, compose (A i) C = compose C (B i)) :
    compose (chain A) C = compose C (chain B) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [chain_succ]
    rw [compose_assoc, ih _ _ (fun i => h i.succ), ← compose_assoc, h 0, compose_assoc]

/-- The slab of two rows with prescribed vertical boundary bits at each
column. -/
def rowPair {N : ℕ} (P : Spectral.Parameters) (x y : ℝ)
    (z : Fin N → ℝ) (s n : Fin N → Bool) : Kernel (Bool × Bool) :=
  chain fun c i o => YangBaxter.column P x y (z c) i o (s c) (n c)

theorem rowPair_crossing {N : ℕ} (P : Spectral.Parameters) (x y : ℝ)
    (z : Fin N → ℝ) (s n : Fin N → Bool) :
    compose (rowPair P x y z s n) (YangBaxter.crossing P (y-x)) =
    compose (YangBaxter.crossing P (y-x)) (rowPair P y x z s n) := by
  apply chain_intertwining
  intro c
  funext i o
  exact YangBaxter.column_crossing P x y (z c) i o (s c) (n c)

/-- The train argument with the domain-wall left and right occupations. -/
theorem rowPair_swap {N : ℕ} (P : Spectral.Parameters) {x y : ℝ}
    (h : P.aAt (y - x - P.gammaPlus) ≠ 0)
    (z : Fin N → ℝ) (s n : Fin N → Bool) :
    rowPair P x y z s n (true,true) (false,false) =
    rowPair P y x z s n (true,true) (false,false) := by
  have he := congrFun (congrFun (rowPair_crossing P x y z s n) (true,true)) (false,false)
  simp only [compose, YangBaxter.crossing_equal_input, YangBaxter.crossing_equal_output,
    mul_ite, ite_mul, zero_mul, mul_zero, Fintype.sum_ite_eq'] at he
  exact mul_right_cancel₀ h (he.trans (mul_comm _ _))

end

end SixVertexJams.Transfer
