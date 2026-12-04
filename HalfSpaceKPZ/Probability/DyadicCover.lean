module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite dyadic covers of bounded Euclidean parameter sets -/

noncomputable section

public section

open Set

namespace HalfSpaceKPZ

/-- Any nonempty bounded subset of a finite real coordinate space has dyadic
covers whose representatives remain in the subset. The size bound counts all
coordinate boxes of the ambient cube, including empty boxes. -/
theorem exists_geometricGrids_bounded_pi {d : ℕ} (S : Set (Fin d → ℝ)) (hS : S.Nonempty)
    (K : ℕ) (hK : ∀ x ∈ S, ∀ j, |x j| ≤ (K:ℝ)) :
    ∃ (grid : ∀ n, Fin ((2*K+1)^d * (2^d)^n) → S)
      (pick : ∀ n, S → Fin ((2*K+1)^d * (2^d)^n)),
      ∀ n x, dist (grid n (pick n x)) x ≤ (1/2:ℝ)^n := by
  classical
  let N (n : ℕ) := 2^n * (2*K+1)
  let v (n : ℕ) (x : S) (j : Fin d) : ℝ := (2:ℝ)^n * (x.val j + K)
  have hv₀ (n : ℕ) (x : S) (j : Fin d) : 0 ≤ v n x j := by
    have hx := (abs_le.mp (hK x.val x.property j)).1
    exact mul_nonneg (by positivity) (by linarith)
  have hvN (n : ℕ) (x : S) (j : Fin d) : v n x j < (N n : ℝ) := by
    have hx := (abs_le.mp (hK x.val x.property j)).2
    dsimp only [v,N]
    push_cast
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  let cell (n : ℕ) (x : S) (j : Fin d) : Fin (N n) :=
    ⟨⌊v n x j⌋₊, (Nat.floor_lt (hv₀ n x j)).2 (hvN n x j)⟩
  have hdist (n : ℕ) (x y : S) (hxy : cell n x = cell n y) :
      dist x y ≤ (1/2:ℝ)^n := by
    change dist x.val y.val ≤ (1/2:ℝ)^n
    rw [dist_pi_le_iff (by positivity)]
    intro j
    have he := congrArg (fun z : Fin d → Fin (N n) ↦ (z j).val) hxy
    change ⌊v n x j⌋₊ = ⌊v n y j⌋₊ at he
    have hxy₁ : v n x j - v n y j ≤ 1 := by
      have h₁ := Nat.lt_floor_add_one (v n x j)
      have h₂ := Nat.floor_le (hv₀ n y j)
      rw [he] at h₁
      linarith only [h₁,h₂]
    have hyx₁ : v n y j - v n x j ≤ 1 := by
      have h₁ := Nat.lt_floor_add_one (v n y j)
      have h₂ := Nat.floor_le (hv₀ n x j)
      rw [← he] at h₁
      linarith only [h₁,h₂]
    have hdiff : v n x j - v n y j = (2:ℝ)^n * (x.val j - y.val j) := by
      dsimp only [v]
      ring
    have hd : (2:ℝ)^n * (1/2:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
    rw [Real.dist_eq, abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
      rw [mul_neg, hd, ← hdiff]
      linarith only [hyx₁]
    · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
      rw [hd, ← hdiff]
      exact hxy₁
  let default : S := ⟨hS.choose, hS.choose_spec⟩
  let repr (n : ℕ) (k : Fin d → Fin (N n)) : S :=
    if h : ∃ x, cell n x = k then h.choose else default
  have hre (n : ℕ) (x : S) : cell n (repr n (cell n x)) = cell n x := by
    have h : ∃ y, cell n y = cell n x := ⟨x,rfl⟩
    simp only [repr, dite_eq_left h]
    exact h.choose_spec
  have hCard (n : ℕ) : Fintype.card (Fin d → Fin (N n)) = (2*K+1)^d * (2^d)^n := by
    simp only [Fintype.card_fun, Fintype.card_fin, N]
    rw [mul_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm n d, mul_comm]
  let e (n : ℕ) : (Fin d → Fin (N n)) ≃ Fin ((2*K+1)^d * (2^d)^n) :=
    (Fintype.equivFin _).trans (finCongr (hCard n))
  refine ⟨fun n j ↦ repr n ((e n).symm j), fun n x ↦ e n (cell n x), fun n x ↦ ?_⟩
  change dist (repr n ((e n).symm (e n (cell n x)))) x ≤ (1/2:ℝ)^n
  rw [Equiv.symm_apply_apply]
  exact hdist n _ _ (hre n x)

/-- A finite-dimensional isometric embedding transfers a dyadic cover back
to the original bounded parameter space. -/
theorem exists_geometricGrids_of_isometry {D : Type*} [MetricSpace D] [Nonempty D] {d : ℕ}
    (f : D → (Fin d → ℝ)) (hf : Isometry f) (K : ℕ) (hK : ∀ x j, |f x j| ≤ (K:ℝ)) :
    ∃ (grid : ∀ n, Fin ((2*K+1)^d * (2^d)^n) → D)
      (pick : ∀ n, D → Fin ((2*K+1)^d * (2^d)^n)),
      ∀ n x, dist (grid n (pick n x)) x ≤ (1/2:ℝ)^n := by
  let e : D ≃ range f := Equiv.ofInjective f hf.injective
  have hDist (x y : D) : dist (e x) (e y) = dist x y := hf.dist_eq x y
  obtain ⟨grid,pick,h⟩ := exists_geometricGrids_bounded_pi (range f) (range_nonempty f) K
    (fun _ ⟨x,hx⟩ j ↦ hx ▸ hK x j)
  refine ⟨fun n i ↦ e.symm (grid n i), fun n x ↦ pick n (e x), fun n x ↦ ?_⟩
  have hr := hDist (e.symm (grid n (pick n (e x)))) x
  rw [e.apply_symm_apply] at hr
  exact hr ▸ h n (e x)

end HalfSpaceKPZ
