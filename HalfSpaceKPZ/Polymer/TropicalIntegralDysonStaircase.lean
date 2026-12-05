module

public import HalfSpaceKPZ.Polymer.TropicalIntegralDysonPoissonGrid
public import HalfSpaceKPZ.Polymer.TropicalMelonSuffixSchedule
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonCoalescingBridge

/-! # The coalesced word entrance and the staircase particle chart -/

noncomputable section
public section

open Finset Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer.IntegralTropicalTriangle

theorem padded_zero (n : ℕ) : (zero n).Padded := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,fun _ _ ↦ rfl⟩

private theorem eq_zero_of_upper_zero {m : ℕ} (t : IntegralTropicalTriangle m)
    (hPad : t.Padded) (hInt : t.Interlaces) (hUpper : ∀ i < m, t.upper i = 0) :
    t = zero m := by
  induction t with
  | empty => rfl
  | @addRow m l r ih =>
    have hLower : ∀ i < m, l.upper i = 0 := by
      intro i hi
      have hinter := hInt.2 i hi
      rw [show r i = 0 from hUpper i (by omega),show r (i+1) = 0 from hUpper (i+1) (by omega)] at hinter
      omega
    have hR : r = fun _ ↦ 0 := by
      funext i
      by_cases hi : i < m+1
      · exact hUpper i hi
      · exact hPad.2 i (by omega)
    rw [ih hPad.1 hInt.1 hLower,hR]
    rfl

/-- The staircase has exactly one hidden integral array, the zero entrance. -/
theorem dysonFiber_staircase (m : ℕ) : dysonFiber (oyConsecutiveParticleConfiguration m 0) = {zero m} := by
  classical
  have hChart : dysonChart (oyConsecutiveParticleConfiguration m 0).level = fun i : Fin m ↦ (i.val:ℤ) := by
    funext i
    simp only [dysonChart,oyConsecutiveParticleConfiguration,zero_add,Fin.val_rev]
    have := i.isLt
    omega
  ext t
  rw [dysonFiber,hChart,mem_fiber_iff,Finset.mem_singleton]
  constructor
  · rintro ⟨hPad,hInt,hUpper⟩
    apply eq_zero_of_upper_zero t hPad hInt
    intro i hi
    have hv := congrFun hUpper (⟨i,hi⟩ : Fin m)
    change (i:ℤ)-t.upper i = (i:ℤ) at hv
    omega
  · intro ht
    subst t
    refine ⟨padded_zero m,interlaces_zero m,?_⟩
    funext i
    simp [rowParticles]

theorem dysonFiberMean_staircase {m : ℕ} (F : IntegralTropicalTriangle m → ℝ) :
    dysonFiberMean (oyConsecutiveParticleConfiguration m 0) F = F (zero m) := by
  simp [dysonFiberMean,dysonFiber_staircase]

/-- The native zero entrance has the exact visible Poisson Dyson grid law
and the uniform terminal hidden fiber. -/
theorem poissonGridTest_zero {n : ℕ} (rate : ℝ≥0)
    (grid : List (ℝ≥0 × OYParticleConfiguration (n+1))) (F : IntegralTropicalTriangle (n+1) → ℝ)
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) :
    poissonGridTest rate grid F (zero (n+1)) =
      poissonGridMass rate grid (oyConsecutiveParticleConfiguration (n+1) 0) *
        dysonFiberMean (poissonGridTerminal grid (oyConsecutiveParticleConfiguration (n+1) 0)) F := by
  rw [← dysonFiberMean_staircase (poissonGridTest rate grid F),dysonFiberMean_poissonGridTest _ _ _ _ hF]

theorem insertWord_append {m : ℕ} (x : IntegralTropicalTriangle m) (w v : List (Fin m)) :
    x.insertWord (w++v) = (x.insertWord w).insertWord v := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => exact ih (x.insert i).1

theorem insertWord_ofFn_eq_readWord {m : ℕ} (x : IntegralTropicalTriangle m) (word : ℕ → Fin m)
    (k : ℕ) : x.insertWord (List.ofFn (fun i : Fin k ↦ word i.val)) = x.readWord word k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ_last,insertWord_append]
    rw [show (List.ofFn (fun i : Fin k ↦ word i.castSucc.val)) =
      List.ofFn (fun i : Fin k ↦ word i.val) from rfl,ih]
    rfl

end HalfSpaceKPZ.Polymer.IntegralTropicalTriangle
