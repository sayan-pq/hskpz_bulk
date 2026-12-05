module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterIntertwining
import Mathlib.Order.Fin.Basic

/-! # Coercivity of Givental links with fixed total and terminal coordinates -/

public section

open Finset Real

namespace HalfSpaceKPZ.Polymer

/-- One Givental rank-link energy in logarithmic coordinates. -/
@[expose] noncomputable def whittakerGiventalLogEnergy {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (exp (y i-x i.castSucc)+exp (x i.succ-y i))

/-- The rank link in log coordinates has the adjacent-edge energy. -/
theorem whittakerGiventalLink_exp_eq {n : ℕ} (γ : ℂ) (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    whittakerGiventalLink γ (fun i ↦ exp (x i)) (fun i ↦ exp (y i)) =
      Complex.exp (γ*(((∑ i, x i)-∑ i, y i:ℝ):ℂ)-(whittakerGiventalLogEnergy x y:ℂ)) := by
  simp only [whittakerGiventalLink,whittakerGiventalLogEnergy,Real.log_exp,Real.exp_sub]

theorem whittakerGiventalLogEnergy_nonneg {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    0 ≤ whittakerGiventalLogEnergy x y := by
  unfold whittakerGiventalLogEnergy
  exact sum_nonneg fun _ _ ↦ by positivity

/-- Each lower coordinate lies between its two neighbors up to the
logarithm of one plus the rank-link energy. -/
theorem whittakerGiventalLogEnergy_interlace {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    x i.succ-log (1+whittakerGiventalLogEnergy x y) ≤ y i ∧
      y i ≤ x i.castSucc+log (1+whittakerGiventalLogEnergy x y) := by
  have hSum : exp (y i-x i.castSucc)+exp (x i.succ-y i) ≤ whittakerGiventalLogEnergy x y := by
    unfold whittakerGiventalLogEnergy
    exact Finset.single_le_sum (f := fun j : Fin n ↦ exp (y j-x j.castSucc)+exp (x j.succ-y j))
      (fun _ _ ↦ by positivity) (mem_univ i)
  have hL : exp (x i.succ-y i) ≤ 1+whittakerGiventalLogEnergy x y := by
    linarith [exp_pos (y i-x i.castSucc)]
  have hR : exp (y i-x i.castSucc) ≤ 1+whittakerGiventalLogEnergy x y := by
    linarith [exp_pos (x i.succ-y i)]
  have hl := log_le_log (exp_pos _) hL
  have hr := log_le_log (exp_pos _) hR
  rw [Real.log_exp] at hl hr
  exact ⟨by linarith, by linarith⟩

/-- A cap on the total and a lower bound on the terminal coordinate make
each log coordinate at most logarithmic in the Givental energy. -/
theorem abs_le_whittakerGiventalLogEnergy_of_cap {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hSum : ∑ i, x i ≤ A) (hLast : -A ≤ x (Fin.last n)) :
    let L := log (1+whittakerGiventalLogEnergy x y)
    let C := ((n:ℝ)+1)*(A+2*(n:ℝ)*L)
    (∀ i, |x i| ≤ C) ∧ (∀ i, |y i| ≤ C+L) := by
  intro L C
  let R := A+2*(n:ℝ)*L
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [whittakerGiventalLogEnergy_nonneg x y])
  have hR : 0 ≤ R := by unfold R; positivity
  have hR' : A ≤ R := by unfold R; exact le_add_of_nonneg_right (by positivity)
  have hRC : R ≤ C := by
    change R ≤ ((n:ℝ)+1)*R
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hR]
  have hAdj (i : Fin n) : x i.succ-x i.castSucc ≤ 2*L := by
    have h := whittakerGiventalLogEnergy_interlace x y i
    change x i.succ-L ≤ y i ∧ y i ≤ x i.castSucc+L at h
    linarith [h.1,h.2]
  let g (i : Fin (n+1)) := x i-2*(i.val:ℝ)*L
  have hMono : Antitone g := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    simp only [g,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    linarith [hAdj i]
  have hLo (i : Fin (n+1)) : -R ≤ x i := by
    have h := hMono (Fin.le_last i)
    simp only [g,Fin.val_last] at h
    unfold R
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hL]
  have hHi (i : Fin (n+1)) : x i ≤ C := by
    have hc : (univ.erase i).card = n := by simp
    have hOthers : -(n:ℝ)*R ≤ ∑ j ∈ univ.erase i, x j := by
      have h := Finset.sum_le_sum (s := univ.erase i) (fun j _ ↦ hLo j)
      simpa only [sum_const,nsmul_eq_mul,hc,mul_neg,neg_mul] using h
    have hT := Finset.sum_erase_add (Finset.univ : Finset (Fin (n+1))) x (mem_univ i)
    change x i ≤ ((n:ℝ)+1)*R
    linarith
  refine ⟨fun i ↦ abs_le.mpr ⟨(neg_le_neg hRC).trans (hLo i),hHi i⟩,fun i ↦ ?_⟩
  have hI := whittakerGiventalLogEnergy_interlace x y i
  change x i.succ-L ≤ y i ∧ y i ≤ x i.castSucc+L at hI
  exact abs_le.mpr ⟨by linarith [hI.1,hLo i.succ],by linarith [hI.2,hHi i.castSucc]⟩

end HalfSpaceKPZ.Polymer
