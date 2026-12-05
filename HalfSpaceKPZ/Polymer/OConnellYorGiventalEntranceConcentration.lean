module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceCoercivity
public import HalfSpaceKPZ.Probability.LaplaceConcentration
import HalfSpaceKPZ.Polymer.ACQSquareMomentBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Arbitrary-width Whittaker entrance concentration -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

theorem integrable_exp_oyEntranceTriangleEnergy (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun p : OYEntranceTriangle n ↦ exp (-b*oyEntranceTriangleEnergy n 0 p)) := by
  let a := ((n:ℝ)+1)^2
  have ha : 0 < a := by dsimp [a]; positivity
  let f (x : ℝ) := exp (-(b/a)*|x|)
  have hf : Integrable f := by
    simpa only [pow_zero,one_mul] using integrable_one_add_abs_pow_mul_exp_neg_abs 0 (div_pos hb ha)
  have hF : Integrable (fun p : OYEntranceTriangle n ↦ ∏ j, ∏ i, f (p j i)) := by
    exact Integrable.fin_nat_prod fun _ ↦ Integrable.fin_nat_prod fun _ ↦ hf
  apply hF.mono'
  · exact (continuous_exp.comp (continuous_const.mul ((continuous_oyEntranceTriangleEnergy n).comp
      (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  · refine ae_of_all _ fun p ↦ ?_
    have hPos : 0 < exp (-b*oyEntranceTriangleEnergy n 0 p) := exp_pos _
    rw [Real.norm_eq_abs,abs_of_pos hPos]
    simp only [f,← exp_sum,exp_le_exp,← Finset.mul_sum]
    have hE : ‖p‖ ≤ oyEntranceTriangleEnergy n 0 p := by
      simpa only [norm_zero,zero_add] using norm_le_oyEntranceTriangleEnergy n 0 p
    have hS : (∑ j : Fin n, ∑ i : Fin (j.val+1), |p j i|) ≤ a*oyEntranceTriangleEnergy n 0 p := by
      calc
        _ ≤ ∑ j : Fin n, ∑ _i : Fin (j.val+1), ‖p‖ := Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun i _ ↦ (norm_le_pi_norm (p j) i).trans (norm_le_pi_norm p j)
        _ = ∑ j : Fin n, ((j.val:ℝ)+1)*‖p‖ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        _ ≤ ∑ _j : Fin n, ((n:ℝ)+1)*‖p‖ := by
          apply Finset.sum_le_sum fun j _ ↦ ?_
          have hj : (j.val:ℝ) ≤ n := by exact_mod_cast j.isLt.le
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg p)
        _ ≤ a*‖p‖ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          have hn : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg p)
          dsimp [a]
          nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hE ha.le
    change -b*oyEntranceTriangleEnergy n 0 p ≤ -(b/a)*(∑ j : Fin n, ∑ i : Fin (j.val+1), |p j i|)
    have hS' := mul_le_mul_of_nonneg_left hS (div_pos hb ha).le
    rw [← mul_assoc,div_mul_cancel₀ _ ha.ne'] at hS'
    linarith

/-- At every finite width the centered hidden-triangle Gibbs weight
concentrates exponentially near the zero driver offsets. -/
theorem exists_oyEntranceTriangleLaplaceBound (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η C κ : ℝ, 0 < η ∧ 0 < C ∧ 0 < κ ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → ∀ δ : Fin (n+1) → ℝ, ‖δ‖ ≤ η →
        let w (p : OYEntranceTriangle n) := exp (-(oyEntranceTriangleEnergy n δ p)/t)
        Integrable w ∧ 0 < (∫ p, w p) ∧
          (∫ p in {p : OYEntranceTriangle n | ε ≤ ‖p‖}, w p)/(∫ p, w p) ≤ C*exp (-κ/t) := by
  obtain ⟨g,hg,hGap⟩ := exists_gap_oyEntranceTriangleEnergy n hε
  exact exists_laplaceConcentration_bound (oyEntranceTriangleEnergy n) (continuous_oyEntranceTriangleEnergy n)
    (fun {_} h ↦ integrable_exp_oyEntranceTriangleEnergy n h) (fun δ {_} hη hδ p ↦
      (oyEntranceTriangleEnergy_bounds n δ hη hδ p).1) hg hGap

end HalfSpaceKPZ.Polymer
