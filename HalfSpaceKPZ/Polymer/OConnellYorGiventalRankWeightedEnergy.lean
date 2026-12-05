module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEnergyTelescope
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalStoppedInsertion
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankKernel
public import HalfSpaceKPZ.Polymer.BrownianTodaFeynmanKacGrid

/-! # The deterministic weights of the arbitrary-width stopped transport -/

noncomputable section
public section

open MeasureTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

@[expose] def oyGiventalLeftLinkEnergy {n : ℕ} (x : Fin (n+1) → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, exp (x i.succ-z i)

theorem measurable_oyGiventalLeftLinkEnergy {n : ℕ} :
    Measurable (fun q : (Fin (n+1) → ℝ) × (Fin n → ℝ) ↦ oyGiventalLeftLinkEnergy q.1 q.2) :=
  Finset.measurable_sum _ fun i _ ↦
    (((measurable_pi_apply i.succ).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd)).exp

@[expose] def oyGiventalTodaPathEnergy {n : ℕ} (T : ℝ≥0) (w : Fin (n+1) → C(ℝ,ℝ)) : ℝ :=
  ∑ i : Fin n, oyGiventalPairAction T (w i.castSucc) (w i.succ)

theorem measurable_oyGiventalTodaPathEnergy {n : ℕ} (T : ℝ≥0) :
    Measurable (oyGiventalTodaPathEnergy (n := n) T) := by
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have m : Measurable (fun w : Fin (n+1) → C(ℝ,ℝ) ↦ (w i.castSucc,w i.succ)) :=
    (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
  exact (continuous_oyGiventalPairAction T).measurable.comp m

theorem oyGiventalTodaPathEnergy_congr {n : ℕ} (T : ℝ≥0) (w v : Fin (n+1) → C(ℝ,ℝ))
    (h : ∀ i, EqOn (w i) (v i) (Icc 0 (T:ℝ))) :
    oyGiventalTodaPathEnergy T w = oyGiventalTodaPathEnergy T v := by
  apply Finset.sum_congr rfl
  intro i _
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le T.coe_nonneg] at hs
  change exp (w i.succ s-w i.castSucc s) = exp (v i.succ s-v i.castSucc s)
  rw [h _ hs,h _ hs]

theorem oyGiventalTodaPathEnergy_stopped {n : ℕ} (T : ℝ≥0) (w : Fin (n+1) → C(ℝ,ℝ)) :
    oyGiventalTodaPathEnergy T (fun i ↦ oyPathWindowStop T (w i)) = oyGiventalTodaPathEnergy T w :=
  oyGiventalTodaPathEnergy_congr T _ _ fun i _ hs ↦ oyPathWindowStop_apply_of_mem T (w i) hs

theorem oyGiventalRankLink_right_left {n : ℕ} (x : Fin (n+1) → ℝ) (z : Fin n → ℝ) :
    ENNReal.ofReal (oyGiventalRankLink x z) =
      (∏ i : Fin n, oyGiventalRightLink (x i.castSucc) (z i)) *
        ENNReal.ofReal (exp (-oyGiventalLeftLinkEnergy x z)) := by
  unfold oyGiventalRankLink whittakerGiventalLogEnergy oyGiventalRightLink oyGiventalLeftLinkEnergy
  rw [Finset.sum_add_distrib,neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le,←Finset.sum_neg_distrib,
    Real.exp_sum,ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ ↦ exp_nonneg _

theorem brownianTodaRealWeight_eq_exp_pathEnergy {n : ℕ} (T : ℝ≥0) (p : Fin (n+1) → C(ℝ≥0,ℝ)) :
    brownianTodaRealWeight T oyTodaHamiltonian p =
      exp (-oyGiventalTodaPathEnergy T (fun i ↦ oyBrownianStartedPath 0 (p i))) := by
  unfold brownianTodaRealWeight oyGiventalTodaPathEnergy
  rw [←Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  unfold bridgeSoftWeight oyTodaHamiltonian oyGiventalPairAction
  simp only [oyBrownianStartedPath,ContinuousMap.coe_mk,zero_add]
  rw [intervalIntegral.integral_of_le T.coe_nonneg,restrict_Ioc_eq_restrict_Icc]

theorem oyGiventalStoppedInsertion_leftEnergy {n : ℕ} (T : ℝ≥0) (x : Fin (n+2) → ℝ)
    (d : C(ℝ,ℝ)) (y : Fin (n+1) → C(ℝ,ℝ)) :
    let Q := oyGiventalStoppedInsertion T (n+1) x d y
    oyGiventalLeftLinkEnergy x (fun i ↦ y i 0)+oyGiventalTodaPathEnergy T y =
      oyGiventalLeftLinkEnergy (fun i ↦ Q.1 i T) Q.2 + oyGiventalTodaPathEnergy T Q.1 := by
  intro Q
  let W := oyGiventalFiniteInsertion (n+1) x y d
  have h := oyGiventalFiniteInsertion_leftEnergy n T x y d
  have hT (i : Fin (n+2)) : Q.1 i T = W i T :=
    oyPathWindowStop_apply_of_mem T (W i) ⟨T.coe_nonneg,le_rfl⟩
  have hA : oyGiventalTodaPathEnergy T Q.1 = oyGiventalTodaPathEnergy T W :=
    oyGiventalTodaPathEnergy_stopped T W
  simp_rw [hT]
  rw [hA]
  change _ = (∑ i : Fin (n+1), exp (W i.succ T-y i T))+
    (∑ i : Fin (n+1), oyGiventalPairAction T (W i.castSucc) (W i.succ))
  rw [← Finset.sum_add_distrib]
  exact h

end HalfSpaceKPZ.Polymer
