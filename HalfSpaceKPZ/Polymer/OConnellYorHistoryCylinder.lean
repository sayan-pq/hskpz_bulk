module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryCutVolume

/-! # The exact finite cylinder formula for ordered history clocks -/

noncomputable section

public section

open Finset MeasureTheory Set Real
open scoped Classical

namespace HalfSpaceKPZ.Polymer

variable {m r : ℕ}

private theorem oyHistoryCutVolume_emptyCuts (a b : OYParticleConfiguration m) {s t : ℝ}
    (hst : s ≤ t) (c : Fin 0 → OYParticleConfiguration m) (q : Fin 0 → ℝ) :
    oyHistoryCutVolume a b c q s t =
      oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ 1) s a b t := by
  have h := oyNonintersectingLinePartition_eq_sum_history 0 (fun _ ↦ 0) 0 a b hst
  have hg : oyLineJumpWeight 0 (fun _ ↦ 0) 0 = fun _ ↦ ContinuousMap.const ℝ 1 := by
    funext j
    ext v
    simp [oyLineJumpWeight]
  simpa only [oyNonintersectingLinePartition,oyJumpHistoryPartition,oyJumpHistoryWeight,neg_zero,zero_mul,
    exp_zero,prod_const_one,one_mul,mul_one,hg,oyHistoryCutVolume,OYJumpHistory.cutVolume,
    OYJumpHistory.cutIndicator,Fin.prod_univ_zero] using h.symm

private theorem oyHistoryCutVolume_insert_at_terminal (a b : OYParticleConfiguration m)
    (c : Fin (r+1) → OYParticleConfiguration m) (q : Fin (r+1) → ℝ) (s : ℝ) :
    oyHistoryCutVolume a b c q s (q (Fin.last r)) =
      oyHistoryCutVolume a b (Fin.init c) (Fin.init q) s (q (Fin.last r)) *
        (if b = c (Fin.last r) then 1 else 0) := by
  simp only [oyHistoryCutVolume,Finset.sum_mul,OYJumpHistory.cutVolume]
  apply sum_congr rfl
  intro p _
  rw [← integral_mul_const]
  apply setIntegral_congr_fun (isOpen_oyJumpSimplex _ _ _).measurableSet
  intro u hu
  have hEnd := p.configurationAt_of_end_le u hu (le_rfl : q (Fin.last r) ≤ q (Fin.last r))
  simp only [OYJumpHistory.cutIndicator]
  rw [Fin.prod_univ_castSucc,hEnd]
  rfl

/-- The joint clock volume at any nonempty finite list of ordered cuts
is a product of the nonintersecting transitions over the consecutive gaps. -/
theorem oyHistoryCutVolume_eq_transitionProduct (a b : OYParticleConfiguration m)
    (c : Fin (r+1) → OYParticleConfiguration m) (q : Fin (r+1) → ℝ) (hq : Monotone q)
    {s t : ℝ} (hs : s ≤ q 0) (ht : q (Fin.last r) ≤ t) {L : ℕ}
    (hB : ∀ j, b.level j ≤ L) (hC : ∀ i j, (c i).level j ≤ L) :
    oyHistoryCutVolume a b c q s t =
      oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ 1) s a (c 0) (q 0) *
      (∏ i : Fin r, oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ 1)
        (q i.castSucc) (c i.castSucc) (c i.succ) (q i.succ)) *
      oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ 1)
        (q (Fin.last r)) (c (Fin.last r)) b t := by
  induction r generalizing b t with
  | zero =>
    let S := oyBoundedConfigurations m L
    have hb : b ∈ S := mem_oyBoundedConfigurations.mpr hB
    have hc : c (Fin.last 0) ∈ S := mem_oyBoundedConfigurations.mpr (hC (Fin.last 0))
    rw [oyHistoryCutVolume_timeCut a b c q (show s ≤ q (Fin.last 0) from hs) ht
      (fun i ↦ hq (Fin.le_last i)) S hb (fun _ hd ↦ oyPredecessor_mem_oyBoundedConfigurations hd)]
    simp_rw [oyHistoryCutVolume_insert_at_terminal,oyHistoryCutVolume_emptyCuts _ _ (show s ≤ q (Fin.last 0) from hs),
      mul_right_comm _ (ite _ _ _),mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq',ite_eq_left hc,Fin.prod_univ_zero,mul_one,show Fin.last 0 = 0 from Fin.ext rfl]
  | succ r ih =>
    let S := oyBoundedConfigurations m L
    let u := q (Fin.last (r+1))
    let d := c (Fin.last (r+1))
    have hsu : s ≤ u := hs.trans (hq (Fin.zero_le _))
    have hb : b ∈ S := mem_oyBoundedConfigurations.mpr hB
    have hc : d ∈ S := mem_oyBoundedConfigurations.mpr (hC _)
    rw [oyHistoryCutVolume_timeCut a b c q hsu ht (fun i ↦ hq (Fin.le_last i)) S hb
      (fun _ hd ↦ oyPredecessor_mem_oyBoundedConfigurations hd)]
    simp only [u]
    simp_rw [oyHistoryCutVolume_insert_at_terminal,mul_right_comm _ (ite _ _ _),mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq',ite_eq_left (show c (Fin.last (r+1)) ∈ S from hc)]
    have hq' : Monotone (Fin.init q) := fun _ _ hij ↦ hq (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hs' : s ≤ (Fin.init q) 0 := by simpa only [Fin.init,Fin.castSucc_zero] using hs
    have ht' : (Fin.init q) (Fin.last r) ≤ u := hq (Fin.le_last _)
    rw [ih d (Fin.init c) (Fin.init q) hq' hs' ht' (hC _) (fun i ↦ hC i.castSucc)]
    conv_rhs =>
      rw [Fin.prod_univ_castSucc]
    simp only [Fin.init,Fin.castSucc_zero,Fin.succ_castSucc,Fin.succ_last,u,d,mul_assoc]

end HalfSpaceKPZ.Polymer
