import AggarwalHuang.SeparatedBridgeGroups
import SixVertexJams.FreeBrownianBlockLaw

/-!
# The free-bridge rank comparison used in Section 16.2

Extra lower paths and extra upper paths put both bridge systems in the
same dimension and permit the ordinary endpoint comparison. Sending the
extra paths to infinity removes their mutual avoidance with the original
paths, leaving the rank-shifted comparison.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal BigOperators

noncomputable section

/-- Subtract an integer rank shift without changing the ambient rank type. -/
def shiftedBridgeRank {n : ℕ} (d : ℕ) (i : Fin n) : Fin n :=
  ⟨i.val-d,(Nat.sub_le _ _).trans_lt i.isLt⟩

private def swapAppendCoordinates {α : Type*} {n d : ℕ}
    (u : Fin d → α) (v : Fin n → α) (i : Fin (n+d)) : α :=
  Fin.addCases u v (i.cast (Nat.add_comm n d))

private theorem swapAppendCoordinates_right {α : Type*} {n d : ℕ}
    (u : Fin d → α) (v : Fin n → α) (i : Fin (n+d)) (hi : d ≤ i.val) :
    swapAppendCoordinates u v i =
      v ⟨i.val-d,by have := i.isLt; omega⟩ := by
  let j : Fin n := ⟨i.val-d,by have := i.isLt; omega⟩
  have h : i.cast (Nat.add_comm n d) = Fin.natAdd d j := by
    apply Fin.ext
    change i.val = d+(i.val-d)
    exact (Nat.add_sub_of_le hi).symm
  unfold swapAppendCoordinates
  rw [h,Fin.addCases_right]

private theorem swapAppendCoordinates_left {α : Type*} {n d : ℕ}
    (u : Fin d → α) (v : Fin n → α) (i : Fin (n+d)) (hi : i.val < d) :
    swapAppendCoordinates u v i = u ⟨i.val,hi⟩ := by
  let j : Fin d := ⟨i.val,hi⟩
  have h : i.cast (Nat.add_comm n d) = Fin.castAdd n j := Fin.ext rfl
  unfold swapAppendCoordinates
  rw [h,Fin.addCases_left]

private theorem eventually_appendEndpoint_order {n d : ℕ}
    {a a' : Fin n → ℝ} {u : Fin d → ℝ}
    (h : ∀ i : Fin n, d ≤ i.val → a i ≤ a' (shiftedBridgeRank d i)) :
    ∀ᶠ R : ℕ in atTop,
      (Fin.addCases a (fun j => u j-(R:ℝ)) : Fin (n+d) → ℝ) ≤
        swapAppendCoordinates (fun j => u j+(R:ℝ)) a' := by
  let M := (∑ i : Fin n, |a i|)+(∑ i : Fin n, |a' i|)+(∑ j : Fin d, |u j|)
  have m₁ : 0 ≤ ∑ i : Fin n, |a i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have m₂ : 0 ≤ ∑ i : Fin n, |a' i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have m₃ : 0 ≤ ∑ j : Fin d, |u j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM₁ (i : Fin n) : |a i| ≤ M :=
    (Finset.single_le_sum (f := fun i : Fin n => |a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (by dsimp [M]; linarith only [m₁,m₂,m₃])
  have hM₂ (i : Fin n) : |a' i| ≤ M :=
    (Finset.single_le_sum (f := fun i : Fin n => |a' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (by dsimp [M]; linarith only [m₁,m₂,m₃])
  have hM₃ (i : Fin d) : |u i| ≤ M :=
    (Finset.single_le_sum (f := fun i : Fin d => |u i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (by dsimp [M]; linarith only [m₁,m₂,m₃])
  obtain ⟨K,hK⟩ := exists_nat_gt (2*M)
  filter_upwards [eventually_ge_atTop K] with R hR
  have hR' : 2*M ≤ (R:ℝ) := hK.le.trans (by exact_mod_cast hR)
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.addCases_left]
    by_cases hi : d ≤ i.val
    · rw [swapAppendCoordinates_right _ _ _ hi]
      exact h i hi
    · have hi' : (Fin.castAdd d i).val < d := lt_of_not_ge hi
      rw [swapAppendCoordinates_left _ _ _ hi']
      change a i ≤ u ⟨i.val,hi'⟩+(R:ℝ)
      have ha := (le_abs_self (a i)).trans (hM₁ i)
      have hu := (neg_abs_le (u ⟨i.val,hi'⟩)).trans' (neg_le_neg (hM₃ _))
      linarith only [ha,hu,hR']
  | right i =>
    simp only [Fin.addCases_right]
    by_cases hi : d ≤ (Fin.natAdd n i).val
    · rw [swapAppendCoordinates_right _ _ _ hi]
      have hu := (le_abs_self (u i)).trans (hM₃ i)
      have ha := (neg_abs_le (a' ⟨(Fin.natAdd n i).val-d,by have := i.isLt; omega⟩)).trans'
        (neg_le_neg (hM₂ _))
      linarith only [hu,ha,hR']
    · have hi' : (Fin.natAdd n i).val < d := lt_of_not_ge hi
      rw [swapAppendCoordinates_left _ _ _ hi']
      have hu := (le_abs_self (u i)).trans (hM₃ i)
      have hv := (neg_abs_le (u ⟨(Fin.natAdd n i).val,hi'⟩)).trans' (neg_le_neg (hM₃ _))
      have hR0 : 0 ≤ (R:ℝ) := Nat.cast_nonneg R
      linarith only [hu,hv,hR',hR0]

private theorem tendsto_freeBridgeOrdered_append_suffix_cast
    {n m k : ℕ} (h : k = n+m) (a b : Fin n → ℝ) (c d : Fin m → ℝ)
    (F : BridgeFamily m → ℝ) (hF : Measurable F) (hFI : ∀ p, F p ∈ Icc 0 1) :
    Tendsto (fun R : ℕ =>
      ∫ p in freeBridgeOrdered k, F (fun j => p ((Fin.natAdd n j).cast h.symm)) ∂
        independentUnitBridges
          (fun i => Fin.addCases (fun j => a j+(R:ℝ)) c (i.cast h))
          (fun i => Fin.addCases (fun j => b j+(R:ℝ)) d (i.cast h))) atTop
      (𝓝 ((∫ _ in freeBridgeOrdered n, (1:ℝ) ∂independentUnitBridges a b) *
        (∫ p in freeBridgeOrdered m, F p ∂independentUnitBridges c d))) := by
  subst k
  simpa only [Fin.cast_refl] using! tendsto_freeBridgeOrdered_append_suffix a b c d F hF hFI

private theorem dummy_freeBridgeOrdered_integral_pos (d : ℕ) :
    0 < ∫ _ in freeBridgeOrdered d, (1:ℝ) ∂
      independentUnitBridges (fun j => -(j.val:ℝ)) (fun j => -(j.val:ℝ)) := by
  let u (j : Fin d) := -(j.val:ℝ)
  have hu : StrictAnti u := fun _ _ h => neg_lt_neg (by exact_mod_cast h)
  by_cases hd : d = 0
  · subst d
    have hE : freeBridgeOrdered 0 = univ := by
      ext p
      simp [mem_freeBridgeOrdered]
    rw [hE]
    simp
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, d = m+1 := ⟨d-1,by omega⟩
    have hE : freeBridgeOrdered (m+1) = freeBlockOrdered m := by
      ext p
      rw [mem_freeBridgeOrdered]
      change _ ↔ reverseBlock p ∈ strictlyOrderedBridges (m+1)
      unfold strictlyOrderedBridges
      constructor
      · intro hp t i j hij
        exact hp t j.rev i.rev (Fin.rev_lt_rev.mpr hij)
      · intro hp t i j hij
        have hv := hp t (Fin.rev_lt_rev.mpr hij)
        simpa only [reverseBlock,Fin.rev_rev] using hv
    rw [hE,setIntegral_const,smul_eq_mul,mul_one,measureReal_def]
    exact ENNReal.toReal_pos (independentUnitBridges_freeBlockOrdered_pos hu hu).ne' (measure_ne_top _ _)

set_option maxHeartbeats 1800000 in
/-- The upper bound from the paper's rank-shift comparison, tested on
bounded continuous increasing cylinders of the ranks to which the
shift applies. The unnormalized form permits zero acceptance mass
for either original ensemble. -/
theorem freeBridgeOrdered_expectation_compare_rankShift
    {n d k : ℕ} {a a' b b' : Fin n → ℝ}
    (ha : ∀ i : Fin n, d ≤ i.val → a i ≤ a' (shiftedBridgeRank d i))
    (hb : ∀ i : Fin n, d ≤ i.val → b i ≤ b' (shiftedBridgeRank d i))
    (sites : Fin k → Fin n × UnitTime) (hSites : ∀ j, d ≤ (sites j).1.val)
    (F : (Fin k → ℝ) → ℝ) (hF : Continuous F) (hFm : Monotone F) (hFI : ∀ z, F z ∈ Icc 0 1) :
    let sites' := fun j => (shiftedBridgeRank d (sites j).1,(sites j).2)
    (∫ p in freeBridgeOrdered n, F (bridgeSites sites p) ∂independentUnitBridges a b) *
      (∫ _ in freeBridgeOrdered n, (1:ℝ) ∂independentUnitBridges a' b') ≤
    (∫ _ in freeBridgeOrdered n, (1:ℝ) ∂independentUnitBridges a b) *
      (∫ p in freeBridgeOrdered n, F (bridgeSites sites' p) ∂independentUnitBridges a' b') := by
  let u (j : Fin d) := -(j.val:ℝ)
  let sites' (j : Fin k) := (shiftedBridgeRank d (sites j).1,(sites j).2)
  let sitesFull (j : Fin k) := (Fin.castAdd d (sites j).1,(sites j).2)
  let leftTest (p : BridgeFamily n) := F (bridgeSites sites p)
  let rightTest (p : BridgeFamily n) := F (bridgeSites sites' p)
  let leftData (R : ℕ) (v : Fin n → ℝ) := (Fin.addCases v (fun j => u j-(R:ℝ)) : Fin (n+d) → ℝ)
  let rightData (R : ℕ) (v : Fin n → ℝ) := swapAppendCoordinates (fun j => u j+(R:ℝ)) v
  let A := ∫ p in freeBridgeOrdered n, leftTest p ∂independentUnitBridges a b
  let A' := ∫ p in freeBridgeOrdered n, rightTest p ∂independentUnitBridges a' b'
  let M := ∫ _ in freeBridgeOrdered n, (1:ℝ) ∂independentUnitBridges a b
  let M' := ∫ _ in freeBridgeOrdered n, (1:ℝ) ∂independentUnitBridges a' b'
  let Q := ∫ _ in freeBridgeOrdered d, (1:ℝ) ∂independentUnitBridges u u
  have hQ : 0 < Q := dummy_freeBridgeOrdered_integral_pos d
  have hAL := tendsto_freeBridgeOrdered_append_prefix a b u u leftTest
    (hF.comp (continuous_bridgeSites sites)).measurable (fun p => hFI _)
  have hML := tendsto_freeBridgeOrdered_append_prefix a b u u (fun _ => (1:ℝ))
    measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  have hAR := tendsto_freeBridgeOrdered_append_suffix_cast (Nat.add_comm n d) u u a' b' rightTest
    (hF.comp (continuous_bridgeSites sites')).measurable (fun p => hFI _)
  have hMR := tendsto_freeBridgeOrdered_append_suffix_cast (Nat.add_comm n d) u u a' b' (fun _ => (1:ℝ))
    measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  have hObs' (p : BridgeFamily (n+d)) :
      bridgeSites sites' (fun j => p ((Fin.natAdd d j).cast (Nat.add_comm n d).symm)) =
        bridgeSites sitesFull p := by
    funext j
    unfold bridgeSites sites' sitesFull
    have he : ((Fin.natAdd d (shiftedBridgeRank d (sites j).1)).cast (Nat.add_comm n d).symm) =
        Fin.castAdd d (sites j).1 := by
      apply Fin.ext
      exact Nat.add_sub_of_le (hSites j)
    change p ((Fin.natAdd d (shiftedBridgeRank d (sites j).1)).cast (Nat.add_comm n d).symm) (sites j).2 =
      p (Fin.castAdd d (sites j).1) (sites j).2
    rw [he]
  have hAR' : Tendsto (fun R : ℕ => ∫ p in freeBridgeOrdered (n+d),
      F (bridgeSites sitesFull p) ∂independentUnitBridges (rightData R a') (rightData R b'))
      atTop (𝓝 (Q*A')) := by
    simpa only [rightTest,hObs',rightData,swapAppendCoordinates,Q,A'] using! hAR
  have hCompare :
      (A*Q)*(Q*M') ≤ (M*Q)*(Q*A') := by
    apply le_of_tendsto_of_tendsto (hAL.mul hMR) (hML.mul hAR')
    filter_upwards [eventually_appendEndpoint_order (u := u) ha,
      eventually_appendEndpoint_order (u := u) hb] with R h₁ h₂
    exact unitBridgeAvoidance_expectation_compare h₁ h₂ continuous_const continuous_const
      continuous_const continuous_const le_rfl le_rfl sitesFull F hF hFm hFI
  have hQ' : 0 < Q*Q := mul_pos hQ hQ
  have hOut := (mul_le_mul_iff_of_pos_left hQ').mp
    (show (Q*Q)*(A*M') ≤ (Q*Q)*(M*A') from by
      calc
        _ = (A*Q)*(Q*M') := by ring
        _ ≤ (M*Q)*(Q*A') := hCompare
        _ = _ := by ring)
  exact hOut

end

end AggarwalHuang
