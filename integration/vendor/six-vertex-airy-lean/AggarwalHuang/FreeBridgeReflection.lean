import AggarwalHuang.FreeBridgeTailTransfer
import SixVertexJams.BrownianBridgeWall

/-!
# Reflection of ordered Brownian bridges

Negating the heights and reversing all ranks preserves the strict
ordering. An inclusive upper tail and the reflected upper tail cover
all ranks. Tails with a positive separation are disjoint.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

/-- Reflect the heights while keeping ranks in descending height order. -/
def reflectBridgeGroup {n : ℕ} (p : BridgeFamily n) : BridgeFamily n :=
  fun i => -(p i.rev)

theorem continuous_reflectBridgeGroup (n : ℕ) :
    Continuous (reflectBridgeGroup (n := n)) :=
  continuous_pi fun i => (continuous_apply i.rev).neg

@[simp] theorem reflectBridgeGroup_apply {n : ℕ} (p : BridgeFamily n)
    (i : Fin n) (t : UnitTime) : reflectBridgeGroup p i t = -(p i.rev t) :=
  ContinuousMap.neg_apply ..

@[simp] theorem reflectBridgeGroup_involutive {n : ℕ} (p : BridgeFamily n) :
    reflectBridgeGroup (reflectBridgeGroup p) = p := by
  funext i
  simp [reflectBridgeGroup]

theorem reflectBridgeGroup_mem_ordered {n : ℕ} {p : BridgeFamily n}
    (hp : p ∈ freeBridgeOrdered n) : reflectBridgeGroup p ∈ freeBridgeOrdered n := by
  rw [mem_freeBridgeOrdered]
  intro t i j hij
  have hRev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  simpa only [reflectBridgeGroup_apply,neg_lt_neg_iff] using
    mem_freeBridgeOrdered.mp hp t j.rev i.rev hRev

theorem reflectBridgeGroup_ordered_preimage (n : ℕ) :
    reflectBridgeGroup (n := n) ⁻¹' freeBridgeOrdered n = freeBridgeOrdered n := by
  ext p
  change reflectBridgeGroup p ∈ freeBridgeOrdered n ↔ p ∈ freeBridgeOrdered n
  exact ⟨fun h => by simpa only [reflectBridgeGroup_involutive] using
    reflectBridgeGroup_mem_ordered h, reflectBridgeGroup_mem_ordered⟩

private theorem brownianUnitBridgeFromTo_map_neg (x y : ℝ) :
    (brownianUnitBridgeFromTo x y).map (fun f : UnitPath => -f) =
      brownianUnitBridgeFromTo (-x) (-y) := by
  have h (a b : ℝ) : affineUnitBridgeMeasure 1 a b = brownianUnitBridgeFromTo a b := by
    unfold affineUnitBridgeMeasure brownianUnitBridgeFromTo
    congr 1
    funext f
    simp [add_comm]
  simpa only [h] using affineUnitBridgeMeasure_map_neg 1 x y

theorem independentUnitBridges_reflect {n : ℕ} (a b : Fin n → ℝ) :
    (independentUnitBridges a b).map reflectBridgeGroup =
      independentUnitBridges (fun i => -a i.rev) (fun i => -b i.rev) := by
  let R : BridgeFamily n ≃ᵐ BridgeFamily n :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => UnitPath) Fin.revPerm
  have hR : ∀ (p : BridgeFamily n) (i : Fin n), R p i = p i.rev := by
    intro p i
    simpa only [R,Fin.revPerm_apply,Fin.rev_rev] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => UnitPath) Fin.revPerm p i.rev)
  let N (p : BridgeFamily n) : BridgeFamily n := fun i => -p i
  have hN : Continuous N := continuous_pi fun i => (continuous_apply i).neg
  have hF : reflectBridgeGroup (n := n) = N ∘ R := by
    funext p i
    simp [N,reflectBridgeGroup,hR]
  have hRM : (independentUnitBridges a b).map R =
      independentUnitBridges (fun i => a i.rev) (fun i => b i.rev) := by
    unfold independentUnitBridges
    simpa only [R,Fin.revPerm_apply,Fin.rev_rev] using
      (Measure.pi_map_piCongrLeft Fin.revPerm
        (fun i : Fin n => brownianUnitBridgeFromTo (a i.rev) (b i.rev)))
  rw [hF,← Measure.map_map hN.measurable R.measurable,hRM]
  unfold independentUnitBridges
  change (Measure.pi (fun i : Fin n => brownianUnitBridgeFromTo (a i.rev) (b i.rev))).map
    (fun p i => -p i) = _
  rw [Measure.pi_map_pi (fun i => continuous_neg.measurable.aemeasurable)]
  simp only [brownianUnitBridgeFromTo_map_neg]

theorem freeBridgeOrdered_measure_reflect {n : ℕ} (a b : Fin n → ℝ) :
    ((independentUnitBridges a b).restrict (freeBridgeOrdered n)).map reflectBridgeGroup =
      (independentUnitBridges (fun i => -a i.rev) (fun i => -b i.rev)).restrict
        (freeBridgeOrdered n) := by
  have h := Measure.restrict_map (μ := independentUnitBridges a b)
    (continuous_reflectBridgeGroup n).measurable (measurableSet_freeBridgeOrdered n)
  rw [independentUnitBridges_reflect,reflectBridgeGroup_ordered_preimage] at h
  exact h.symm

private theorem reflected_tail_eq {n k : ℕ} (x : Fin n → ℝ) (z : ℝ) :
    tallEmpiricalTail k (fun i => -x i.rev) (-z) =
      ((Finset.univ.filter fun i : Fin n => x i ≤ z).card : ℝ)/k := by
  classical
  unfold tallEmpiricalTail
  have h := Finset.card_equiv Fin.revPerm
    (s := Finset.univ.filter fun i : Fin n => -z ≤ -x i.rev)
    (t := Finset.univ.filter fun i : Fin n => x i ≤ z) (by simp)
  rw [h]

/-- Inclusive upper tails of a snapshot and its reflection cover every rank. -/
theorem mass_le_tallEmpiricalTail_add_reflected {n k : ℕ} (x : Fin n → ℝ) (z : ℝ) :
    (n:ℝ)/k ≤ tallEmpiricalTail k x z+tallEmpiricalTail k (fun i => -x i.rev) (-z) := by
  classical
  rw [reflected_tail_eq]
  unfold tallEmpiricalTail
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let s := Finset.univ.filter fun i : Fin n => z ≤ x i
  let t := Finset.univ.filter fun i : Fin n => x i ≤ z
  have hU : s ∪ t = Finset.univ := by
    ext i
    simp only [s,t,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact le_total ..
  have hSum : n ≤ s.card+t.card := by
    have h := Finset.card_inter_add_card_union s t
    rw [hU,Finset.card_univ,Fintype.card_fin] at h
    omega
  exact_mod_cast hSum

/-- At positive separation, the two inclusive tails occupy disjoint ranks. -/
theorem tallEmpiricalTail_add_reflected_le_mass {n k : ℕ} (x : Fin n → ℝ)
    {z w : ℝ} (hw : z < w) :
    tallEmpiricalTail k x w+tallEmpiricalTail k (fun i => -x i.rev) (-z) ≤ (n:ℝ)/k := by
  classical
  rw [reflected_tail_eq]
  unfold tallEmpiricalTail
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let s := Finset.univ.filter fun i : Fin n => w ≤ x i
  let t := Finset.univ.filter fun i : Fin n => x i ≤ z
  have hI : s ∩ t = ∅ := by
    ext i
    simp only [s,t,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.notMem_empty,iff_false,not_and]
    exact fun h₁ h₂ => (not_le_of_gt hw) (h₁.trans h₂)
  have hSum : s.card+t.card ≤ n := by
    have h := Finset.card_inter_add_card_union s t
    rw [hI,Finset.card_empty,zero_add] at h
    rw [← h]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  exact_mod_cast hSum

end

end AggarwalHuang
