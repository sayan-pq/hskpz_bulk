module

public import HalfSpaceKPZ.Polymer.OUOrderedWindowPathLaw
import HalfSpaceKPZ.Probability.PrefixProductLaws
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Projecting OU path resampling to ascending configuration grids -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Read the whole exterior at the selected times in ascending rank order. -/
@[expose] def ouAscendingExteriorGrid {n : ℕ} {a : ℝ} {T : ℝ≥0} {J : Type*}
    (s : J → FiniteRankOutsideTime a T) (p : FiniteRankOutside n a T) (j : J) (i : Fin n) : ℝ :=
  p (i.rev,s j)

theorem measurable_ouAscendingExteriorGrid {n : ℕ} {a : ℝ} {T : ℝ≥0} {J : Type*}
    (s : J → FiniteRankOutsideTime a T) : Measurable (ouAscendingExteriorGrid (n := n) s) :=
  Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _

/-- Read the whole interior at the selected times in ascending rank order. -/
@[expose] def ouAscendingInteriorGrid {n : ℕ} {T : ℝ≥0} {J : Type*}
    (u : J → (Iic T : Set ℝ≥0)) (p : FiniteRankWindow n T) (j : J) (i : Fin n) : ℝ :=
  p (i.rev,u j)

theorem measurable_ouAscendingInteriorGrid {n : ℕ} {T : ℝ≥0} {J : Type*}
    (u : J → (Iic T : Set ℝ≥0)) : Measurable (ouAscendingInteriorGrid (n := n) u) :=
  Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _

/-- The conditional law of the ascending interior grid given the
ascending exterior grid, with both endpoint indices supplied. -/
def orderedOUWindowGridKernel {n : ℕ} {T : ℝ≥0} {I J : Type*} (hT : 0 < T) (l r : I)
    (u : J → (Iic T : Set ℝ≥0)) : Kernel (I → Fin n → ℝ) (J → Fin n → ℝ) :=
  ((ouOrderedBridgeWindowKernel n hT).comap
    (fun z ↦ (fun i ↦ z l i.rev,fun i ↦ z r i.rev))
    ((Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply l)).prodMk
      (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply r)))).map
    (ouAscendingInteriorGrid (n := n) u ∘ compactOUWindow n T)

instance {n : ℕ} {T : ℝ≥0} {I J : Type*} (hT : 0 < T) (l r : I) (u : J → (Iic T : Set ℝ≥0)) :
    IsMarkovKernel (orderedOUWindowGridKernel (n := n) hT l r u) := by
  unfold orderedOUWindowGridKernel
  exact Kernel.IsMarkovKernel.map _ ((measurable_ouAscendingInteriorGrid u).comp
    (measurable_compactOUWindow n T))

theorem orderedOUWindowGridKernel_apply {n : ℕ} {T : ℝ≥0} {I J : Type*} (hT : 0 < T) (l r : I)
    (u : J → (Iic T : Set ℝ≥0)) (z : I → Fin n → ℝ) :
    orderedOUWindowGridKernel hT l r u z =
      (ouOrderedBridgeWindowKernel n hT (fun i ↦ z l i.rev,fun i ↦ z r i.rev)).map
        (fun p j i ↦ p i.rev (u j).val) := by
  have hM := (measurable_ouAscendingInteriorGrid (n := n) u).comp (measurable_compactOUWindow n T)
  unfold orderedOUWindowGridKernel
  rw [Kernel.map_apply _ hM,Kernel.comap_apply]
  rfl

/-- Retaining both endpoints in the exterior grid allows projection of
the exact continuous OU resampling law to this grid kernel. -/
theorem map_finiteRankOUWindow_compProd_ascendingGrids {n : ℕ} {a : ℝ} {T : ℝ≥0}
    {I J : Type*} (hT : 0 < T) (s : I → FiniteRankOutsideTime a T)
    (u : J → (Iic T : Set ℝ≥0)) (l r : I)
    (hl : s l = finiteRankOutsideLeft a T) (hr : s r = finiteRankOutsideRight a T)
    (ν : Measure (FiniteRankOutside n a T)) [IsFiniteMeasure ν] :
    (ν.compProd (finiteRankOUWindowKernel n a hT)).map
        (fun p ↦ (ouAscendingExteriorGrid s p.1,ouAscendingInteriorGrid u p.2)) =
      (ν.map (ouAscendingExteriorGrid s)).compProd (orderedOUWindowGridKernel hT l r u) := by
  let A := ouAscendingExteriorGrid (n := n) s
  let B := ouAscendingInteriorGrid (n := n) u
  let K := finiteRankOUWindowKernel n a hT
  have mA := measurable_ouAscendingExteriorGrid (n := n) s
  have mB := measurable_ouAscendingInteriorGrid (n := n) u
  let : IsMarkovKernel (K.map B) := Kernel.IsMarkovKernel.map K mB
  have hFactor (z : FiniteRankOutside n a T) :
      (K.map B) z = orderedOUWindowGridKernel hT l r u (A z) := by
    rw [Kernel.map_apply _ mB,finiteRankOUWindowKernel_apply,orderedOUWindowGridKernel_apply,
      Measure.map_map mB (measurable_compactOUWindow n T)]
    have hp : (ouWindowEndpoints n a T z) = ((fun i ↦ A z l i.rev),(fun i ↦ A z r i.rev)) := by
      apply Prod.ext <;> funext i
      · change z (i,finiteRankOutsideLeft a T) = z (i.rev.rev,s l)
        rw [hl,Fin.rev_rev]
      · change z (i,finiteRankOutsideRight a T) = z (i.rev.rev,s r)
        rw [hr,Fin.rev_rev]
    rw [hp]
    rfl
  have hProj := map_compProd_keep_interior_of_factor ν mA (K.map B) (orderedOUWindowGridKernel hT l r u) hFactor
  have mRead : Measurable (fun p : FiniteRankOutside n a T × (J → Fin n → ℝ) ↦ (A p.1,p.2)) :=
    (mA.comp measurable_fst).prodMk measurable_snd
  rw [Measure.compProd_map mB,Measure.map_map mRead (measurable_id.prodMap mB)] at hProj
  exact hProj

end HalfSpaceKPZ.Polymer
