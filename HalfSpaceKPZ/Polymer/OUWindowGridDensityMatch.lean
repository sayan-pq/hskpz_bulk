module

public import HalfSpaceKPZ.Polymer.OUWindowGridProjection
public import HalfSpaceKPZ.Polymer.OUOrderedWindowKernelGrid
public import HalfSpaceKPZ.Polymer.OUConsecutiveGridDisintegration

/-! # Matching the projected window kernel with the contiguous-grid density -/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- At strictly ordered boundary configurations, the projected window
kernel has exactly the middle determinant density of a split OU grid. -/
theorem orderedOUWindowGridKernel_eq_middleDensity_of_strict {n k : ℕ} {I : Type*}
    (s : ℝ) {T : ℝ≥0} (hT : 0 < T) (l r : I) (u : Fin k → (Iic T : Set ℝ≥0))
    (hu : StrictMono (fun j ↦ (u j).val)) (hBetween : ∀ j, (u j).val ∈ Ioo 0 T)
    (z : I → Fin n → ℝ) (hl : StrictMono (z l)) (hr : StrictMono (z r)) :
    orderedOUWindowGridKernel hT l r u z =
      (orderedOUGridVolume k n).withDensity (fun w ↦ ENNReal.ofReal
        (orderedOUMiddleDensity s (s+(T:ℝ)) (fun j ↦ s+((u j).val:ℝ)) (z l) (z r) w)) := by
  have hl' : StrictAnti (fun i : Fin n ↦ z l i.rev) := fun _ _ h ↦ hl (Fin.rev_lt_rev.mpr h)
  have hr' : StrictAnti (fun i : Fin n ↦ z r i.rev) := fun _ _ h ↦ hr (Fin.rev_lt_rev.mpr h)
  rw [orderedOUWindowGridKernel_apply, map_ouOrderedBridgeWindowKernel_ascendingGrid_eq_withDensity
    hT (fun j ↦ (u j).val) hu hBetween _ _ hl' hr']
  have hL : (fun i : Fin n ↦ z l i.rev) ∘ Fin.revPerm = z l := by
    funext i
    simp only [Function.comp_apply,Fin.revPerm_apply,Fin.rev_rev]
  have hR : (fun i : Fin n ↦ z r i.rev) ∘ Fin.revPerm = z r := by
    funext i
    simp only [Function.comp_apply,Fin.revPerm_apply,Fin.rev_rev]
  rw [hL,hR]
  change volume.withDensity ((strictOUGridChamber (Fin k) n).indicator _) = _
  rw [withDensity_indicator measurableSet_strictOUGridChamber]
  congr 1
  funext w
  rw [orderedOUMiddleDensity_eq_ouBridgeChamberGridDensity]
  rfl


/-- Exact finite-window disintegration on the whole ascending OU grid, with
both exterior endpoints retained and any strictly interior sample dates. -/
theorem orderedOUGridMeasure_map_split_windowKernel {n a b k : ℕ}
    (s : Fin (a+1) → ℝ) (t : Fin (b+1) → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (ht : StrictMono (Fin.append (m := a+1) (n := b+1) s t))
    (hEnd : t 0 = s (Fin.last a)+(T:ℝ)) (u : Fin k → (Iic T : Set ℝ≥0))
    (hu : StrictMono (fun j ↦ (u j).val)) (hBetween : ∀ j, (u j).val ∈ Ioo 0 T) :
    (orderedOUGridMeasure (n := n) (l := (a+1)+(k+b))
      (Fin.append (m := a+1) (n := k+(b+1)) s (Fin.append (fun j ↦ s (Fin.last a)+((u j).val:ℝ)) t))).map
        (consecutiveGridSplitEquiv (a+1) k (b+1)) =
      (orderedOUGridMeasure (n := n) (l := (a+1)+b) (Fin.append (m := a+1) (n := b+1) s t)).compProd
        (orderedOUWindowGridKernel hT (Fin.castAdd (b+1) (Fin.last a)) (Fin.natAdd (a+1) (0 : Fin (b+1))) u) := by
  let l := Fin.castAdd (b+1) (Fin.last a)
  let r := Fin.natAdd (a+1) (0 : Fin (b+1))
  let K := orderedOUWindowGridKernel (n := n) hT l r u
  have hC : ∀ᵐ z ∂orderedOUGridMeasure (n := n) (l := (a+1)+b) (Fin.append (m := a+1) (n := b+1) s t),
      z ∈ strictOUGridChamber (Fin ((a+1)+(b+1))) n := by
    unfold orderedOUGridMeasure orderedOUGridVolume
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_mem measurableSet_strictOUGridChamber
  apply orderedOUGridMeasure_map_split s t (fun j ↦ s (Fin.last a)+((u j).val:ℝ)) ht K
  filter_upwards [hC] with z hz
  rw [hEnd]
  exact orderedOUWindowGridKernel_eq_middleDensity_of_strict (s (Fin.last a)) hT l r u hu hBetween z (hz l) (hz r)

end HalfSpaceKPZ.Polymer
