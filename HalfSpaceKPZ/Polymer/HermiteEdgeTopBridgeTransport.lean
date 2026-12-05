module

public import HalfSpaceKPZ.Polymer.HermiteEdgeBridgeTransport

/-! # Exact nearest-wall normalization of the finite Hermite top block -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

/-- The block-resampling kernel from the ordered OU bridge disintegration,
with the Brownian clock decoded at its input and output. -/
@[expose] def ouOrderedBridgeWindowBlockKernel {n u l k : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin k ≃ Fin n) (x y : Fin n → ℝ)
    {S : ℝ≥0} (hClock : 0 < ouBrownianClock S) :
    Kernel ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) (BrownianBridgeFamily k) :=
  let K := brownianBridgeBlockKernel e x (fun i ↦ exp (S:ℝ)*y i) 1 hClock
  let f := MeasurableEquiv.piCongrRight (fun _ : Fin u ⊕ Fin l ↦ brownianToOUPathEquiv)
  let g := MeasurableEquiv.piCongrRight (fun _ : Fin k ↦ brownianToOUPathEquiv)
  (K.map g).comap f.symm f.symm.measurable

instance {n u l k : ℕ} (e : (Fin u ⊕ Fin l) ⊕ Fin k ≃ Fin n) (x y : Fin n → ℝ)
    {S : ℝ≥0} (hClock : 0 < ouBrownianClock S) :
    IsMarkovKernel (ouOrderedBridgeWindowBlockKernel e x y hClock) := by
  let K := brownianBridgeBlockKernel e x (fun i ↦ exp (S:ℝ)*y i) 1 hClock
  let f := MeasurableEquiv.piCongrRight (fun _ : Fin u ⊕ Fin l ↦ brownianToOUPathEquiv)
  let g := MeasurableEquiv.piCongrRight (fun _ : Fin k ↦ brownianToOUPathEquiv)
  let : IsMarkovKernel (K.map g) := Kernel.IsMarkovKernel.map K g.measurable
  change IsMarkovKernel ((K.map g).comap f.symm f.symm.measurable)
  infer_instance

theorem ouOrderedBridgeWindow_block_resampling_eq {n u l k : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin k ≃ Fin n)
    (he : StrictMono (fun i : Fin k ↦ e (.inr i)))
    (hu : ∀ (i : Fin u) (j : Fin k), e (.inl (.inl i)) < e (.inr j))
    (hl : ∀ (i : Fin l) (j : Fin k), e (.inr j) < e (.inl (.inr i)))
    (x y : Fin n → ℝ) {S : ℝ≥0} (hClock : 0 < ouBrownianClock S) :
    let ν := ouOrderedBridgeReference S x y
    let A : Set (BrownianBridgeFamily n) := {p | ∀ t ≤ S, StrictAnti (fun i ↦ p i t)}
    let ρ := ((ν A)⁻¹ • ν.restrict A).map (brownianBridgeBlockCoordinates e)
    ρ = ρ.fst ⊗ₘ ouOrderedBridgeWindowBlockKernel e x y hClock :=
  ouOrderedBridgeWindow_block_resampling e he hu hl x y hClock

private theorem brownianToOUPathEquiv_symm_apply (p : C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    brownianToOUPathEquiv.symm p t =
      exp (ouBrownianClockInverse t:ℝ)*p (ouBrownianClockInverse t) := rfl

/-- At every strictly compatible top-block boundary, the finite OU
disintegration kernel becomes the exact parabolic Hermite kernel with
the single highest lower path as its wall. -/
theorem map_ouOrderedBridgeWindowBlockKernel_eq_hermiteEdgeAvoidingBridgeIicKernel
    {N l k : ℕ} (e : (Fin 0 ⊕ Fin l) ⊕ Fin k ≃ Fin N)
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T) [LocallyCompactSpace (Iic T : Set ℝ≥0)] (n : ℕ)
    (x y : Fin N → ℝ) (w : (Fin 0 ⊕ Fin l) → C(ℝ≥0,ℝ)) (j₀ : Fin l)
    (hx : StrictAnti (fun i : Fin k ↦ x (e (.inr i))))
    (hy : StrictAnti (fun i : Fin k ↦ y (e (.inr i))))
    (h₀ : ∀ i : Fin k, w (.inr j₀) 0 < x (e (.inr i)))
    (h₁ : ∀ i : Fin k, w (.inr j₀) (hermiteEdgePhysicalDuration n T) < y (e (.inr i)))
    (hWall : ∀ j : Fin l, ∀ t ≤ hermiteEdgePhysicalDuration n T, w (.inr j) t ≤ w (.inr j₀) t) :
    (ouOrderedBridgeWindowBlockKernel e x y (ouBrownianClock_hermiteEdgePhysicalDuration_pos hT n) w).map
        (hermiteEdgeParabolicWindow a T n) =
      hermiteEdgeAvoidingBridgeIicKernel a hT n (hermiteEdgeParabolicBandParameters a T n
        (fun i ↦ x (e (.inr i))) (fun i ↦ y (e (.inr i)))
        (fun _ : Fin 1 ↦ w (.inr j₀)) (Fin.elim0 : BrownianBridgeFamily 0)) := by
  let S := hermiteEdgePhysicalDuration n T
  let hClock := ouBrownianClock_hermiteEdgePhysicalDuration_pos hT n
  let X (i : Fin k) := x (e (.inr i))
  let Y (i : Fin k) := y (e (.inr i))
  let lo (j : Fin l) := brownianToOUPathEquiv.symm (w (.inr j))
  let up : BrownianBridgeFamily 0 := Fin.elim0
  let B := hermiteEdgeParabolicWindow (k := k) a T n
  let g := MeasurableEquiv.piCongrRight (fun _ : Fin k ↦ brownianToOUPathEquiv)
  let p : BrownianBridgeBandParameters k 1 0 :=
    (X,fun i ↦ exp (S:ℝ)*Y i,fun _ ↦ lo j₀,up)
  have mB : Measurable B := measurable_hermiteEdgeParabolicWindow a T n
  have hLo (j : Fin l) (t : ℝ≥0) (ht : t ≤ ouBrownianClock S) : lo j t ≤ lo j₀ t := by
    have hs : ouBrownianClockInverse t ≤ S := ouBrownianClock_strictMono.le_iff_le.mp (by
      rwa [ouBrownianClock_apply_inverse])
    unfold lo
    simp only [brownianToOUPathEquiv_symm_apply]
    exact mul_le_mul_of_nonneg_left (hWall j _ hs) (exp_nonneg _)
  have hDom := brownianAvoidingBridgeFamilyKernel_eq_dominant_walls 1 hClock X
    (fun i ↦ exp (S:ℝ)*Y i) lo up (fun _ : Fin 1 ↦ j₀) (id : Fin 0 → Fin 0)
    (fun j ↦ ⟨0,hLo j⟩) (fun j ↦ j.elim0)
  have hAccept : 0 < brownianBridgeFamilyReferenceKernel 1 hClock p
      (brownianBridgeBandEvent (ouBrownianClock S) p.2.2.1 p.2.2.2) := by
    have hz : ouBrownianClockInverse 0 = 0 := by
      simpa only [ouBrownianClock_zero] using ouBrownianClockInverse_apply_clock 0
    refine brownianBridgeFamilyReferenceKernel_band_pos_above (by norm_num) hClock p hx
      (fun i j hij ↦ mul_lt_mul_of_pos_left (hy hij) (exp_pos _)) ?_ ?_
    · intro i j
      change brownianToOUPathEquiv.symm (w (.inr j₀)) 0 < X i
      simpa only [brownianToOUPathEquiv_symm_apply,hz,NNReal.coe_zero,exp_zero,one_mul] using h₀ i
    · intro i j
      change brownianToOUPathEquiv.symm (w (.inr j₀)) (ouBrownianClock S) < exp (S:ℝ)*Y i
      rw [brownianToOUPathEquiv_symm_apply,ouBrownianClockInverse_apply_clock]
      exact mul_lt_mul_of_pos_left (h₁ i) (exp_pos _)
  have hK : ouOrderedBridgeWindowBlockKernel e x y hClock w =
      (brownianAvoidingBridgeFamilyKernel 1 hClock (X,fun i ↦ exp (S:ℝ)*Y i,lo,up)).map g := by
    unfold ouOrderedBridgeWindowBlockKernel
    rw [Kernel.comap_apply,Kernel.map_apply _ g.measurable]
    rw [brownianBridgeBlockKernel_apply]
    have hUp : (fun i : Fin 0 ↦ brownianToOUPathEquiv.symm (w (.inl i))) = up := by
      funext i
      exact i.elim0
    change (brownianAvoidingBridgeFamilyKernel 1 hClock (X,fun i ↦ exp (S:ℝ)*Y i,lo,
      fun i ↦ brownianToOUPathEquiv.symm (w (.inl i)))).map g = _
    rw [hUp]
  rw [hK,hDom,Measure.map_map mB g.measurable]
  have hUp : (fun i : Fin 0 ↦ brownianToOUPathEquiv.symm (Fin.elim0 i)) = up := by
    funext i
    exact i.elim0
  have h := map_brownianAvoidingBridgeFamilyKernel_eq_hermiteEdgeAvoidingBridgeIicKernel a hT n X Y
    (fun _ : Fin 1 ↦ w (.inr j₀)) (Fin.elim0 : BrownianBridgeFamily 0) (by
      change 0 < brownianBridgeFamilyReferenceKernel 1 hClock
        (X,fun i ↦ exp (S:ℝ)*Y i,fun _ : Fin 1 ↦ lo j₀,fun i : Fin 0 ↦ brownianToOUPathEquiv.symm (Fin.elim0 i))
        (brownianBridgeBandEvent (ouBrownianClock S) (fun _ : Fin 1 ↦ lo j₀)
          (fun i : Fin 0 ↦ brownianToOUPathEquiv.symm (Fin.elim0 i)))
      rwa [hUp])
  simp only at h
  rw [hUp] at h
  exact h

end HalfSpaceKPZ.Polymer
