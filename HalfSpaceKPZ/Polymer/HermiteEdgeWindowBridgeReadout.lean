module

public import HalfSpaceKPZ.Polymer.HermiteEdgeTopBridgeTransport
public import HalfSpaceKPZ.Polymer.OUOrderedWindowPathLaw

/-! # Restricting the finite Hermite resampling identity to compact windows -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private theorem restrictBridgeFamily_surjective {k : ℕ} (T : ℝ≥0) :
    Function.Surjective (restrictBridgeFamily (k := k) T) := by
  intro f
  let d : C(ℝ≥0,Icc (0:ℝ) (T:ℝ)) :=
    ⟨fun t ↦ ⟨(min t T : ℝ≥0),NNReal.zero_le_coe,by exact_mod_cast min_le_right t T⟩,
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const)).subtype_mk _⟩
  refine ⟨fun i ↦ (f i).comp d,?_⟩
  funext i
  ext t
  have ht : (t.val).toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ t.property.1]
    exact t.property.2
  simp only [restrictBridgeFamily_apply,ContinuousMap.comp_apply]
  congr 1
  apply Subtype.ext
  change ((min t.val.toNNReal T : ℝ≥0):ℝ) = t.val
  rw [min_eq_left ht,Real.coe_toNNReal _ t.property.1]

/-- The Hermite edge kernel uses only the exterior barriers on its window. -/
theorem hermiteEdgeAvoidingBridgeIicKernel_eq_of_walls_eqOn {k l u : ℕ}
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T) [LocallyCompactSpace (Iic T : Set ℝ≥0)] (n : ℕ)
    (x y : Fin k → ℝ) (lo lo' : BrownianBridgeFamily l) (up up' : BrownianBridgeFamily u)
    (hL : ∀ j, EqOn (lo j) (lo' j) (Iic T))
    (hU : ∀ j, EqOn (up j) (up' j) (Iic T)) :
    hermiteEdgeAvoidingBridgeIicKernel a hT n (x,y,lo,up) =
      hermiteEdgeAvoidingBridgeIicKernel a hT n (x,y,lo',up') := by
  have hE : (compactBridgeBandEvent T lo up : Set (CompactBridgeFamily k T)) =
      compactBridgeBandEvent T lo' up' := by
    ext f
    obtain ⟨g,rfl⟩ := restrictBridgeFamily_surjective T f
    simp only [restrictBridgeFamily_mem_compactBand_iff,brownianBridgeBandEvent,mem_ofPred_eq]
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨h₁,fun i j t ht ↦ (hL j ht) ▸ h₂ i j t ht,fun i j t ht ↦ (hU j ht) ▸ h₃ i j t ht⟩
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨h₁,fun i j t ht ↦ (hL j ht).symm ▸ h₂ i j t ht,fun i j t ht ↦ (hU j ht).symm ▸ h₃ i j t ht⟩
  rw [hermiteEdgeAvoidingBridgeIicKernel_apply,hermiteEdgeAvoidingBridgeIicKernel_apply]
  unfold hermiteEdgeAvoidingBridgeIicLaw hermiteEdgeAvoidingBridgeLaw
  simpa only using congrArg (fun E : Set (CompactBridgeFamily k T) ↦
    ((((hermiteEdgeFreeParabolicBridgeBundleLaw a T n x y).toFiniteMeasure.restrict E).normalize.map
      (compactBridgeFamilyToIic T)).toMeasure)) hE

/-- The finite ordered OU kernel is supported on the ordered portions of its paths. -/
theorem ae_ouOrderedBridgeWindowKernel_strict_order {N : ℕ} {S : ℝ≥0} (hS : 0 < S)
    (x y : Fin N → ℝ) (hx : StrictAnti x) (hy : StrictAnti y) :
    ∀ᵐ p ∂ouOrderedBridgeWindowKernel N hS (x,y), ∀ t ≤ S, StrictAnti (fun i ↦ p i t) := by
  rw [ouOrderedBridgeWindowKernel_apply_of_strictAnti hS x y hx hy]
  let E : Set (BrownianBridgeFamily N) := {p | ∀ t ≤ S, StrictAnti (fun i ↦ p i t)}
  have hE : E = brownianBridgeBandEvent S (Fin.elim0 : BrownianBridgeFamily 0)
      (Fin.elim0 : BrownianBridgeFamily 0) := by
    ext p
    exact ⟨fun h ↦ ⟨fun i j hij t ht ↦ h t ht hij,fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩,
      fun h t ht i j hij ↦ h.1 i j hij t ht⟩
  have mE : MeasurableSet E := hE ▸ measurableSet_brownianBridgeBandEvent S _ _
  exact Measure.ae_smul_measure (ae_restrict_mem mE) _

/-- The first (k) ranks and their lower complement in a descending ensemble. -/
@[expose] def hermiteTopBridgeBlockIndex (k l : ℕ) :
    (Fin 0 ⊕ Fin l) ⊕ Fin k ≃ Fin (k+l) :=
  ((Equiv.emptySum (Fin 0) (Fin l)).sumCongr (Equiv.refl _)).trans
    ((Equiv.sumComm _ _).trans finSumFinEquiv)

@[simp] theorem hermiteTopBridgeBlockIndex_inside (k l : ℕ) (i : Fin k) :
    hermiteTopBridgeBlockIndex k l (.inr i) = Fin.castAdd l i := rfl

@[simp] theorem hermiteTopBridgeBlockIndex_lower (k l : ℕ) (j : Fin l) :
    hermiteTopBridgeBlockIndex k l (.inl (.inr j)) = Fin.natAdd k j := rfl

/-- A joint disintegration survives a measurable exterior readout whenever
the transported conditional measures depend only on that readout. -/
theorem map_joint_eq_compProd_of_section_transport
    {Z X Y X' Y' : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    (μ : Measure Z) [IsFiniteMeasure μ] (R : Z → X × Y) (mR : Measurable R)
    (K : Kernel X Y) [IsMarkovKernel K] (L : Kernel X' Y') [IsMarkovKernel L]
    (E : X → X') (I : Y → Y') (mE : Measurable E) (mI : Measurable I)
    (hR : μ.map R = (μ.map R).fst ⊗ₘ K)
    (hL : ∀ᵐ z ∂μ, (K (R z).1).map I = L (E (R z).1)) :
    μ.map (Prod.map E I ∘ R) = (μ.map (E ∘ Prod.fst ∘ R)) ⊗ₘ L := by
  let M : Measure (X × Y) := μ.map R
  have hf : M.fst = μ.map (Prod.fst ∘ R) := by
    change (μ.map R).map Prod.fst = _
    rw [Measure.map_map measurable_fst mR]
  ext Q mQ
  rw [← Measure.map_map (mE.prodMap mI) mR,← Measure.map_map mE (measurable_fst.comp mR),← hf]
  change M.map (Prod.map E I) Q = ((M.fst.map E) ⊗ₘ L) Q
  rw [Measure.map_apply (mE.prodMap mI) mQ]
  conv_lhs => rw [show M = M.fst ⊗ₘ K from hR]
  have f := Kernel.measurable_kernel_prodMk_left (κ := K) ((mE.prodMap mI) mQ)
  have g := Kernel.measurable_kernel_prodMk_left (κ := L) mQ
  -- Pulling both integrals back uses measurable scalar evaluations.
  rw [Measure.compProd_apply ((mE.prodMap mI) mQ),
    Measure.compProd_apply mQ,lintegral_map g mE,hf,lintegral_map f (measurable_fst.comp mR)]
  change _ = ∫⁻ z, ((fun x ↦ L x (Prod.mk x ⁻¹' Q)) ∘ E) z ∂μ.map (Prod.fst ∘ R)
  rw [lintegral_map (g.comp mE) (measurable_fst.comp mR)]
  apply lintegral_congr_ae
  filter_upwards [hL] with z hz
  change K (R z).1 (I ⁻¹' (Prod.mk (E (R z).1) ⁻¹' Q)) =
    L (E (R z).1) (Prod.mk (E (R z).1) ⁻¹' Q)
  rw [← hz,Measure.map_apply mI (measurable_prodMk_left mQ)]

/-- An outer mixture preserves an interior conditional identity when every
outer section uses the same kernel on the final exterior readout. -/
theorem map_compProd_eq_compProd_of_map_sections
    {Z W X Y : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Z) [IsFiniteMeasure ν] (K : Kernel Z W) [IsMarkovKernel K]
    (L : Kernel X Y) [IsMarkovKernel L] (E : Z × W → X) (I : W → Y)
    (mE : Measurable E) (mI : Measurable I)
    (h : ∀ᵐ z ∂ν, (K z).map (fun w ↦ (E (z,w),I w)) = ((K z).map (fun w ↦ E (z,w))) ⊗ₘ L) :
    (ν ⊗ₘ K).map (fun q ↦ (E q,I q.2)) = ((ν ⊗ₘ K).map E) ⊗ₘ L := by
  ext Q mQ
  have mP : Measurable (fun q : Z × W ↦ (E q,I q.2)) :=
    mE.prodMk (mI.comp measurable_snd)
  have f := Kernel.measurable_kernel_prodMk_left (κ := L) mQ
  rw [Measure.map_apply mP mQ,Measure.compProd_apply (mP mQ),Measure.compProd_apply mQ,
    lintegral_map f mE]
  change _ = ∫⁻ z, ((fun x ↦ L x (Prod.mk x ⁻¹' Q)) ∘ E) z ∂(ν ⊗ₘ K)
  rw [Measure.lintegral_compProd (f.comp mE)]
  apply lintegral_congr_ae
  filter_upwards [h] with z hz
  have mz : Measurable (fun w ↦ E (z,w)) := mE.comp measurable_prodMk_left
  have mIz := mz.prodMk mI
  have hQ := congrArg (fun θ : Measure (X × Y) ↦ θ Q) hz
  rw [Measure.map_apply mIz mQ,Measure.compProd_apply mQ,lintegral_map f mz] at hQ
  exact hQ

/-- A whole-window ordered OU bridge can be observed through any
measurable exterior readout retaining the top-block endpoints and the
highest lower wall on the window. The interior has the exact Hermite edge
resampling law at this readout. -/
theorem map_ouOrderedBridgeWindowKernel_top_block
    {Y : Type*} [MeasurableSpace Y] {N l k : ℕ} (e : (Fin 0 ⊕ Fin l) ⊕ Fin k ≃ Fin N)
    (j₀ : Fin l) (he : StrictMono (fun i : Fin k ↦ e (.inr i)))
    (hl : ∀ (j : Fin l) (i : Fin k), e (.inr i) < e (.inl (.inr j)))
    (hj : ∀ j : Fin l, e (.inl (.inr j₀)) ≤ e (.inl (.inr j)))
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T) [LocallyCompactSpace (Iic T : Set ℝ≥0)] (n : ℕ)
    (x y : Fin N → ℝ) (hx : StrictAnti x) (hy : StrictAnti y)
    (E : ((Fin 0 ⊕ Fin l) → C(ℝ≥0,ℝ)) → Y) (mE : Measurable E)
    (P : Y → BrownianBridgeBandParameters k 1 0) (mP : Measurable P)
    (hP : ∀ w, (∀ j : Fin l, w (.inr j) 0 = x (e (.inl (.inr j))) ∧
        w (.inr j) (hermiteEdgePhysicalDuration n T) = y (e (.inl (.inr j)))) →
      let p := hermiteEdgeParabolicBandParameters a T n
        (fun i ↦ x (e (.inr i))) (fun i ↦ y (e (.inr i)))
        (fun _ : Fin 1 ↦ w (.inr j₀)) (Fin.elim0 : BrownianBridgeFamily 0)
      (P (E w)).1 = p.1 ∧ (P (E w)).2.1 = p.2.1 ∧
        ∀ j, EqOn ((P (E w)).2.2.1 j) (p.2.2.1 j) (Iic T)) :
    let μ := ouOrderedBridgeWindowKernel N (hermiteEdgePhysicalDuration_pos hT n) (x,y)
    let R := brownianBridgeBlockCoordinates e
    let I := hermiteEdgeParabolicWindow (k := k) a T n
    let L := (hermiteEdgeAvoidingBridgeIicKernel a hT n).comap P mP
    μ.map (Prod.map E I ∘ R) = (μ.map (E ∘ Prod.fst ∘ R)) ⊗ₘ L := by
  intro μ R I L
  let S := hermiteEdgePhysicalDuration n T
  let hS := hermiteEdgePhysicalDuration_pos hT n
  let hClock := ouBrownianClock_hermiteEdgePhysicalDuration_pos hT n
  let K := ouOrderedBridgeWindowBlockKernel e x y hClock
  have hR : μ.map R = (μ.map R).fst ⊗ₘ K := by
    change (ouOrderedBridgeWindowKernel N hS (x,y)).map R = _
    unfold μ
    rw [ouOrderedBridgeWindowKernel_apply_of_strictAnti hS x y hx hy]
    exact ouOrderedBridgeWindow_block_resampling_eq e he (fun i ↦ i.elim0) hl x y hClock
  have hL : ∀ᵐ v ∂μ, (K (R v).1).map I = L (E (R v).1) := by
    change ∀ᵐ v ∂ouOrderedBridgeWindowKernel N hS (x,y), _
    filter_upwards [ae_ouOrderedBridgeWindowKernel_endpoints hS x y hx hy,
      ae_ouOrderedBridgeWindowKernel_strict_order hS x y hx hy] with v hv ho
    let w := (R v).1
    have hw (j : Fin l) : w (.inr j) = v (e (.inl (.inr j))) := rfl
    have h₀ (i : Fin k) : w (.inr j₀) 0 < x (e (.inr i)) := by
      rw [hw,← (hv (e (.inr i))).1]
      exact ho 0 zero_le (hl j₀ i)
    have h₁ (i : Fin k) : w (.inr j₀) S < y (e (.inr i)) := by
      rw [hw,← (hv (e (.inr i))).2]
      exact ho S le_rfl (hl j₀ i)
    have hWall (j : Fin l) (t : ℝ≥0) (ht : t ≤ S) : w (.inr j) t ≤ w (.inr j₀) t := by
      rw [hw,hw]
      exact (ho t ht).antitone (hj j)
    change (K w).map I = L (E w)
    rw [show L (E w) = hermiteEdgeAvoidingBridgeIicKernel a hT n (P (E w)) by
      exact Kernel.comap_apply _ _ _]
    unfold K I
    rw [map_ouOrderedBridgeWindowBlockKernel_eq_hermiteEdgeAvoidingBridgeIicKernel
      e a hT n x y w j₀ (fun _ _ hij ↦ hx (he hij)) (fun _ _ hij ↦ hy (he hij)) h₀ h₁ hWall]
    let p := hermiteEdgeParabolicBandParameters a T n
      (fun i ↦ x (e (.inr i))) (fun i ↦ y (e (.inr i)))
      (fun _ : Fin 1 ↦ w (.inr j₀)) (Fin.elim0 : BrownianBridgeFamily 0)
    obtain ⟨hX,hY,hWall⟩ := hP w (fun j ↦ by rw [hw]; exact hv _)
    have h := hermiteEdgeAvoidingBridgeIicKernel_eq_of_walls_eqOn a hT n p.1 p.2.1
      p.2.2.1 (P (E w)).2.2.1 p.2.2.2 (P (E w)).2.2.2
      (fun j ↦ (hWall j).symm) (fun j ↦ j.elim0)
    change hermiteEdgeAvoidingBridgeIicKernel a hT n p =
      hermiteEdgeAvoidingBridgeIicKernel a hT n (P (E w))
    rw [h,← hX,← hY]
  exact map_joint_eq_compProd_of_section_transport μ R R.measurable K L E I mE
    (measurable_hermiteEdgeParabolicWindow a T n) hR hL

end HalfSpaceKPZ.Polymer
