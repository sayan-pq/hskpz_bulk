module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeBlockResampling
public import HalfSpaceKPZ.Probability.BrownianCompactBandBlockResampling
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Soft bridge kernels with exterior-dependent endpoints -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

abbrev BrownianBridgeEndpointPair (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

private def endpointReferenceParameters {n : ℕ} (p : BrownianBridgeEndpointPair n) :
    BrownianBridgeBandParameters n 0 0 :=
  (p.1,p.2,Fin.elim0,Fin.elim0)

private theorem measurable_endpointReferenceParameters (n : ℕ) :
    Measurable (endpointReferenceParameters (n := n)) :=
  measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))

private def brownianEndpointFamilyReferenceKernel (n : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (BrownianBridgeEndpointPair n) (BrownianBridgeFamily n) :=
  (brownianBridgeFamilyReferenceKernel σ hT).comap _ (measurable_endpointReferenceParameters n)

private instance (n : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (brownianEndpointFamilyReferenceKernel n σ hT) := by
  unfold brownianEndpointFamilyReferenceKernel
  infer_instance

private theorem brownianEndpointFamilyReferenceKernel_apply (n : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeEndpointPair n) :
    brownianEndpointFamilyReferenceKernel n σ hT p =
      Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure σ T (p.1 i) (p.2 i)) := by
  rw [brownianEndpointFamilyReferenceKernel,Kernel.comap_apply,brownianBridgeFamilyReferenceKernel_apply_pi]
  rfl

/-- The full soft window is a Markov kernel in its endpoint vectors. -/
def brownianSoftBridgeWindowKernel (n : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) :
    Kernel (BrownianBridgeEndpointPair (n+1)) (BrownianBridgeFamily (n+1)) :=
  normalizedWeightedKernel (brownianEndpointFamilyReferenceKernel (n+1) σ hT)
    (fun p ↦ brownianSoftBridgeChainWeight T H p.2)

theorem brownianSoftBridgeWindowKernel_apply (n : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (p : BrownianBridgeEndpointPair (n+1)) :
    brownianSoftBridgeWindowKernel n σ hT H p = brownianSoftBridgeWindowLaw T H σ p.1 p.2 := by
  unfold brownianSoftBridgeWindowKernel
  have mW : Measurable (fun p : BrownianBridgeEndpointPair (n+1) × BrownianBridgeFamily (n+1) ↦
      brownianSoftBridgeChainWeight T H p.2) :=
    (measurable_brownianSoftBridgeChainWeight T H).comp measurable_snd
  rw [normalizedWeightedKernel_apply_eq_smul _ mW]
  unfold brownianSoftBridgeWindowLaw
  rw [brownianEndpointFamilyReferenceKernel_apply]

theorem isMarkovKernel_brownianSoftBridgeWindowKernel (n : ℕ) (σ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) :
    IsMarkovKernel (brownianSoftBridgeWindowKernel n σ hT H) := by
  unfold brownianSoftBridgeWindowKernel
  apply isMarkovKernel_normalizedWeightedKernel _
    ((measurable_brownianSoftBridgeChainWeight T H).comp measurable_snd)
  · intro p
    unfold brownianSoftBridgeChainWeight consecutiveGridProduct
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      (brownianSoftBridgeInteraction_pos T H _ _).ne')
  · intro p
    unfold brownianSoftBridgeChainWeight consecutiveGridProduct
    exact Finset.prod_le_one fun _ _ ↦ brownianSoftBridgeInteraction_le_one T H hH _ _

private def brownianSoftTopBlockEndpoints (m l : ℕ)
    (p : BrownianBridgeEndpointPair ((m+1)+(l+1)) × BrownianBridgeFamily (l+1)) :
    BrownianBridgeEndpointPair (m+1) :=
  (fun i ↦ p.1.1 (Fin.castAdd (l+1) i),fun i ↦ p.1.2 (Fin.castAdd (l+1) i))

private theorem measurable_brownianSoftTopBlockEndpoints (m l : ℕ) :
    Measurable (brownianSoftTopBlockEndpoints m l) :=
  (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst.fst).prodMk
    (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst.snd)

private def brownianSoftTopBlockReference (m l : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (BrownianBridgeEndpointPair ((m+1)+(l+1)) × BrownianBridgeFamily (l+1))
      (BrownianBridgeFamily (m+1)) :=
  (brownianEndpointFamilyReferenceKernel (m+1) σ hT).comap _ (measurable_brownianSoftTopBlockEndpoints m l)

private instance (m l : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (brownianSoftTopBlockReference m l σ hT) := by
  unfold brownianSoftTopBlockReference
  infer_instance

private theorem measurable_brownianSoftTopBlockStateWeight (m l : ℕ) (T : ℝ≥0) (H : C(ℝ,ℝ)) :
    Measurable (fun p : (BrownianBridgeEndpointPair ((m+1)+(l+1)) × BrownianBridgeFamily (l+1)) ×
      BrownianBridgeFamily (m+1) ↦ brownianSoftBridgeTopBlockWeight T H (p.1.2,p.2)) :=
  (measurable_brownianSoftBridgeTopBlockWeight T H).comp (measurable_fst.snd.prodMk measurable_snd)

/-- Conditional top-block resampling as a kernel jointly in the original
endpoint vectors and the lower-path complement. -/
def brownianSoftTopBlockStateKernel (m l : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) :
    Kernel (BrownianBridgeEndpointPair ((m+1)+(l+1)) × BrownianBridgeFamily (l+1))
      (BrownianBridgeFamily (m+1)) :=
  normalizedWeightedKernel (brownianSoftTopBlockReference m l σ hT)
    (fun p ↦ brownianSoftBridgeTopBlockWeight T H (p.1.2,p.2))

theorem isMarkovKernel_brownianSoftTopBlockStateKernel (m l : ℕ) (σ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) :
    IsMarkovKernel (brownianSoftTopBlockStateKernel m l σ hT H) := by
  unfold brownianSoftTopBlockStateKernel
  exact isMarkovKernel_normalizedWeightedKernel _ (measurable_brownianSoftTopBlockStateWeight m l T H)
    (fun p ↦ brownianSoftBridgeTopBlockWeight_pos T H (p.1.2,p.2))
    (fun p ↦ brownianSoftBridgeTopBlockWeight_le_one T H hH (p.1.2,p.2))

theorem brownianSoftTopBlockStateKernel_apply (m l : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (p : BrownianBridgeEndpointPair ((m+1)+(l+1))) (w : BrownianBridgeFamily (l+1)) :
    brownianSoftTopBlockStateKernel m l σ hT H (p,w) =
      brownianSoftBridgeTopBlockKernel (m := m) (l := l) T H σ p.1 p.2 w := by
  unfold brownianSoftTopBlockStateKernel brownianSoftBridgeTopBlockKernel
  rw [normalizedWeightedKernel_apply _ (measurable_brownianSoftTopBlockStateWeight m l T H),
    normalizedWeightedSectionKernel_apply _ (measurable_brownianSoftBridgeTopBlockWeight T H),
    brownianSoftTopBlockReference,Kernel.comap_apply,brownianEndpointFamilyReferenceKernel_apply]
  rfl

/-- A full soft bridge law conditional on an outer observation also
resamples its top block conditional on the remaining paths. -/
theorem brownianSoftBridgeWindowKernel_nested_topBlock {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (m l : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (r : X → BrownianBridgeEndpointPair ((m+1)+(l+1))) (mr : Measurable r) :
    let F := (brownianSoftBridgeWindowKernel ((m+1)+l) σ hT H).comap r mr
    let G := F.map (brownianSoftBridgeTopBlockCoordinates m l)
    let K := (brownianSoftTopBlockStateKernel m l σ hT H).comap (Prod.map r id) (mr.prodMap measurable_id)
    let ρ := (ν ⊗ₘ G).map MeasurableEquiv.prodAssoc.symm
    ρ = ρ.fst ⊗ₘ K := by
  let E := brownianSoftBridgeTopBlockCoordinates m l
  let F := (brownianSoftBridgeWindowKernel ((m+1)+l) σ hT H).comap r mr
  let G := F.map E
  let K := (brownianSoftTopBlockStateKernel m l σ hT H).comap (Prod.map r id) (mr.prodMap measurable_id)
  let _ := isMarkovKernel_brownianSoftBridgeWindowKernel ((m+1)+l) σ hT H hH
  let _ : IsMarkovKernel G := Kernel.IsMarkovKernel.map _ E.measurable
  let _ := isMarkovKernel_brownianSoftTopBlockStateKernel m l σ hT H hH
  let _ : IsMarkovKernel K := by unfold K; infer_instance
  refine compProd_assoc_of_ae_fiber_sections ν G K (ae_of_all _ fun x ↦ ?_)
  have hK : Kernel.sectR K x = brownianSoftBridgeTopBlockKernel (m := m) (l := l) T H σ (r x).1 (r x).2 := by
    ext w S mS
    rw [Kernel.sectR_apply,show K (x,w) = _ from Kernel.comap_apply _ _ _,brownianSoftTopBlockStateKernel_apply]
    rfl
  rw [hK,Kernel.map_apply _ E.measurable,Kernel.comap_apply,brownianSoftBridgeWindowKernel_apply]
  exact brownianSoftBridgeWindowLaw_topBlock_resampling T H hH σ _ _


private theorem brownianSoftTopBlockStateKernel_eq_extend_restrict (m l : ℕ) (σ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (p : BrownianBridgeEndpointPair ((m+1)+(l+1)))
    (w : BrownianBridgeFamily (l+1)) :
    brownianSoftTopBlockStateKernel m l σ hT H (p,w) =
      brownianSoftTopBlockStateKernel m l σ hT H (p,brownianBridgeWindowExtend T
        (brownianBridgeWindowRestrict T w)) := by
  let w' := brownianBridgeWindowExtend T (brownianBridgeWindowRestrict T w)
  let R := brownianSoftTopBlockReference m l σ hT
  have hR : R (p,w) = R (p,w') := rfl
  have hW (f : BrownianBridgeFamily (m+1)) :
      brownianSoftBridgeTopBlockWeight T H (w,f) = brownianSoftBridgeTopBlockWeight T H (w',f) := by
    unfold brownianSoftBridgeTopBlockWeight brownianSoftBridgeInteraction bridgeSoftWeight
    congr 4
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have hyt : y.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 hy.2
    change H (w 0 y.toNNReal-f (Fin.last m) y.toNNReal) = H (w' 0 y.toNNReal-f (Fin.last m) y.toNNReal)
    rw [brownianBridgeWindowExtend_restrict_eqOn T w 0 hyt]
  simp only [brownianSoftTopBlockStateKernel,normalizedWeightedKernel_apply _
    (measurable_brownianSoftTopBlockStateWeight m l T H)]
  change (R (p,w)).withDensity (fun f ↦ (∫⁻ z, brownianSoftBridgeTopBlockWeight T H (w,z) ∂R (p,w))⁻¹ *
    brownianSoftBridgeTopBlockWeight T H (w,f)) =
      (R (p,w')).withDensity (fun f ↦ (∫⁻ z, brownianSoftBridgeTopBlockWeight T H (w',z) ∂R (p,w'))⁻¹ *
        brownianSoftBridgeTopBlockWeight T H (w',f))
  simp only [hR,hW]

/-- Conditional top-block bridge kernel given original endpoint data
and lower paths only on the compact window. -/
def brownianSoftTopBlockCompactKernel {X : Type*} [MeasurableSpace X]
    (m l : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (r : X → BrownianBridgeEndpointPair ((m+1)+(l+1))) (mr : Measurable r) :
    Kernel (X × (Fin (l+1) → C(Iic T,ℝ))) (Fin (m+1) → C(Iic T,ℝ)) :=
  ((brownianSoftTopBlockStateKernel m l σ hT H).comap
    (Prod.map r (brownianBridgeWindowExtend T)) (mr.prodMap (measurable_brownianBridgeWindowExtend T))).map
      (brownianBridgeWindowRestrict T)

theorem brownianSoftTopBlockCompactKernel_apply {X : Type*} [MeasurableSpace X]
    (m l : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (r : X → BrownianBridgeEndpointPair ((m+1)+(l+1))) (mr : Measurable r)
    (p : X × (Fin (l+1) → C(Iic T,ℝ))) :
    brownianSoftTopBlockCompactKernel m l σ hT H r mr p =
      (brownianSoftTopBlockStateKernel m l σ hT H (r p.1,brownianBridgeWindowExtend T p.2)).map
        (brownianBridgeWindowRestrict T) := by
  rw [brownianSoftTopBlockCompactKernel,Kernel.map_apply _ (measurable_brownianBridgeWindowRestrict T),
    Kernel.comap_apply]
  rfl

theorem isMarkovKernel_brownianSoftTopBlockCompactKernel {X : Type*} [MeasurableSpace X]
    (m l : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (r : X → BrownianBridgeEndpointPair ((m+1)+(l+1))) (mr : Measurable r) :
    IsMarkovKernel (brownianSoftTopBlockCompactKernel m l σ hT H r mr) := by
  let _ := isMarkovKernel_brownianSoftTopBlockStateKernel m l σ hT H hH
  unfold brownianSoftTopBlockCompactKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_brownianBridgeWindowRestrict T)

/-- A conditional full-vector soft bridge law on a compact window
implies the compact top-block law conditional on its lower complement. -/
theorem brownianSoftBridgeWindowKernel_nested_topBlock_compact {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (m l : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (r : X → BrownianBridgeEndpointPair ((m+1)+(l+1))) (mr : Measurable r) :
    let F := ((brownianSoftBridgeWindowKernel ((m+1)+l) σ hT H).comap r mr).map
      (brownianBridgeWindowRestrict T)
    let ρ := (ν ⊗ₘ F).map (fun p ↦ ((p.1,fun i : Fin (l+1) ↦ p.2 (Fin.natAdd (m+1) i)),
      fun j : Fin (m+1) ↦ p.2 (Fin.castAdd (l+1) j)))
    ρ = ρ.fst ⊗ₘ brownianSoftTopBlockCompactKernel m l σ hT H r mr := by
  let E := brownianSoftBridgeTopBlockCoordinates m l
  let F := (brownianSoftBridgeWindowKernel ((m+1)+l) σ hT H).comap r mr
  let K := (brownianSoftTopBlockStateKernel m l σ hT H).comap (Prod.map r id) (mr.prodMap measurable_id)
  let P : X × BrownianBridgeFamily (l+1) → X × (Fin (l+1) → C(Iic T,ℝ)) :=
    Prod.map id (brownianBridgeWindowRestrict T)
  let Q : BrownianBridgeFamily (m+1) → Fin (m+1) → C(Iic T,ℝ) := brownianBridgeWindowRestrict T
  let J := brownianSoftTopBlockCompactKernel m l σ hT H r mr
  let S : X × BrownianBridgeFamily ((m+1)+(l+1)) → (X × BrownianBridgeFamily (l+1)) ×
      BrownianBridgeFamily (m+1) := MeasurableEquiv.prodAssoc.symm ∘ (Prod.map id E)
  let Sc : X × (Fin ((m+1)+(l+1)) → C(Iic T,ℝ)) → (X × (Fin (l+1) → C(Iic T,ℝ))) ×
      (Fin (m+1) → C(Iic T,ℝ)) :=
    fun p ↦ ((p.1,fun i ↦ p.2 (Fin.natAdd (m+1) i)),fun j ↦ p.2 (Fin.castAdd (l+1) j))
  let _ := isMarkovKernel_brownianSoftBridgeWindowKernel ((m+1)+l) σ hT H hH
  let _ := isMarkovKernel_brownianSoftTopBlockStateKernel m l σ hT H hH
  let _ : IsMarkovKernel K := by unfold K; infer_instance
  have mP : Measurable P := measurable_id.prodMap (measurable_brownianBridgeWindowRestrict T)
  have mQ : Measurable Q := measurable_brownianBridgeWindowRestrict T
  have mS : Measurable S :=
    MeasurableEquiv.prodAssoc.symm.measurable.comp (measurable_id.prodMap E.measurable)
  have mSc : Measurable Sc := (measurable_fst.prodMk (Measurable.of_eval fun i ↦
    (measurable_pi_apply (Fin.natAdd (m+1) i)).comp measurable_snd)).prodMk
      (Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.castAdd (l+1) i)).comp measurable_snd)
  let _ : IsMarkovKernel J := by
    unfold J brownianSoftTopBlockCompactKernel
    exact Kernel.IsMarkovKernel.map _ mQ
  let ρ := (ν ⊗ₘ F).map S
  have hρ : ρ = ρ.fst ⊗ₘ K := by
    have h := brownianSoftBridgeWindowKernel_nested_topBlock ν m l σ hT H hH r mr
    dsimp only at h
    change (ν ⊗ₘ F.map E).map MeasurableEquiv.prodAssoc.symm =
      ((ν ⊗ₘ F.map E).map MeasurableEquiv.prodAssoc.symm).fst ⊗ₘ K at h
    rw [Measure.compProd_map E.measurable,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap E.measurable)] at h
    exact h
  have hJ (x : X × BrownianBridgeFamily (l+1)) : K.map Q x = J (P x) := by
    rw [Kernel.map_apply _ mQ]
    unfold K J brownianSoftTopBlockCompactKernel
    rw [Kernel.map_apply _ mQ,Kernel.comap_apply,Kernel.comap_apply]
    exact congrArg (Measure.map Q) (brownianSoftTopBlockStateKernel_eq_extend_restrict m l σ hT H (r x.1) x.2)
  have hPush : ρ.map (Prod.map P Q) = (ρ.fst.map P) ⊗ₘ J := by
    conv_lhs => rw [hρ]
    ext A mA
    rw [Measure.map_apply (mP.prodMap mQ) mA,Measure.compProd_apply ((mP.prodMap mQ) mA),
      Measure.compProd_apply mA,lintegral_map (Kernel.measurable_kernel_prodMk_left mA) mP]
    apply lintegral_congr fun x ↦ ?_
    rw [← hJ,Kernel.map_apply' _ mQ _ (measurable_prodMk_left mA)]
    rfl
  have hParent : (ν ⊗ₘ F.map (brownianBridgeWindowRestrict T)).map Sc = ρ.map (Prod.map P Q) := by
    unfold ρ
    rw [Measure.compProd_map (measurable_brownianBridgeWindowRestrict T),
      Measure.map_map mSc (measurable_id.prodMap (measurable_brownianBridgeWindowRestrict T)),
      Measure.map_map (mP.prodMap mQ) mS]
    rfl
  change (ν ⊗ₘ F.map (brownianBridgeWindowRestrict T)).map Sc =
    ((ν ⊗ₘ F.map (brownianBridgeWindowRestrict T)).map Sc).fst ⊗ₘ J
  rw [hParent,hPush,Measure.fst_compProd]

end HalfSpaceKPZ
