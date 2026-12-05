module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeHardLimit
import HalfSpaceKPZ.Probability.PrefixProductLaws
import HalfSpaceKPZ.Probability.ConsecutiveGridSplit
import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Scalar conditional resampling inside a soft two-curve window -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Pinned scalar endpoints, the upper curve, and the lower curve. -/
abbrev BrownianSoftTwoWallData := (ℝ × ℝ) × C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)

private def scalarBridgeBandParameters (p : BrownianSoftTwoWallData) : BrownianBridgeBandParameters 1 0 0 :=
  (fun _ ↦ p.1.1,fun _ ↦ p.1.2,Fin.elim0,Fin.elim0)

private theorem measurable_scalarBridgeBandParameters : Measurable scalarBridgeBandParameters :=
  (Measurable.of_eval fun _ ↦ measurable_fst.fst).prodMk
    ((Measurable.of_eval fun _ ↦ measurable_fst.snd).prodMk measurable_const)

private def brownianSoftTwoWallReference (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel BrownianSoftTwoWallData C(ℝ≥0,ℝ) :=
  ((brownianBridgeFamilyReferenceKernel σ hT).comap scalarBridgeBandParameters
    measurable_scalarBridgeBandParameters).map (fun p ↦ p 0)

private instance (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) : IsMarkovKernel (brownianSoftTwoWallReference σ hT) := by
  unfold brownianSoftTwoWallReference
  exact Kernel.IsMarkovKernel.map _ (measurable_pi_apply 0)

private theorem brownianSoftTwoWallReference_apply (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianSoftTwoWallData) :
    brownianSoftTwoWallReference σ hT p = scaledBrownianBridgeReferenceMeasure σ T p.1.1 p.1.2 := by
  classical
  rw [brownianSoftTwoWallReference,Kernel.map_apply _ (measurable_pi_apply 0),Kernel.comap_apply,
    brownianBridgeFamilyReferenceKernel_apply_pi, Measure.pi_map_eval]
  simp [scalarBridgeBandParameters]

/-- The exponential soft interaction of a scalar path with its two neighbors. -/
@[expose] def brownianSoftTwoWallWeight (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianSoftTwoWallData) (q : C(ℝ≥0,ℝ)) : ℝ≥0∞ :=
  brownianSoftBridgeInteraction T H p.2.1 q * brownianSoftBridgeInteraction T H q p.2.2

theorem measurable_brownianSoftTwoWallWeight (T : ℝ≥0) (H : C(ℝ,ℝ)) :
    Measurable (fun p : BrownianSoftTwoWallData × C(ℝ≥0,ℝ) ↦ brownianSoftTwoWallWeight T H p.1 p.2) :=
  ((measurable_brownianSoftBridgeInteraction T H).comp (measurable_fst.snd.fst.prodMk measurable_snd)).mul
    ((measurable_brownianSoftBridgeInteraction T H).comp (measurable_snd.prodMk measurable_fst.snd.snd))

/-- The full-path scalar conditional law when both neighbors are observed. -/
def brownianSoftTwoWallKernel (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) :
    Kernel BrownianSoftTwoWallData C(ℝ≥0,ℝ) :=
  normalizedWeightedKernel (brownianSoftTwoWallReference σ hT)
    (fun p ↦ brownianSoftTwoWallWeight T H p.1 p.2)

theorem isMarkovKernel_brownianSoftTwoWallKernel (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (hH : ∀ x, 0 ≤ H x) : IsMarkovKernel (brownianSoftTwoWallKernel σ hT H) :=
  isMarkovKernel_normalizedWeightedKernel _ (measurable_brownianSoftTwoWallWeight T H)
    (fun _ ↦ ENNReal.mul_pos (brownianSoftBridgeInteraction_pos ..).ne'
      (brownianSoftBridgeInteraction_pos ..).ne')
    (fun _ ↦ mul_le_one' (brownianSoftBridgeInteraction_le_one T H hH _ _)
      (brownianSoftBridgeInteraction_le_one T H hH _ _))

theorem brownianSoftTwoWallKernel_apply (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (p : BrownianSoftTwoWallData) :
    let ν := scaledBrownianBridgeReferenceMeasure σ T p.1.1 p.1.2
    brownianSoftTwoWallKernel σ hT H p = ν.withDensity
      (fun w ↦ (∫⁻ q, brownianSoftTwoWallWeight T H p q ∂ν)⁻¹ * brownianSoftTwoWallWeight T H p w) := by
  dsimp only [brownianSoftTwoWallKernel]
  rw [normalizedWeightedKernel_apply (brownianSoftTwoWallReference σ hT)
    (measurable_brownianSoftTwoWallWeight T H),brownianSoftTwoWallReference_apply]

@[expose] def twoWallBottomParameters (p : BrownianBridgeBandParameters 2 1 0)
    (u : C(ℝ≥0,ℝ)) : BrownianSoftTwoWallData := ((p.1 1,p.2.1 1),u,p.2.2.1 0)

theorem measurable_twoWallBottomParameters (p : BrownianBridgeBandParameters 2 1 0) :
    Measurable (twoWallBottomParameters p) :=
  measurable_const.prodMk (measurable_id.prodMk measurable_const)

set_option maxHeartbeats 600000 in
/-- The full top-two bridge tilt disintegrates into the top path marginal and
the exact scalar two-wall bottom kernel. -/
theorem brownianSoftTwoLineBandLaw_bottom_conditional (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (p : BrownianBridgeBandParameters 2 1 0) :
    let L := (brownianSoftBridgeBandTopProbability 1 σ T H hH p).toMeasure.map
      (fun q : BrownianBridgeFamily 2 ↦ (q 0,q 1))
    L = L.fst ⊗ₘ (brownianSoftTwoWallKernel σ hT H).comap (twoWallBottomParameters p)
      (measurable_twoWallBottomParameters p) := by
  let P := C(ℝ≥0,ℝ)
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ P)
  let ν (i : Fin 2) := scaledBrownianBridgeReferenceMeasure σ T (p.1 i) (p.2.1 i)
  let R := brownianBridgeFamilyReferenceKernel σ hT p
  let J := twoWallBottomParameters p
  have mJ : Measurable J := measurable_twoWallBottomParameters p
  let g (q : P × P) := brownianSoftTwoWallWeight T H (J q.1) q.2
  have mg : Measurable g := (measurable_brownianSoftTwoWallWeight T H).comp
    ((mJ.comp measurable_fst).prodMk measurable_snd)
  have hPos (q) : 0 < g q := ENNReal.mul_pos (brownianSoftBridgeInteraction_pos ..).ne'
    (brownianSoftBridgeInteraction_pos ..).ne'
  have hBound (q) : g q ≤ 1 := mul_le_one' (brownianSoftBridgeInteraction_le_one T H hH _ _)
    (brownianSoftBridgeInteraction_le_one T H hH _ _)
  let W := fun q : BrownianBridgeFamily 2 ↦ brownianSoftBridgeTopBlockWeight T H (p.2.2.1,q)
  have hWeight (q : BrownianBridgeFamily 2) : W q = g (e q) := by
    simp only [W,brownianSoftBridgeTopBlockWeight,brownianSoftBridgeChainWeight,
      consecutiveGridProduct,Fin.prod_univ_one,Fin.castSucc_zero,Fin.succ_zero_eq_one]
    rfl
  have hR : R.map e = (ν 0).prod (ν 1) := by
    rw [show R = Measure.pi ν from brownianBridgeFamilyReferenceKernel_apply_pi σ hT p]
    exact (measurePreserving_piFinTwo ν).map_eq
  have hMass : ∫⁻ q, W q ∂R = (((ν 0).prod (ν 1)).withDensity g) univ := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← hR,lintegral_map mg e.measurable]
    exact lintegral_congr hWeight
  have hMap : (brownianSoftBridgeBandTopProbability 1 σ T H hH p).toMeasure.map e =
      ((((ν 0).prod (ν 1)).withDensity g) univ)⁻¹ • ((ν 0).prod (ν 1)).withDensity g := by
    rw [brownianSoftBridgeBandTopProbability_toMeasure 1 σ hT H hH p]
    change ((∫⁻ q, W q ∂R)⁻¹ • R.withDensity W).map e = _
    rw [Measure.map_smul _ e.measurable.aemeasurable,
      map_withDensity_comp_eq e.measurable hR mg (fun q ↦ (hWeight q).symm),hMass]
  let K := (brownianSoftTwoWallKernel σ hT H).comap J mJ
  have hK : normalizedWeightedSectionKernel (ν 1) g = K := by
    ext u : 1
    rw [normalizedWeightedSectionKernel_apply _ mg,Kernel.comap_apply,brownianSoftTwoWallKernel_apply]
    rfl
  let L := (brownianSoftBridgeBandTopProbability 1 σ T H hH p).toMeasure.map e
  change L = L.fst ⊗ₘ K
  dsimp only [L]
  rw [hMap,← hK]
  simpa only [one_mul] using normalized_weightedProduct_eq_fst_compProd (ν 0) (ν 1)
    (fun _ ↦ (1:ℝ≥0∞)) measurable_const mg hPos hBound

@[expose] def scalarBridgeWindowRestrict (T : ℝ≥0) (f : C(ℝ≥0,ℝ)) : C(Iic T,ℝ) :=
  f.restrict (Iic T)

theorem measurable_scalarBridgeWindowRestrict (T : ℝ≥0) :
    Measurable (scalarBridgeWindowRestrict T) :=
  (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable

/-- Extend the compact wall constantly to the right. -/
@[expose] def scalarBridgeWindowExtend (T : ℝ≥0) (f : C(Iic T,ℝ)) : C(ℝ≥0,ℝ) :=
  brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ f) 0

theorem measurable_scalarBridgeWindowExtend (T : ℝ≥0) : Measurable (scalarBridgeWindowExtend T) :=
  (measurable_pi_apply 0).comp ((measurable_brownianBridgeWindowExtend T).comp
    (Measurable.of_eval fun _ ↦ measurable_id))

private theorem softInteraction_eq_of_eqOn {T : ℝ≥0} (H : C(ℝ,ℝ))
    {u u' l l' : C(ℝ≥0,ℝ)} (hu : EqOn u u' (Iic T)) (hl : EqOn l l' (Iic T)) :
    brownianSoftBridgeInteraction T H u l = brownianSoftBridgeInteraction T H u' l' := by
  unfold brownianSoftBridgeInteraction bridgeSoftWeight
  apply congrArg (fun v : ℝ ↦ ENNReal.ofReal (Real.exp (-v)))
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  have hvt : v.toNNReal ≤ T := by exact_mod_cast (Real.coe_toNNReal _ hv.1).trans_le hv.2
  change H (l v.toNNReal-u v.toNNReal) = H (l' v.toNNReal-u' v.toNNReal)
  rw [hu hvt,hl hvt]

/-- Two compact walls and the scalar pinned endpoints. -/
abbrev BrownianSoftCompactTwoWallData (T : ℝ≥0) := (ℝ × ℝ) × C(Iic T,ℝ) × C(Iic T,ℝ)

private def twoWallCompactParameters (T : ℝ≥0) (p : BrownianSoftCompactTwoWallData T) :
    BrownianSoftTwoWallData :=
  (p.1,scalarBridgeWindowExtend T p.2.1,scalarBridgeWindowExtend T p.2.2)

private theorem measurable_twoWallCompactParameters (T : ℝ≥0) : Measurable (twoWallCompactParameters T) :=
  measurable_fst.prodMk (((measurable_scalarBridgeWindowExtend T).comp measurable_snd.fst).prodMk
    ((measurable_scalarBridgeWindowExtend T).comp measurable_snd.snd))

/-- The exact conditional scalar kernel on the compact window with two walls. -/
def brownianSoftCompactTwoWallKernel (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) :
    Kernel (BrownianSoftCompactTwoWallData T) C(Iic T,ℝ) :=
  ((brownianSoftTwoWallKernel σ hT H).comap (twoWallCompactParameters T)
    (measurable_twoWallCompactParameters T)).map (scalarBridgeWindowRestrict T)

theorem brownianSoftCompactTwoWallKernel_apply (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (p : BrownianSoftCompactTwoWallData T) :
    brownianSoftCompactTwoWallKernel σ hT H p =
      (brownianSoftTwoWallKernel σ hT H (p.1,scalarBridgeWindowExtend T p.2.1,
        scalarBridgeWindowExtend T p.2.2)).map (scalarBridgeWindowRestrict T) := by
  rw [brownianSoftCompactTwoWallKernel,Kernel.map_apply _ (measurable_scalarBridgeWindowRestrict T),
    Kernel.comap_apply]
  rfl

theorem isMarkovKernel_brownianSoftCompactTwoWallKernel (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (hH : ∀ x, 0 ≤ H x) : IsMarkovKernel (brownianSoftCompactTwoWallKernel σ hT H) := by
  let _ := isMarkovKernel_brownianSoftTwoWallKernel σ hT H hH
  unfold brownianSoftCompactTwoWallKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_scalarBridgeWindowRestrict T)

/-- The scalar kernel only uses the upper wall on the resampling window. -/
theorem brownianSoftTwoWallKernel_upper_restrict (σ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (a b : ℝ) (u l : C(ℝ≥0,ℝ)) :
    brownianSoftTwoWallKernel σ hT H ((a,b),u,l) =
      brownianSoftTwoWallKernel σ hT H ((a,b),scalarBridgeWindowExtend T (scalarBridgeWindowRestrict T u),l) := by
  have hW : brownianSoftTwoWallWeight T H ((a,b),u,l) =
      brownianSoftTwoWallWeight T H ((a,b),scalarBridgeWindowExtend T (scalarBridgeWindowRestrict T u),l) := by
    funext w
    unfold brownianSoftTwoWallWeight
    congr 1
    apply softInteraction_eq_of_eqOn H _ (fun _ _ ↦ rfl)
    exact brownianBridgeWindowExtend_restrict_eqOn T (fun _ : Fin 1 ↦ u) 0
  rw [brownianSoftTwoWallKernel_apply,brownianSoftTwoWallKernel_apply]
  dsimp only
  rw [hW]

/-- The compact top-two bridge draw, read as the upper and lower paths,
has the scalar two-wall redraw kernel conditional on the upper path. -/
theorem brownianSoftTwoLineCompactLaw_bottom_conditional (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (p : BrownianBridgeEndpointPair 2 × C(Iic T,ℝ)) :
    let L := (brownianSoftNearestLowerCompactKernel 1 σ hT H p).map
      (fun q : Fin 2 → C(Iic T,ℝ) ↦ (q 0,q 1))
    let J (u : C(Iic T,ℝ)) : BrownianSoftCompactTwoWallData T := ((p.1.1 1,p.1.2 1),u,p.2)
    L = L.fst ⊗ₘ (brownianSoftCompactTwoWallKernel σ hT H).comap J
      (measurable_const.prodMk (measurable_id.prodMk measurable_const)) := by
  let a := p.1.1 1
  let b := p.1.2 1
  let Q := brownianCompactOneLowerBandParameters 1 T p
  let ρ := (brownianSoftBridgeBandTopProbability 1 σ T H hH Q).toMeasure.map
    (fun q : BrownianBridgeFamily 2 ↦ (q 0,q 1))
  let J (u : C(Iic T,ℝ)) : BrownianSoftCompactTwoWallData T := ((a,b),u,p.2)
  have mJ : Measurable J := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  let F := (brownianSoftTwoWallKernel σ hT H).comap (twoWallBottomParameters Q)
    (measurable_twoWallBottomParameters Q)
  let G := (brownianSoftCompactTwoWallKernel σ hT H).comap J mJ
  let cut := scalarBridgeWindowRestrict T
  have mcut := measurable_scalarBridgeWindowRestrict T
  have hρ : ρ = ρ.fst ⊗ₘ F := brownianSoftTwoLineBandLaw_bottom_conditional σ hT H hH Q
  have hF (u) : F.map cut u = G (cut u) := by
    unfold F G
    rw [Kernel.map_apply _ mcut,Kernel.comap_apply,Kernel.comap_apply,brownianSoftCompactTwoWallKernel_apply]
    change (brownianSoftTwoWallKernel σ hT H ((a,b),u,scalarBridgeWindowExtend T p.2)).map cut = _
    exact congrArg (fun μ : Measure C(ℝ≥0,ℝ) ↦ μ.map cut)
      (brownianSoftTwoWallKernel_upper_restrict σ hT H a b u (scalarBridgeWindowExtend T p.2))
  let _ := isMarkovKernel_brownianSoftTwoWallKernel σ hT H hH
  let _ := isMarkovKernel_brownianSoftCompactTwoWallKernel σ hT H hH
  let _ : IsMarkovKernel F := by unfold F; infer_instance
  let _ : IsMarkovKernel G := by unfold G; infer_instance
  let _ : IsMarkovKernel (F.map cut) := Kernel.IsMarkovKernel.map _ mcut
  have hPush : ρ.map (Prod.map cut cut) = (ρ.fst.map cut) ⊗ₘ G := by
    conv_lhs => rw [hρ]
    have hComp : Prod.map cut cut =
        (fun q : C(ℝ≥0,ℝ) × C(Iic T,ℝ) ↦ (cut q.1,q.2)) ∘ Prod.map id cut := rfl
    have mProj : Measurable (fun q : C(ℝ≥0,ℝ) × C(Iic T,ℝ) ↦ (cut q.1,q.2)) :=
      (mcut.comp measurable_fst).prodMk measurable_snd
    rw [hComp,← Measure.map_map mProj (measurable_id.prodMap mcut),
      ← Measure.compProd_map mcut,map_compProd_keep_interior_of_factor ρ.fst mcut (F.map cut) G hF]
  have hL : (brownianSoftNearestLowerCompactKernel 1 σ hT H p).map
      (fun q : Fin 2 → C(Iic T,ℝ) ↦ (q 0,q 1)) = ρ.map (Prod.map cut cut) := by
    rw [brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map 1 σ hT H hH p,
      Measure.map_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
        (measurable_brownianBridgeWindowRestrict T)]
    unfold ρ
    rw [Measure.map_map (mcut.prodMap mcut) ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))]
    rfl
  change (brownianSoftNearestLowerCompactKernel 1 σ hT H p).map
      (fun q : Fin 2 → C(Iic T,ℝ) ↦ (q 0,q 1)) = _ ⊗ₘ G
  rw [hL,hPush,Measure.fst_compProd]

end HalfSpaceKPZ
