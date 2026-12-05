module

public import HalfSpaceKPZ.Probability.BrownianSoftTwoWallDisintegration
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeAcceptance
import HalfSpaceKPZ.Probability.ConsecutiveGridSplit
import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation
import HalfSpaceKPZ.Probability.PrefixProductLaws
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Scalar bottom-curve conditional law for a finite soft Gibbs block -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

/-- The bottom endpoints and adjacent walls in a prefix with at least two curves. -/
@[expose] def brownianSoftBandBottomParameters (m : ℕ) (p : BrownianBridgeBandParameters (m+2) 1 0)
    (u : BrownianBridgeFamily (m+1)) : BrownianSoftTwoWallData :=
  ((p.1 (Fin.last (m+1)),p.2.1 (Fin.last (m+1))),u (Fin.last m),p.2.2.1 0)

theorem measurable_brownianSoftBandBottomParameters (m : ℕ)
    (p : BrownianBridgeBandParameters (m+2) 1 0) : Measurable (brownianSoftBandBottomParameters m p) :=
  measurable_const.prodMk ((measurable_pi_apply _).prodMk measurable_const)

set_option maxHeartbeats 700000 in
/-- Given all higher paths, the bottom bridge in a finite soft Gibbs
prefix has the scalar two-wall law with its nearest neighbors. -/
theorem brownianSoftBridgeBandLaw_bottom_conditional (m : ℕ) (σ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (p : BrownianBridgeBandParameters (m+2) 1 0) :
    let L := (brownianSoftBridgeBandTopProbability (m+1) σ T H hH p).toMeasure.map
      (fun q : BrownianBridgeFamily (m+2) ↦ (Fin.init q,q (Fin.last (m+1))))
    L = L.fst ⊗ₘ (brownianSoftTwoWallKernel σ hT H).comap
      (brownianSoftBandBottomParameters m p) (measurable_brownianSoftBandBottomParameters m p) := by
  let P := C(ℝ≥0,ℝ)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+2) ↦ P) (Fin.last (m+1))).trans
    MeasurableEquiv.prodComm
  let ν (i : Fin (m+2)) := scaledBrownianBridgeReferenceMeasure σ T (p.1 i) (p.2.1 i)
  let R := brownianBridgeFamilyReferenceKernel σ hT p
  let μ := Measure.pi (fun i : Fin (m+1) ↦ ν i.castSucc)
  let J := brownianSoftBandBottomParameters m p
  have mJ : Measurable J := measurable_brownianSoftBandBottomParameters m p
  let f := brownianSoftBridgeChainWeight (n := m) T H
  let g (q : BrownianBridgeFamily (m+1) × P) := brownianSoftTwoWallWeight T H (J q.1) q.2
  have mg : Measurable g := (measurable_brownianSoftTwoWallWeight T H).comp
    ((mJ.comp measurable_fst).prodMk measurable_snd)
  have hPos (q) : 0 < g q := ENNReal.mul_pos (brownianSoftBridgeInteraction_pos ..).ne'
    (brownianSoftBridgeInteraction_pos ..).ne'
  have hBound (q) : g q ≤ 1 := mul_le_one' (brownianSoftBridgeInteraction_le_one T H hH _ _)
    (brownianSoftBridgeInteraction_le_one T H hH _ _)
  have hE (q : BrownianBridgeFamily (m+2)) : e q = (Fin.init q,q (Fin.last (m+1))) := by
    apply Prod.ext
    · funext i
      simp [e,MeasurableEquiv.piFinSuccAbove_apply,Fin.init]
      rfl
    · simp [e,MeasurableEquiv.piFinSuccAbove_apply]
      rfl
  let W := fun q : BrownianBridgeFamily (m+2) ↦ brownianSoftBridgeTopBlockWeight T H (p.2.2.1,q)
  have hWeight (q : BrownianBridgeFamily (m+2)) : W q = f (e q).1*g (e q) := by
    rw [hE]
    unfold W f g brownianSoftBridgeTopBlockWeight brownianSoftTwoWallWeight J brownianSoftBandBottomParameters
    rw [brownianSoftBridgeChainWeight,← Fin.snoc_init_self q,consecutiveGridProduct_snoc]
    simp only [Fin.init_snoc,Fin.snoc_last,brownianSoftBridgeChainWeight]
    exact mul_assoc _ _ _
  have hR : R.map e = μ.prod (ν (Fin.last (m+1))) := by
    rw [show R = Measure.pi ν from brownianBridgeFamilyReferenceKernel_apply_pi σ hT p]
    have h := (Measure.measurePreserving_swap.comp
      (measurePreserving_piFinSuccAbove ν (Fin.last (m+1)))).map_eq
    rw [show (e : BrownianBridgeFamily (m+2) → _) = Prod.swap ∘
      ⇑(Fin.snocEquiv (fun _ : Fin (m+2) ↦ P)).symm by
        funext q
        rw [hE]
        rfl]
    simpa [e,μ] using h
  have mW : Measurable (fun q : BrownianBridgeFamily (m+1) × P ↦ f q.1*g q) :=
    ((measurable_brownianSoftBridgeChainWeight T H).comp measurable_fst).mul mg
  have hMass : ∫⁻ q, W q ∂R = ((μ.prod (ν (Fin.last (m+1)))).withDensity
      (fun q ↦ f q.1*g q)) univ := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← hR,lintegral_map mW e.measurable]
    exact lintegral_congr hWeight
  let ρ := (μ.prod (ν (Fin.last (m+1)))).withDensity (fun q ↦ f q.1*g q)
  have hMap : (brownianSoftBridgeBandTopProbability (m+1) σ T H hH p).toMeasure.map e =
      (ρ univ)⁻¹ • ρ := by
    rw [brownianSoftBridgeBandTopProbability_toMeasure (m+1) σ hT H hH p]
    change ((∫⁻ q, W q ∂R)⁻¹ • R.withDensity W).map e = _
    rw [Measure.map_smul _ e.measurable.aemeasurable,
      map_withDensity_comp_eq e.measurable hR mW (fun q ↦ (hWeight q).symm),hMass]
  let K := (brownianSoftTwoWallKernel σ hT H).comap J mJ
  have hK : normalizedWeightedSectionKernel (ν (Fin.last (m+1))) g = K := by
    ext u : 1
    rw [normalizedWeightedSectionKernel_apply _ mg,Kernel.comap_apply,brownianSoftTwoWallKernel_apply]
    rfl
  simp_rw [← hE]
  change _ = ((brownianSoftBridgeBandTopProbability (m+1) σ T H hH p).toMeasure.map e).fst ⊗ₘ K
  rw [hMap,← hK]
  exact normalized_weightedProduct_eq_fst_compProd μ (ν (Fin.last (m+1))) f
    (measurable_brownianSoftBridgeChainWeight T H) mg hPos hBound

/-- Read the bottom endpoints and the directly adjacent compact walls. -/
@[expose] def brownianSoftCompactBottomParameters (m : ℕ) (T : ℝ≥0)
    (p : BrownianCompactOneLowerParameters (m+1) T) (u : Fin (m+1) → C(Iic T,ℝ)) :
    BrownianSoftCompactTwoWallData T :=
  ((p.1.1 (Fin.last (m+1)),p.1.2 (Fin.last (m+1))),u (Fin.last m),p.2)

theorem measurable_brownianSoftCompactBottomParameters (m : ℕ) (T : ℝ≥0)
    (p : BrownianCompactOneLowerParameters (m+1) T) :
    Measurable (brownianSoftCompactBottomParameters m T p) :=
  measurable_const.prodMk ((measurable_pi_apply _).prodMk measurable_const)

/-- The lowest curve in an arbitrary compact soft Gibbs prefix can be
redrawn from its exact scalar two-wall kernel given the higher curves. -/
theorem brownianSoftCompactLaw_bottom_conditional (m : ℕ) (σ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (p : BrownianCompactOneLowerParameters (m+1) T) :
    let L := (brownianSoftNearestLowerCompactKernel (m+1) σ hT H p).map
      (fun q : Fin (m+2) → C(Iic T,ℝ) ↦ (Fin.init q,q (Fin.last (m+1))))
    L = L.fst ⊗ₘ (brownianSoftCompactTwoWallKernel σ hT H).comap
      (brownianSoftCompactBottomParameters m T p) (measurable_brownianSoftCompactBottomParameters m T p) := by
  let U := BrownianBridgeFamily (m+1)
  let V := Fin (m+1) → C(Iic T,ℝ)
  let a := p.1.1 (Fin.last (m+1))
  let b := p.1.2 (Fin.last (m+1))
  let Q := brownianCompactOneLowerBandParameters (m+1) T p
  let split {X : Type} (q : Fin (m+2) → X) := (Fin.init q,q (Fin.last (m+1)))
  have mSplit {X : Type} [MeasurableSpace X] : Measurable (split (X := X)) :=
    (Measurable.of_eval fun (i : Fin (m+1)) ↦ measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply _)
  let ρ := (brownianSoftBridgeBandTopProbability (m+1) σ T H hH Q).toMeasure.map split
  let J := brownianSoftCompactBottomParameters m T p
  have mJ : Measurable J := measurable_brownianSoftCompactBottomParameters m T p
  let F := (brownianSoftTwoWallKernel σ hT H).comap (brownianSoftBandBottomParameters m Q)
    (measurable_brownianSoftBandBottomParameters m Q)
  let G := (brownianSoftCompactTwoWallKernel σ hT H).comap J mJ
  let cut := scalarBridgeWindowRestrict T
  let cutFamily := brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  have mcut := measurable_scalarBridgeWindowRestrict T
  have mFamily := measurable_brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  have hρ : ρ = ρ.fst ⊗ₘ F := brownianSoftBridgeBandLaw_bottom_conditional m σ hT H hH Q
  have hF (u : U) : F.map cut u = G (cutFamily u) := by
    unfold F G
    rw [Kernel.map_apply _ mcut,Kernel.comap_apply,Kernel.comap_apply,brownianSoftCompactTwoWallKernel_apply]
    change (brownianSoftTwoWallKernel σ hT H ((a,b),u (Fin.last m),scalarBridgeWindowExtend T p.2)).map cut =
      (brownianSoftTwoWallKernel σ hT H ((a,b),scalarBridgeWindowExtend T (cut (u (Fin.last m))),
        scalarBridgeWindowExtend T p.2)).map cut
    exact congrArg (fun μ : Measure C(ℝ≥0,ℝ) ↦ μ.map cut)
      (brownianSoftTwoWallKernel_upper_restrict σ hT H a b (u (Fin.last m)) (scalarBridgeWindowExtend T p.2))
  let _ := isMarkovKernel_brownianSoftTwoWallKernel σ hT H hH
  let _ := isMarkovKernel_brownianSoftCompactTwoWallKernel σ hT H hH
  let _ : IsMarkovKernel F := by unfold F; infer_instance
  let _ : IsMarkovKernel G := by unfold G; infer_instance
  let _ : IsMarkovKernel (F.map cut) := Kernel.IsMarkovKernel.map _ mcut
  have hPush : ρ.map (Prod.map cutFamily cut) = (ρ.fst.map cutFamily) ⊗ₘ G := by
    conv_lhs => rw [hρ]
    have hComp : Prod.map cutFamily cut =
        (fun q : U × C(Iic T,ℝ) ↦ (cutFamily q.1,q.2)) ∘ Prod.map id cut := rfl
    have mProj : Measurable (fun q : U × C(Iic T,ℝ) ↦ (cutFamily q.1,q.2)) :=
      (mFamily.comp measurable_fst).prodMk measurable_snd
    rw [hComp,← Measure.map_map mProj (measurable_id.prodMap mcut),
      ← Measure.compProd_map mcut,map_compProd_keep_interior_of_factor ρ.fst mFamily (F.map cut) G hF]
  have hL : (brownianSoftNearestLowerCompactKernel (m+1) σ hT H p).map split =
      ρ.map (Prod.map cutFamily cut) := by
    rw [brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map (m+1) σ hT H hH p,
      Measure.map_map mSplit (measurable_brownianBridgeWindowRestrict T)]
    unfold ρ
    rw [Measure.map_map (mFamily.prodMap mcut) mSplit]
    rfl
  change (brownianSoftNearestLowerCompactKernel (m+1) σ hT H p).map split = _ ⊗ₘ G
  rw [hL,hPush,Measure.fst_compProd]

end HalfSpaceKPZ
