module

public import HalfSpaceKPZ.Probability.BrownianBridgePrefixTilt
public import HalfSpaceKPZ.Probability.BrownianCompactBandBlockResampling

/-! # The independent bridge family on a prefix, given its new endpoint -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

local instance (S : ℝ≥0) : LocallyCompactSpace (Iic S : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Joining corresponding coordinates gives the product of their independent pair laws. -/
theorem map_piProduct_join {ι X Y : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ι → Measure X) (ν : ι → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map
      (fun p : (ι → X) × (ι → Y) ↦ fun i ↦ (p.1 i,p.2 i)) =
        Measure.pi (fun i ↦ (μ i).prod (ν i)) := by
  apply Eq.symm
  refine Measure.pi_eq_generateFrom (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod)
    (fun i ↦ (μ i).toFiniteSpanningSetsIn.prod (ν i).toFiniteSpanningSetsIn) ?_
  intro S hS
  choose A hA B hB he using hS
  have mJ : Measurable (fun p : (ι → X) × (ι → Y) ↦ fun i ↦ (p.1 i,p.2 i)) :=
    Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hRect :
      (fun p : (ι → X) × (ι → Y) ↦ fun i ↦ (p.1 i,p.2 i)) ⁻¹' (univ.pi S) =
        (univ.pi A) ×ˢ (univ.pi B) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_univ_pi,← he,Set.mem_prod,forall_and]
  have mS : MeasurableSet (univ.pi S) := MeasurableSet.univ_pi fun i ↦ he i ▸ (hA i).prod (hB i)
  rw [Measure.map_apply mJ mS,hRect,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← he,Measure.prod_prod]

/-- Given the centered long-bridge observation at the prefix end, this
is the actual endpoint of the same bridge, with its full affine mean. -/
@[expose] def brownianBridgePrefixEnd (σ : ℝ) (S T : ℝ≥0) (a b z : ℝ) : ℝ :=
  a+(S:ℝ)/(T:ℝ)*(b-a)+σ*z

private theorem bridgeAffinePrefix_readout {σ : ℝ} (hσ : σ ≠ 0) {S T : ℝ≥0}
    (hS : 0 < S) (a b z : ℝ) (p : C(ℝ≥0,ℝ)) (t : Iic S) :
    scaledBrownianBridgePath σ S a (brownianBridgePrefixEnd σ S T a b z) p t.val =
      brownianBridgePrefixResidual σ S T a b p t.val+z*(σ/(S:ℝ))*(t.val:ℝ) := by
  have hS' : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hts : (t.val:ℝ) ≤ S := t.property
  simp only [scaledBrownianBridgePath,smul_apply,smul_eq_mul,brownianBridgePath,ContinuousMap.coe_mk,bridge,
    centeredBridge,brownianBridgePrefixResidual,brownianBridgePrefixEnd,min_eq_left hts]
  rw [show min t.val S = t.val from min_eq_left t.property]
  field_simp
  ring

/-- The reference bridge at the shorter duration with endpoints computed
from one independent tilt value per rank. -/
@[expose] def brownianBridgePrefixSample {n : ℕ} (σ : ℝ) (S T : ℝ≥0) (a b : Fin n → ℝ)
    (p : BrownianBridgeFamily n × (Fin n → ℝ)) (i : Fin n) : C(Iic S,ℝ) :=
  (scaledBrownianBridgePath σ S (a i) (brownianBridgePrefixEnd σ S T (a i) (b i) (p.2 i)) (p.1 i)).restrict _

theorem measurable_brownianBridgePrefixSample {n : ℕ} (σ : ℝ) (S T : ℝ≥0) (a b : Fin n → ℝ) :
    Measurable (brownianBridgePrefixSample σ S T a b) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let X (p : BrownianBridgeFamily n × (Fin n → ℝ)) := p.1 i t.val
  let Y (p : BrownianBridgeFamily n × (Fin n → ℝ)) := p.1 i S
  let Z (p : BrownianBridgeFamily n × (Fin n → ℝ)) := p.2 i
  have mX : Measurable X := (ContinuousMap.measurable_eval _).comp
    ((measurable_pi_apply i).comp measurable_fst)
  have mY : Measurable Y := (ContinuousMap.measurable_eval _).comp
    ((measurable_pi_apply i).comp measurable_fst)
  have mZ : Measurable Z := (measurable_pi_apply i).comp measurable_snd
  change Measurable (fun p ↦ σ*bridge S (a i/σ)
    (brownianBridgePrefixEnd σ S T (a i) (b i) (Z p)/σ) (fun t q ↦ q.1 i t) t.val p)
  simp only [bridge,centeredBridge,brownianBridgePrefixEnd]
  change Measurable (fun p ↦ σ*(X p-(t.val:ℝ)/(S:ℝ)*Y p+
    (a i/σ+(t.val:ℝ)/(S:ℝ)*((a i+(S:ℝ)/(T:ℝ)*(b i-a i)+σ*Z p)/σ-a i/σ))))
  exact ((mX.sub (mY.const_mul _)).add (measurable_const.add
    (((mZ.const_mul σ).const_add _).div_const σ |>.sub_const _ |>.const_mul _))).const_mul σ

/-- The prefix of the independent long bridge family is a mixture of free
short bridges with the exact new random endpoints. -/
theorem map_brownianBridgeFamilyReference_prefix {n : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {S T : ℝ≥0} (hS : 0 < S) (hST : S < T) (a b : Fin n → ℝ) :
    (Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure σ T (a i) (b i))).map
        (brownianBridgeWindowRestrict (ι:=Fin n) S) =
      ((Measure.pi (fun _ : Fin n ↦ brownianPathLaw)).prod
        (Measure.pi (fun _ : Fin n ↦ brownianPathLaw.map (brownianBridgePrefixTilt S T)))).map
        (brownianBridgePrefixSample σ S T a b) := by
  let μ := Measure.pi (fun _ : Fin n ↦ brownianPathLaw)
  let ν := Measure.pi (fun _ : Fin n ↦ brownianPathLaw.map (brownianBridgePrefixTilt S T))
  let R (i : Fin n) := brownianBridgePrefixResidual σ S T (a i) (b i)
  let Z := brownianBridgePrefixTilt S T
  let F (w : BrownianBridgeFamily n) (i : Fin n) := (R i (w i),Z (w i))
  let L (p : BrownianBridgeFamily n × (Fin n → ℝ)) (i : Fin n) := (R i (p.1 i),p.2 i)
  let U (p : Fin n → C(ℝ≥0,ℝ) × ℝ) (i : Fin n) : C(Iic S,ℝ) :=
    ⟨fun t ↦ (p i).1 t.val+(p i).2*(σ/(S:ℝ))*(t.val:ℝ),by fun_prop⟩
  have mR (i : Fin n) : Measurable (R i) := measurable_brownianBridgePrefixResidual _ _ _ _ _
  have mZ : Measurable Z := measurable_brownianBridgePrefixTilt _ _
  have mF : Measurable F := Measurable.of_eval fun i ↦
    ((mR i).prodMk mZ).comp (measurable_pi_apply i)
  have mL : Measurable L := Measurable.of_eval fun i ↦
    ((mR i).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have mU : Measurable U := Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦
    ((ContinuousMap.measurable_eval t.val).comp (measurable_fst.comp (measurable_pi_apply i))).add
      (((measurable_snd.comp (measurable_pi_apply i)).mul_const _).mul_const _)
  have hπ : μ.map F = (μ.prod ν).map L := by
    have : IsProbabilityMeasure (brownianPathLaw.map Z) :=
      (Measure.isProbabilityMeasure_map_iff mZ.aemeasurable).mpr inferInstance
    let J (p : BrownianBridgeFamily n × (Fin n → ℝ)) (i : Fin n) := (p.1 i,p.2 i)
    have mJ : Measurable J := Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    let Φ (p : Fin n → C(ℝ≥0,ℝ) × ℝ) (i : Fin n) := (R i (p i).1,(p i).2)
    have mΦ (i : Fin n) : Measurable (fun (p : C(ℝ≥0,ℝ) × ℝ) ↦ (R i p.1,p.2)) :=
      ((mR i).comp measurable_fst).prodMk measurable_snd
    have mΦ' : Measurable Φ := Measurable.of_eval fun i ↦ (mΦ i).comp (measurable_pi_apply i)
    have hL : L = Φ ∘ J := rfl
    rw [hL,← Measure.map_map mΦ' mJ,show (μ.prod ν).map J =
      Measure.pi (fun _ : Fin n ↦ brownianPathLaw.prod (brownianPathLaw.map Z)) from
        map_piProduct_join _ _]
    unfold μ F Φ
    rw [Measure.pi_map_pi (fun i ↦ ((mR i).prodMk mZ).aemeasurable),
      Measure.pi_map_pi (fun i ↦ (mΦ i).aemeasurable)]
    congr 1
    funext i
    rw [(indepFun_brownianBridgePrefixResidual_tilt σ hS hST (a i) (b i)).map_prod_eq_prod_map_map
      (mR i).aemeasurable mZ.aemeasurable]
    rw [show (fun p : C(ℝ≥0,ℝ) × ℝ ↦ (R i p.1,p.2)) = Prod.map (R i) id from rfl]
    simpa only [Measure.map_id] using
      Measure.map_prod_map brownianPathLaw (brownianPathLaw.map Z) (mR i) measurable_id
  let B (w : BrownianBridgeFamily n) (i : Fin n) := scaledBrownianBridgePath σ T (a i) (b i) (w i)
  have mB' (i : Fin n) : Measurable (scaledBrownianBridgePath σ T (a i) (b i)) :=
    (measurable_brownianBridgePath _ _ _).const_smul σ
  have mB : Measurable B := Measurable.of_eval fun i ↦ (mB' i).comp (measurable_pi_apply i)
  have hOld : brownianBridgeWindowRestrict S ∘ B = U ∘ F := by
    funext w i
    ext t
    exact scaledBrownianBridgePath_eq_prefixTilt hσ hS T (a i) (b i) (w i) t.property
  have hNew : brownianBridgePrefixSample σ S T a b = U ∘ L := by
    funext p i
    ext t
    exact bridgeAffinePrefix_readout hσ hS (a i) (b i) (p.2 i) (p.1 i) t
  have hB : μ.map B = Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure σ T (a i) (b i)) :=
    Measure.pi_map_pi fun i ↦ (mB' i).aemeasurable
  rw [← hB,Measure.map_map (measurable_brownianBridgeWindowRestrict S) mB,hOld,
    ← Measure.map_map mU mF,hπ,Measure.map_map mU mL,← hNew]

end HalfSpaceKPZ
