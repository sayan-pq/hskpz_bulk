module

public import HalfSpaceKPZ.Probability.BrownianBridgePrefixMixture
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeAcceptance

/-! # A long-window normalization bound controls its shorter prefixes -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Restrict a compact bridge window to an earlier endpoint. -/
@[expose] def compactBridgePrefix {S T : ℝ≥0} (hST : S ≤ T) (f : C(Iic T,ℝ)) : C(Iic S,ℝ) :=
  f.comp ⟨fun s ↦ ⟨s.val,s.property.trans hST⟩,continuous_subtypeVal.subtype_mk _⟩

/-- The free bridge endpoint vectors and obstacle for the earlier window. -/
@[expose] def brownianCompactPrefixParameters {m : ℕ} {S T : ℝ≥0} (hST : S ≤ T)
    (p : BrownianCompactOneLowerParameters m T) (f : Fin (m+1) → C(Iic S,ℝ)) :
    BrownianCompactOneLowerParameters m S :=
  ((p.1.1,fun i ↦ f i ⟨S,le_rfl⟩),compactBridgePrefix hST p.2)

theorem measurable_brownianCompactPrefixParameters {m : ℕ} {S T : ℝ≥0} (hST : S ≤ T) :
    Measurable (fun p : BrownianCompactOneLowerParameters m T × (Fin (m+1) → C(Iic S,ℝ)) ↦
      brownianCompactPrefixParameters hST p.1 p.2) := by
  apply Continuous.measurable
  unfold brownianCompactPrefixParameters compactBridgePrefix
  exact (continuous_fst.fst.fst.prodMk (continuous_pi fun i ↦
    (continuous_eval_const _).comp ((continuous_apply i).comp continuous_snd))).prodMk
      ((ContinuousMap.continuous_precomp _).comp continuous_fst.snd)

private theorem bridgeSoftWeight_eq_of_eqOn {T : ℝ≥0} (H : C(ℝ,ℝ))
    {f g f' g' : C(ℝ≥0,ℝ)} (hf : EqOn f f' (Iic T)) (hg : EqOn g g' (Iic T)) :
    bridgeSoftWeight T H f g = bridgeSoftWeight T H f' g' := by
  unfold bridgeSoftWeight
  congr 2
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have h : t.toNNReal ∈ Iic T := Real.toNNReal_le_iff_le_coe.mpr ht.2
  change H (f t.toNNReal-g t.toNNReal) = H (f' t.toNNReal-g' t.toNNReal)
  rw [hf h,hg h]

private theorem bridgeSoftWeight_le_prefix {S T : ℝ≥0} (hST : S ≤ T) (H : C(ℝ,ℝ))
    (hH : ∀ x, 0 ≤ H x) (f g : C(ℝ≥0,ℝ)) : bridgeSoftWeight T H f g ≤ bridgeSoftWeight S H f g := by
  let Hfg (t : ℝ) := H (f t.toNNReal-g t.toNNReal)
  have hC : Continuous Hfg := H.continuous.comp
    ((f.continuous.comp continuous_real_toNNReal).sub (g.continuous.comp continuous_real_toNNReal))
  have hI : (∫ t in Icc 0 (S:ℝ), Hfg t) ≤ ∫ t in Icc 0 (T:ℝ), Hfg t :=
    setIntegral_mono_set hC.integrableOn_Icc (ae_of_all _ fun _ ↦ hH _)
      (ae_of_all _ (Icc_subset_Icc le_rfl (NNReal.coe_le_coe.mpr hST)))
  exact Real.exp_le_exp.mpr (neg_le_neg hI)

private theorem topBlockWeight_eq_of_eqOn {m : ℕ} {T : ℝ≥0} (H : C(ℝ,ℝ))
    {F F' : BrownianBridgeFamily (m+1)} {L L' : BrownianBridgeFamily 1}
    (hF : ∀ i, EqOn (F i) (F' i) (Iic T)) (hL : EqOn (L 0) (L' 0) (Iic T)) :
    brownianSoftBridgeTopBlockWeight T H (L,F) = brownianSoftBridgeTopBlockWeight T H (L',F') := by
  unfold brownianSoftBridgeTopBlockWeight
  congr 1
  · unfold brownianSoftBridgeChainWeight consecutiveGridProduct
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg ENNReal.ofReal (bridgeSoftWeight_eq_of_eqOn H (hF _) (hF _))
  · exact congrArg ENNReal.ofReal (bridgeSoftWeight_eq_of_eqOn H hL (hF _))

private theorem topBlockWeight_le_prefix {m : ℕ} {S T : ℝ≥0} (hST : S ≤ T) (H : C(ℝ,ℝ))
    (hH : ∀ x, 0 ≤ H x) (F : BrownianBridgeFamily (m+1)) (L : BrownianBridgeFamily 1) :
    brownianSoftBridgeTopBlockWeight T H (L,F) ≤ brownianSoftBridgeTopBlockWeight S H (L,F) := by
  unfold brownianSoftBridgeTopBlockWeight
  apply mul_le_mul'
  · unfold brownianSoftBridgeChainWeight consecutiveGridProduct
    exact Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal (bridgeSoftWeight_le_prefix hST H hH _ _)
  · exact ENNReal.ofReal_le_ofReal (bridgeSoftWeight_le_prefix hST H hH _ _)

private def compactPrefixWeight {m : ℕ} {S : ℝ≥0} (H : C(ℝ,ℝ)) (L : C(Iic S,ℝ))
    (f : Fin (m+1) → C(Iic S,ℝ)) : ℝ≥0∞ :=
  brownianSoftBridgeTopBlockWeight S H
    (brownianBridgeWindowExtend S (fun _ : Fin 1 ↦ L),brownianBridgeWindowExtend S f)

private theorem measurable_compactPrefixWeight {m : ℕ} {S : ℝ≥0} (H : C(ℝ,ℝ)) (L : C(Iic S,ℝ)) :
    Measurable (compactPrefixWeight (m:=m) H L) :=
  (measurable_brownianSoftBridgeTopBlockWeight _ _).comp
    (measurable_const.prodMk (measurable_brownianBridgeWindowExtend _))

private theorem compactPrefixWeight_restrict {m : ℕ} {S : ℝ≥0} (H : C(ℝ,ℝ)) (L : C(Iic S,ℝ))
    (f : BrownianBridgeFamily (m+1)) :
    compactPrefixWeight H L (brownianBridgeWindowRestrict S f) =
      brownianSoftBridgeTopBlockWeight S H (brownianBridgeWindowExtend S (fun _ : Fin 1 ↦ L),f) :=
  topBlockWeight_eq_of_eqOn H
    (fun i ↦ (brownianBridgeWindowExtend_restrict_eqOn S f i).symm) (fun _ _ ↦ rfl)

private theorem topBlockWeight_le_compactPrefix {m : ℕ} {S T : ℝ≥0} (hST : S ≤ T)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (L : C(Iic T,ℝ)) (f : BrownianBridgeFamily (m+1)) :
    brownianSoftBridgeTopBlockWeight T H (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ L),f) ≤
      compactPrefixWeight H (compactBridgePrefix hST L) (brownianBridgeWindowRestrict S f) := by
  rw [compactPrefixWeight_restrict]
  refine (topBlockWeight_le_prefix hST H hH _ _).trans_eq (topBlockWeight_eq_of_eqOn H
    (fun _ _ _ ↦ rfl) ?_)
  intro t ht
  change L ⟨min t T,min_le_right _ _⟩ = L ⟨min t S,(min_le_right _ _).trans hST⟩
  apply congrArg L
  apply Subtype.ext
  exact (min_eq_left ((show t ≤ S from ht).trans hST)).trans (min_eq_left (show t ≤ S from ht)).symm

private theorem lintegral_compactPrefixWeight_sample {m : ℕ} (σ : ℝ)
    {S T : ℝ≥0} (hS : 0 < S) (H : C(ℝ,ℝ)) (L : C(Iic S,ℝ)) (a b z : Fin (m+1) → ℝ) :
    (∫⁻ w, compactPrefixWeight H L (brownianBridgePrefixSample σ S T a b (w,z))
      ∂Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)) =
      brownianSoftNearestLowerAcceptance m σ hS H
        ((a,fun i ↦ brownianBridgePrefixEnd σ S T (a i) (b i) (z i)),L) := by
  let y (i : Fin (m+1)) := brownianBridgePrefixEnd σ S T (a i) (b i) (z i)
  let P (w : BrownianBridgeFamily (m+1)) (i : Fin (m+1)) := scaledBrownianBridgePath σ S (a i) (y i) (w i)
  let W (f : BrownianBridgeFamily (m+1)) :=
    brownianSoftBridgeTopBlockWeight S H (brownianBridgeWindowExtend S (fun _ : Fin 1 ↦ L),f)
  have mP (i : Fin (m+1)) : Measurable (scaledBrownianBridgePath σ S (a i) (y i)) :=
    (measurable_brownianBridgePath _ _ _).const_smul σ
  have hR : (Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)).map P =
      Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure σ S (a i) (y i)) :=
    Measure.pi_map_pi fun i ↦ (mP i).aemeasurable
  have mP' : Measurable P := Measurable.of_eval fun i ↦ (mP i).comp (measurable_pi_apply i)
  have mW : Measurable W := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp
    (measurable_const.prodMk measurable_id)
  rw [brownianSoftNearestLowerAcceptance_eq,brownianCompactOneLowerReference_apply,brownianBridgeFamilyReferenceKernel_apply_pi]
  change _ = ∫⁻ f, W f ∂Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure σ S (a i) (y i))
  rw [← hR,lintegral_map mW mP']
  exact lintegral_congr fun w ↦ compactPrefixWeight_restrict H L (P w)

private theorem brownianBridgePrefixSample_endpoint {m : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {S T : ℝ≥0} (hS : 0 < S) (a b : Fin (m+1) → ℝ)
    (w : BrownianBridgeFamily (m+1)) (z : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    brownianBridgePrefixSample σ S T a b (w,z) i ⟨S,le_rfl⟩ =
      brownianBridgePrefixEnd σ S T (a i) (b i) (z i) := by
  let y := brownianBridgePrefixEnd σ S T (a i) (b i) (z i)
  change σ*bridge S (a i/σ) (y/σ) (fun t w ↦ w t) S (w i) = y
  rw [bridge_at_duration hS.ne']
  exact mul_div_cancel₀ y hσ

private theorem lintegral_smallPrefixAcceptance_le {m : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {S T : ℝ≥0} (hS : 0 < S) (hST : S < T) (H : C(ℝ,ℝ))
    (p : BrownianCompactOneLowerParameters m T) (δ : ℝ≥0∞) :
    let q := brownianCompactPrefixParameters hST.le p
    let E := {f | brownianSoftNearestLowerAcceptance m σ hS H (q f) < δ}
    ∫⁻ f in E, compactPrefixWeight H (compactBridgePrefix hST.le p.2) f
      ∂((brownianCompactOneLowerReference m σ (hS.trans hST) p).map
        (brownianBridgeWindowRestrict (ι:=Fin (m+1)) S)) ≤ δ := by
  intro q E
  let L := compactBridgePrefix hST.le p.2
  let W := compactPrefixWeight (m:=m) H L
  let μ := Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)
  let Z := brownianBridgePrefixTilt S T
  let ν := Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw.map Z)
  let F := brownianBridgePrefixSample σ S T p.1.1 p.1.2
  have mQ : Measurable q :=
    measurable_brownianCompactPrefixParameters hST.le |>.comp (measurable_const.prodMk measurable_id)
  have mE : MeasurableSet E :=
    measurableSet_lt ((measurable_brownianSoftNearestLowerAcceptance _ _ _ _).comp mQ) measurable_const
  have mW : Measurable W := measurable_compactPrefixWeight H L
  have mF : Measurable F := measurable_brownianBridgePrefixSample _ _ _ _ _
  have : IsProbabilityMeasure (brownianPathLaw.map Z) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_brownianBridgePrefixTilt _ _).aemeasurable).mpr inferInstance
  rw [brownianCompactOneLowerReference_apply,brownianBridgeFamilyReferenceKernel_apply_pi]
  change (∫⁻ f in E, W f ∂((Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure σ T (p.1.1 i) (p.1.2 i))).map
    (brownianBridgeWindowRestrict S))) ≤ δ
  rw [map_brownianBridgeFamilyReference_prefix hσ hS hST,← lintegral_indicator mE,
    lintegral_map (mW.indicator mE) mF]
  change (∫⁻ x, E.indicator W (F x) ∂(μ.prod ν)) ≤ δ
  have mTest : Measurable (fun x ↦ E.indicator W (F x)) := (mW.indicator mE).comp mF
  have hConst : (∫⁻ _ : Fin (m+1) → ℝ, δ ∂ν) = δ := by
    have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
    simp
  rw [lintegral_prod_symm' _ mTest,← hConst]
  apply lintegral_mono
  intro z
  let Q : BrownianCompactOneLowerParameters m S :=
    ((p.1.1,fun i ↦ brownianBridgePrefixEnd σ S T (p.1.1 i) (p.1.2 i) (z i)),L)
  have hQ (w : BrownianBridgeFamily (m+1)) : q (F (w,z)) = Q := by
    apply Prod.ext
    · exact Prod.ext rfl (funext (brownianBridgePrefixSample_endpoint hσ hS _ _ w z))
    · rfl
  by_cases hz : brownianSoftNearestLowerAcceptance m σ hS H Q < δ
  · have hMem (w : BrownianBridgeFamily (m+1)) : F (w,z) ∈ E := by
      change brownianSoftNearestLowerAcceptance m σ hS H (q (F (w,z))) < δ
      rwa [hQ]
    simp_rw [indicator_of_mem (hMem _)]
    exact (lintegral_compactPrefixWeight_sample σ hS H L _ _ z).trans_le hz.le
  · have hNonmem (w : BrownianBridgeFamily (m+1)) : F (w,z) ∉ E := by
      change ¬brownianSoftNearestLowerAcceptance m σ hS H (q (F (w,z))) < δ
      rwa [hQ]
    simp_rw [indicator_of_notMem (hNonmem _),lintegral_zero]
    exact zero_le

/-- Under the long-window tilted bridge, a short prefix with a small
conditional normalizer has probability at most the threshold divided by the
long-window normalizing mass. -/
theorem measure_softNearestLowerCompactKernel_smallPrefixAcceptance_le {m : ℕ} {σ : ℝ}
    (hσ : σ ≠ 0) {S T : ℝ≥0} (hS : 0 < S) (hST : S < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (p : BrownianCompactOneLowerParameters m T) (δ : ℝ≥0∞) :
    let hT := hS.trans hST
    brownianSoftNearestLowerCompactKernel m σ hT H p
      {f | brownianSoftNearestLowerAcceptance m σ hS H
        (brownianCompactPrefixParameters hST.le p (fun i ↦ compactBridgePrefix hST.le (f i))) < δ} ≤
      (brownianSoftNearestLowerAcceptance m σ hT H p)⁻¹*δ := by
  intro hT
  let C (f : Fin (m+1) → C(Iic T,ℝ)) (i : Fin (m+1)) := compactBridgePrefix hST.le (f i)
  let E := {f | brownianSoftNearestLowerAcceptance m σ hS H (brownianCompactPrefixParameters hST.le p f) < δ}
  let R := brownianCompactOneLowerReference m σ hT p
  let W (f : BrownianBridgeFamily (m+1)) := brownianSoftBridgeTopBlockWeight T H
    (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2),f)
  let V := compactPrefixWeight (m:=m) H (compactBridgePrefix hST.le p.2)
  let b := brownianBridgeWindowRestrict (ι:=Fin (m+1)) T
  let r := brownianBridgeWindowRestrict (ι:=Fin (m+1)) S
  have mC : Measurable C := Measurable.of_eval fun i ↦
    (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)
  have mE : MeasurableSet E := measurableSet_lt ((measurable_brownianSoftNearestLowerAcceptance _ _ _ _).comp
    (measurable_brownianCompactPrefixParameters hST.le |>.comp (measurable_const.prodMk measurable_id))) measurable_const
  have mW : Measurable W := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp
    (measurable_const.prodMk measurable_id)
  have mV : Measurable V := measurable_compactPrefixWeight _ _
  have mb : Measurable b := measurable_brownianBridgeWindowRestrict _
  have mr : Measurable r := measurable_brownianBridgeWindowRestrict _
  have hCB : C ∘ b = r := rfl
  change brownianSoftNearestLowerCompactKernel m σ hT H p (C ⁻¹' E) ≤ _
  rw [brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map _ _ _ _ hH,
    brownianSoftBridgeBandTopProbability_toMeasure m σ hT H hH,Measure.map_apply mb (mC mE),
    ← brownianCompactOneLowerReference_apply]
  change ((∫⁻ f, W f ∂R)⁻¹ • R.withDensity W) (b ⁻¹' (C ⁻¹' E)) ≤ _
  have hMass : (∫⁻ f, W f ∂R) = brownianSoftNearestLowerAcceptance m σ hT H p :=
    (brownianSoftNearestLowerAcceptance_eq _ _ _ _ _).symm
  rw [hMass,smul_apply,smul_eq_mul,withDensity_apply _ (mb (mC mE)),← preimage_comp,hCB]
  gcongr
  have hBound : (∫⁻ f in r ⁻¹' E, W f ∂R) ≤ ∫⁻ f in r ⁻¹' E, V (r f) ∂R :=
    lintegral_mono fun f ↦ topBlockWeight_le_compactPrefix hST.le H hH p.2 f
  apply hBound.trans
  rw [← lintegral_indicator (mr mE)]
  change (∫⁻ f : Fin (m+1) → C(ℝ≥0,ℝ), E.indicator V (r f) ∂R) ≤ δ
  have hMap : (∫⁻ g, E.indicator V g ∂R.map r) = ∫⁻ f, E.indicator V (r f) ∂R :=
    lintegral_map (mV.indicator mE) mr
  rw [← hMap,lintegral_indicator mE]
  exact lintegral_smallPrefixAcceptance_le hσ hS hST H p δ

/-- Mixing long soft bridges over their exterior data transfers the
lower-tail bound on the normalizing mass to each shorter prefix. -/
theorem measure_compProd_softNearestLowerCompactKernel_smallPrefixAcceptance_le
    {m : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {S T : ℝ≥0} (hS : 0 < S) (hST : S < T)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (ν : Measure (BrownianCompactOneLowerParameters m T))
    [IsProbabilityMeasure ν] (α δ : ℝ≥0∞) :
    let hT := hS.trans hST
    (ν.compProd (brownianSoftNearestLowerCompactKernel m σ hT H))
      {p | brownianSoftNearestLowerAcceptance m σ hS H
        (brownianCompactPrefixParameters hST.le p.1 (fun i ↦ compactBridgePrefix hST.le (p.2 i))) < δ} ≤
      ν {p | brownianSoftNearestLowerAcceptance m σ hT H p < α} + α⁻¹*δ := by
  intro hT
  let K := brownianSoftNearestLowerCompactKernel m σ hT H
  let D := {p | brownianSoftNearestLowerAcceptance m σ hT H p < α}
  let C (f : Fin (m+1) → C(Iic T,ℝ)) (i : Fin (m+1)) := compactBridgePrefix hST.le (f i)
  let E : Set (BrownianCompactOneLowerParameters m T × (Fin (m+1) → C(Iic T,ℝ))) :=
    {p | brownianSoftNearestLowerAcceptance m σ hS H (brownianCompactPrefixParameters hST.le p.1 (C p.2)) < δ}
  have mC : Measurable C := Measurable.of_eval fun i ↦
    (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)
  have mD : MeasurableSet D := measurableSet_lt (measurable_brownianSoftNearestLowerAcceptance _ _ _ _) measurable_const
  have mE : MeasurableSet E := measurableSet_lt ((measurable_brownianSoftNearestLowerAcceptance _ _ _ _).comp
    ((measurable_brownianCompactPrefixParameters hST.le).comp (measurable_id.prodMap mC))) measurable_const
  have := isMarkovKernel_brownianSoftNearestLowerCompactKernel m σ hT H hH
  have hK (p : BrownianCompactOneLowerParameters m T) :
      K p (Prod.mk p ⁻¹' E) ≤ D.indicator (fun _ ↦ 1) p+α⁻¹*δ := by
    by_cases hp : p ∈ D
    · rw [indicator_of_mem hp]
      exact (measure_mono (μ := K p) (subset_univ _)).trans ((measure_univ).le.trans (self_le_add_right _ _))
    · rw [indicator_of_notMem hp,zero_add]
      exact (measure_softNearestLowerCompactKernel_smallPrefixAcceptance_le hσ hS hST H hH p δ).trans
        (mul_le_mul' (ENNReal.inv_le_inv.mpr (le_of_not_gt hp)) le_rfl)
  change (ν.compProd K) E ≤ ν D+α⁻¹*δ
  rw [Measure.compProd_apply mE]
  refine (lintegral_mono hK).trans_eq ?_
  rw [lintegral_add_left (measurable_const.indicator mD),lintegral_indicator_const mD,lintegral_const,
    measure_univ,mul_one,one_mul]

end HalfSpaceKPZ
