module

public import HalfSpaceKPZ.Probability.BrownianHardExteriorTaper
public import HalfSpaceKPZ.Polymer.KPZRankedClusterOrderIdentification

/-! # A growing-window exterior coupling criterion for ranked KPZ identification -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private abbrev RankedPath := ℕ → C(ℝ,ℝ)

private theorem integral_le_add_compl_of_on
    {X : Type*} [MeasurableSpace X] (κ : Measure X) [IsProbabilityMeasure κ]
    (G : Set X) (mG : MeasurableSet G) (F H : X → ℝ)
    (mF : Measurable F) (mH : Measurable H)
    (bF : ∀ z, F z ∈ Icc 0 1) (bH : ∀ z, H z ∈ Icc 0 1)
    (hGood : ∀ᵐ z ∂κ, z ∈ G → F z ≤ H z) :
    (∫ z,F z ∂κ) ≤ (∫ z,H z ∂κ)+κ.real Gᶜ := by
  let D : X → ℝ := Gᶜ.indicator (fun _ ↦ 1)
  have iD : Integrable D κ := (integrable_const (1:ℝ)).indicator mG.compl
  have iF : Integrable F κ := Integrable.of_bound mF.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (bF z).1]; exact (bF z).2)
  have iH : Integrable H κ := Integrable.of_bound mH.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (bH z).1]; exact (bH z).2)
  have h : F ≤ᵐ[κ] H+D := by
    filter_upwards [hGood] with z hz
    by_cases hzG : z ∈ G
    · have hz' : z ∉ Gᶜ := by simpa only [mem_compl_iff,not_not] using hzG
      simpa only [Pi.add_apply,D,indicator_of_notMem hz',add_zero] using hz hzG
    · have hz' : z ∈ Gᶜ := hzG
      simpa only [Pi.add_apply,D,indicator_of_mem hz'] using
        (bF z).2.trans (le_add_of_nonneg_left (bH z).1)
  have hD : (∫ z,D z ∂κ) = κ.real Gᶜ := by
    change (∫ z,Gᶜ.indicator (fun _ ↦ (1:ℝ)) z ∂κ) = _
    rw [integral_indicator mG.compl,integral_const,smul_eq_mul,mul_one,measureReal_def,
      Measure.restrict_apply_univ,measureReal_def]
  have hI := integral_mono_ae iF (iH.add iD) h
  change (∫ z,F z ∂κ) ≤ ∫ z,H z+D z ∂κ at hI
  simpa only [integral_add iH iD,hD] using hI

private def kpzTaperParameters (m : ℕ) (a : ℝ) (T : ℝ≥0) (f : RankedPath) :
    BrownianCompactOneLowerParameters m T :=
  oySpatialPrefixParameters m 0 a T (prefixProductProjection 1 (oySpatialTopBlockExterior m a T f))

private theorem ae_strict_kpzTaperParameters (μ : ProbabilityMeasure RankedPath)
    (hμ : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ f ∂μ.toMeasure,
      let p := kpzTaperParameters m a T f
      StrictAnti p.1.1 ∧ StrictAnti p.1.2 ∧
        p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m) ∧
        p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m) := by
  filter_upwards [hμ a,hμ (a+(T:ℝ))] with f h₀ h₁
  refine ⟨fun i j hij ↦ h₀ (by exact_mod_cast hij),fun i j hij ↦ h₁ (by exact_mod_cast hij),?_,?_⟩
  · change f (m+1+0) (a+((0:ℝ≥0):ℝ)) < f m a
    simpa only [add_zero,NNReal.coe_zero] using h₀ (Nat.lt_succ_self m)
  · change f (m+1+0) (a+(T:ℝ)) < f m (a+(T:ℝ))
    exact h₁ (Nat.lt_succ_self m)

private theorem integral_kpzHardKernel_exterior_eq (μ : ProbabilityMeasure RankedPath)
    (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hGibbs : let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (F : (Fin (m+1) → C(Iic T,ℝ)) → ℝ) (mF : Measurable F) (bF : ∀ z, ‖F z‖ ≤ 1) :
    (∫ f, F (oySpatialTopBlockWindow m a T f) ∂μ.toMeasure) =
      ∫ f, ∫ z, F z ∂kpzHardKernel m a hT (oySpatialTopBlockExterior m a T f) ∂μ.toMeasure := by
  let E := oySpatialTopBlockExterior m a T
  let I := oySpatialTopBlockWindow m a T
  let K := kpzHardKernel m a hT
  let H : OYSpatialTopBlockExterior m a T × (Fin (m+1) → C(Iic T,ℝ)) → ℝ := F ∘ Prod.snd
  let G (e : OYSpatialTopBlockExterior m a T) := ∫ z,F z ∂K e
  have mE : Measurable E := measurable_oySpatialTopBlockExterior m a T
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow m a T).measurable
  have mH : Measurable H := mF.comp measurable_snd
  have mG : Measurable G := mF.stronglyMeasurable.integral_kernel.measurable
  have hI : Integrable H ((μ.toMeasure.map E).compProd K) :=
    Integrable.of_bound mH.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ bF p.2)
  have hMap := integral_map (μ := μ.toMeasure) (mE.prodMk mI).aemeasurable mH.aestronglyMeasurable
  change (∫ v,H v ∂μ.toMeasure.map (fun f ↦ (E f,I f))) = _ at hMap
  rw [hGibbs,Measure.integral_compProd hI] at hMap
  change (∫ e,G e ∂μ.toMeasure.map E) = _ at hMap
  exact hMap.symm.trans (integral_map mE.aemeasurable mG.aestronglyMeasurable)

/-- Compare the two exterior configurations in a particular hard Gibbs window.
The wall tolerance may be large away from the queried endpoint. -/
@[expose] def KPZHardExteriorTaper (m : ℕ) (a : ℝ) (T : ℝ≥0) (d h : ℝ)
    (f g : ℕ → C(ℝ,ℝ)) : Prop :=
  (∀ i : Fin (m+1), f i.val a ≤ g i.val a+d) ∧
  (∀ i : Fin (m+1), f i.val (a+T) ≤ g i.val (a+T)+d) ∧
  (∀ t : Iic T, f (m+1) (a+t.val) ≤
    g (m+1) (a+t.val)+d+h*brownianBridgeMidpointTent T t.val)

/-- Compare exterior paths with a common affine correction and an additional wall tent. -/
@[expose] def KPZHardAffineExteriorTaper (m : ℕ) (a : ℝ) (T : ℝ≥0) (d e h : ℝ)
    (f g : ℕ → C(ℝ,ℝ)) : Prop :=
  (∀ i : Fin (m+1), f i.val a ≤ g i.val a+d) ∧
  (∀ i : Fin (m+1), f i.val (a+T) ≤ g i.val (a+T)+(d+e*T)) ∧
  (∀ t : Iic T, f (m+1) (a+t.val) ≤
    g (m+1) (a+t.val)+(d+e*t.val)+h*brownianBridgeMidpointTent T t.val)

private theorem KPZHardExteriorTaper.to_affine
    {m : ℕ} {a : ℝ} {T : ℝ≥0} {d h : ℝ} {f g : ℕ → C(ℝ,ℝ)}
    (hData : KPZHardExteriorTaper m a T d h f g) : KPZHardAffineExteriorTaper m a T d 0 h f g := by
  simpa only [KPZHardAffineExteriorTaper,KPZHardExteriorTaper,zero_mul,add_zero] using hData

/-- Coupled exterior comparison for one Gibbs window. The only additive
probability error is the mass where the exterior comparison was unavailable. -/
theorem integral_kpzHardGibbs_top_le_of_affine_exterior_taper
    (μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hμ : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hν : ∀ x : ℝ, ∀ᵐ f ∂ν.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hGibbsμ : let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hGibbsν : let E := oySpatialTopBlockExterior m a T
      ν.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (ν.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (κ : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ))))
    (hκ₁ : κ.toMeasure.map Prod.fst = μ.toMeasure) (hκ₂ : κ.toMeasure.map Prod.snd = ν.toMeasure)
    (G : Set ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ)))) (mG : MeasurableSet G)
    (d e h ε : ℝ) (hh : 0 ≤ h)
    (hGood : ∀ᵐ z ∂κ.toMeasure, z ∈ G → KPZHardAffineExteriorTaper m a T d e h z.1 z.2)
    {J : Type*} [Fintype J] (time : J → Iic T)
    (hQuery : ∀ i, d+e*(time i).val+h*brownianBridgeMidpointTent T (time i).val ≤ ε)
    (φ : (J → ℝ) → ℝ) (cφ : Continuous φ) (hφ : Monotone φ) (bφ : ∀ x, φ x ∈ Icc 0 1) :
    (∫ f, φ (fun i ↦ f 0 (a+(time i).val)) ∂μ.toMeasure) ≤
      (∫ f, φ (fun i ↦ f 0 (a+(time i).val)+ε) ∂ν.toMeasure)+κ.toMeasure.real Gᶜ := by
  let E := oySpatialTopBlockExterior m a T
  let K := kpzHardKernel m a hT
  let F (z : Fin (m+1) → C(Iic T,ℝ)) := φ (fun i ↦ z 0 (time i))
  let H (z : Fin (m+1) → C(Iic T,ℝ)) := φ (fun i ↦ z 0 (time i)+ε)
  let f (p : RankedPath) := ∫ z,F z ∂K (E p)
  let g (p : RankedPath) := ∫ z,H z ∂K (E p)
  have mEval : Measurable (fun (z : Fin (m+1) → C(Iic T,ℝ)) i ↦ z 0 (time i)) :=
    Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval (time i)).comp (measurable_pi_apply _)
  have mF : Measurable F := cφ.measurable.comp mEval
  have mH : Measurable H := cφ.measurable.comp (mEval.add measurable_const)
  have bF (z) : F z ∈ Icc 0 1 := bφ _
  have bH (z) : H z ∈ Icc 0 1 := bφ _
  have mf : Measurable f := mF.stronglyMeasurable.integral_kernel.measurable.comp
    (measurable_oySpatialTopBlockExterior m a T)
  have mg : Measurable g := mH.stronglyMeasurable.integral_kernel.measurable.comp
    (measurable_oySpatialTopBlockExterior m a T)
  have hBounds (L : (Fin (m+1) → C(Iic T,ℝ)) → ℝ) (mL : Measurable L)
      (bL : ∀ z, L z ∈ Icc 0 1) (p : RankedPath) : (∫ z,L z ∂K (E p)) ∈ Icc 0 1 := by
    refine ⟨integral_nonneg (fun z ↦ (bL z).1),?_⟩
    have iL : Integrable L (K (E p)) := Integrable.of_bound mL.aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (bL z).1]; exact (bL z).2)
    simpa only [integral_const,probReal_univ,smul_eq_mul,mul_one] using
      integral_mono iL (integrable_const (1:ℝ)) (fun z ↦ (bL z).2)
  have hLaw (p : RankedPath) : K (E p) = brownianHardNearestLowerCompactKernel
      m (√2) hT (kpzTaperParameters m a T p) :=
    (kpzHardKernel_apply_eq_prefix m 0 a hT (E p)).trans (kpzHardPrefixKernel_apply m 0 a hT _)
  have hA := ae_strict_kpzTaperParameters μ hμ m a T
  have hB := ae_strict_kpzTaperParameters ν hν m a T
  rw [← hκ₁] at hA
  rw [← hκ₂] at hB
  have hA' := ae_of_ae_map measurable_fst.aemeasurable hA
  have hB' := ae_of_ae_map measurable_snd.aemeasurable hB
  have hLE : ∀ᵐ z ∂κ.toMeasure, z ∈ G → f z.1 ≤ g z.2 := by
    filter_upwards [hGood,hA',hB'] with z hData hp hq hz
    rcases hData hz with ⟨h₀,h₁,hwall⟩
    rcases hp with ⟨hp₀,hp₁,hl₀,hl₁⟩
    rcases hq with ⟨hq₀,hq₁,hu₀,hu₁⟩
    change (∫ v,F v ∂K (E z.1)) ≤ ∫ v,H v ∂K (E z.2)
    rw [hLaw,hLaw]
    exact integral_brownianHardNearestLowerCompactKernel_le_of_affine_exterior_taper m
      (by positivity : 0 < √2) hT _ _ hp₀ hp₁ hq₀ hq₁ hl₀ hl₁ hu₀ hu₁
      d e h ε hh h₀ h₁ hwall (fun _ ↦ 0) time hQuery φ cφ hφ bφ
  have hCoupling := integral_le_add_compl_of_on κ.toMeasure G mG (f ∘ Prod.fst) (g ∘ Prod.snd)
    (mf.comp measurable_fst) (mg.comp measurable_snd) (fun z ↦ hBounds F mF bF z.1)
    (fun z ↦ hBounds H mH bH z.2) hLE
  change (∫ z,f z.1 ∂κ.toMeasure) ≤ (∫ z,g z.2 ∂κ.toMeasure)+κ.toMeasure.real Gᶜ at hCoupling
  rw [← integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable,
    ← integral_map measurable_snd.aemeasurable mg.aestronglyMeasurable,hκ₁,hκ₂] at hCoupling
  exact (integral_kpzHardKernel_exterior_eq μ m a hT hGibbsμ F mF
    (fun z ↦ (Real.norm_of_nonneg (bF z).1).trans_le (bF z).2)).trans_le
    (hCoupling.trans_eq (congrArg (fun r ↦ r+κ.toMeasure.real Gᶜ)
      (integral_kpzHardKernel_exterior_eq ν m a hT hGibbsν H mH
        (fun z ↦ (Real.norm_of_nonneg (bH z).1).trans_le (bH z).2)).symm))

/-- Coupled exterior comparison for one Gibbs window. The only additive
probability error is the mass where the exterior comparison was unavailable. -/
theorem integral_kpzHardGibbs_top_le_of_exterior_taper
    (μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hμ : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hν : ∀ x : ℝ, ∀ᵐ f ∂ν.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hGibbsμ : let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hGibbsν : let E := oySpatialTopBlockExterior m a T
      ν.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (ν.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (κ : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ))))
    (hκ₁ : κ.toMeasure.map Prod.fst = μ.toMeasure) (hκ₂ : κ.toMeasure.map Prod.snd = ν.toMeasure)
    (G : Set ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ)))) (mG : MeasurableSet G)
    (d h ε : ℝ) (hh : 0 ≤ h)
    (hGood : ∀ᵐ z ∂κ.toMeasure, z ∈ G → KPZHardExteriorTaper m a T d h z.1 z.2)
    {J : Type*} [Fintype J] (time : J → Iic T)
    (hQuery : ∀ i, h*brownianBridgeMidpointTent T (time i).val ≤ ε)
    (φ : (J → ℝ) → ℝ) (cφ : Continuous φ) (hφ : Monotone φ) (bφ : ∀ x, φ x ∈ Icc 0 1) :
    (∫ f, φ (fun i ↦ f 0 (a+(time i).val)) ∂μ.toMeasure) ≤
      (∫ f, φ (fun i ↦ f 0 (a+(time i).val)+(d+ε)) ∂ν.toMeasure)+κ.toMeasure.real Gᶜ := by
  exact integral_kpzHardGibbs_top_le_of_affine_exterior_taper μ ν hμ hν m a hT hGibbsμ hGibbsν
    κ hκ₁ hκ₂ G mG d 0 h (d+ε) hh (hGood.mono fun z hz hzG ↦ (hz hzG).to_affine)
    time (fun i ↦ by simpa only [zero_mul,add_zero] using add_le_add_right (hQuery i) d) φ cφ hφ bφ

/-- Exterior couplings on a sequence of windows containing a fixed observation
grid. The height error at queried points and the bad-set probability vanish. -/
structure KPZHardAffineExteriorTaperSequence {J : Type*} (x : J → ℝ)
    (μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) where
  depth : ℕ → ℕ
  start : ℕ → ℝ
  duration : ℕ → ℝ≥0
  duration_pos : ∀ n, 0 < duration n
  time : ∀ n, J → Iic (duration n)
  time_eq : ∀ n i, start n+((time n i).val:ℝ) = x i
  coupling : ℕ → ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ)))
  map_fst : ∀ n, (coupling n).toMeasure.map Prod.fst = μ.toMeasure
  map_snd : ∀ n, (coupling n).toMeasure.map Prod.snd = ν.toMeasure
  good : ℕ → Set ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ)))
  good_measurable : ∀ n, MeasurableSet (good n)
  pinError : ℕ → ℝ
  slope : ℕ → ℝ
  wallHeight : ℕ → ℝ
  queryError : ℕ → ℝ
  wallHeight_nonneg : ∀ n, 0 ≤ wallHeight n
  taper_on_good : ∀ n, ∀ᵐ z ∂(coupling n).toMeasure, z ∈ good n →
    KPZHardAffineExteriorTaper (depth n) (start n) (duration n) (pinError n) (slope n) (wallHeight n) z.1 z.2
  taper_query_le : ∀ n i, slope n*(time n i).val + wallHeight n*brownianBridgeMidpointTent (duration n) (time n i).val ≤ queryError n
  height_error_tendsto : Tendsto (fun n ↦ pinError n+queryError n) atTop (𝓝 0)
  failure_tendsto : Tendsto (fun n ↦ (coupling n).toMeasure.real (good n)ᶜ) atTop (𝓝 0)

/-- Exterior couplings on a sequence of windows containing a fixed observation
grid. The height error at queried points and the bad-set probability vanish. -/
structure KPZHardExteriorTaperSequence {J : Type*} (x : J → ℝ)
    (μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) where
  depth : ℕ → ℕ
  start : ℕ → ℝ
  duration : ℕ → ℝ≥0
  duration_pos : ∀ n, 0 < duration n
  time : ∀ n, J → Iic (duration n)
  time_eq : ∀ n i, start n+((time n i).val:ℝ) = x i
  coupling : ℕ → ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ)))
  map_fst : ∀ n, (coupling n).toMeasure.map Prod.fst = μ.toMeasure
  map_snd : ∀ n, (coupling n).toMeasure.map Prod.snd = ν.toMeasure
  good : ℕ → Set ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ)))
  good_measurable : ∀ n, MeasurableSet (good n)
  pinError : ℕ → ℝ
  wallHeight : ℕ → ℝ
  queryError : ℕ → ℝ
  wallHeight_nonneg : ∀ n, 0 ≤ wallHeight n
  taper_on_good : ∀ n, ∀ᵐ z ∂(coupling n).toMeasure, z ∈ good n →
    KPZHardExteriorTaper (depth n) (start n) (duration n) (pinError n) (wallHeight n) z.1 z.2
  taper_query_le : ∀ n i, wallHeight n * brownianBridgeMidpointTent (duration n) (time n i).val ≤ queryError n
  height_error_tendsto : Tendsto (fun n ↦ pinError n+queryError n) atTop (𝓝 0)
  failure_tendsto : Tendsto (fun n ↦ (coupling n).toMeasure.real (good n)ᶜ) atTop (𝓝 0)

/-- A constant endpoint tolerance is the zero-slope specialization. -/
def KPZHardExteriorTaperSequence.toAffine {J : Type*} {x : J → ℝ}
    {μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))} (S : KPZHardExteriorTaperSequence x μ ν) :
    KPZHardAffineExteriorTaperSequence x μ ν where
  depth := S.depth
  start := S.start
  duration := S.duration
  duration_pos := S.duration_pos
  time := S.time
  time_eq := S.time_eq
  coupling := S.coupling
  map_fst := S.map_fst
  map_snd := S.map_snd
  good := S.good
  good_measurable := S.good_measurable
  pinError := S.pinError
  slope := fun _ ↦ 0
  wallHeight := S.wallHeight
  queryError := S.queryError
  wallHeight_nonneg := S.wallHeight_nonneg
  taper_on_good n := (S.taper_on_good n).mono fun z hz hzG ↦ (hz hzG).to_affine
  taper_query_le n i := by simpa only [zero_mul,zero_add] using S.taper_query_le n i
  height_error_tendsto := S.height_error_tendsto
  failure_tendsto := S.failure_tendsto

/-- Exterior couplings give stochastic order on the untreated physical grid. -/
theorem integral_topCylinder_le_of_affine_exterior_taper_sequence {J : Type*} [Fintype J] (x : J → ℝ)
    (μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hμ : ∀ y : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i y))
    (hν : ∀ y : ℝ, ∀ᵐ f ∂ν.toMeasure, StrictAnti (fun i : ℕ ↦ f i y))
    (hGibbsμ : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hGibbsν : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      ν.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (ν.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (S : KPZHardAffineExteriorTaperSequence x μ ν)
    (g : (J → ℝ) → ℝ) (hg : Monotone g) (cg : Continuous g)
    (bg : ∃ C : ℝ, ∀ z, |g z| ≤ C) :
    (∫ f,g (fun i ↦ f 0 (x i)) ∂μ.toMeasure) ≤ ∫ f,g (fun i ↦ f 0 (x i)) ∂ν.toMeasure := by
  obtain ⟨C,hC⟩ := bg
  have Cnonneg : 0 ≤ C := (abs_nonneg (g (fun _ ↦ 0))).trans (hC _)
  let B := 2*(C+1)
  have hB : 0 < B := by dsimp [B]; positivity
  let φ (z : J → ℝ) := (g z+C)/B
  have hφ : Monotone φ := fun _ _ huv ↦ div_le_div_of_nonneg_right (add_le_add_left (hg huv) _) hB.le
  have cφ : Continuous φ := (cg.add_const C).div_const B
  have bφ (z : J → ℝ) : φ z ∈ Icc 0 1 := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hC z)
    exact ⟨div_nonneg (by linarith only [hlo]) hB.le,
      (div_le_one hB).2 (by dsimp [B]; linarith only [hhi])⟩
  let E (f : RankedPath) (i : J) := f 0 (x i)
  let δ (n : ℕ) := S.pinError n+S.queryError n
  let H (n : ℕ) (f : RankedPath) := φ (fun i ↦ E f i+δ n)
  let F (f : RankedPath) := φ (E f)
  have mE : Measurable E := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (x i)).comp (measurable_pi_apply (0:ℕ))
  have mH (n : ℕ) : Measurable (H n) := cφ.measurable.comp (mE.add measurable_const)
  have hLim : Tendsto (fun n ↦ ∫ f,H n f ∂ν.toMeasure) atTop (𝓝 (∫ f,F f ∂ν.toMeasure)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
      (fun n ↦ (mH n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun f ↦ (Real.norm_of_nonneg (bφ _).1).trans_le (bφ _).2)
    exact ae_of_all _ fun f ↦ (cφ.continuousAt (x := E f)).tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ by
        change Tendsto (fun n ↦ E f i+δ n) atTop (𝓝 (E f i))
        simpa only [add_zero] using (tendsto_const_nhds (x := E f i)).add S.height_error_tendsto)
  have hSingle (n : ℕ) : (∫ f,F f ∂μ.toMeasure) ≤ (∫ f,H n f ∂ν.toMeasure)+
      (S.coupling n).toMeasure.real (S.good n)ᶜ := by
    simpa only [S.time_eq,F,H,E,δ] using integral_kpzHardGibbs_top_le_of_affine_exterior_taper μ ν hμ hν
      (S.depth n) (S.start n) (S.duration_pos n)
      (hGibbsμ (S.depth n) (S.start n) (S.duration n) (S.duration_pos n))
      (hGibbsν (S.depth n) (S.start n) (S.duration n) (S.duration_pos n))
      (S.coupling n) (S.map_fst n) (S.map_snd n) (S.good n) (S.good_measurable n)
      (S.pinError n) (S.slope n) (S.wallHeight n) (δ n) (S.wallHeight_nonneg n) (S.taper_on_good n)
      (S.time n) (fun i ↦ by
        have h := S.taper_query_le n i
        change S.pinError n+S.slope n*(S.time n i).val+
          S.wallHeight n*brownianBridgeMidpointTent (S.duration n) (S.time n i).val ≤
          S.pinError n+S.queryError n
        linarith only [h]) φ cφ hφ bφ
  have hF : (∫ f,F f ∂μ.toMeasure) ≤ ∫ f,F f ∂ν.toMeasure := by
    have hR : Tendsto (fun n ↦ (∫ f,H n f ∂ν.toMeasure)+
        (S.coupling n).toMeasure.real (S.good n)ᶜ) atTop (𝓝 (∫ f,F f ∂ν.toMeasure)) := by
      simpa only [add_zero] using hLim.add S.failure_tendsto
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hR hSingle
  have hUnnormalize (ρ : ProbabilityMeasure RankedPath) :
      (∫ f,F f ∂ρ.toMeasure) = ((∫ f,g (E f) ∂ρ.toMeasure)+C)/B := by
    have hInt : Integrable (fun f ↦ g (E f)) ρ.toMeasure :=
      Integrable.of_bound (cg.measurable.comp mE).aestronglyMeasurable C (ae_of_all _ fun f ↦ hC _)
    change (∫ f,(g (E f)+C)/B ∂ρ.toMeasure) = _
    rw [integral_div,integral_add hInt (integrable_const C)]
    simp only [integral_const,probReal_univ,one_smul]
  rw [hUnnormalize μ,hUnnormalize ν,div_le_div_iff_of_pos_right hB,add_le_add_iff_right] at hF
  exact hF

/-- Exterior couplings give stochastic order on the untreated physical grid. -/
theorem integral_topCylinder_le_of_exterior_taper_sequence {J : Type*} [Fintype J] (x : J → ℝ)
    (μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hμ : ∀ y : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i y))
    (hν : ∀ y : ℝ, ∀ᵐ f ∂ν.toMeasure, StrictAnti (fun i : ℕ ↦ f i y))
    (hGibbsμ : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hGibbsν : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      ν.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (ν.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (S : KPZHardExteriorTaperSequence x μ ν)
    (g : (J → ℝ) → ℝ) (hg : Monotone g) (cg : Continuous g)
    (bg : ∃ C : ℝ, ∀ z, |g z| ≤ C) :
    (∫ f,g (fun i ↦ f 0 (x i)) ∂μ.toMeasure) ≤ ∫ f,g (fun i ↦ f 0 (x i)) ∂ν.toMeasure :=
  integral_topCylinder_le_of_affine_exterior_taper_sequence x μ ν hμ hν hGibbsμ hGibbsν
    S.toAffine g hg cg bg

/-- For each fixed observation grid it suffices to construct exterior taper
couplings in a single orientation. The orientation may vary across grids. -/
theorem eq_parabolicAiryRankedProbabilityLaw_of_cluster_affine_exterior_taper
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    (hTaper : ∀ s : Finset ℝ,
      Nonempty (KPZHardAffineExteriorTaperSequence (fun i : s ↦ i.val) μ parabolicAiryRankedProbabilityLaw) ∨
      Nonempty (KPZHardAffineExteriorTaperSequence (fun i : s ↦ i.val) parabolicAiryRankedProbabilityLaw μ)) :
    μ = parabolicAiryRankedProbabilityLaw := by
  have ⟨hOrd,hGibbs⟩ := oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs F mF τ hτ hScale G hμ
  let ν := parabolicAiryRankedProbabilityLaw
  have hν (x : ℝ) : ∀ᵐ f ∂ν.toMeasure, StrictAnti (fun i : ℕ ↦ f i x) :=
    ae_parabolicAiryRankedPathLaw_strict_order.mono fun _ hf ↦ hf x
  have hμOrd (x : ℝ) : ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x) :=
    hOrd.mono fun _ hf ↦ hf x
  apply eq_parabolicAiryRankedProbabilityLaw_of_cluster_top_order F mF τ hτ hScale G hμ
  intro s
  rcases hTaper s with ⟨S⟩ | ⟨S⟩
  · exact Or.inl (integral_topCylinder_le_of_affine_exterior_taper_sequence (fun i : s ↦ i.val) μ ν hμOrd hν
      hGibbs parabolicAiryRankedPathLaw_kpzHardGibbs S.some)
  · exact Or.inr (integral_topCylinder_le_of_affine_exterior_taper_sequence (fun i : s ↦ i.val) ν μ hν hμOrd
      parabolicAiryRankedPathLaw_kpzHardGibbs hGibbs S.some)

/-- For each fixed observation grid it suffices to construct exterior taper
couplings in a single orientation. The orientation may vary across grids. -/
theorem eq_parabolicAiryRankedProbabilityLaw_of_cluster_exterior_taper
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    (hTaper : ∀ s : Finset ℝ,
      Nonempty (KPZHardExteriorTaperSequence (fun i : s ↦ i.val) μ parabolicAiryRankedProbabilityLaw) ∨
      Nonempty (KPZHardExteriorTaperSequence (fun i : s ↦ i.val) parabolicAiryRankedProbabilityLaw μ)) :
    μ = parabolicAiryRankedProbabilityLaw := by
  apply eq_parabolicAiryRankedProbabilityLaw_of_cluster_affine_exterior_taper F mF τ hτ hScale G hμ
  intro s
  rcases hTaper s with h | h
  · exact Or.inl ⟨h.some.toAffine⟩
  · exact Or.inr ⟨h.some.toAffine⟩

end HalfSpaceKPZ.Polymer
