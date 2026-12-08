import AHWeightedCorrelations
import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
import HalfSpaceKPZ.Probability.PathProductLaws
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.Interval.Set.Nat

/-! # Agreement of the Airy cell-count laws -/

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

open SixVertexJams.Airy
open SixVertexJams.LineEnsemble (Ensemble)

private theorem lintegral_coordinate_product {X : Type*} [MeasurableSpace X] (n : ℕ)
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)] (f : Fin n → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ X) 0
    let A (v : Fin n → X) := ∏ i, f i.succ (v i)
    have hA : Measurable A :=
      Finset.measurable_prod _ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
    have hm : MeasurePreserving E (Measure.pi μ) ((μ 0).prod (Measure.pi fun i ↦ μ i.succ)) :=
      measurePreserving_piFinSuccAbove μ 0
    let F (z : X × (Fin n → X)) := f 0 z.1 * A z.2
    have hF : Measurable F := ((hf 0).comp measurable_fst).mul (hA.comp measurable_snd)
    have hprod (v : Fin (n+1) → X) : (∏ i, f i (v i)) = F (E v) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hprod]
    change (∫⁻ x, F (E x) ∂Measure.pi μ) = _
    rw [hm.lintegral_comp hF,lintegral_prod _ hF.aemeasurable,Fin.prod_univ_succ]
    have hE (a : X) : (∫⁻ v, F (a,v) ∂Measure.pi fun i ↦ μ i.succ) =
        f 0 a * (∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ i.succ) := by
      change (∫⁻ v, f 0 a * A v ∂Measure.pi fun i ↦ μ i.succ) = _
      rw [lintegral_const_mul _ hA,ih (fun i ↦ μ i.succ) (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
    simp_rw [hE]
    rw [lintegral_mul_const _ (hf 0)]

private theorem pi_weighted {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {w : X → ℝ≥0∞} (mw : Measurable w) (hw : ∀ x, w x ≤ 1) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ μ.withDensity w) =
      (Measure.pi fun _ : Fin n ↦ μ).withDensity (fun x ↦ ∏ i, w (x i)) := by
  letI : SigmaFinite (μ.withDensity w) := Measure.sigmaFinite_of_le μ
    ((withDensity_mono (ae_of_all μ hw)).trans_eq (withDensity_one (μ := μ)))
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi,
    lintegral_coordinate_product _ _ _ (fun _ ↦ mw)]
  simp_rw [withDensity_apply _ (hs _)]

private def labelsAsTimes {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) :
    Fin k ≃ (Finset.univ.image t : Finset ℝ) :=
  Equiv.ofBijective (fun i ↦ ⟨t i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h ↦ ht (congrArg Subtype.val h),by
      rintro ⟨x,hx⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
      exact ⟨i,Subtype.ext hi⟩⟩

private def timeCoordinate {k : ℕ} {t : Fin k → ℝ} (ht : Function.Injective t) :
    Fin k × ℝ ≃ᵐ ↥(Finset.univ.image t) × ℝ :=
  let e := labelsAsTimes t ht
  let e' : Fin k ≃ᵐ ↥(Finset.univ.image t) :=
    ⟨e,measurable_of_countable e,measurable_of_countable e.symm⟩
  e'.prodCongr (MeasurableEquiv.refl ℝ)

private def lowerCutoff {T : Finset ℝ} (L : ℝ) : Set (T × ℝ) := {p | L < p.2}

private theorem measurableSet_lowerCutoff {T : Finset ℝ} (L : ℝ) :
    MeasurableSet (lowerCutoff (T := T) L) :=
  measurableSet_lt measurable_const measurable_snd

private theorem measurePreserving_timeCoordinate {k : ℕ} {t : Fin k → ℝ} (ht : Function.Injective t)
    (L : ℝ) :
    MeasurePreserving (timeCoordinate ht) (extendedAiryGapRegion (fun _ ↦ L))
      ((finiteTimeIntensity (Finset.univ.image t)).restrict (lowerCutoff L)) := by
  let e := labelsAsTimes t ht
  have hCount : (Measure.count : Measure (Fin k)).map e = Measure.count := by
    apply le_antisymm
    · exact e.injective.map_count_le (measurable_of_countable e)
    · have h := e.symm.injective.map_count_le (measurable_of_countable e.symm)
      have h' := Measure.map_mono h (measurable_of_countable e)
      rwa [Measure.map_map (measurable_of_countable e) (measurable_of_countable e.symm),
        e.self_comp_symm,Measure.map_id] at h'
  have hP : (Measure.count.prod (volume : Measure ℝ)).map (timeCoordinate ht) =
      finiteTimeIntensity (Finset.univ.image t) := by
    change _ = Measure.count.prod volume
    rw [show (timeCoordinate ht : Fin k × ℝ → _) = Prod.map e id from rfl,
      ← Measure.map_prod_map _ _ (measurable_of_countable e) measurable_id,hCount,Measure.map_id]
  have hm := (timeCoordinate ht).measurable
  refine ⟨hm,?_⟩
  rw [← hP,Measure.restrict_map hm (measurableSet_lowerCutoff L)]
  rfl

private theorem extendedAiryCountFredholm_eq_correlationSeries {k : ℕ} {t : Fin k → ℝ}
    (ht : Function.Injective t) (L : ℝ) {d : ↥(Finset.univ.image t) × ℝ → ℝ}
    (md : Measurable d) (hd : ∀ p, d p ∈ Icc (0:ℝ) 1) :
    extendedAiryCountFredholm t (fun _ ↦ L) (d ∘ timeCoordinate ht) =
    ∑' n : ℕ, (-1:ℝ)^n * ((∫ z : Fin n → ↥(Finset.univ.image t) × ℝ
        in Set.univ.pi (fun _ : Fin n ↦ lowerCutoff L),
      (∏ i, d (z i)) * correlationDensity (Finset.univ.image t) n z
        ∂Measure.pi (fun _ : Fin n ↦ finiteTimeIntensity (Finset.univ.image t))) / (n.factorial:ℝ)) := by
  let e := timeCoordinate ht
  let T := Finset.univ.image t
  let ρ := (finiteTimeIntensity T).restrict (lowerCutoff L)
  let w (p : T × ℝ) := ENNReal.ofReal (d p)
  have mw : Measurable w := ENNReal.measurable_ofReal.comp md
  have hw (p : T × ℝ) : w p ≤ 1 := (ENNReal.ofReal_le_ofReal (hd p).2).trans_eq ENNReal.ofReal_one
  have hMP : MeasurePreserving e (extendedAiryGapRegion (fun _ ↦ L)) ρ :=
    measurePreserving_timeCoordinate ht L
  have hWeight : MeasurePreserving e
      ((extendedAiryGapRegion (fun _ ↦ L)).withDensity (w ∘ e)) (ρ.withDensity w) := by
    refine ⟨e.measurable,?_⟩
    ext A mA
    rw [Measure.map_apply e.measurable mA,withDensity_apply _ (e.measurable mA),withDensity_apply _ mA,
      ← hMP.map_eq,Measure.restrict_map e.measurable mA,lintegral_map mw e.measurable]
    rfl
  letI : SigmaFinite (finiteTimeIntensity (Finset.univ.image t)) := by
    unfold finiteTimeIntensity
    infer_instance
  letI : SigmaFinite ρ := by unfold ρ T; infer_instance
  letI : SigmaFinite (ρ.withDensity w) := Measure.sigmaFinite_of_le ρ
    ((withDensity_mono (ae_of_all ρ hw)).trans_eq (withDensity_one (μ := ρ)))
  unfold extendedAiryCountFredholm gramFredholmDet
  apply tsum_congr
  intro n
  let E : (Fin n → Fin k × ℝ) ≃ᵐ (Fin n → T × ℝ) := MeasurableEquiv.piCongrRight fun _ ↦ e
  have hE : MeasurePreserving E
      (Measure.pi fun _ : Fin n ↦ (extendedAiryGapRegion (fun _ ↦ L)).withDensity (w ∘ e))
      (Measure.pi fun _ : Fin n ↦ ρ.withDensity w) := measurePreserving_pi _ _ fun _ ↦ hWeight
  have hCorr (z : Fin n → Fin k × ℝ) :
      (Matrix.of fun i j ↦ extendedAiryKernel (t (z i).1) (z i).2 (t (z j).1) (z j).2).det =
        correlationDensity T n (E z) := by
    simp only [correlationDensity,extendedAiryKernel_eq_sixVertex]
    rfl
  unfold fredholmTerm
  simp_rw [hCorr]
  have hI := hE.integral_comp E.measurableEmbedding (correlationDensity T n)
  change ((-1:ℝ)^n/(n.factorial:ℝ)) *
    (∫ x, correlationDensity T n (E x) ∂Measure.pi fun _ ↦
      (extendedAiryGapRegion (fun _ ↦ L)).withDensity (w ∘ e)) = _
  rw [hI,pi_weighted ρ mw hw,
    integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_prod,w,ENNReal.toReal_ofReal (hd _).1,smul_eq_mul]
    unfold ρ
    rw [Measure.restrict_pi_pi]
    ring
  · exact Finset.measurable_prod _ fun i _ ↦ mw.comp (measurable_pi_apply i)
  · exact ae_of_all _ fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private def stationaryCellCount {T : Finset ℝ} {c : ℕ} (A : Set (T × ℝ))
    (label : T × ℝ → Fin c) (L : Ensemble) (j : Fin c) : ℕ :=
  Nat.floor (regionCount T (A ∩ label ⁻¹' {j}) L).toReal

private theorem measurable_stationaryCellCount {T : Finset ℝ} {c : ℕ} {A : Set (T × ℝ)}
    (hA : MeasurableSet A) {label : T × ℝ → Fin c} (ml : Measurable label) :
    Measurable (stationaryCellCount A label) :=
  Measurable.of_eval fun j ↦
    (measurable_regionCount T _ (hA.inter (ml (measurableSet_singleton j)))).ennreal_toReal.nat_floor

private theorem stationaryCellCount_eq_card_filter {T : Finset ℝ} {c : ℕ} {A : Set (T × ℝ)}
    (label : T × ℝ → Fin c) (L : Ensemble) (hL : (regionLabels T A L).Finite) (j : Fin c) :
    letI : Fintype (regionLabels T A L) := hL.fintype
    stationaryCellCount A label L j =
      (Finset.univ.filter fun p : regionLabels T A L ↦ label (p.val.1,L p.val.2 p.val.1.val) = j).card := by
  classical
  let S := regionLabels T A L
  letI : Fintype S := hL.fintype
  let P := regionLabels T (A ∩ label ⁻¹' {j}) L
  let U : Finset S := univ.filter fun p ↦ label (p.val.1,L p.val.2 p.val.1.val) = j
  let e : P ≃ (U : Set S) :=
    { toFun := fun p ↦ ⟨⟨p.val,p.property.1⟩,mem_filter.mpr ⟨mem_univ _,p.property.2⟩⟩
      invFun := fun p ↦ ⟨p.val.val,⟨p.val.property,(mem_filter.mp p.property).2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hP : P.Finite := hL.subset fun _ hp ↦ hp.1
  have hc : hP.toFinset.card = U.card := by
    rw [← Set.ncard_eq_toFinset_card P hP,Set.ncard_congr' e,Set.ncard_coe_finset]
  change Nat.floor (Measure.count P).toReal = U.card
  rw [Measure.count_apply_finite P hP,hc,ENNReal.toReal_natCast,Nat.floor_natCast]

private theorem integral_stationaryCellCount_eq_fredholm {μ : Measure Ensemble}
    (hμ : IsStationaryAiryLaw μ) {k c : ℕ} {t : Fin k → ℝ} (ht : Function.Injective t) (L : ℝ)
    {lab : Fin k × ℝ → Fin c} (ml : Measurable lab) (z : Fin c → ℝ) (hz : ∀ j, z j ∈ Icc (0:ℝ) 1) :
    (∫ f, ∏ j, (z j)^(stationaryCellCount (lowerCutoff L) (lab ∘ (timeCoordinate ht).symm) f j) ∂μ) =
      extendedAiryCountFredholm t (fun _ ↦ L) (fun p ↦ 1-z (lab p)) := by
  classical
  let e := timeCoordinate ht
  let T := Finset.univ.image t
  let A := lowerCutoff (T := T) L
  let label := lab ∘ e.symm
  let d (p : T × ℝ) := 1-z (label p)
  have md : Measurable d :=
    measurable_const.sub ((measurable_of_countable z).comp (ml.comp e.symm.measurable))
  have hd (p : T × ℝ) : d p ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hz _).2,sub_le_self _ (hz _).1⟩
  have hD : d ∘ e = fun p ↦ 1-z (lab p) := by
    funext p
    change 1-z (lab (e.symm (e p))) = _
    rw [e.symm_apply_apply]
  rw [← hD,extendedAiryCountFredholm_eq_correlationSeries ht L md hd]
  symm
  apply HasSum.tsum_eq
  refine hasSum_weighted_airyCorrelation hμ (measurableSet_lowerCutoff L) md hd L
    (fun p hp ↦ (show L < p.2 from hp).le) ?_
  intro f hf
  let S := regionLabels T A f
  letI : Fintype S := hf.fintype
  let signature (p : S) := label (p.val.1,f p.val.2 p.val.1.val)
  change (∏ j, (z j)^(stationaryCellCount A label f j)) = ∏ p : S, (1-(1-z (signature p)))
  simp_rw [sub_sub_cancel]
  rw [← Finset.prod_fiberwise' (Finset.univ : Finset S) signature z]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.prod_const,stationaryCellCount_eq_card_filter label f hf j]

private theorem ranked_height_le_iff_upper_count {g : ℕ → ℝ} (hg : StrictAnti g)
    (i : ℕ) (b : ℝ) (hfin : {r | b < g r}.Finite) :
    g i ≤ b ↔ {r | b < g r}.ncard ≤ i := by
  constructor
  · intro h
    have hsub : {r | b < g r} ⊆ Set.Iio i := fun r hr ↦
      lt_of_not_ge fun hir ↦ (not_lt_of_ge ((hg.antitone hir).trans h)) hr
    simpa using Set.ncard_le_ncard hsub (Set.finite_Iio i)
  · intro h
    by_contra! hb
    have hsub : Set.Iio (i+1) ⊆ {r | b < g r} := fun r hr ↦
      hb.trans_le (hg.antitone (Nat.lt_succ_iff.mp hr))
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_Iio_nat] at hle
    omega

private theorem ranked_height_orthant_iff_cellCount {k q : ℕ} {t : Fin (k+1) → ℝ}
    (ht : Function.Injective t) (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) (b : Fin q → ℝ)
    {L : ℝ} (hL : ∀ j, L ≤ b j) (f : Ensemble)
    (hf : ∀ x, StrictAnti (fun r ↦ f r x)) (hFin : (regionLabels (Finset.univ.image t) (lowerCutoff L) f).Finite) :
    (fun j ↦ f (i j) (t (s j))) ∈ Iic b ↔
      stationaryCellCount (lowerCutoff L) (airyUpperRaySignature s b ∘ (timeCoordinate ht).symm) f ∈
        airyOrderedCountOrthant i := by
  classical
  let T := Finset.univ.image t
  let A := lowerCutoff (T := T) L
  let e := timeCoordinate ht
  let S := regionLabels T A f
  letI : Fintype S := hFin.fintype
  let C := Fin (Fintype.card (Fin q → Bool))
  let lab := airyUpperRaySignature s b ∘ e.symm
  let signature (p : S) : C := lab (p.val.1,f p.val.2 p.val.1.val)
  let U (j : Fin q) : Finset S := univ.filter fun p ↦ (Fintype.equivFin (Fin q → Bool)).symm (signature p) j
  let V (j : Fin q) : Finset C := univ.filter fun c ↦ (Fintype.equivFin (Fin q → Bool)).symm c j
  have hcount (j : Fin q) :
      (∑ c ∈ V j, stationaryCellCount A lab f c) = (U j).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := signature) (t := V j) (s := U j) (fun p hp ↦ by
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩)]
    apply Finset.sum_congr rfl
    intro c hc
    rw [stationaryCellCount_eq_card_filter lab f hFin c]
    change (univ.filter fun p : S ↦ signature p = c).card = _
    congr 1
    ext p
    simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun hp ↦ ⟨by simpa [hp] using (mem_filter.mp hc).2,hp⟩,And.right⟩
  let above (j : Fin q) : Set ℕ := {r | b j < f r (t (s j))}
  have hSignature (j : Fin q) (p : S) : p ∈ U j ↔
      p.val.1 = labelsAsTimes t ht (s j) ∧ b j < f p.val.2 (t (s j)) := by
    simp only [U,mem_filter,Finset.mem_univ,true_and,signature,lab,Function.comp_apply,
      airyUpperRaySignature,Equiv.symm_apply_apply,upperRayCell,decide_eq_true_eq]
    change (labelsAsTimes t ht).symm p.val.1 = s j ∧ b j < f p.val.2 p.val.1.val ↔ _
    rw [Equiv.symm_apply_eq]
    exact and_congr_right (fun h ↦ by rw [h]; rfl)
  have hEquiv (j : Fin q) : above j ≃ (U j : Set S) :=
    { toFun := fun r ↦ by
        let a := labelsAsTimes t ht (s j)
        let p : S := ⟨(a,r.val),(hL j).trans_lt r.property⟩
        exact ⟨p,(hSignature j p).mpr ⟨rfl,r.property⟩⟩
      invFun := fun p ↦ ⟨p.val.val.2,((hSignature j p.val).mp p.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (((hSignature j p.val).mp p.property).1).symm rfl }
  change (∀ j, f (i j) (t (s j)) ≤ b j) ↔
    ∀ j, (∑ c ∈ V j, stationaryCellCount A lab f c) ≤ i j
  simp_rw [hcount]
  apply forall_congr'
  intro j
  letI : Fintype (above j) := Fintype.ofEquiv (U j : Set S) (hEquiv j).symm
  have hc := Set.ncard_congr' (hEquiv j)
  rw [Set.ncard_coe_finset] at hc
  rw [← hc]
  exact ranked_height_le_iff_upper_count (hf (t (s j))) _ _ (Set.toFinite (above j))

/-- The ranked joint laws of a stationary six-vertex Airy ensemble are
the same finite-dimensional laws obtained from the Hermite edge limit. -/
theorem map_ranked_evaluations_eq_airyRankedFiniteLaw {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    {k q : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t) (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) :
    μ.map (fun f j ↦ f (i j) (t (s j))) = (airyRankedFiniteLaw t ht s i : Measure (Fin q → ℝ)) := by
  classical
  letI : IsProbabilityMeasure μ := hμ.1
  let F (f : Ensemble) (j : Fin q) := f (i j) (t (s j))
  have mF : Measurable F := Measurable.of_eval fun j ↦ SixVertexJams.LineEnsemble.measurable_eval _ _
  apply measure_realPi_eq_of_real_Iic
  intro b
  obtain ⟨L,hL⟩ := Finite.bddBelow_range b
  have hB (j : Fin q) : L ≤ b j := hL (mem_range_self j)
  obtain ⟨Q,hPGF,hCDF⟩ := (exists_tendsto_airyRankedFiniteLaw t ht s i).choose_spec.2 b L hB
  change (airyRankedFiniteLaw t ht s i : Measure (Fin q → ℝ)).real (Iic b) = _ at hCDF
  let lab := airyUpperRaySignature s b
  let e := timeCoordinate ht.injective
  let X := stationaryCellCount (lowerCutoff L) (lab ∘ e.symm)
  have ml : Measurable lab := measurable_airyUpperRaySignature s b
  have mX : Measurable X := measurable_stationaryCellCount (measurableSet_lowerCutoff L) (ml.comp e.symm.measurable)
  have hQ : μ.map X = (Q : Measure _) := by
    have h := map_eq_of_jointCountGenerating_eq (ν := Q.toMeasure) mX measurable_id
      (fun z hz ↦ (integral_stationaryCellCount_eq_fredholm hμ ht.injective L ml z
        (fun c ↦ ⟨(hz c).1.le,(hz c).2.le⟩)).trans (hPGF z hz).symm)
    rwa [Measure.map_id] at h
  rw [hCDF,← hQ,Measure.real,Measure.real,
    Measure.map_apply mF measurableSet_Iic,
    Measure.map_apply mX ((Set.to_countable _).measurableSet)]
  congr 1
  apply measure_congr
  filter_upwards [hμ.2.1,regionLabels_finite_ae hμ _ _ (measurableSet_lowerCutoff L) L
    (fun p hp ↦ (show L < p.2 from hp).le)] with f hf hFin
  exact ranked_height_orthant_iff_cellCount ht.injective s i b hB f
    (fun x ↦ strictAnti_nat_of_succ_lt fun j ↦ hf j x) hFin

/-- An Airy law in the six-vertex determinantal formulation is the
canonical ranked Airy path law of this project. -/
theorem stationaryAiryLaw_eq_airyRankedContinuousPathLaw {μ : Measure Ensemble}
    (hμ : IsStationaryAiryLaw μ) : μ = airyRankedContinuousPathLaw := by
  letI : IsProbabilityMeasure μ := hμ.1
  apply measure_eq_of_map_finset_of_eval_generates airyRankedPathEvaluation
    measurable_airyRankedPathEvaluation
  · refine le_antisymm measurable_airyRankedPathEvaluation.comap_le ?_
    change MeasurableSpace.pi ≤ MeasurableSpace.comap airyRankedPathEvaluation inferInstance
    rw [MeasurableSpace.pi]
    apply iSup_le
    intro i
    change MeasurableSpace.comap (fun f : Ensemble ↦ f i) ContinuousMap.measurableSpace ≤ _
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.comap_iSup]
    apply iSup_le
    intro t
    rw [MeasurableSpace.comap_comp]
    have he : @Measurable _ _ (MeasurableSpace.comap airyRankedPathEvaluation inferInstance) _
        airyRankedPathEvaluation := Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply (i,t)).comp he).comap_le
  · intro S
    let t := rankedTimes S
    let s := rankedQueries S
    let i (j : Fin S.card) := (S.equivFin.symm j).val.1
    let F (f : Ensemble) (j : Fin S.card) := f (i j) (t (s j))
    let G (f : ℕ × ℝ → ℝ) (j : Fin S.card) := f (i j,t (s j))
    let H (x : Fin S.card → ℝ) (p : S) := x (S.equivFin p)
    have hT (j : Fin S.card) : t (s j) = (S.equivFin.symm j).val.2 := by
      unfold t s rankedTimes rankedQueries rankedTimeLabel
      rw [OrderIso.apply_symm_apply]
    have hH : H ∘ F = S.restrict ∘ airyRankedPathEvaluation := by
      funext f p
      change f (i (S.equivFin p)) (t (s (S.equivFin p))) = f p.val.1 p.val.2
      rw [hT]
      simp [i]
    have mF : Measurable F := Measurable.of_eval fun j ↦ SixVertexJams.LineEnsemble.measurable_eval _ _
    have mH : Measurable H := Measurable.of_eval fun p ↦ measurable_pi_apply (S.equivFin p)
    have mG : Measurable G := Measurable.of_eval fun j ↦ measurable_pi_apply (i j,t (s j))
    have hG : G ∘ airyRankedPathEvaluation = F := rfl
    rw [← hH,← Measure.map_map mH mF,← Measure.map_map mH mF]
    congr 1
    rw [map_ranked_evaluations_eq_airyRankedFiniteLaw hμ t (strictMono_rankedTimes S) s i,
      ← hG,← Measure.map_map mG measurable_airyRankedPathEvaluation,
      airyRankedContinuousPathLaw_map_eval,airyRankedProcessLaw_map_eval t (strictMono_rankedTimes S) s i]

end HalfSpaceKPZ.Polymer
