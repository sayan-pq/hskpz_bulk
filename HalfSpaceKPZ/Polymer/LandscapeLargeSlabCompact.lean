module

public import HalfSpaceKPZ.Polymer.LandscapeLargeSlabMass
public import HalfSpaceKPZ.Polymer.LandscapeShortSlabCentering

/-! # Short-slab log-mass tail at large physical durations -/

noncomputable section

public section

open Filter MeasureTheory Set Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem map_fullSHEInitialNegativeMass_eq_positive
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {t : ℝ} (ht : 0 < t) :
    whiteNoiseLaw.map (fullSHEInitialMass ht Z (Iio 0) 0 (fun _ => 0)) =
      whiteNoiseLaw.map (fullSHEInitialMass ht Z (Ioi 0) 0 (fun _ => 0)) := by
  let P := fullSHEInitialMass ht Z (Iio 0) 0 (fun _ => 0)
  let Q := fullSHEInitialMass ht Z (Ioi 0) 0 (fun _ => 0)
  let ν := measurePreserving_spatialAffineOnTime (show (-1:ℝ)^2 = 1 by norm_num) 0 0
  let η := reindexWhiteNoise ν
  have hη := measurePreserving_reindexWhiteNoise ν
  have mP : Measurable P := measurable_fullSHEInitialMass ht Z mZ _ _ measurable_const measurable_id
  have hEq : P ∘ η =ᵐ[whiteNoiseLaw] Q := by
    filter_upwards [Z.ae_spatialAffineOnTime (show (-1:ℝ)^2 = 1 by norm_num) 0 0] with ω hω
    let e (z : ℝ) : SHEEndpointDomain univ := ⟨((z,0),(0,t)),mem_univ _,mem_univ _,ht⟩
    let f (z : ℝ) := Z.kernel (e z) (η ω)
    have hPoint (z : ℝ) : f (-z) = Z.kernel (e z) ω := by
      have he : spatialAffineSHEEndpoint (-1) 0 0 (e z) = e (-z) := by
        apply Subtype.ext
        simp [spatialAffineSHEEndpoint,spatialAffineOnTime,e]
      simpa [f,η,ν,he] using hω (e z)
    have he : MeasurableEmbedding (fun z : ℝ => -z) :=
      (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hpre : (fun z : ℝ => -z) ⁻¹' Iio 0 = Ioi 0 := by ext z; simp
    have htrans := ((Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb he f (Iio 0)).symm
    rw [hpre] at htrans
    change (∫ z in Iio 0, exp 0*_) = ∫ z in Ioi 0, exp 0*_
    simp only [exp_zero,one_mul]
    exact htrans.trans (setIntegral_congr_fun measurableSet_Ioi fun z _ => hPoint z)
  change whiteNoiseLaw.map P = whiteNoiseLaw.map Q
  rw [← Measure.map_congr hEq,← Measure.map_map mP hη.measurable,hη.map_eq]

/-- The entire source mass has exponential upper tails on the physical
cube-root time scale by spatial reflection and a union bound. -/
theorem exists_fullSHEInitialTotalMass_exp_upper_tail_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (t : ℝ) (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ m : ℝ, 0 < m →
        whiteNoiseLaw {ω | exp (-t/24+(3*m+12)*t^(1/3:ℝ)) <
          fullSHEInitialMass ht Z univ 0 (fun _ => 0) ω} ≤ ENNReal.ofReal (C*exp (-c*m)) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_fullSHEInitialPositiveMass_exp_upper_tail_of_crossoverLaw Z mZ hLaw
  refine ⟨2*C,c,by positivity,hc,?_⟩
  intro t ht hκ m hm
  let S := t^(1/3:ℝ)
  have hS : 1 ≤ S := by
    have h := rpow_le_rpow (show 0 ≤ t/2 by positivity) (show t/2 ≤ t by linarith)
      (show 0 ≤ (1/3:ℝ) by norm_num)
    linarith
  let B := exp (-t/24+(3*m+11)*S)
  have hB : 2*B ≤ exp (-t/24+(3*m+12)*S) := by
    have hExp : 2 ≤ exp S := (show 2 ≤ S+1 by linarith).trans (add_one_le_exp S)
    refine (mul_le_mul_of_nonneg_right hExp (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  let L := fullSHEInitialMass ht Z (Iio 0) 0 (fun _ => 0)
  let R := fullSHEInitialMass ht Z (Ioi 0) 0 (fun _ => 0)
  have mL : Measurable L := measurable_fullSHEInitialMass ht Z mZ _ _ measurable_const measurable_id
  have mR : Measurable R := measurable_fullSHEInitialMass ht Z mZ _ _ measurable_const measurable_id
  have hNeg : whiteNoiseLaw {ω | B < L ω} = whiteNoiseLaw {ω | B < R ω} := by
    change whiteNoiseLaw (L ⁻¹' Ioi B) = whiteNoiseLaw (R ⁻¹' Ioi B)
    rw [← Measure.map_apply mL measurableSet_Ioi,← Measure.map_apply mR measurableSet_Ioi,
      map_fullSHEInitialNegativeMass_eq_positive Z mZ ht]
  have hEvent : whiteNoiseLaw {ω | exp (-t/24+(3*m+12)*S) <
      fullSHEInitialMass ht Z univ 0 (fun _ => 0) ω} ≤ whiteNoiseLaw ({ω | B < L ω} ∪ {ω | B < R ω}) := by
    apply measure_mono_ae
    filter_upwards [ae_integrable_fullSHEOriginSource Z mZ ht] with ω hI hω
    have hSum : fullSHEInitialMass ht Z univ 0 (fun _ => 0) ω = L ω+R ω := by
      simp only [L,R,fullSHEInitialMass,exp_zero,one_mul,setIntegral_univ]
      have hDis : Disjoint (Iio (0:ℝ)) (Ioi 0) :=
        disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.le) hy
      rw [← setIntegral_union hDis measurableSet_Ioi hI.integrableOn hI.integrableOn]
      have hCut : Iio (0:ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ := by ext x; simp
      rw [hCut,setIntegral_compl (by simp) hI,integral_singleton]
      simp [measureReal_def]
    by_contra h
    have hn := not_or.mp (show ¬(B < L ω ∨ B < R ω) from h)
    have hh := hB.trans_lt hω
    rw [hSum] at hh
    linarith [le_of_not_gt hn.1,le_of_not_gt hn.2]
  refine (hEvent.trans (measure_union_le _ _)).trans ?_
  rw [hNeg]
  refine (add_le_add (hTail t ht hκ m hm) (hTail t ht hκ m hm)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ C*exp (-c*m)) (by positivity)]
  congr 1
  ring

/-- The centered compact mass based at an arbitrary space-time terminal point
has the law of the corresponding spatially recentered mass at the origin. -/
theorem map_fullSHECompactSource_eq_origin
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (u v y s t : ℝ) (hst : s < t) :
    whiteNoiseLaw.map (fun ω => ∫ z in Icc u v,
      Z.kernel ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩ ω) =
      whiteNoiseLaw.map (fullSHEInitialMass (sub_pos.mpr hst) Z (Icc (u-y) (v-y)) 0 (fun _ => 0)) := by
  let d := t-s
  have hd : 0 < d := sub_pos.mpr hst
  let e (z : ℝ) : SHEEndpointDomain univ := ⟨((z,0),(0,d)),mem_univ _,mem_univ _,hd⟩
  let e' (z : ℝ) : SHEEndpointDomain univ := ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩
  let A := spatialAffineSHEEndpoint 1 0 y
  let B := shiftSHEEndpointTime (S := univ) s
  let ps := measurePreserving_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) 0 y
  let pt := measurePreserving_shiftTime s
  let φ := reindexWhiteNoise ps
  let ψ := reindexWhiteNoise pt
  have hφ := measurePreserving_reindexWhiteNoise ps
  have hψ := measurePreserving_reindexWhiteNoise pt
  have hP : ∀ᵐ ω ∂whiteNoiseLaw, ∀ z, Z.kernel (e' (z+y)) (ψ (φ ω)) = Z.kernel (e z) ω := by
    filter_upwards [Z.ae_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) 0 y,
      hφ.quasiMeasurePreserving.ae (Z.ae_shiftTime s)] with ω ha hb
    intro z
    have he : B (A (e z)) = e' (z+y) := by
      apply Subtype.ext
      simp [A,B,e,e',spatialAffineSHEEndpoint,spatialAffineOnTime,shiftSHEEndpointTime,shiftTime,d]
    have hb' : Z.kernel (e' (z+y)) (ψ (φ ω)) = Z.kernel (A (e z)) (φ ω) := by
      simpa only [φ,ψ,pt,he,B] using hb (A (e z))
    exact hb'.trans (by simpa [A,φ,ps] using ha (e z))
  let M (ω : NoiseTests → ℝ) := ∫ z in Icc u v, Z.kernel (e' z) ω
  have mM : Measurable M := by
    have me' : Measurable e' := ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
    have mg : Measurable (fun p : (NoiseTests → ℝ) × ℝ => Z.kernel (e' p.2) p.1) :=
      mZ.comp ((me'.comp measurable_snd).prodMk measurable_fst)
    exact (mg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc u v))).measurable
  have hEq : M ∘ (ψ ∘ φ) =ᵐ[whiteNoiseLaw]
      fullSHEInitialMass hd Z (Icc (u-y) (v-y)) 0 (fun _ => 0) := by
    filter_upwards [hP] with ω hω
    let f (z : ℝ) := Z.kernel (e' z) (ψ (φ ω))
    have hm : MeasurableEmbedding (fun z : ℝ => z+y) :=
      (Homeomorph.addRight y).isClosedEmbedding.measurableEmbedding
    have hpre : (fun z : ℝ => z+y) ⁻¹' Icc u v = Icc (u-y) (v-y) := by
      ext z; exact and_congr (sub_le_iff_le_add.symm) (le_sub_iff_add_le.symm)
    have hTrans := ((measurePreserving_add_right (volume : Measure ℝ) y).setIntegral_preimage_emb hm f (Icc u v)).symm
    rw [hpre] at hTrans
    change (∫ z in Icc u v, f z) = ∫ z in Icc (u-y) (v-y), exp 0*_
    simp only [exp_zero,one_mul]
    exact hTrans.trans (setIntegral_congr_fun measurableSet_Icc fun z _ => hω z)
  change whiteNoiseLaw.map M = _
  rw [← Measure.map_congr hEq,← Measure.map_map mM (hψ.comp hφ).measurable,(hψ.comp hφ).map_eq]

/-- An arbitrary compact source window containing a full KPZ-width block
adjacent to the terminal position has exponential upper and lower tails. -/
theorem exists_fullSHECompactSource_exp_tails_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (u v y s t : ℝ) (hst : s < t),
      let d := t-s
      let S := d^(1/3:ℝ)
      4 ≤ (d/2)^(1/3:ℝ) → Ioc y (y+S^2) ⊆ Icc u v → ∀ m : ℝ, 0 < m →
      let M (ω : NoiseTests → ℝ) := ∫ z in Icc u v,
        Z.kernel ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩ ω
      whiteNoiseLaw {ω | M ω < exp (-d/24-(3*m+12)*S)} +
        whiteNoiseLaw {ω | exp (-d/24+(3*m+12)*S) < M ω} ≤ ENNReal.ofReal (C*exp (-c*m)) := by
  obtain ⟨C,c,hC,hc,hBlock⟩ := exists_fullSHEInitialUnitMass_exp_tails_of_crossoverLaw Z mZ hLaw
  obtain ⟨D,d₀,hD,hd₀,hFull⟩ := exists_fullSHEInitialTotalMass_exp_upper_tail_of_crossoverLaw Z mZ hLaw
  let a := min c d₀
  refine ⟨C+D,a,by positivity,lt_min hc hd₀,?_⟩
  intro u v y s t hst d S hκ hW m hm M
  have hd : 0 < d := sub_pos.mpr hst
  have hS : 0 < S := rpow_pos_of_pos hd _
  let W := Icc (u-y) (v-y)
  let M₀ := fullSHEInitialMass hd Z W 0 (fun _ => 0)
  have hTranslation : whiteNoiseLaw.map M = whiteNoiseLaw.map M₀ :=
    map_fullSHECompactSource_eq_origin Z mZ u v y s t hst
  let e (z : ℝ) : SHEEndpointDomain univ := ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩
  have me : Measurable e := ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
  have mG : Measurable (fun p : (NoiseTests → ℝ) × ℝ => Z.kernel (e p.2) p.1) :=
    mZ.comp ((me.comp measurable_snd).prodMk measurable_fst)
  have mM : Measurable M := (mG.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc u v))).measurable
  have mM₀ : Measurable M₀ := measurable_fullSHEInitialMass hd Z mZ _ _ measurable_const measurable_id
  let L := exp (-d/24-(3*m+12)*S)
  let U := exp (-d/24+(3*m+12)*S)
  have hLower : whiteNoiseLaw {ω | M ω < L} ≤ ENNReal.ofReal (C*exp (-c*m)) := by
    change whiteNoiseLaw (M ⁻¹' Iio L) ≤ _
    rw [← Measure.map_apply mM measurableSet_Iio,hTranslation,Measure.map_apply mM₀ measurableSet_Iio]
    refine (measure_mono_ae (t := {ω | fullSHEInitialUnitMass hd Z ω < exp (-d/24-(m+2)*S)}) ?_).trans
      (hBlock d hd hκ m hm).1
    filter_upwards [ae_integrable_fullSHEOriginSource Z mZ hd,Z.ae_pos_full] with ω hi hp hω
    have hW' : Ioc (0:ℝ) (S^2) ⊆ W := by
      intro z hz
      have hz' : z+y ∈ Ioc y (y+S^2) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      exact ⟨by linarith [(hW hz').1],by linarith [(hW hz').2]⟩
    have hM : fullSHEInitialUnitMass hd Z ω ≤ M₀ ω := by
      unfold fullSHEInitialUnitMass M₀
      simp only [fullSHEInitialMass,exp_zero,one_mul]
      exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => (hp _).le)
        (Eventually.of_forall hW')
    have hL : L ≤ exp (-d/24-(m+2)*S) := exp_le_exp.mpr (by nlinarith)
    exact (hM.trans_lt hω).trans_le hL
  have hUpper : whiteNoiseLaw {ω | U < M ω} ≤ ENNReal.ofReal (D*exp (-d₀*m)) := by
    change whiteNoiseLaw (M ⁻¹' Ioi U) ≤ _
    rw [← Measure.map_apply mM measurableSet_Ioi,hTranslation,Measure.map_apply mM₀ measurableSet_Ioi]
    refine (measure_mono_ae (t := {ω | U < fullSHEInitialMass hd Z univ 0 (fun _ => 0) ω}) ?_).trans
      (hFull d hd hκ m hm)
    filter_upwards [ae_integrable_fullSHEOriginSource Z mZ hd,Z.ae_pos_full] with ω hi hp hω
    have hM : M₀ ω ≤ fullSHEInitialMass hd Z univ 0 (fun _ => 0) ω := by
      unfold M₀
      simp only [fullSHEInitialMass,exp_zero,one_mul,setIntegral_univ]
      exact setIntegral_le_integral hi (ae_of_all _ fun _ => (hp _).le)
    exact hω.trans_le hM
  refine (add_le_add hLower hUpper).trans ?_
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ C*exp (-c*m)) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hm.le)) hC.le)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hm.le)) hD.le)

end HalfSpaceKPZ.Polymer
