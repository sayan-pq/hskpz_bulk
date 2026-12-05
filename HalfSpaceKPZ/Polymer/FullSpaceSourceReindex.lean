module

public import HalfSpaceKPZ.Polymer.LandscapeLargeSlabCompact

/-! # Reindexing full-space SHE source integrals -/

noncomputable section

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- The full-space kernel has the parabolic shift of the origin law at
arbitrary spatial endpoints and fixed duration. -/
theorem map_fullSHE_endpoint_eq_parabolic_origin
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    whiteNoiseLaw.map (F.kernel ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩) =
      whiteNoiseLaw.map (fun ω => exp (-(y-x)^2/(2*t)) *
        F.kernel ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω) := by
  let e : SHEEndpointDomain univ := ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  let e' : SHEEndpointDomain univ := ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩
  let a := (y-x)/t
  let p := measurePreserving_spatialAffineOnTime (show (1:ℝ)^2=1 by norm_num) a x
  let η := reindexWhiteNoise p
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise p
  have he : spatialAffineSHEEndpoint 1 a x e = e' := by
    have ha : a*t+x = y := by unfold a; rw [div_mul_cancel₀ _ ht.ne']; ring
    apply Subtype.ext
    simp [spatialAffineSHEEndpoint,spatialAffineOnTime,e,e',ha]
  have hEq : (F.kernel e') ∘ η =ᵐ[whiteNoiseLaw] fun ω => exp (-(y-x)^2/(2*t))*F.kernel e ω := by
    filter_upwards [F.ae_spatialAffineOnTime (show (1:ℝ)^2=1 by norm_num) a x] with ω hω
    have h := hω e
    rw [he] at h
    have ha : -(a^2*t/2) = -(y-x)^2/(2*t) := by unfold a; field_simp [ht.ne']
    simpa only [η,p,e,Prod.fst,Prod.snd,sub_self,mul_zero,zero_sub,sub_zero,ha,Function.comp_apply] using h
  have hm : Measurable (F.kernel e') := mF.comp (measurable_const.prodMk measurable_id)
  change whiteNoiseLaw.map (F.kernel e') = _
  rw [← Measure.map_congr hEq,← Measure.map_map hm hη.measurable,hη.map_eq]

/-- Unweighted total source mass has a translation-invariant distribution. -/
theorem map_fullSHETotalSource_eq_origin
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    whiteNoiseLaw.map (fun ω => ∫ z, F.kernel ⟨((z,0),(y,t)),mem_univ _,mem_univ _,ht⟩ ω) =
      whiteNoiseLaw.map (fullSHEInitialMass ht F univ 0 (fun _ => 0)) := by
  let e (y z : ℝ) : SHEEndpointDomain univ := ⟨((z,0),(y,t)),mem_univ _,mem_univ _,ht⟩
  let p := measurePreserving_spatialAffineOnTime (show (1:ℝ)^2=1 by norm_num) 0 y
  let η := reindexWhiteNoise p
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise p
  have hP : ∀ᵐ ω ∂whiteNoiseLaw, ∀ z, F.kernel (e y (z+y)) (η ω) = F.kernel (e 0 z) ω := by
    filter_upwards [F.ae_spatialAffineOnTime (show (1:ℝ)^2=1 by norm_num) 0 y] with ω hω z
    have he : spatialAffineSHEEndpoint 1 0 y (e 0 z) = e y (z+y) := by
      apply Subtype.ext
      simp [e,spatialAffineSHEEndpoint,spatialAffineOnTime]
    simpa only [η,p,he,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,zero_div,neg_zero,
      sub_zero,exp_zero,one_mul] using hω (e 0 z)
  let M (ω : NoiseTests → ℝ) := ∫ z, F.kernel (e y z) ω
  have mM : Measurable M := by
    have me : Measurable (e y) := ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
    have mg : Measurable (fun q : (NoiseTests → ℝ) × ℝ => F.kernel (e y q.2) q.1) :=
      mF.comp ((me.comp measurable_snd).prodMk measurable_fst)
    exact (mg.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hEq : M ∘ η =ᵐ[whiteNoiseLaw] fullSHEInitialMass ht F univ 0 (fun _ => 0) := by
    filter_upwards [hP] with ω hω
    let f (z : ℝ) := F.kernel (e y z) (η ω)
    have hm : MeasurableEmbedding (fun z : ℝ => z+y) :=
      (Homeomorph.addRight y).isClosedEmbedding.measurableEmbedding
    have he := ((measurePreserving_add_right (volume : Measure ℝ) y).setIntegral_preimage_emb
      hm f univ).symm
    simp only [preimage_univ,Measure.restrict_univ] at he
    have he' : (∫ z, f z) = ∫ z, F.kernel (e 0 z) ω := he.trans (integral_congr_ae (ae_of_all _ hω))
    simpa only [M,Function.comp_apply,f,e,fullSHEInitialMass,exp_zero,one_mul,Measure.restrict_univ] using he'
  change whiteNoiseLaw.map M = _
  rw [← Measure.map_congr hEq,← Measure.map_map mM hη.measurable,hη.map_eq]

/-- An arbitrary terminal point has an integrable source profile. -/
theorem ae_integrable_fullSHESource
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      Integrable (fun z : ℝ => F.kernel ⟨((z,0),(y,t)),mem_univ _,mem_univ _,ht⟩ ω) := by
  let e (v x : ℝ) : SHEEndpointDomain univ := ⟨((x,0),(v,t)),mem_univ _,mem_univ _,ht⟩
  let p := measurePreserving_spatialAffineOnTime (show (1:ℝ)^2=1 by norm_num) 0 (-y)
  let η := reindexWhiteNoise p
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise p
  filter_upwards [hη.quasiMeasurePreserving.ae (ae_integrable_fullSHEOriginSource F mF ht),
    F.ae_spatialAffineOnTime (show (1:ℝ)^2=1 by norm_num) 0 (-y)] with ω hI he
  let g (z : ℝ) := F.kernel (e 0 z) (η ω)
  have hE (z : ℝ) : g (z-y) = F.kernel (e y z) ω := by
    have hA : spatialAffineSHEEndpoint 1 0 (-y) (e y z) = e 0 (z-y) := by
      apply Subtype.ext
      simp [e,spatialAffineSHEEndpoint,spatialAffineOnTime,sub_eq_add_neg]
    simpa only [g,η,p,hA,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,zero_div,
      neg_zero,sub_zero,exp_zero,one_mul] using he (e y z)
  have h' := (measurePreserving_add_right (volume : Measure ℝ) (-y)).integrable_comp
    (g := g) hI.aestronglyMeasurable
  exact (h'.mpr hI).congr (ae_of_all _ fun z => by
    change g (z+-y) = F.kernel (e y z) ω
    rw [← sub_eq_add_neg]
    exact hE z)

end HalfSpaceKPZ.Polymer
