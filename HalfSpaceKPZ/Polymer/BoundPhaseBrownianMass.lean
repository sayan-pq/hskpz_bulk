module

public import HalfSpaceKPZ.Polymer.BoundPhaseShear
public import HalfSpaceKPZ.Probability.BrownianSuperposition
public import HalfSpaceKPZ.Probability.SHEContinuousPositivity

/-! # Full-space half-Brownian masses and their spatial shifts -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Pointwise integrand of the full-space half-Brownian superposition. -/
@[expose] noncomputable def fullHalfBrownianIntegrand {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (b y u : ℝ)
    (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) : ℝ :=
  exp (z.1 u.toNNReal+b*u) * F.kernel ⟨((u,0),(y,t)),mem_univ _,mem_univ _,ht⟩ z.2

private theorem measurable_fullSHEInitialEndpoint {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Measurable (fun u : ℝ ↦ (⟨((u,0),(y,t)),mem_univ _,mem_univ _,ht⟩ : SHEEndpointDomain univ)) :=
  ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk

/-- A jointly measurable initial weight gives a measurable mass. -/
theorem measurable_fullSHEInitialMass {Ω : Type*} [MeasurableSpace Ω] {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (S : Set ℝ) (y : ℝ)
    {B : Ω → ℝ → ℝ} (mB : Measurable (fun q : ℝ × Ω ↦ B q.2 q.1))
    {ω : Ω → NoiseTests → ℝ} (mω : Measurable ω) :
    Measurable (fun z ↦ fullSHEInitialMass ht F S y (B z) (ω z)) := by
  have hF := mF.comp (((measurable_fullSHEInitialEndpoint ht y).comp measurable_fst).prodMk
    (mω.comp measurable_snd))
  exact (mB.exp.mul hF).stronglyMeasurable.integral_prod_left'.measurable

/-- At a fixed positive time the full-space half-Brownian integrand with
any fixed drift is integrable almost surely. -/
theorem ae_integrableOn_fullHalfBrownianIntegrand {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (b y : ℝ) :
    ∀ᵐ z ∂brownianNoiseLaw, IntegrableOn (fun u ↦ fullHalfBrownianIntegrand ht F b y u z) (Ioi 0) := by
  let Ω := C(ℝ≥0,ℝ) × (NoiseTests → ℝ)
  let ρ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let G (q : ℝ × Ω) := brownianInitialWeight (-b) q.1.toNNReal q.2.1 *
    F.kernel ⟨((q.1,0),(y,t)),mem_univ _,mem_univ _,ht⟩ q.2.2
  have mG : Measurable G :=
    ((measurable_brownianInitialWeight (-b)).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd.fst)).mul
      (mF.comp (((measurable_fullSHEInitialEndpoint ht y).comp measurable_fst).prodMk measurable_snd.snd))
  let L := brownianSHEIntegrand fullSHEKernelBound (-b) 0 t y ht
  have hGL u : (fun z ↦ G (u,z)) =ᵐ[brownianNoiseLaw] ⇑(L u) := by
    let e : SHEEndpointDomain univ := ⟨((u,0),(y,t)),mem_univ _,mem_univ _,ht⟩
    let W := sheChaosKernel (a := (u,0)) (b := (y,t)) (fullSHEKernelBound (t-0)) ht
    have hK : F.kernel e =ᵐ[whiteNoiseLaw] ⇑W := (F.ae_eq e).symm
    filter_upwards [coeFn_l2Tensor (brownianInitialL2 (-b) u.toNNReal) W,
      Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_brownianInitialL2 (-b) u.toNNReal),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hK] with z hT hB hN
    change G (u,z) = l2Tensor (brownianInitialL2 (-b) u.toNNReal) W z
    rw [hT]
    exact congrArg₂ (· * ·) hB.symm hN
  have hi := integrable_prod_of_integrable_L2 (η := ρ) mG hGL
    (integrableOn_brownianSHEIntegrand fullSHEKernelBound (-b) 0 t y ht)
  filter_upwards [hi.prod_left_ae] with z hz
  apply hz.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
  dsimp [G,brownianInitialWeight,fullHalfBrownianIntegrand]
  rw [max_eq_left (le_of_lt hu),neg_mul,sub_neg_eq_add]

/-- Brownian increments about `a`, continued on each side using a
Brownian marginal. Only the portion above `-a` is used in (3.22). -/
@[expose] noncomputable def boundPhaseBrownianShift (a : ℝ≥0) (p : C(ℝ≥0,ℝ)) (u : ℝ) : ℝ :=
  if 0 ≤ u then shiftedBrownianPath a p u.toNNReal else reversedBrownianPath a p (-u).toNNReal

theorem measurable_boundPhaseBrownianShift (a : ℝ≥0) :
    Measurable (fun q : ℝ × C(ℝ≥0,ℝ) ↦ boundPhaseBrownianShift a q.2 q.1) := by
  have hEval : Continuous (fun q : C(ℝ≥0,ℝ) × ℝ≥0 ↦ q.1 q.2) := continuous_eval
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
    (hEval.measurable.comp (((measurable_shiftedBrownianPath a).comp measurable_snd).prodMk measurable_fst.real_toNNReal))
    (hEval.measurable.comp (((measurable_reversedBrownianPath a).comp measurable_snd).prodMk measurable_fst.neg.real_toNNReal))

theorem boundPhaseBrownianShift_eq {a : ℝ≥0} (p : C(ℝ≥0,ℝ)) {u : ℝ} (hu : -(a : ℝ) ≤ u) :
    boundPhaseBrownianShift a p u = p ((a : ℝ)+u).toNNReal-p a := by
  by_cases hu₀ : 0 ≤ u
  · rw [boundPhaseBrownianShift,ite_eq_left hu₀]
    change p (a+u.toNNReal)-p a = _
    have h : a+u.toNNReal = ((a : ℝ)+u).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add,Real.coe_toNNReal _ hu₀]
      exact (Real.coe_toNNReal ((a : ℝ)+u) (add_nonneg a.property hu₀)).symm
    rw [h]
  · rw [boundPhaseBrownianShift,ite_eq_right hu₀]
    have hu' : (-u).toNNReal ≤ a := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ (by linarith)]
      linarith
    change p (a-(-u).toNNReal)-p (max a (-u).toNNReal) = _
    rw [max_eq_left hu']
    have h : a-(-u).toNNReal = ((a : ℝ)+u).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_sub hu',Real.coe_toNNReal _ (by linarith),Real.coe_toNNReal _ (by linarith)]
      ring
    rw [h]

/-- The half-Brownian mass of the full-space kernel, at a fixed endpoint. -/
@[expose] noncomputable def fullHalfBrownianMass {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (b y : ℝ)
    (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) : ℝ :=
  fullSHEInitialMass ht F (Ioi 0) y (fun u ↦ z.1 u.toNNReal+b*u) z.2

theorem measurable_fullHalfBrownianMass {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (b y : ℝ) : Measurable (fullHalfBrownianMass ht F b y) := by
  have h : Continuous (fun q : ℝ × C(ℝ≥0,ℝ) ↦ q.2 q.1.toNNReal+b*q.1) :=
    (continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))).add
      (continuous_const.mul continuous_fst)
  exact measurable_fullSHEInitialMass ht F mF _ y
    (h.measurable.comp (measurable_fst.prodMk measurable_snd.fst)) measurable_snd

/-- The mass of the full-space kernel with Brownian data recentered at `a`. -/
@[expose] noncomputable def boundPhaseFullMass {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (a : ℝ≥0) (S : Set ℝ)
    (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) : ℝ :=
  fullSHEInitialMass ht F S 0 (boundPhaseBrownianShift a z.1) z.2

theorem measurable_boundPhaseFullMass {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (a : ℝ≥0) (S : Set ℝ) : Measurable (boundPhaseFullMass ht F a S) :=
  measurable_fullSHEInitialMass ht F mF S 0 (B := fun z ↦ boundPhaseBrownianShift a z.1)
    ((measurable_boundPhaseBrownianShift a).comp (measurable_fst.prodMk measurable_snd.fst)) measurable_snd

private theorem measurePreserving_prod_path_noise
    {f : C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ)} (mf : Measurable f) (hf : HasLaw f brownianPathLaw brownianPathLaw)
    {g : (NoiseTests → ℝ) → (NoiseTests → ℝ)} (hg : MeasurePreserving g whiteNoiseLaw whiteNoiseLaw) :
    MeasurePreserving (Prod.map f g) brownianNoiseLaw brownianNoiseLaw :=
  ⟨mf.prodMap hg.measurable,by
    change (brownianPathLaw.prod whiteNoiseLaw).map (Prod.map f g) = brownianPathLaw.prod whiteNoiseLaw
    rw [← Measure.map_prod_map _ _ mf hg.measurable,hf.map_eq,hg.map_eq]⟩

/-- The halves of the recentered mass both have the zero-drift half-Brownian
law. The positive-half mass bounds the mass truncated at `-a` below, and the
sum of both halves bounds it above, on the same sample space. -/
theorem boundPhaseHalfMasses {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel)) (a : ℝ≥0) :
    let P := boundPhaseFullMass ht F a (Ioi 0)
    let Q := boundPhaseFullMass ht F a (Iic 0)
    let A := boundPhaseFullMass ht F a (Ioi (-(a : ℝ)))
    let law := brownianNoiseLaw.map (fullHalfBrownianMass ht F 0 0)
    HasLaw P law brownianNoiseLaw ∧ HasLaw Q law brownianNoiseLaw ∧
      (∀ᵐ z ∂brownianNoiseLaw, 0 < P z ∧ 0 < Q z ∧ P z ≤ A z ∧ A z ≤ P z + Q z) := by
  intro P Q A law
  let Ω := C(ℝ≥0,ℝ) × (NoiseTests → ℝ)
  let H := fullHalfBrownianMass ht F 0 0
  let f (z : Ω) (u : ℝ) := exp (boundPhaseBrownianShift a z.1 u) *
    F.kernel ⟨((u,0),(0,t)),mem_univ _,mem_univ _,ht⟩ z.2
  let e := reindexWhiteNoise (measurePreserving_spatialAffineOnTime (show (-1:ℝ)^2 = 1 by norm_num) 0 0)
  let G := Prod.map (shiftedBrownianPath a) (id : (NoiseTests → ℝ) → _)
  let J := Prod.map (reversedBrownianPath a) e
  have hG : MeasurePreserving G brownianNoiseLaw brownianNoiseLaw :=
    measurePreserving_prod_path_noise (measurable_shiftedBrownianPath a) (hasLaw_shiftedBrownianPath a)
      (MeasurePreserving.id _)
  have hJ : MeasurePreserving J brownianNoiseLaw brownianNoiseLaw :=
    measurePreserving_prod_path_noise (measurable_reversedBrownianPath a) (hasLaw_reversedBrownianPath a)
      (measurePreserving_reindexWhiteNoise (measurePreserving_spatialAffineOnTime (show (-1:ℝ)^2 = 1 by norm_num) 0 0))
  have hpos (z : Ω) {u : ℝ} (hu : 0 ≤ u) : f z u = fullHalfBrownianIntegrand ht F 0 0 u (G z) := by
    simp [f,fullHalfBrownianIntegrand,boundPhaseBrownianShift,hu,G]
  have hneg : ∀ᵐ z ∂brownianNoiseLaw, ∀ u : ℝ, u ≤ 0 →
      f z u = fullHalfBrownianIntegrand ht F 0 0 (-u) (J z) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (F.ae_spatialAffineOnTime (show (-1:ℝ)^2 = 1 by norm_num) 0 0)] with z hz
    intro u hu
    let E : SHEEndpointDomain univ := ⟨((u,0),(0,t)),mem_univ _,mem_univ _,ht⟩
    have hE : spatialAffineSHEEndpoint (-1) 0 0 E = ⟨((-u,0),(0,t)),mem_univ _,mem_univ _,ht⟩ := by
      apply Subtype.ext
      simp [spatialAffineSHEEndpoint,spatialAffineOnTime,E]
    have hK := hz E
    rw [hE] at hK
    simp only [zero_mul,zero_pow two_ne_zero,mul_zero,zero_div,sub_zero,exp_zero,one_mul] at hK
    have hB : boundPhaseBrownianShift a z.1 u = reversedBrownianPath a z.1 (-u).toNNReal := by
      rcases lt_or_eq_of_le hu with hu'|rfl
      · exact ite_eq_right (not_le_of_gt hu')
      · simp [boundPhaseBrownianShift,shiftedBrownianPath,reversedBrownianPath]
    change exp (boundPhaseBrownianShift a z.1 u)*F.kernel E z.2 =
      exp (reversedBrownianPath a z.1 (-u).toNNReal+0*(-u))*F.kernel _ (e z.2)
    rw [hB,zero_mul,add_zero,hK]
  have hN := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hEmb : MeasurableEmbedding (fun u : ℝ ↦ -u) := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hPre : (fun u : ℝ ↦ -u) ⁻¹' Ici (0:ℝ) = Iic 0 := by ext u; simp
  have hposMass : P = H ∘ G := by
    funext z
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ hpos z (le_of_lt hu)
  have hnegMass : Q =ᵐ[brownianNoiseLaw] H ∘ J := by
    filter_upwards [hneg] with z hz
    change (∫ u in Iic (0:ℝ), f z u) = ∫ u in Ioi (0:ℝ), fullHalfBrownianIntegrand ht F 0 0 u (J z)
    rw [← integral_Ici_eq_integral_Ioi,← hN.setIntegral_preimage_emb hEmb
      (fun u ↦ fullHalfBrownianIntegrand ht F 0 0 u (J z)) (Ici 0), hPre]
    exact setIntegral_congr_fun measurableSet_Iic fun u hu ↦ hz u hu
  have hLaw (K : Ω → Ω) (hK : MeasurePreserving K brownianNoiseLaw brownianNoiseLaw) :
      HasLaw (H ∘ K) law brownianNoiseLaw := by
    have mH := measurable_fullHalfBrownianMass ht F mF 0 0
    exact HasLaw.comp (⟨mH.aemeasurable,rfl⟩ : HasLaw H law brownianNoiseLaw) hK.hasLaw
  refine ⟨(hLaw G hG).congr (Eventually.of_forall fun z ↦ congrFun hposMass z),
    (hLaw J hJ).congr hnegMass,?_⟩
  have hi := ae_integrableOn_fullHalfBrownianIntegrand ht F mF 0 0
  filter_upwards [hG.quasiMeasurePreserving.ae hi,hJ.quasiMeasurePreserving.ae hi,hneg,
    Measure.quasiMeasurePreserving_snd.ae F.ae_pos_full] with z hiP hiQ hn hp
  have hfp (u : ℝ) : 0 < f z u := mul_pos (exp_pos _) (hp _)
  have hSupp : Function.support (f z) = univ := eq_univ_of_forall fun u ↦ (hfp u).ne'
  have hIP : IntegrableOn (f z) (Ioi 0) := hiP.congr_fun (fun u hu ↦ (hpos z (le_of_lt hu)).symm) measurableSet_Ioi
  have hIQ : IntegrableOn (f z) (Iic 0) := by
    have hiQ' := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hiQ
    have h := (hN.integrableOn_comp_preimage hEmb).mpr hiQ'
    rw [hPre] at h
    exact h.congr_fun (fun u hu ↦ (hn u hu).symm) measurableSet_Iic
  have hIall : Integrable (f z) := by
    rw [← integrableOn_univ,← Ioi_union_Iic (a := (0:ℝ))]
    exact hIP.union hIQ
  have hA : Ioi (-(a : ℝ)) ⊆ (univ : Set ℝ) := subset_univ _
  refine ⟨?_,?_,?_,?_⟩
  · exact (integral_pos_iff_support_of_nonneg (fun u ↦ (hfp u).le) hIP).mpr (by
      rw [hSupp,Measure.restrict_apply_univ,Real.volume_Ioi]; exact ENNReal.zero_lt_top)
  · exact (integral_pos_iff_support_of_nonneg (fun u ↦ (hfp u).le) hIQ).mpr (by
      rw [hSupp,Measure.restrict_apply_univ,Real.volume_Iic]; exact ENNReal.zero_lt_top)
  · exact setIntegral_mono_set (hIall.integrableOn) (Eventually.of_forall fun u ↦ (hfp u).le)
      (Eventually.of_forall (Ioi_subset_Ioi (neg_nonpos.mpr a.property)))
  · change (∫ u in Ioi (-(a : ℝ)), f z u) ≤ (∫ u in Ioi (0:ℝ), f z u)+(∫ u in Iic (0:ℝ), f z u)
    rw [← setIntegral_union (Ioi_disjoint_Iic le_rfl) measurableSet_Iic hIP hIQ,Ioi_union_Iic,Measure.restrict_univ]
    simpa only [Measure.restrict_univ] using
      setIntegral_mono_set hIall.integrableOn (Eventually.of_forall fun u ↦ (hfp u).le) (Eventually.of_forall hA)

/-- The right-hand side of (3.21) has the law of the recentered mass in
(3.22), with the factor two and the Gaussian Brownian offset retained. -/
theorem hasLaw_boundPhaseFullMass_shear {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (b x : ℝ) (ha : 0 ≤ b*t-x) :
    let a := (b*t-x).toNNReal
    HasLaw (fun z ↦ 2*exp (b^2*t/2-b*x+z.1 a)*boundPhaseFullMass ht F a (Ioi (-(a : ℝ))) z)
      (brownianNoiseLaw.map (fun z ↦ 2*fullHalfBrownianMass ht F b (-x) z)) brownianNoiseLaw := by
  intro a
  let η := reindexWhiteNoise (measurePreserving_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) (-b) (b*t-x))
  let J := Prod.map (id : C(ℝ≥0,ℝ) → _) η
  have hJ : MeasurePreserving J brownianNoiseLaw brownianNoiseLaw :=
    measurePreserving_prod_path_noise measurable_id ⟨aemeasurable_id,Measure.map_id⟩
      (measurePreserving_reindexWhiteNoise (measurePreserving_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) (-b) (b*t-x)))
  have mH := (measurable_fullHalfBrownianMass ht F mF b (-x)).const_mul 2
  refine (HasLaw.fun_comp (⟨mH.aemeasurable,rfl⟩ : HasLaw
    (fun z ↦ 2*fullHalfBrownianMass ht F b (-x) z) _ brownianNoiseLaw) hJ.hasLaw).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_boundPhaseShear ht F b x)] with z hz
  let B : ℝ → ℝ := fun u ↦ z.1 u.toNNReal
  have hz' : fullHalfBrownianMass ht F b (-x) (J z) =
      exp (b^2*t/2-b*x+z.1 a)*fullSHEInitialMass ht F (Ioi (-(b*t-x))) 0
        (fun u ↦ z.1 (b*t-x+u).toNNReal-z.1 a) z.2 := hz B
  have hca : (a : ℝ) = b*t-x := Real.coe_toNNReal _ ha
  have hMass : boundPhaseFullMass ht F a (Ioi (-(a : ℝ))) z =
      fullSHEInitialMass ht F (Ioi (-(b*t-x))) 0
        (fun u ↦ z.1 (b*t-x+u).toNNReal-z.1 a) z.2 := by
    unfold boundPhaseFullMass
    rw [← hca]
    unfold fullSHEInitialMass
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [boundPhaseBrownianShift_eq _ (le_of_lt hu)]
  rw [hz',hMass,mul_assoc]

end HalfSpaceKPZ.Polymer
