module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeUpwardGain
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeAcceptance

/-! # A high lower wall cannot occupy a macroscopic interval under a capped top bridge -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- The cap event is measurable in the uniform path topology. -/
@[expose] def brownianCompactTopBridgeCap (T : ℝ≥0) (M : ℝ) : Set (Fin 1 → C(Iic T,ℝ)) :=
  {f | ∀ s : Iic T, |f 0 s| ≤ M}

theorem measurableSet_brownianCompactTopBridgeCap (T : ℝ≥0) (M : ℝ) :
    MeasurableSet (brownianCompactTopBridgeCap T M) := by
  have hF (s : Iic T) : Continuous (fun f : Fin 1 → C(Iic T,ℝ) ↦ |f 0 s|) :=
    ((continuous_eval_const s).comp (continuous_apply 0)).abs
  have h : IsClosed (brownianCompactTopBridgeCap T M) := by
    unfold brownianCompactTopBridgeCap
    rw [show {f : Fin 1 → C(Iic T,ℝ) | ∀ s : Iic T, |f 0 s| ≤ M} =
      ⋂ s : Iic T, {f | |f 0 s| ≤ M} by ext f; simp]
    exact isClosed_iInter fun s ↦ isClosed_le (hF s) continuous_const
  exact h.measurableSet

/-- The high part of the wall on the center half of the window. -/
@[expose] def brownianSoftHighWallSet (T : ℝ≥0) (M e : ℝ) (g : C(ℝ≥0,ℝ)) : Set ℝ :=
  Icc ((T:ℝ)/4) (3*(T:ℝ)/4) ∩ {s | M+e ≤ g s.toNNReal}

theorem measurableSet_brownianSoftHighWallSet (T : ℝ≥0) (M e : ℝ) (g : C(ℝ≥0,ℝ)) :
    MeasurableSet (brownianSoftHighWallSet T M e g) := measurableSet_Icc.inter
  (measurableSet_le measurable_const (g.continuous.measurable.comp continuous_real_toNNReal.measurable))

theorem brownianSoftBridgeInteraction_eq_of_paths_eqOn {T : ℝ≥0} (H : C(ℝ,ℝ))
    {f F g G : C(ℝ≥0,ℝ)} (hf : EqOn f F (Iic T)) (hg : EqOn g G (Iic T)) :
    brownianSoftBridgeInteraction T H f g = brownianSoftBridgeInteraction T H F G := by
  unfold brownianSoftBridgeInteraction bridgeSoftWeight
  congr 3
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have ht : s.toNNReal ∈ Iic T := (Real.toNNReal_le_iff_le_coe).2 hs.2
  change H (g s.toNNReal-f s.toNNReal) = H (G s.toNNReal-F s.toNNReal)
  rw [hf ht,hg ht]

theorem brownianSoftBridgeTopBlockWeight_singleton_eq (T : ℝ≥0) (H : C(ℝ,ℝ)) (f g : BrownianBridgeFamily 1) :
    brownianSoftBridgeTopBlockWeight T H (g,f) = brownianSoftBridgeInteraction T H (f 0) (g 0) := by
  simp [brownianSoftBridgeTopBlockWeight,brownianSoftBridgeChainWeight,consecutiveGridProduct]

theorem gaussianReal_midpoint_bin_pos {T : ℝ≥0} (hT : 0 < T) (A : ℝ) :
    0 < gaussianReal 0 (T/4) (Icc (A+1) (A+2)) := by
  have hVar : (T/4:ℝ≥0) ≠ 0 := (show 0 < T/4 from div_pos hT (by norm_num)).ne'
  rw [gaussianReal_apply _ hVar]
  apply (lintegral_pos_iff_support (measurable_gaussianPDF _ _)).2
  rw [show Function.support (gaussianPDF 0 (T/4)) = univ from
    eq_univ_of_forall fun x ↦ (gaussianPDF_pos _ hVar x).ne',Measure.restrict_apply_univ,Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (by linarith)

/-- Inverse gain from a favorable midpoint bin of fixed width. -/
@[expose] def brownianSoftWallOccupationBound (T : ℝ≥0) (σ κ M e d : ℝ) (c : ℝ≥0) : ℝ≥0∞ :=
  (gaussianReal 0 (T/4) (Icc (2*M/σ+1) (2*M/σ+2)) *
    ENNReal.ofReal (exp (d * (κ * ((c:ℝ)^2 * exp ((c:ℝ)*e)) *
      (1 - exp (-(c:ℝ)*(σ/2)))))))⁻¹

/-- Times on the central half of the window at which the lower wall exceeds
the upper bridge by at least the specified gap. -/
@[expose] def brownianSoftReverseGapSet (T : ℝ≥0) (e : ℝ)
    (f g : C(ℝ≥0,ℝ)) : Set ℝ :=
  Icc ((T:ℝ)/4) (3*(T:ℝ)/4) ∩ {s | e ≤ g s.toNNReal-f s.toNNReal}

theorem measurableSet_brownianSoftReverseGapSet (T : ℝ≥0) (e : ℝ) (f g : C(ℝ≥0,ℝ)) :
    MeasurableSet (brownianSoftReverseGapSet T e f g) := measurableSet_Icc.inter
  (measurableSet_le measurable_const ((g.continuous.measurable.comp continuous_real_toNNReal.measurable).sub
    (f.continuous.measurable.comp continuous_real_toNNReal.measurable)))

/-- Capped bridges with a macroscopic interval of reversed order have small
conditional soft mass by comparison with an upward-shifted midpoint bin. -/
theorem brownianSoftNearestLowerCompactKernel_event_le_of_reverseGapOccupation {σ κ M e d : ℝ}
    (hσ : 0 < σ) (hκ : 0 ≤ κ) (_hM : 0 ≤ M) (_hd : 0 ≤ d) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    (p : BrownianCompactOneLowerParameters 0 T) (hA : |p.1.1 0| ≤ M) (hB : |p.1.2 0| ≤ M)
    {C : Set (Fin 1 → C(Iic T,ℝ))} (mC : MeasurableSet C) (hCap : C ⊆ brownianCompactTopBridgeCap T M)
    (hOcc : ∀ f ∈ C, d ≤ volume.real (brownianSoftReverseGapSet T e
      (brownianBridgeWindowExtend T f 0) (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0))) :
    brownianSoftNearestLowerCompactKernel 0 σ hT (scaledPrefactorExponentialBridgeHamiltonian κ c) p C ≤
      brownianSoftWallOccupationBound T σ κ M e d c := by
  let a := p.1.1 0
  let b := p.1.2 0
  let H := scaledPrefactorExponentialBridgeHamiltonian κ c
  have hH (x : ℝ) : 0 ≤ H x := scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _
  let g := brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0
  let P := brownianCompactOneLowerBandParameters 0 T p
  let R := brownianCompactOneLowerReference 0 σ hT p
  let D := brownianBridgeWindowRestrict (ι := Fin 1) T
  let W (f : BrownianBridgeFamily 1) := brownianSoftBridgeTopBlockWeight T H (P.2.2.1,f)
  let U (f : Fin 1 → C(Iic T,ℝ)) := brownianSoftBridgeInteraction T H (brownianBridgeWindowExtend T f 0) g
  let ρ := brownianPathLaw.map (brownianBridgeMidpointResidual T (a/σ) (b/σ))
  let ν := gaussianReal 0 (T/4)
  let F (z : C(ℝ≥0,ℝ) × ℝ) : Fin 1 → C(Iic T,ℝ) := fun _ ↦ (brownianBridgeFromMidpoint σ T z).restrict (Iic T)
  let Z (z : C(ℝ≥0,ℝ) × ℝ) := U (F z)
  let Q := κ*((c:ℝ)^2*exp ((c:ℝ)*e))*(1-exp (-(c:ℝ)*(σ/2)))
  let B := ENNReal.ofReal (exp (d*Q))
  let J := Icc (2*M/σ+1) (2*M/σ+2)
  have mD : Measurable D := measurable_brownianBridgeWindowRestrict T
  have mF : Measurable F := Measurable.of_eval fun _ ↦
    (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable.comp
      (measurable_brownianBridgeFromMidpoint σ T)
  have mW : Measurable W := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp (measurable_const.prodMk measurable_id)
  have mU : Measurable U := (measurable_brownianSoftBridgeInteraction _ _).comp ((
    (measurable_pi_apply 0).comp (measurable_brownianBridgeWindowExtend T)).prodMk measurable_const)
  have mZ : Measurable Z := mU.comp mF
  have hWeight (f : BrownianBridgeFamily 1) : W f = U (D f) := by
    unfold W U
    rw [brownianSoftBridgeTopBlockWeight_singleton_eq]
    exact brownianSoftBridgeInteraction_eq_of_paths_eqOn H (brownianBridgeWindowExtend_restrict_eqOn T f 0) (fun _ _ ↦ rfl)
  have hWeightF (z : C(ℝ≥0,ℝ) × ℝ) : Z z = brownianSoftBridgeInteraction T H (brownianBridgeFromMidpoint σ T z) g := by
    let u : BrownianBridgeFamily 1 := fun _ ↦ brownianBridgeFromMidpoint σ T z
    exact brownianSoftBridgeInteraction_eq_of_paths_eqOn H (fun s hs ↦ (brownianBridgeWindowExtend_restrict_eqOn T u 0 hs).symm) (fun _ _ ↦ rfl)
  have hRef : R.map D = (ρ.prod ν).map F := by
    let E (f : BrownianBridgeFamily 1) := f 0
    let r (f : C(ℝ≥0,ℝ)) := f.restrict (Iic T)
    let Dup (f : C(Iic T,ℝ)) : Fin 1 → C(Iic T,ℝ) := fun _ ↦ f
    have mE : Measurable E := measurable_pi_apply 0
    have mr : Measurable r := (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable
    have mDup : Measurable Dup := Measurable.of_eval fun _ ↦ measurable_id
    have hE : R.map E = scaledBrownianBridgeReferenceMeasure σ T a b := by
      unfold R E
      rw [brownianCompactOneLowerReference_apply,brownianBridgeFamilyReferenceKernel_apply_pi,Measure.pi_map_eval]
      have hEmpty : (Finset.univ.erase (0:Fin 1)) = ∅ := by
        ext j
        have : j = 0 := Subsingleton.elim j 0
        subst j
        simp
      rw [hEmpty,Finset.prod_empty,one_smul]
      rfl
    have hD : D = Dup ∘ r ∘ E := by
      funext f i
      have hi : i = 0 := Subsingleton.elim i 0
      subst i
      rfl
    rw [hD,← Measure.map_map mDup (mr.comp mE),← Measure.map_map mr mE,hE]
    rw [show r = (fun f : C(ℝ≥0,ℝ) ↦ f.restrict (Iic T)) from rfl,
      map_scaledBrownianBridgeReferenceMeasure_restrict_midpoint hT σ a b]
    exact Measure.map_map mDup (mr.comp (measurable_brownianBridgeFromMidpoint σ T))
  have hD : (R.withDensity W).map D = ((ρ.prod ν).withDensity Z).map F := by
    rw [map_withDensity_comp_eq mD hRef mU (fun f ↦ (hWeight f).symm),
      map_withDensity_comp_eq mF rfl mU (fun _ ↦ rfl)]
  have hInt : (∫⁻ f, W f ∂R) = ∫⁻ z, Z z ∂ρ.prod ν := by
    have h := congrArg (fun μ : Measure (Fin 1 → C(Iic T,ℝ)) ↦ μ univ) hD
    simpa only [Measure.map_apply mD MeasurableSet.univ,Measure.map_apply mF MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using h
  have hRes : ∀ᵐ r ∂ρ, r (T/2) = (a/σ+b/σ)/2 := by
    rw [ae_map_iff (measurable_brownianBridgeMidpointResidual T (a/σ) (b/σ)).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)]
    exact ae_of_all _ (brownianBridgeMidpointResidual_at_midpoint hT (a/σ) (b/σ))
  have hBin : ∀ᵐ r ∂ρ, ∀ x, F (r,x) ∈ C → ∀ y ∈ J, B*Z (r,x) ≤ Z (r,y) := by
    filter_upwards [hRes] with r hr
    intro x hx y hy
    have hTmid : T/2 ≤ T := (div_lt_self hT (by norm_num)).le
    have hMid := hCap hx ⟨T/2,hTmid⟩
    change |σ*(r (T/2)+x*brownianBridgeMidpointTent T (T/2))| ≤ M at hMid
    rw [hr,brownianBridgeMidpointTent_at_midpoint hT,mul_one] at hMid
    have hMidEq : σ*((a/σ+b/σ)/2+x) = (a+b)/2+σ*x := by field_simp [hσ.ne']
    rw [hMidEq] at hMid
    have hx' : x ≤ 2*M/σ := by
      apply (le_div_iff₀ hσ).2
      rw [mul_comm]
      linarith only [(abs_le.mp hMid).2,(abs_le.mp hA).1,(abs_le.mp hB).1]
    have hLift : 1 ≤ y-x := by linarith only [hx',hy.1]
    let f := brownianBridgeFromMidpoint σ T (r,x)
    let u := (σ*(y-x)) • brownianBridgeMidpointTent T
    have hEq : brownianBridgeFromMidpoint σ T (r,y) = f+u := by
      ext t
      change σ*(r t+y*brownianBridgeMidpointTent T t) =
        σ*(r t+x*brownianBridgeMidpointTent T t)+σ*(y-x)*brownianBridgeMidpointTent T t
      ring
    rw [hWeightF,hWeightF,hEq]
    let S := brownianSoftReverseGapSet T e (brownianBridgeWindowExtend T (F (r,x)) 0) g
    have hOcc' : d ≤ volume.real S := hOcc _ hx
    have hS : S ⊆ Icc (0:ℝ) (T:ℝ) := by
      intro z hz
      have h₁ : (T:ℝ)/4 ≤ z := hz.1.1
      have h₂ : z ≤ 3*(T:ℝ)/4 := hz.1.2
      exact ⟨by linarith only [h₁,NNReal.coe_nonneg T],by linarith only [h₂,NNReal.coe_nonneg T]⟩
    have hU (s : ℝ≥0) (_ : s ≤ T) : 0 ≤ u s :=
      mul_nonneg (mul_nonneg hσ.le (by linarith only [hLift])) (brownianBridgeMidpointTent_nonneg hT _)
    have hUS (z : ℝ) (hz : z ∈ S) : σ/2 ≤ u z.toNNReal := by
      have hz₀ : 0 ≤ z := (hS hz).1
      have hTent := brownianBridgeMidpointTent_ge_half hT (t := z.toNNReal)
        (by rw [Real.coe_toNNReal _ hz₀]; exact hz.1.1)
        (by rw [Real.coe_toNNReal _ hz₀]; exact hz.1.2)
      change σ/2 ≤ σ*(y-x)*brownianBridgeMidpointTent T z.toNNReal
      rw [mul_assoc,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hσ.le
      calc
        (2:ℝ)⁻¹ = 1*(1/2) := by norm_num
        _ ≤ (y-x)*brownianBridgeMidpointTent T z.toNNReal :=
          mul_le_mul hLift hTent (by norm_num) (by linarith only [hLift])
    have hGap (z : ℝ) (hz : z ∈ S) : e ≤ g z.toNNReal - f z.toNNReal := by
      have hzT : z.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 (hS hz).2
      have h := hz.2
      change e ≤ g z.toNNReal-(brownianBridgeWindowExtend T (F (r,x)) 0) z.toNNReal at h
      have hEq' : (brownianBridgeWindowExtend T (F (r,x)) 0) z.toNNReal = f z.toNNReal := by
        let H₀ : BrownianBridgeFamily 1 := fun _ ↦ f
        exact (brownianBridgeWindowExtend_restrict_eqOn T H₀ 0 hzT).symm
      rwa [hEq'] at h
    have hGain := bridgeSoftInteraction_upwardGain hκ (half_pos hσ).le c f g u hU
      (measurableSet_brownianSoftReverseGapSet T e _ _) hS hUS hGap
    have hQ : 0 ≤ Q := by
      have h₁ : exp (-(c:ℝ)*(σ/2)) ≤ 1 := exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr c.property) (half_pos hσ).le)
      exact mul_nonneg (mul_nonneg hκ (mul_nonneg (sq_nonneg _) (exp_nonneg _))) (sub_nonneg.mpr h₁)
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hOcc' hQ))) le_rfl).trans hGain
  have hMass := lintegral_indicator_weight_le_of_favorable_bin ρ ν (mF mC) measurableSet_Icc mZ hBin
  let Z₀ := ∫⁻ z, Z z ∂ρ.prod ν
  have hZ₀ : Z₀ ≠ 0 := by
    rw [show Z₀ = brownianSoftNearestLowerAcceptance 0 σ hT H p from hInt.symm.trans
      (brownianSoftNearestLowerAcceptance_eq _ _ _ _ _).symm]
    exact (brownianSoftNearestLowerAcceptance_pos _ _ _ _ _).ne'
  have hZF : Z₀ ≠ ∞ := by
    apply ne_top_of_le_ne_top (by simp : (∫⁻ z, (1:ℝ≥0∞) ∂ρ.prod ν) ≠ ∞)
    apply lintegral_mono
    intro z
    exact brownianSoftBridgeInteraction_le_one _ _ hH _ _
  have hNum : brownianSoftNearestLowerCompactKernel 0 σ hT H p C = Z₀⁻¹*(∫⁻ z in F ⁻¹' C, Z z ∂ρ.prod ν) := by
    rw [brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map 0 σ hT H hH,
      brownianSoftBridgeBandTopProbability_toMeasure 0 σ hT H hH]
    change ((∫⁻ f, W f ∂brownianBridgeFamilyReferenceKernel σ hT P)⁻¹ •
      (brownianBridgeFamilyReferenceKernel σ hT P).withDensity W).map D C = _
    rw [← brownianCompactOneLowerReference_apply,Measure.map_smul _ mD.aemeasurable,hD,
      smul_apply,smul_eq_mul,hInt,Measure.map_apply mF mC,withDensity_apply _ (mF mC)]
  have hBinPos : 0 < ν J := gaussianReal_midpoint_bin_pos hT _
  have hBPos : B ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have hProd : ν J*B ≠ 0 := (ENNReal.mul_pos hBinPos.ne' hBPos).ne'
  have hProdFin : ν J*B ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  change brownianSoftNearestLowerCompactKernel 0 σ hT H p C ≤ (ν J*B)⁻¹
  rw [hNum]
  calc
    _ = (ν J*B)⁻¹*((B*ν J)*(∫⁻ z in F ⁻¹' C, Z z ∂ρ.prod ν)*Z₀⁻¹) := by
      rw [show B*ν J = ν J*B by rw [mul_comm],← mul_assoc,← mul_assoc,
        ENNReal.inv_mul_cancel hProd hProdFin,one_mul,mul_comm]
    _ ≤ (ν J*B)⁻¹*(Z₀*Z₀⁻¹) := mul_le_mul' le_rfl (mul_le_mul' hMass le_rfl)
    _ = _ := by rw [ENNReal.mul_inv_cancel hZ₀ hZF,mul_one]

/-- A high lower-wall occupation gives a small conditional probability that
the top bridge stays in a fixed cap. -/
theorem brownianSoftNearestLowerCompactKernel_cap_le_of_highWallOccupation {σ κ M e d : ℝ}
    (hσ : 0 < σ) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hd : 0 ≤ d) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    (p : BrownianCompactOneLowerParameters 0 T) (hA : |p.1.1 0| ≤ M) (hB : |p.1.2 0| ≤ M)
    (hOcc : d ≤ volume.real (brownianSoftHighWallSet T M e (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0))) :
    brownianSoftNearestLowerCompactKernel 0 σ hT (scaledPrefactorExponentialBridgeHamiltonian κ c) p
      (brownianCompactTopBridgeCap T M) ≤ brownianSoftWallOccupationBound T σ κ M e d c := by
  apply brownianSoftNearestLowerCompactKernel_event_le_of_reverseGapOccupation hσ hκ hM hd hT c p hA hB
    (measurableSet_brownianCompactTopBridgeCap _ _) subset_rfl
  intro f hf
  refine hOcc.trans (measureReal_mono ?_ ?_)
  · intro x hx
    refine ⟨hx.1,?_⟩
    have hxt : x.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 (by
      have h := hx.1.2
      change x ≤ 3*(T:ℝ)/4 at h
      linarith only [h,NNReal.coe_nonneg T])
    have h := (abs_le.mp (hf ⟨x.toNNReal,hxt⟩)).2
    have hg : M+e ≤ (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0) x.toNNReal := hx.2
    change e ≤ (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0) x.toNNReal-
      (brownianBridgeWindowExtend T f 0) x.toNNReal
    have hEq : (brownianBridgeWindowExtend T f 0) x.toNNReal = f 0 ⟨x.toNNReal,hxt⟩ := by
      change f 0 ⟨min x.toNNReal T,min_le_right _ _⟩ = _
      congr 1
      exact Subtype.ext (min_eq_left hxt)
    rw [hEq]
    linarith only [h,hg]
  · exact ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_left)

end HalfSpaceKPZ
