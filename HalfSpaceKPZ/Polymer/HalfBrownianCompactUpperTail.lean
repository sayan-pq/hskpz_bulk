module

public import HalfSpaceKPZ.Polymer.HalfBrownianLowerTail
public import HalfSpaceKPZ.Probability.SHEContinuousIndependence
import Mathlib.Probability.Independence.Integration

/-! # Compact source mass from a two-slab comparison -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- The full-space source mass on the first positive window of KPZ width. -/
@[expose] def fullSHEInitialUnitMass {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (ω : NoiseTests → ℝ) : ℝ :=
  fullSHEInitialMass ht F (Ioc 0 ((t^(1/3:ℝ))^2)) 0 (fun _ ↦ 0) ω

private theorem weighted_bad_fraction_bound {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ρ : Measure X) [IsProbabilityMeasure μ] [SFinite ρ]
    (a b : X → Ω → ℝ≥0∞) (ma : Measurable (Function.uncurry a)) (mb : Measurable (Function.uncurry b))
    (hInd : ∀ x, IndepFun (a x) (b x) μ) (ε : ℝ≥0∞)
    (hA : ∀ᵐ x ∂ρ, (∫⁻ ω, a x ω ∂μ) ≤ ε)
    (hB : ∀ᵐ ω ∂μ, (∫⁻ x, b x ω ∂ρ) = 1) :
    μ {ω | (1/2:ℝ≥0∞) ≤ ∫⁻ x, a x ω*b x ω ∂ρ} ≤ 2*ε := by
  have mG : Measurable (Function.uncurry (fun x ω ↦ a x ω*b x ω)) := ma.mul mb
  have hE : (∫⁻ ω, (∫⁻ x, a x ω*b x ω ∂ρ) ∂μ) ≤ ε := by
    rw [← lintegral_lintegral_swap (μ := ρ) (ν := μ) mG.aemeasurable]
    calc
      _ ≤ ∫⁻ x, ε*(∫⁻ ω, b x ω ∂μ) ∂ρ := by
        apply lintegral_mono_ae
        filter_upwards [hA] with x hx
        have mA : Measurable (a x) := ma.comp (measurable_const.prodMk measurable_id)
        have mB : Measurable (b x) := mb.comp (measurable_const.prodMk measurable_id)
        rw [show (∫⁻ ω, a x ω*b x ω ∂μ) = _ from
          lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun mA mB (hInd x)]
        gcongr
      _ = _ := by
        rw [lintegral_const_mul _ (mb.lintegral_prod_right),
          lintegral_lintegral_swap (μ := ρ) (ν := μ) mb.aemeasurable,lintegral_congr_ae hB,
          lintegral_const,measure_univ,mul_one,mul_one]
  refine (meas_ge_le_lintegral_div mG.lintegral_prod_left.aemeasurable
    (by norm_num : (1/2:ℝ≥0∞) ≠ 0) (by norm_num : (1/2:ℝ≥0∞) ≠ ∞)).trans ?_
  exact (ENNReal.div_le_div hE le_rfl).trans_eq (by
    rw [one_div,div_eq_mul_inv,inv_inv,mul_comm])

private theorem exists_measurable_continuous_profile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ → ℝ) (mX : ∀ y, Measurable (fun ω ↦ X ω y))
    (hX : ∀ᵐ ω ∂μ, Continuous (X ω)) :
    ∃ P : Ω → C(ℝ,ℝ), Measurable P ∧ (∀ᵐ ω ∂μ, ∀ y, P ω y = X ω y) := by
  classical
  obtain ⟨N,hN,mN,hμ⟩ := exists_measurable_superset_of_null (ae_iff.mp hX)
  have hC (ω : Ω) (hω : ω ∈ Nᶜ) : Continuous (X ω) := by
    by_contra hn
    exact hω (hN hn)
  let P (ω : Ω) : C(ℝ,ℝ) := if h : ω ∈ Nᶜ then ⟨X ω,hC ω h⟩ else 0
  refine ⟨P,ContinuousMap.measurable_iff_eval.mpr fun y ↦ ?_,?_⟩
  · have he : (fun ω ↦ P ω y) = (Nᶜ).indicator (fun ω ↦ X ω y) := by
      funext ω
      by_cases h : ω ∈ Nᶜ
      · unfold P
        rw [dite_eq_left h,indicator_of_mem h]
        rfl
      · unfold P
        rw [dite_eq_right h,indicator_of_notMem h]
        rfl
    rw [he]
    exact (mX y).indicator mN.compl
  · filter_upwards [show ∀ᵐ ω ∂μ, ω ∈ Nᶜ by
      rw [ae_iff]
      change μ (Nᶜ)ᶜ = 0
      rw [compl_compl,hμ]]
      with ω hω y
    unfold P
    rw [dite_eq_left hω]
    rfl

private theorem indepFun_continuous_profile_of_eval {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] (μ : Measure Ω)
    (A : Ω → Y) (P : Ω → C(ℝ,ℝ))
    (h : IndepFun A (fun ω y ↦ P ω y) μ) : IndepFun A P μ := by
  let e := MeasurableEquiv.continuousMapToFun ℝ ℝ
  have he : MeasurableSpace.comap (fun f : C(ℝ,ℝ) ↦ (fun y : ℝ ↦ f y))
      (inferInstance : MeasurableSpace (ℝ → ℝ)) = (inferInstance : MeasurableSpace C(ℝ,ℝ)) := by
    change MeasurableSpace.comap (Subtype.val ∘ e) _ = _
    rw [← MeasurableSpace.comap_comp]
    exact e.measurableEmbedding.comap_eq
  change ProbabilityTheory.Kernel.Indep _ _ _ _ at h ⊢
  change ProbabilityTheory.Kernel.Indep _ (MeasurableSpace.comap
    ((fun f : C(ℝ,ℝ) ↦ fun y : ℝ ↦ f y) ∘ P) _) _ _ at h
  rw [← MeasurableSpace.comap_comp,he] at h
  exact h

private theorem indepFun_past_and_future_profile
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {t : ℝ} (ht : 0 < t) :
    let X (ω : NoiseTests → ℝ) (y : ℝ) :=
      F.kernel ⟨((y,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω
    let Y (x : ℝ) (ω : NoiseTests → ℝ) :=
      F.kernel ⟨((0,-t),(x,0)),mem_univ _,mem_univ _,neg_lt_zero.mpr ht⟩ ω
    ∃ P : (NoiseTests → ℝ) → C(ℝ,ℝ), Measurable P ∧
      (∀ᵐ ω ∂whiteNoiseLaw, ∀ y, P ω y = X ω y) ∧
      (∀ x, IndepFun (Y x) P whiteNoiseLaw) := by
  intro X Y
  let e (y : ℝ) : SHEEndpointDomain univ := ⟨((y,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  have he : Continuous e := by
    unfold e
    apply Continuous.subtype_mk
    fun_prop
  obtain ⟨P,mP,hP⟩ := exists_measurable_continuous_profile whiteNoiseLaw X
    (fun y ↦ mF.comp (measurable_const.prodMk measurable_id))
    (F.ae_continuous_and_holder.mono fun _ hω ↦ hω.1.comp he)
  refine ⟨P,mP,hP,fun x ↦ indepFun_continuous_profile_of_eval _ _ _ ?_⟩
  let s (b : Bool) : ℝ := if b then 0 else -t
  let u (b : Bool) : ℝ := if b then t else 0
  have hd : Pairwise fun i j ↦ Disjoint (Ioo (s i) (u i)) (Ioo (s j) (u j)) := by
    intro i j hij
    have h : Disjoint (Ioo (-t) (0:ℝ)) (Ioo 0 t) := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      (not_lt_of_ge h₁.2.le) h₂.1
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact h
    · exact h.symm
    · exact (hij rfl).elim
  have hI := (iIndepFun_continuousSHEVersion_of_disjoint_times (fun _ : Bool ↦ F) s u hd).indepFun
    (show false ≠ true by decide)
  let l : {w : SHEEndpointDomain univ // Ioo w.val.1.2 w.val.2.2 ⊆ Ioo (s false) (u false)} :=
    ⟨⟨((0,-t),(x,0)),mem_univ _,mem_univ _,neg_lt_zero.mpr ht⟩,Subset.rfl⟩
  let r (y : ℝ) : {w : SHEEndpointDomain univ // Ioo w.val.1.2 w.val.2.2 ⊆ Ioo (s true) (u true)} :=
    ⟨e y,Subset.rfl⟩
  have hIX : IndepFun (Y x) X whiteNoiseLaw :=
    hI.comp (measurable_pi_apply l) (Measurable.of_eval fun y ↦ measurable_pi_apply (r y))
  exact hIX.congr EventuallyEq.rfl (hP.mono fun ω hω ↦ (funext hω).symm)


private theorem fullSHEInitialUnitMass_upper_of_two_slabs
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {t : ℝ} (ht : 0 < t)
    {c L : ℝ} (hc : 0 < c) (ε₁ ε₂ : ℝ≥0∞)
    (h₁ : ∀ x ∈ Ioc 0 ((t^(1/3:ℝ))^2),
      whiteNoiseLaw {ω | F.kernel ⟨((0,-t),(x,0)),mem_univ _,mem_univ _,neg_lt_zero.mpr ht⟩ ω < c} ≤ ε₁)
    (h₂ : whiteNoiseLaw {ω | L <
      F.kernel ⟨((0,-t),(0,t)),mem_univ _,mem_univ _,(neg_lt_zero.mpr ht).trans ht⟩ ω} ≤ ε₂) :
    whiteNoiseLaw {ω | 2*L/c < fullSHEInitialUnitMass ht F ω} ≤ 2*ε₁+ε₂ := by
  let Ω := NoiseTests → ℝ
  let s := (t^(1/3:ℝ))^2
  have hs : 0 < s := by unfold s; positivity
  let W := Ioc (0:ℝ) s
  let ρ : Measure ℝ := volume.restrict W
  let e (x : ℝ) : SHEEndpointDomain univ := ⟨((x,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  let e' (x : ℝ) : SHEEndpointDomain univ := ⟨((0,-t),(x,0)),mem_univ _,mem_univ _,neg_lt_zero.mpr ht⟩
  let e₀ : SHEEndpointDomain univ := ⟨((0,-t),(0,t)),mem_univ _,mem_univ _,(neg_lt_zero.mpr ht).trans ht⟩
  let Y (x : ℝ) (ω : Ω) := F.kernel (e' x) ω
  obtain ⟨P,mP,hP,hInd⟩ := indepFun_past_and_future_profile F mF ht
  let G (p : C(ℝ,ℝ)) (x : ℝ) := ENNReal.ofReal (p x)
  let N (p : C(ℝ,ℝ)) := ∫⁻ x, G p x ∂ρ
  have mG : Measurable (fun q : ℝ × C(ℝ,ℝ) ↦ G q.2 q.1) :=
    (continuous_eval.measurable.comp measurable_swap).ennreal_ofReal
  have mN : Measurable N := mG.lintegral_prod_left
  let b (x : ℝ) (ω : Ω) := G (P ω) x / N (P ω)
  have mb : Measurable (Function.uncurry b) :=
    (mG.comp (measurable_fst.prodMk (mP.comp measurable_snd))).div (mN.comp (mP.comp measurable_snd))
  have mY : Measurable (Function.uncurry Y) := by
    have me : Measurable e' := ((measurable_const.prodMk (measurable_id.prodMk measurable_const))).subtype_mk
    exact mF.comp ((me.comp measurable_fst).prodMk measurable_snd)
  let D (ω : Ω) := {x | Y x ω < c}
  let A (x : ℝ) := {ω | Y x ω < c}
  let a (x : ℝ) (ω : Ω) := (A x).indicator (fun _ ↦ (1:ℝ≥0∞)) ω
  have mD (ω : Ω) : MeasurableSet (D ω) :=
    measurableSet_lt (mY.comp (measurable_id.prodMk measurable_const)) measurable_const
  have mA (x : ℝ) : MeasurableSet (A x) :=
    measurableSet_lt (mY.comp (measurable_const.prodMk measurable_id)) measurable_const
  have ma : Measurable (Function.uncurry a) :=
    measurable_const.indicator (measurableSet_lt mY measurable_const)
  have hab (x : ℝ) : IndepFun (a x) (b x) whiteNoiseLaw := by
    have hpast : IndepFun (Y x) P whiteNoiseLaw := hInd x
    let evalA (v : ℝ) := (Iio c).indicator (fun _ ↦ (1:ℝ≥0∞)) v
    let evalB (p : C(ℝ,ℝ)) := G p x / N p
    have mEA : Measurable evalA := measurable_const.indicator measurableSet_Iio
    have mEB : Measurable evalB :=
      (mG.comp (measurable_const.prodMk measurable_id)).div mN
    have hA' : a x = evalA ∘ Y x := by
      funext ω
      change ((Y x) ⁻¹' (Iio c)).indicator ((fun _ : ℝ ↦ (1:ℝ≥0∞)) ∘ Y x) ω = _
      exact Set.indicator_comp_right (Y x)
    rw [hA']
    exact hpast.comp mEA mEB
  have haa : ∀ᵐ x ∂ρ, (∫⁻ ω, a x ω ∂whiteNoiseLaw) ≤ ε₁ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := W) measurableSet_Ioc] with x hx
    unfold a
    rw [lintegral_indicator_const (mA x),one_mul]
    exact h₁ x hx
  have hMass : ∀ᵐ ω ∂whiteNoiseLaw,
      N (P ω) = ENNReal.ofReal (fullSHEInitialUnitMass ht F ω) ∧ 0 < fullSHEInitialUnitMass ht F ω := by
    filter_upwards [hP,F.ae_pos_full] with ω hω hpos
    have hi : Integrable (fun x ↦ P ω x) ρ := (P ω).continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnn : ∀ x, 0 < P ω x := fun x ↦ (hω x).symm ▸ hpos (e x)
    have hReal : (∫ x, P ω x ∂ρ) = fullSHEInitialUnitMass ht F ω := by
      unfold fullSHEInitialUnitMass fullSHEInitialMass
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        change P ω x = exp 0 * F.kernel (e x) ω
        rw [exp_zero,one_mul]
        exact hω x
    constructor
    · rw [← hReal,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x ↦ (hnn x).le)]
    · rw [← hReal]
      apply (integral_pos_iff_support_of_nonneg (fun x ↦ (hnn x).le) hi).mpr
      rw [show Function.support (fun x ↦ P ω x) = univ from
        eq_univ_of_forall fun x ↦ (hnn x).ne']
      rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
      exact ENNReal.ofReal_pos.mpr hs
  have hNormalized : ∀ᵐ ω ∂whiteNoiseLaw, (∫⁻ x, b x ω ∂ρ) = 1 := by
    filter_upwards [hMass] with ω hω
    have hN₀ : N (P ω) ≠ 0 := hω.1 ▸ (ENNReal.ofReal_pos.mpr hω.2).ne'
    have hN₁ : N (P ω) ≠ ∞ := hω.1 ▸ ENNReal.ofReal_ne_top
    have mg : Measurable (G (P ω)) := mG.comp (measurable_id.prodMk measurable_const)
    simp_rw [b,div_eq_mul_inv]
    rw [lintegral_mul_const _ mg,← div_eq_mul_inv]
    exact ENNReal.div_self hN₀ hN₁
  let B : Set Ω := {ω | (1/2:ℝ≥0∞) ≤ ∫⁻ x, a x ω*b x ω ∂ρ}
  have hBad : whiteNoiseLaw B ≤ 2*ε₁ :=
    weighted_bad_fraction_bound whiteNoiseLaw ρ a b ma mb hab ε₁ haa hNormalized
  refine (measure_mono_ae (t := B ∪ {ω | L < F.kernel e₀ ω}) ?_).trans
    ((measure_union_le _ _).trans (add_le_add hBad h₂))
  filter_upwards [hP,hMass,hNormalized,ae_quenchedSpaceTimeKernel_composes F,F.ae_pos_full]
    with ω hω hMassω hNorm hComp hpos hx
  by_contra hbad
  have hn : N (P ω) ≠ 0 := hMassω.1 ▸ (ENNReal.ofReal_pos.mpr hMassω.2).ne'
  have hn' : N (P ω) ≠ ∞ := hMassω.1 ▸ ENNReal.ofReal_ne_top
  have hHalf : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2:ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  have hb' : (∫⁻ x in D ω, b x ω ∂ρ) ≤ 1/2 := by
    have h : (∫⁻ x, a x ω*b x ω ∂ρ) < 1/2 := lt_of_not_ge fun he ↦ hbad (Or.inl he)
    have hEq : (∫⁻ x, a x ω*b x ω ∂ρ) = ∫⁻ x in D ω, b x ω ∂ρ := by
      rw [← lintegral_indicator (mD ω)]
      apply lintegral_congr
      intro x
      by_cases h : x ∈ D ω
      · simp only [a,indicator_of_mem (show ω ∈ A x from h),indicator_of_mem h,one_mul]
      · simp only [a,indicator_of_notMem (show ω ∉ A x from h),indicator_of_notMem h,zero_mul]
    exact hEq ▸ h.le
  have hg' : (1/2:ℝ≥0∞) ≤ ∫⁻ x in (D ω)ᶜ, b x ω ∂ρ := by
    have hsum := lintegral_add_compl (μ := ρ) (b · ω) (mD ω)
    rw [hNorm] at hsum
    have hfin : (∫⁻ x in D ω, b x ω ∂ρ) ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hb'
    exact ENNReal.le_of_add_le_add_left hfin (by
      rw [hsum]
      exact (add_le_add hb' le_rfl).trans_eq (by
        rw [hHalf,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num))
  have hGmul : (1/2:ℝ≥0∞) * N (P ω) ≤ ∫⁻ x in (D ω)ᶜ, G (P ω) x ∂ρ := by
    have mg : Measurable (G (P ω)) := mG.comp (measurable_id.prodMk measurable_const)
    simp_rw [b,div_eq_mul_inv] at hg'
    rw [lintegral_mul_const _ mg,← div_eq_mul_inv] at hg'
    exact (ENNReal.le_div_iff_mul_le (Or.inl hn) (Or.inl hn')).mp hg'
  have hFull : (∫⁻ x : ℝ, ENNReal.ofReal (Y x ω) * ENNReal.ofReal (F.kernel (e x) ω)) =
      ENNReal.ofReal (F.kernel e₀ ω) := by
    have he := hComp.1 (0,-t) (0,t) 0 (neg_lt_zero.mpr ht) ht
    simpa only [quenchedSpaceTimeKernel,dite_eq_left ht,dite_eq_left (neg_lt_zero.mpr ht),
      dite_eq_left ((neg_lt_zero.mpr ht).trans ht)] using he
  have hEst : ENNReal.ofReal c * ((1/2:ℝ≥0∞)*N (P ω)) ≤ ENNReal.ofReal (F.kernel e₀ ω) := by
    refine le_trans (b := ENNReal.ofReal c * (∫⁻ x in (D ω)ᶜ, G (P ω) x ∂ρ)) (by gcongr) ?_
    have mg : Measurable (G (P ω)) := mG.comp (measurable_id.prodMk measurable_const)
    rw [← lintegral_const_mul _ mg,← hFull]
    have hρ : ρ.restrict (D ω)ᶜ ≤ (volume : Measure ℝ) :=
      Measure.restrict_le_self.trans Measure.restrict_le_self
    refine (lintegral_mono_ae ?_).trans (lintegral_mono' hρ le_rfl)
    filter_upwards [ae_restrict_mem (μ := ρ) (mD ω).compl] with x hX
    have hY : c ≤ Y x ω := le_of_not_gt hX
    unfold G
    rw [hω x]
    gcongr
  rw [hMassω.1,hHalf] at hEst
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),← ENNReal.ofReal_mul hc.le] at hEst
  have hEst' := (ENNReal.ofReal_le_ofReal_iff (hpos e₀).le).mp hEst
  have hTop : F.kernel e₀ ω ≤ L := le_of_not_gt fun hh ↦ hbad (Or.inr hh)
  have hx' : 2*L/c < fullSHEInitialUnitMass ht F ω := hx
  have hx'' := (div_lt_iff₀ hc).mp hx'
  nlinarith only [hEst',hTop,hx'']


private theorem map_fullSHE_past_target_eq_future_source
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    whiteNoiseLaw.map (F.kernel ⟨((0,-t),(x,0)),mem_univ _,mem_univ _,neg_lt_zero.mpr ht⟩) =
      whiteNoiseLaw.map (F.kernel ⟨((x,0),(0,t)),mem_univ _,mem_univ _,ht⟩) := by
  let e : SHEEndpointDomain univ := ⟨((x,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  let e' : SHEEndpointDomain univ := ⟨((0,-t),(x,0)),mem_univ _,mem_univ _,neg_lt_zero.mpr ht⟩
  let η := reindexWhiteNoise measurePreserving_reflectTime
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise _
  have he : reverseSHEEndpointTime e = e' := by
    apply Subtype.ext
    simp [reverseSHEEndpointTime,e,e',reflectTime]
  have hEq : (F.kernel e') ∘ η =ᵐ[whiteNoiseLaw] F.kernel e := by
    filter_upwards [F.ae_reverseTime fullChainKernel_symm] with ω hω
    simpa only [Function.comp_apply,η,← he] using hω e
  have hm : Measurable (F.kernel e') := mF.comp (measurable_const.prodMk measurable_id)
  change whiteNoiseLaw.map (F.kernel e') = _
  rw [← Measure.map_congr hEq,← Measure.map_map hm hη.measurable,hη.map_eq]

/-- A block upper tail comes from a diagonal lower bound at duration `t`
and a diagonal upper bound at duration `2*t`. -/
theorem fullSHEInitialUnitMass_upper_tail_le_of_endpoint_bounds
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {t : ℝ} (ht : 0 < t)
    (hS₁ : 1 ≤ t^(1/3:ℝ)) {m : ℝ} (hm : 0 < m) {ε : ℝ≥0∞}
    (hLow₀ : whiteNoiseLaw {ω | quenchedSpaceTimeKernel F ω (0,0) (0,t) <
      ENNReal.ofReal (exp (-t/24-m*t^(1/3:ℝ)))} ≤ ε)
    (hUpper : whiteNoiseLaw {ω | exp (-(t- -t)/24+m*(t- -t)^(1/3:ℝ)) <
      F.kernel ⟨((0,-t),(0,t)),mem_univ _,mem_univ _,(neg_lt_zero.mpr ht).trans ht⟩ ω} ≤ ε) :
    whiteNoiseLaw {ω | exp (-t/24+(3*m+2)*t^(1/3:ℝ)) < fullSHEInitialUnitMass ht F ω} ≤ 2*ε+ε := by
  let S := t^(1/3:ℝ)
  have hS : 0 < S := rpow_pos_of_pos ht _
  let c := exp (-t/24-(m+1)*S)
  let L := exp (-(t- -t)/24+m*(t- -t)^(1/3:ℝ))
  have hLow (x : ℝ) (hx : x ∈ Ioc 0 (S^2)) :
      whiteNoiseLaw {ω | F.kernel ⟨((0,-t),(x,0)),mem_univ _,mem_univ _,neg_lt_zero.mpr ht⟩ ω < c} ≤
        ε := by
    let e₀ : SHEEndpointDomain univ := ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩
    let e₁ : SHEEndpointDomain univ := ⟨((0,-t),(x,0)),mem_univ _,mem_univ _,neg_lt_zero.mpr ht⟩
    have mK (e : SHEEndpointDomain univ) : Measurable (F.kernel e) :=
      mF.comp (measurable_const.prodMk measurable_id)
    let A := Iio c
    change whiteNoiseLaw ((F.kernel e₁) ⁻¹' A) ≤ _
    rw [← Measure.map_apply (mK e₁) measurableSet_Iio,map_fullSHE_past_target_eq_future_source F mF ht x,
      map_fullSHE_source_eq_parabolic_origin F mF ht x,
      Measure.map_apply ((mK e₀).const_mul (exp (-x^2/(2*t)))) measurableSet_Iio]
    refine (measure_mono ?_).trans hLow₀
    intro ω hω
    have hSt : S^3 = t := by
      unfold S
      rw [← rpow_mul_natCast ht.le,show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,rpow_one]
    have hpar : x^2/(2*t) ≤ S := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ (S^2)^2 := pow_le_pow_left₀ hx.1.le hx.2 2
        _ = S*t := by rw [← hSt]; ring
        _ ≤ S*(2*t) := by gcongr; linarith
    have hsmall : exp (-x^2/(2*t))*F.kernel e₀ ω < c := hω
    have hM : F.kernel e₀ ω < exp (-t/24-m*S) := by
      apply lt_of_mul_lt_mul_left _ (exp_nonneg (-x^2/(2*t)))
      refine hsmall.trans_le ?_
      rw [← exp_add]
      apply exp_le_exp.mpr
      calc
        -t/24-(m+1)*S = -S + (-t/24-m*S) := by ring
        _ ≤ -(x^2/(2*t)) + (-t/24-m*S) := add_le_add (neg_le_neg hpar) le_rfl
        _ = _ := by ring
    rw [mem_ofPred_eq,quenchedSpaceTimeKernel,dite_eq_left ht]
    exact (ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).mpr hM
  have hThreshold : 2*L/c ≤ exp (-t/24+(3*m+2)*S) := by
    have hTwo : (t- -t)^(1/3:ℝ) ≤ 2*S := by
      rw [show t- -t = 2*t by ring,mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le]
      apply mul_le_mul_of_nonneg_right _ hS.le
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/3:ℝ) ≤ 1)
    calc
      _ = 2*exp (-t/24+m*(t- -t)^(1/3:ℝ)+(m+1)*S) := by
        unfold L c
        rw [mul_div_assoc,← exp_sub]
        congr 2
        ring
      _ ≤ exp S*exp (-t/24+m*(t- -t)^(1/3:ℝ)+(m+1)*S) :=
        mul_le_mul_of_nonneg_right
          ((show 2 ≤ S+1 by linarith).trans (add_one_le_exp S)) (exp_nonneg _)
      _ ≤ _ := by
        rw [← exp_add]
        exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hTwo hm.le])
  refine (measure_mono (t := {ω | 2*L/c < fullSHEInitialUnitMass ht F ω})
    (fun ω hω ↦ hThreshold.trans_lt hω)).trans ?_
  exact fullSHEInitialUnitMass_upper_of_two_slabs F mF ht (exp_pos _) ε ε hLow hUpper

/-- The normalized upper tail of the compact source mass follows from the
scalar crossover law at durations t and 2t. -/
theorem exists_fullSHEInitialUnitMass_upper_tail_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ m : ℝ, 0 < m →
        whiteNoiseLaw {ω | exp (-t/24+(3*m+2)*t^(1/3:ℝ)) < fullSHEInitialUnitMass ht F ω} ≤
          ENNReal.ofReal (C/m^2) := by
  obtain ⟨C,hC,hTail⟩ := exists_fullSHE_endpoint_height_tails_of_crossoverLaw F mF hLaw
  refine ⟨3*C,by positivity,?_⟩
  intro t ht hκ m hm
  let S := t^(1/3:ℝ)
  have hS₁ : 1 ≤ S := by
    have hκ' : (t/2)^(1/3:ℝ) ≤ S := rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    linarith
  let L := exp (-(t- -t)/24+m*(t- -t)^(1/3:ℝ))
  have hLow₀ : whiteNoiseLaw {ω | quenchedSpaceTimeKernel F ω (0,0) (0,t) <
        ENNReal.ofReal (exp (-t/24-m*S))} ≤ ENNReal.ofReal (C/m^2) := by
    have h := hTail 0 0 t ht (by simpa only [sub_zero] using hκ) m hm
    exact (le_add_of_nonneg_right bot_le).trans (by simpa only [sub_zero] using h)
  have hUpper : whiteNoiseLaw {ω | L <
        F.kernel ⟨((0,-t),(0,t)),mem_univ _,mem_univ _,(neg_lt_zero.mpr ht).trans ht⟩ ω} ≤
        ENNReal.ofReal (C/m^2) := by
    have hκ' : 4 ≤ ((t- -t)/2)^(1/3:ℝ) := hκ.trans
      (rpow_le_rpow (by positivity) (by linarith) (by norm_num))
    have h := hTail 0 (-t) t ((neg_lt_zero.mpr ht).trans ht) hκ' m hm
    have h' : whiteNoiseLaw {ω | ENNReal.ofReal L < quenchedSpaceTimeKernel F ω (0,-t) (0,t)}
        ≤ ENNReal.ofReal (C/m^2) := (le_add_of_nonneg_left bot_le).trans h
    refine (measure_mono ?_).trans h'
    intro ω hω
    rw [mem_ofPred_eq,quenchedSpaceTimeKernel,dite_eq_left ((neg_lt_zero.mpr ht).trans ht)]
    have hlt : L < F.kernel ⟨((0,-t),(0,t)),mem_univ _,mem_univ _,(neg_lt_zero.mpr ht).trans ht⟩ ω := hω
    exact (ENNReal.ofReal_lt_ofReal_iff ((exp_pos _).trans hlt)).mpr hlt
  refine (fullSHEInitialUnitMass_upper_tail_le_of_endpoint_bounds F mF ht hS₁ hm hLow₀ hUpper).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end HalfSpaceKPZ.Polymer
