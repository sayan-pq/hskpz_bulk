module

public import HalfSpaceKPZ.Polymer.BoundPhaseIntegrated
public import HalfSpaceKPZ.Polymer.FullSpaceEndpointTails
import Mathlib.Probability.Moments.Variance

/-! # Lower tails for the half-Brownian integrated full-space height -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A pathwise integral of nonnegative values cannot be small unless the
pointwise lower threshold fails on at least half of the observation window. -/
theorem measure_integral_lt_half_window_of_pointwise_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℝ → Ω → ℝ) (mf : Measurable (Function.uncurry f))
    (hf : ∀ᵐ ω ∂μ, (∀ x, 0 ≤ f x ω) ∧ IntegrableOn (fun x ↦ f x ω) (Ioi 0))
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (ε : ℝ≥0∞)
    (hpt : ∀ x ∈ Ioc 0 d, μ {ω | f x ω < c} ≤ ε) :
    μ {ω | (∫ x in Ioi 0, f x ω) < d/2*c} ≤ 2*ε := by
  let W := Ioc (0:ℝ) d
  let ρ : Measure ℝ := volume.restrict W
  have hρ : ρ univ = ENNReal.ofReal d := by
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  let _ : IsFiniteMeasure ρ := ⟨hρ ▸ ENNReal.ofReal_lt_top⟩
  let A : Set (Ω × ℝ) := {q | f q.2 q.1 < c}
  let D (ω : Ω) : Set ℝ := Prod.mk ω ⁻¹' A
  let V (ω : Ω) := ρ (D ω)
  have mA : MeasurableSet A := measurableSet_lt (mf.comp measurable_swap) measurable_const
  have mD (ω : Ω) : MeasurableSet (D ω) := (measurable_const.prodMk measurable_id) mA
  have mV : Measurable V := measurable_measure_prodMk_left mA
  have hV : (∫⁻ ω, V ω ∂μ) ≤ ε * ENNReal.ofReal d := by
    rw [← Measure.prod_apply mA,Measure.prod_apply_symm mA,← hρ,← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := W) measurableSet_Ioc] with x hx
    exact hpt x hx
  let q := ENNReal.ofReal (d/2)
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hd)).ne'
  have hq' : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqRatio : ENNReal.ofReal d / q = 2 := by
    unfold q
    rw [← ENNReal.ofReal_div_of_pos (half_pos hd),div_div_cancel₀ hd.ne',ENNReal.ofReal_ofNat]
  have hMarkov : μ {ω | q ≤ V ω} ≤ 2*ε := by
    refine (meas_ge_le_lintegral_div mV.aemeasurable hq hq').trans ((ENNReal.div_le_div hV le_rfl).trans_eq ?_)
    conv_lhs => rw [div_eq_mul_inv,mul_assoc,← div_eq_mul_inv,hqRatio,mul_comm]
  refine (measure_mono_ae ?_).trans hMarkov
  filter_upwards [hf] with ω hω hlt
  by_contra hV'
  have hbad : V ω ≤ q := (lt_of_not_ge hV').le
  have hgood : q ≤ ρ (D ω)ᶜ := by
    rw [measure_compl (mD ω) (measure_ne_top _ _),hρ]
    have hqSub : ENNReal.ofReal d - q = q := by
      unfold q
      rw [← ENNReal.ofReal_sub d (half_pos hd).le,show d-d/2 = d/2 by ring]
    exact hqSub ▸ tsub_le_tsub_left hbad _
  have hre : d/2 ≤ ρ.real (D ω)ᶜ := by
    have h := ENNReal.toReal_mono (measure_ne_top ρ _) hgood
    simpa only [q,ENNReal.toReal_ofReal (half_pos hd).le,measureReal_def] using h
  have hi : Integrable (fun x ↦ f x ω) ρ := hω.2.mono_set Ioc_subset_Ioi_self
  have hm : c*(ρ.real (D ω)ᶜ) ≤ ∫ x in (D ω)ᶜ, f x ω ∂ρ := by
    rw [mul_comm c,← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on (integrableOn_const (measure_ne_top ρ _)) hi.integrableOn (mD ω).compl
    intro x hx
    exact le_of_not_gt hx
  have hlower : d/2*c ≤ ∫ x in Ioi 0, f x ω := calc
    _ ≤ c*(ρ.real (D ω)ᶜ) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hre hc.le
    _ ≤ ∫ x in (D ω)ᶜ, f x ω ∂ρ := hm
    _ ≤ ∫ x, f x ω ∂ρ := setIntegral_le_integral hi (ae_of_all _ hω.1)
    _ ≤ _ := setIntegral_mono_set hω.2 (ae_of_all _ hω.1)
      (ae_of_all _ Ioc_subset_Ioi_self)
  exact (not_lt_of_ge hlower) hlt

private theorem measure_brownian_eval_lt_le {S x m : ℝ} (hS : 0 < S) (hm : 0 < m)
    (hx : 0 ≤ x) (hxs : x ≤ S^2) :
    brownianNoiseLaw {z | z.1 x.toNNReal < -m*S} ≤ ENNReal.ofReal (1/m^2) := by
  have hLaw := (isBrownianReal_eval_brownianPathLaw.hasLaw_eval x.toNNReal).fun_comp
    (measurePreserving_fst (μ := brownianPathLaw) (ν := whiteNoiseLaw)).hasLaw
  have hBrown : brownianNoiseLaw {z | z.1 x.toNNReal < -m*S} =
      (gaussianReal 0 x.toNNReal) (Iio (-m*S)) := by
    let g (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := z.1 x.toNNReal
    have mg : Measurable g := (ContinuousMap.measurable_eval _).comp measurable_fst
    change brownianNoiseLaw (g ⁻¹' Iio (-m*S)) = _
    rw [← Measure.map_apply mg measurableSet_Iio]
    exact congrArg (fun μ : Measure ℝ ↦ μ (Iio (-m*S))) hLaw.map_eq
  rw [hBrown]
  have hCheb := meas_ge_le_variance_div_sq (μ := gaussianReal 0 x.toNNReal)
    (memLp_id_gaussianReal (μ := 0) (v := x.toNNReal) 2) (mul_pos hm hS)
  simp only [id_eq,integral_id_gaussianReal,sub_zero,variance_id_gaussianReal,Real.coe_toNNReal _ hx] at hCheb
  refine (measure_mono (show Iio (-m*S) ⊆ {r : ℝ | m*S ≤ |r|} from ?_)).trans (hCheb.trans ?_)
  · intro r hr
    exact (show m*S ≤ -r by linarith [show r < -m*S from hr]).trans (neg_le_abs _)
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_pow,mul_comm (m^2),div_mul_eq_div_div]
    refine (div_le_div_of_nonneg_right ?_ (sq_nonneg m))
    exact (div_le_iff₀ (by positivity : 0 < S^2)).mpr (by simpa only [one_mul] using hxs)

/-- The full-space endpoint kernel at source x has the parabolic shift of
the origin law, with the terminal location fixed at zero. -/
theorem map_fullSHE_source_eq_parabolic_origin
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    whiteNoiseLaw.map (F.kernel ⟨((x,0),(0,t)),mem_univ _,mem_univ _,ht⟩) =
      whiteNoiseLaw.map (fun ω ↦ exp (-x^2/(2*t)) *
        F.kernel ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω) := by
  let e : SHEEndpointDomain univ := ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  let e' : SHEEndpointDomain univ := ⟨((x,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  let a := -x/t
  let η := reindexWhiteNoise (measurePreserving_spatialAffineOnTime
    (show (1:ℝ)^2 = 1 by norm_num) a x)
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw :=
    measurePreserving_reindexWhiteNoise (measurePreserving_spatialAffineOnTime
      (show (1:ℝ)^2 = 1 by norm_num) a x)
  have he : spatialAffineSHEEndpoint 1 a x e = e' := by
    have ha : a*t+x = 0 := by unfold a; rw [div_mul_cancel₀ _ ht.ne']; ring
    apply Subtype.ext
    simp [spatialAffineSHEEndpoint,spatialAffineOnTime,e,e',ha]
  have hEq : (F.kernel e') ∘ η =ᵐ[whiteNoiseLaw] fun ω ↦ exp (-x^2/(2*t))*F.kernel e ω := by
    filter_upwards [F.ae_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) a x] with ω hω
    have h := hω e
    rw [he] at h
    have ha : -(a^2*t/2) = -x^2/(2*t) := by unfold a; field_simp [ht.ne']
    simpa only [η,e,Prod.fst,Prod.snd,sub_self,mul_zero,zero_sub,sub_zero,ha,Function.comp_apply] using h
  have hm : Measurable (F.kernel e') := mF.comp (measurable_const.prodMk measurable_id)
  change whiteNoiseLaw.map (F.kernel e') = _
  rw [← Measure.map_congr hEq, ← Measure.map_map hm hη.measurable,hη.map_eq]


private theorem pointwise_SHE_lower_tail_on_window
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    {t m C : ℝ} (ht : 0 < t)
    (hO : whiteNoiseLaw {ω | quenchedSpaceTimeKernel F ω (0,0) (0,t) <
      ENNReal.ofReal (exp (-t/24-m*t^(1/3:ℝ)))} ≤ ENNReal.ofReal (C/m^2))
    {x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ (t^(1/3:ℝ))^2) :
    brownianNoiseLaw {z | F.kernel ⟨((x,0),(0,t)),mem_univ _,mem_univ _,ht⟩ z.2 <
      exp (-t/24-(m+1)*t^(1/3:ℝ))} ≤ ENNReal.ofReal (C/m^2) := by
  let S := t^(1/3:ℝ)
  have hS : 0 < S := rpow_pos_of_pos ht _
  have hSt : S^3 = t := by
    unfold S
    rw [← rpow_mul_natCast ht.le,show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,rpow_one]
  have hpar : x^2/(2*t) ≤ S := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := pow_le_pow_left₀ hx hxt 2
    change x^2 ≤ (S^2)^2 at h
    calc
      _ ≤ (S^2)^2 := h
      _ = S*t := by rw [← hSt]; ring
      _ ≤ S*(2*t) := by gcongr; linarith
  let Z (x : ℝ) := F.kernel ⟨((x,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  let A := Iio (exp (-t/24-(m+1)*S))
  have mZ (x : ℝ) : Measurable (Z x) := mF.comp (measurable_const.prodMk measurable_id)
  have hProd : brownianNoiseLaw ((Z x ∘ Prod.snd) ⁻¹' A) = whiteNoiseLaw ((Z x) ⁻¹' A) :=
    (measurePreserving_snd (μ := brownianPathLaw) (ν := whiteNoiseLaw)).measure_preimage
      ((mZ x measurableSet_Iio).nullMeasurableSet)
  change brownianNoiseLaw ((Z x ∘ Prod.snd) ⁻¹' A) ≤ _
  rw [hProd,← Measure.map_apply (mZ x) measurableSet_Iio,
    map_fullSHE_source_eq_parabolic_origin F mF ht x,
    Measure.map_apply ((mZ 0).const_mul (exp (-x^2/(2*t)))) measurableSet_Iio]
  refine (measure_mono ?_).trans hO
  intro ω hω
  have hsmall : exp (-x^2/(2*t))*Z 0 ω < exp (-t/24-(m+1)*S) := hω
  have hbound : Z 0 ω < exp (-t/24-m*S) := by
    apply lt_of_mul_lt_mul_left _ (exp_nonneg (-x^2/(2*t)))
    refine hsmall.trans_le ?_
    rw [← exp_add]
    apply exp_le_exp.mpr
    rw [neg_div]
    calc
      _ = -S + (-t/24-m*S) := by ring
      _ ≤ -(x^2/(2*t)) + (-t/24-m*S) := add_le_add (neg_le_neg hpar) le_rfl
      _ = _ := by ring
  rw [mem_ofPred_eq,quenchedSpaceTimeKernel,dite_eq_left ht]
  exact (ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).mpr hbound

/-- Uniform lower-tail tightness of the half-Brownian full-space height
follows from the scalar narrow-wedge crossover law. -/
theorem exists_halfBrownianHeightScale_lower_tail_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ m : ℝ, 0 < m →
        brownianNoiseLaw {z | halfBrownianHeightScale ht F z < -(2*m+2)} ≤
          ENNReal.ofReal (C/m^2) := by
  obtain ⟨C,hC,hTail⟩ := exists_fullSHE_endpoint_height_tails_of_crossoverLaw F mF hLaw
  refine ⟨2*(1+C),by positivity,?_⟩
  intro t ht hκ m hm
  have ht₁ : 1 ≤ t := by
    by_contra! h
    have h' := rpow_lt_rpow (half_pos ht).le (show t/2 < 1 by linarith)
      (show 0 < (1/3:ℝ) by norm_num)
    rw [one_rpow] at h'
    linarith
  let S := t^(1/3:ℝ)
  have hS₁ : 1 ≤ S := one_le_rpow ht₁ (by norm_num)
  have hS : 0 < S := zero_lt_one.trans_le hS₁
  let d := S^2
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : 1 ≤ d := by simpa only [d,one_pow] using pow_le_pow_left₀ zero_le_one hS₁ 2
  let c := exp (-t/24-(2*m+1)*S)
  let f (x : ℝ) := fullHalfBrownianIntegrand ht F 0 0 x
  let Z (x : ℝ) := F.kernel ⟨((x,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  have mF' : Measurable (Function.uncurry f) := by
    have mE : Measurable (fun x : ℝ ↦ (⟨((x,0),(0,t)),mem_univ _,mem_univ _,ht⟩ : SHEEndpointDomain univ)) :=
      ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
    have mB : Measurable (fun w : ℝ × (C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) ↦ w.2.1 w.1.toNNReal) :=
      continuous_eval.measurable.comp (measurable_snd.fst.prodMk measurable_fst.real_toNNReal)
    have he : Function.uncurry f = fun w : ℝ × (C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) ↦
        exp (w.2.1 w.1.toNNReal) * F.kernel
          ⟨((w.1,0),(0,t)),mem_univ _,mem_univ _,ht⟩ w.2.2 := by
      funext w
      simp [f,fullHalfBrownianIntegrand,Function.uncurry]
    rw [he]
    exact mB.exp.mul (mF.comp ((mE.comp measurable_fst).prodMk measurable_snd.snd))
  have hF' : ∀ᵐ z ∂brownianNoiseLaw, (∀ x, 0 ≤ f x z) ∧ IntegrableOn (fun x ↦ f x z) (Ioi 0) := by
    filter_upwards [ae_integrableOn_fullHalfBrownianIntegrand ht F mF 0 0,
      Measure.quasiMeasurePreserving_snd.ae F.ae_pos_full] with z hz hz'
    exact ⟨fun x ↦ mul_nonneg (exp_nonneg _) (hz' _).le,hz⟩
  have hO : whiteNoiseLaw {ω | quenchedSpaceTimeKernel F ω (0,0) (0,t) <
      ENNReal.ofReal (exp (-t/24-m*t^(1/3:ℝ)))} ≤ ENNReal.ofReal (C/m^2) := by
    have h := hTail 0 0 t ht (by simpa only [sub_zero] using hκ) m hm
    exact (le_add_of_nonneg_right bot_le).trans (by simpa only [sub_zero] using h)
  have hPt (x : ℝ) (hx : x ∈ Ioc 0 d) : brownianNoiseLaw {z | f x z < c} ≤
      ENNReal.ofReal ((1+C)/m^2) := by
    let L := exp (-t/24-(m+1)*S)
    let A : Set (C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := {z | z.1 x.toNNReal < -m*S}
    let B : Set (C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := {z | Z x z.2 < L}
    have hA : brownianNoiseLaw A ≤ ENNReal.ofReal (1/m^2) :=
      measure_brownian_eval_lt_le hS hm hx.1.le hx.2
    have hB : brownianNoiseLaw B ≤ ENNReal.ofReal (C/m^2) :=
      pointwise_SHE_lower_tail_on_window F mF ht hO hx.1.le hx.2
    have hsub : {z | f x z < c} ⊆ A ∪ B := by
      intro z hz
      change f x z < c at hz
      by_contra hz'
      have h₁ : -m*S ≤ z.1 x.toNNReal := le_of_not_gt fun h ↦ hz' (Or.inl h)
      have h₂ : L ≤ Z x z.2 := le_of_not_gt fun h ↦ hz' (Or.inr h)
      have he : exp (-m*S)*L = c := by
        unfold L c
        rw [← exp_add]
        congr 1
        ring
      apply not_lt_of_ge _ hz
      rw [← he]
      change _ ≤ exp (z.1 x.toNNReal + 0*x) * Z x z.2
      rw [zero_mul,add_zero]
      exact mul_le_mul (exp_le_exp.mpr h₁) h₂ (exp_nonneg _) (exp_nonneg _)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hA hB).trans_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_div]
  have hSmall := measure_integral_lt_half_window_of_pointwise_tail brownianNoiseLaw f mF' hF'
    hd (exp_pos _) (ENNReal.ofReal ((1+C)/m^2)) hPt
  refine (measure_mono ?_).trans (hSmall.trans_eq ?_)
  · intro z hz
    change fullHalfBrownianMass ht F 0 0 z < d/2*c
    by_contra! hz'
    have he : exp (-t/24-(2*m+2)*S) ≤ d/2*c := by
      calc
        _ = exp (-S)*c := by
          unfold c
          rw [← exp_add]
          congr 1
          ring
        _ ≤ (1/2)*c := by
          apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
          rw [exp_neg,one_div]
          exact inv_anti₀ (by norm_num) ((show 2 ≤ S+1 by linarith).trans (add_one_le_exp S))
        _ ≤ _ := by gcongr
    have hLog := (le_log_iff_exp_le ((exp_pos _).trans_le (he.trans hz'))).mpr (he.trans hz')
    change (log (fullHalfBrownianMass ht F 0 0 z)+t/24)/S < -(2*m+2) at hz
    rw [div_lt_iff₀ hS] at hz
    linarith
  · rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num),← mul_div_assoc]

end HalfSpaceKPZ.Polymer
