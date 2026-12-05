module

public import HalfSpaceKPZ.Polymer.FullSpaceStationaryIncrements
public import HalfSpaceKPZ.Polymer.FullSpaceSourceReindex

/-! # Source mass bounds for the Brownian increment comparison -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

/-- The wrong-side source mass for a positive drift is controlled by the
unweighted total mass and a Brownian maximum with negative drift. -/
theorem exists_fullStationarySHE_wrongMass_exp_upper_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ y m θ : ℝ, 0 < m → 1/t^(1/3:ℝ) ≤ θ →
      (brownianPathPairLaw.prod whiteNoiseLaw) {z | exp (-t/24+(4*m+12)*t^(1/3:ℝ)) <
        twoSidedStationarySHERestrictedMass ht F θ y (Iio 0) z} ≤
      ENNReal.ofReal (C*exp (-c*m)) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_fullSHEInitialTotalMass_exp_upper_tail_of_crossoverLaw F mF hLaw
  refine ⟨C+1,min c 2,by positivity,lt_min hc (by norm_num),?_⟩
  intro t ht hκ y m θ hm hθ
  let ν := brownianPathPairLaw.prod whiteNoiseLaw
  let S := t^(1/3:ℝ)
  have hS : 0 < S := rpow_pos_of_pos ht _
  let K (u : ℝ) := F.kernel ⟨((u,0),(y,t)),mem_univ _,mem_univ _,ht⟩
  let P (ω : NoiseTests → ℝ) := ∫ u, K u ω
  let Q := fullSHEInitialMass ht F univ 0 (fun _ => 0)
  let E := exp (-t/24+(3*m+12)*S)
  let H := {ω | E < P ω}
  let J := {p : BrownianPathPair | m*S < brownianDriftSup (1/S) p.2}
  have mP : Measurable P := by
    let e (x : ℝ) : SHEEndpointDomain univ := ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩
    have me : Measurable e := ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
    have mk : Measurable (fun p : (NoiseTests → ℝ) × ℝ => F.kernel (e p.2) p.1) :=
      mF.comp ((me.comp measurable_snd).prodMk measurable_fst)
    exact (mk.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have mQ : Measurable Q := measurable_fullSHEInitialMass ht F mF _ _ measurable_const measurable_id
  have hH : whiteNoiseLaw H ≤ ENNReal.ofReal (C*exp (-c*m)) := by
    change whiteNoiseLaw (P ⁻¹' Ioi E) ≤ _
    rw [← Measure.map_apply mP measurableSet_Ioi,map_fullSHETotalSource_eq_origin F mF ht y,
      Measure.map_apply mQ measurableSet_Ioi]
    exact hTail t ht hκ m hm
  have mJ : MeasurableSet J :=
    measurableSet_lt measurable_const ((measurable_brownianDriftSup _).comp measurable_snd)
  have hJ : brownianPathPairLaw J = ENNReal.ofReal (exp (-2*m)) := by
    let V := {p : C(ℝ≥0,ℝ) | m*S < brownianDriftSup (1/S) p}
    have mV : MeasurableSet V := measurableSet_lt measurable_const (measurable_brownianDriftSup _)
    change (brownianPathLaw.prod brownianPathLaw) (Prod.snd ⁻¹' V) = _
    rw [(measurePreserving_snd (μ := brownianPathLaw) (ν := brownianPathLaw)).measure_preimage
      mV.nullMeasurableSet]
    rw [show brownianPathLaw V = ENNReal.ofReal (exp (-2*(m*S)*(1/S))) from
      measure_brownianDriftSup_gt (one_div_pos.mpr hS) (mul_pos hm hS)]
    congr 2
    field_simp [hS.ne']
  have qS : QuasiMeasurePreserving Prod.snd ν whiteNoiseLaw := Measure.quasiMeasurePreserving_snd
  have qP : QuasiMeasurePreserving (fun z : BrownianPathPair × (NoiseTests → ℝ) => z.1.2)
      ν brownianPathLaw := by
    exact (Measure.quasiMeasurePreserving_snd (μ := brownianPathLaw) (ν := brownianPathLaw)).comp
      (Measure.quasiMeasurePreserving_fst (μ := brownianPathPairLaw) (ν := whiteNoiseLaw))
  have hI := qS.ae (ae_integrable_fullSHESource F mF ht y)
  have hB := qP.ae (ae_brownianDriftPath_le_sup (one_div_pos.mpr hS))
  have hZero := qP.ae isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
  refine ((measure_mono_ae (t := Prod.snd ⁻¹' H ∪ Prod.fst ⁻¹' J) ?_).trans
    (measure_union_le _ _)).trans ?_
  · filter_upwards [hI,hB,hZero,Measure.quasiMeasurePreserving_snd.ae F.ae_pos_full,
      (integrable_twoSidedStationarySHEIntegrand ht F mF θ y).prod_left_ae]
      with z hz hBrown h0 hPos hW hBad
    by_contra hGood
    have hP : P z.2 ≤ E := le_of_not_gt fun h => hGood (Or.inl h)
    have hJ' : brownianDriftSup (1/S) z.1.2 ≤ m*S :=
      le_of_not_gt fun h => hGood (Or.inr h)
    have hK (u : ℝ) : 0 ≤ K u z.2 := (hPos _).le
    have hwt {u : ℝ} (hu : u < 0) : twoSidedBrownianInitialWeight θ u z.1 ≤ exp (m*S) := by
      have hp := twoSidedBrownianPath_nonpos z.1 (-u).toNNReal
      have hb := (hBrown (-u).toNNReal).trans hJ'
      rw [Real.coe_toNNReal _ (neg_nonneg.mpr hu.le)] at hp hb
      rw [neg_neg,h0,sub_zero] at hp
      unfold twoSidedBrownianInitialWeight
      rw [hp]
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hθ (show 0 ≤ -u by linarith)]
    have hM : twoSidedStationarySHERestrictedMass ht F θ y (Iio 0) z ≤ exp (m*S)*P z.2 := by
      calc
        _ ≤ ∫ u in Iio 0, exp (m*S)*K u z.2 := by
          exact setIntegral_mono_on hW.integrableOn ((hz.const_mul _).integrableOn)
            measurableSet_Iio fun u hu => mul_le_mul_of_nonneg_right (hwt hu) (hK u)
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
            (ae_of_all _ hK) hz) (exp_nonneg _)
    have hh := hM.trans (mul_le_mul_of_nonneg_left hP (exp_nonneg _))
    rw [← exp_add] at hh
    have hE : m*S+(-t/24+(3*m+12)*S) = -t/24+(4*m+12)*S := by ring
    rw [hE] at hh
    exact (not_lt_of_ge hh) hBad
  · have mH : MeasurableSet H := mP measurableSet_Ioi
    have h' : ν (Prod.snd ⁻¹' H) = whiteNoiseLaw H :=
      (measurePreserving_snd (μ := brownianPathPairLaw) (ν := whiteNoiseLaw)).measure_preimage
        mH.nullMeasurableSet
    have h'' : ν (Prod.fst ⁻¹' J) = brownianPathPairLaw J :=
      (measurePreserving_fst (μ := brownianPathPairLaw) (ν := whiteNoiseLaw)).measure_preimage
        mJ.nullMeasurableSet
    rw [h',h'',hJ]
    refine (add_le_add hH le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ C*exp (-(min c 2)*m)+exp (-(min c 2)*m) := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
      _ = _ := by ring


/-- The favorable drift builds a macroscopically larger total source mass.
The proof integrates its pointwise lower estimate on a KPZ-width window
centered at a source distance of order `m*t^(2/3)`. -/
theorem exists_fullStationarySHE_totalMass_exp_lower_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ y R m : ℝ, 0 ≤ R → |y| ≤ R*(t^(1/3:ℝ))^2 → 64*(R+1) ≤ m →
      (brownianPathPairLaw.prod whiteNoiseLaw) {z |
        twoSidedStationarySHEPartition ht F (m/t^(1/3:ℝ)) y z <
          exp (-t/24+(m^2/4)*t^(1/3:ℝ))} ≤ ENNReal.ofReal (C*exp (-c*m)) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_diagonal_endpoint_exp_tails F mF hLaw
  refine ⟨2*(C+1),min c (1/4),by positivity,lt_min hc (by norm_num),?_⟩
  intro t ht hκ y R m hR hy hm
  let ν := brownianPathPairLaw.prod whiteNoiseLaw
  let S := t^(1/3:ℝ)
  have hS : 0 < S := rpow_pos_of_pos ht _
  have hS₁ : 1 ≤ S := by
    have h := rpow_le_rpow (show 0 ≤ t/2 by positivity) (show t/2 ≤ t by linarith)
      (show 0 ≤ (1/3:ℝ) by norm_num)
    linarith
  have hS₃ : S^3 = t := by
    unfold S
    rw [← rpow_mul_natCast ht.le,show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,rpow_one]
  have hm₀ : 0 < m := by linarith
  let a := m*S^2
  let θ := m/S
  let L := exp (-t/24+(m^2/4+1)*S)
  let W := Ioc (0:ℝ) (S^2)
  let K (u : ℝ) := F.kernel ⟨((u,0),(y,t)),mem_univ _,mem_univ _,ht⟩
  let K₀ := F.kernel ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  let B (u : ℝ) (p : BrownianPathPair) := twoSidedBrownianPath p u
  let G (u : ℝ) (z : BrownianPathPair × (NoiseTests → ℝ)) :=
    twoSidedBrownianInitialWeight θ u z.1*K u z.2
  let f (u : ℝ) (z : BrownianPathPair × (NoiseTests → ℝ)) :=
    W.indicator (fun u => G (u+a) z) u
  have mK (x : ℝ) : Measurable (K x) := mF.comp (measurable_const.prodMk measurable_id)
  have mK₀ : Measurable K₀ := mF.comp (measurable_const.prodMk measurable_id)
  have mB (x : ℝ) : Measurable (B x) :=
    (ContinuousMap.measurable_eval _).comp measurable_twoSidedBrownianPath
  have mG : Measurable (Function.uncurry G) := by
    let e (x : ℝ) : SHEEndpointDomain univ := ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩
    have me : Measurable e := ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
    exact ((measurable_twoSidedBrownianInitialWeight θ).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (mF.comp ((me.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have mf : Measurable (Function.uncurry f) := by
    exact (mG.comp ((measurable_fst.add_const a).prodMk measurable_snd)).indicator
      (measurableSet_Ioc.preimage measurable_fst)
  let E := exp (-t/24-m*S)
  have hK₀ : whiteNoiseLaw {ω | K₀ ω < E} ≤ ENNReal.ofReal (C*exp (-c*m)) := by
    have hQ := (le_add_of_nonneg_right bot_le).trans
      (hTail 0 0 t ht (by simpa only [sub_zero] using hκ) m hm₀.le)
    refine (measure_mono (t := {ω | quenchedSpaceTimeKernel F ω (0,0) (0,t) <
      ENNReal.ofReal E}) ?_).trans (by simpa only [sub_zero,E,S] using hQ)
    intro ω hω
    rw [mem_ofPred_eq,quenchedSpaceTimeKernel,dite_eq_left ht]
    exact (ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).mpr hω
  have hK (x : ℝ) : whiteNoiseLaw {ω | K x ω < exp (-(y-x)^2/(2*t))*E} ≤
      ENNReal.ofReal (C*exp (-c*m)) := by
    let b := exp (-(y-x)^2/(2*t))
    change whiteNoiseLaw (K x ⁻¹' Iio (b*E)) ≤ _
    rw [← Measure.map_apply (mK x) measurableSet_Iio,
      map_fullSHE_endpoint_eq_parabolic_origin F mF ht x,
      Measure.map_apply (mK₀.const_mul b) measurableSet_Iio]
    have hp : {ω | b*K₀ ω < b*E} = {ω | K₀ ω < E} := by
      ext ω
      exact mul_lt_mul_iff_of_pos_left (exp_pos _)
    change whiteNoiseLaw {ω | b*K₀ ω < b*E} ≤ _
    rw [hp]
    exact hK₀
  have hB (x : ℝ) (hx : 0 < x) (hxm : x ≤ (m+1)*S^2) :
      brownianPathPairLaw {p | B x p < -m*S} ≤ ENNReal.ofReal (exp (-m/4)) := by
    have h := isBrownianReal_twoSidedBrownianPath_nonneg.hasLaw_eval x.toNNReal
    have h' : HasLaw (B x) (gaussianReal 0 x.toNNReal) brownianPathPairLaw := by
      simpa only [B,Real.coe_toNNReal _ hx.le] using h
    refine (measure_mono (s := {p | B x p < -m*S})
      (t := {p | B x p ≤ 0-m*S}) fun p h => ?_).trans ?_
    · change B x p < -m*S at h
      change B x p ≤ 0-m*S
      linarith
    · refine (measure_le_sub_of_hasLaw_gaussianReal h' (Real.toNNReal_pos.mpr hx)
        (mul_nonneg hm₀.le hS.le)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [Real.coe_toNNReal _ hx.le,exp_le_exp]
      have h1 : m+1 ≤ 2*m := by linarith
      have h2 : x ≤ (2*m)*S^2 := hxm.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
      apply (div_le_iff₀ (show 0 < 2*x by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ m/2 by positivity)]
  have hPoint (u : ℝ) (hu : u ∈ W) :
      ν {z | f u z < L} ≤ ENNReal.ofReal ((C+1)*exp (-(min c (1/4))*m)) := by
    let x := u+a
    have hx₁ : m*S^2 ≤ x := by unfold x a; linarith [hu.1]
    have hx₂ : x ≤ (m+1)*S^2 := by unfold x a; nlinarith [hu.2]
    have hx : 0 < x := (mul_pos hm₀ (sq_pos_of_pos hS)).trans_le hx₁
    let A := {p | B x p < -m*S}
    let J := {ω | K x ω < exp (-(y-x)^2/(2*t))*E}
    have mA : MeasurableSet A := measurableSet_lt (mB x) measurable_const
    have mJ : MeasurableSet J := measurableSet_lt (mK x) measurable_const
    have hPt : {z | f u z < L} ⊆ Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' J := by
      intro z hz
      by_contra hn
      have hb : -m*S ≤ B x z.1 := le_of_not_gt fun h => hn (Or.inl h)
      have hk : exp (-(y-x)^2/(2*t))*E ≤ K x z.2 :=
        le_of_not_gt fun h => hn (Or.inr h)
      have hz' : L ≤ f u z := by
        have hPar : (y-x)^2/(2*t) ≤ ((m+1+R)^2/2)*S := by
          have hyx : |y-x| ≤ (m+1+R)*S^2 := by
            exact (abs_sub _ _).trans (by rw [abs_of_pos hx]; nlinarith)
          have hp := pow_le_pow_left₀ (abs_nonneg (y-x)) hyx 2
          rw [sq_abs] at hp
          apply (div_le_iff₀ (by positivity : 0 < 2*t)).2
          rw [← hS₃]
          convert hp using 1; ring
        have hDrift : m^2*S ≤ θ*x := by
          have hh := mul_le_mul_of_nonneg_left hx₁ (div_nonneg hm₀.le hS.le)
          unfold θ
          convert hh using 1
          field_simp [hS.ne']
        have hNum : m^2/4+1 ≤ m^2-2*m-(m+1+R)^2/2 := by
          have h1 : m+1+R ≤ (65/64:ℝ)*m := by linarith
          have h2 := pow_le_pow_left₀ (show 0 ≤ m+1+R by positivity) h1 2
          have hm' : 64 ≤ m := by linarith
          nlinarith [mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ m by positivity)]
        calc
          L ≤ exp (-m*S+θ*x)*(exp (-(y-x)^2/(2*t))*E) := by
            unfold L E
            rw [← exp_add,← exp_add,exp_le_exp]
            have he : -(y-x)^2/(2*t) = -((y-x)^2/(2*t)) := by ring
            rw [he]
            nlinarith [mul_le_mul_of_nonneg_right hNum hS.le]
          _ ≤ f u z := by
            unfold f
            rw [indicator_of_mem hu]
            change _ ≤ exp (B x z.1+θ*x)*K x z.2
            exact mul_le_mul (exp_le_exp.mpr (add_le_add hb le_rfl)) hk (by positivity)
              (exp_nonneg _)
      exact (not_lt_of_ge hz') hz
    refine ((measure_mono hPt).trans (measure_union_le _ _)).trans ?_
    rw [(measurePreserving_fst (μ := brownianPathPairLaw) (ν := whiteNoiseLaw)).measure_preimage
      mA.nullMeasurableSet,
      (measurePreserving_snd (μ := brownianPathPairLaw) (ν := whiteNoiseLaw)).measure_preimage
        mJ.nullMeasurableSet]
    refine (add_le_add (hB x hx hx₂) (hK x)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ exp (-(min c (1/4))*m)+C*exp (-(min c (1/4))*m) := by
        gcongr
        · nlinarith [mul_le_mul_of_nonneg_right (min_le_right c (1/4)) hm₀.le]
        · exact min_le_left _ _
      _ = _ := by ring
  have hGood : ∀ᵐ z ∂ν, (∀ u, 0 ≤ f u z) ∧ IntegrableOn (fun u => f u z) (Ioi 0) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae F.ae_pos_full,
      (integrable_twoSidedStationarySHEIntegrand ht F mF θ y).prod_left_ae] with z hp hI
    change Integrable (fun u => G u z) at hI
    refine ⟨fun u => indicator_nonneg (fun v _ => mul_nonneg (exp_nonneg _) (hp _).le) u,?_⟩
    have hT := ((measurePreserving_add_right (volume : Measure ℝ) a).integrable_comp
      (g := fun u => G u z) hI.aestronglyMeasurable).mpr hI
    exact (hT.indicator measurableSet_Ioc).integrableOn
  let ε := ENNReal.ofReal ((C+1)*exp (-(min c (1/4))*m))
  have hSmall := measure_integral_lt_half_window_of_pointwise_tail ν f mf hGood
    (sq_pos_of_pos hS) (exp_pos _) ε hPoint
  have hCmp : ν {z | twoSidedStationarySHEPartition ht F θ y z < exp (-t/24+(m^2/4)*S)}
      ≤ ν {z | (∫ u in Ioi 0, f u z) < S^2/2*L} := by
    apply measure_mono_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae F.ae_pos_full,
      (integrable_twoSidedStationarySHEIntegrand ht F mF θ y).prod_left_ae] with z hp hI hz
    change Integrable (fun u => G u z) at hI
    have hInt : (∫ u in Ioi 0,f u z) ≤ twoSidedStationarySHEPartition ht F θ y z := by
      unfold f
      rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self]
      have hPre : (fun u : ℝ => u+a) ⁻¹' Ioc a (a+S^2) = W := by
        ext u
        simp only [mem_preimage,mem_Ioc,W]
        constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      have hIoc := (measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb
        (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding (fun u => G u z)
        (Ioc a (a+S^2))
      rw [hPre] at hIoc
      rw [hIoc]
      exact integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun _ => mul_nonneg (exp_nonneg _) (hp _).le) hI
    have hE : exp (-t/24+(m^2/4)*S) ≤ S^2/2*L := by
      have hExp : 2 ≤ exp S := by linarith [add_one_le_exp S]
      have hA : 1 ≤ S^2/2*exp S := by
        nlinarith [mul_le_mul (one_le_pow₀ hS₁ (n := 2)) hExp (by norm_num : (0:ℝ) ≤ 2)
          (sq_nonneg S)]
      have he : L = exp S*exp (-t/24+(m^2/4)*S) := by
        unfold L
        rw [← exp_add]
        congr 1
        ring
      rw [he,← mul_assoc]
      exact le_mul_of_one_le_left (exp_nonneg _) hA
    exact (hInt.trans_lt hz).trans_le hE
  refine hCmp.trans (hSmall.trans_eq ?_)
  unfold ε
  rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring


/-- The small wrong-side mass gives a high retained fraction. -/
theorem exists_fullStationarySHE_rightRetention_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ y R m : ℝ, 0 ≤ R → |y| ≤ R*(t^(1/3:ℝ))^2 → 64*(R+1) ≤ m →
      let S := t^(1/3:ℝ)
      let θ := m/S
      let q := 1-exp (-(m^2/8)*S)
      (brownianPathPairLaw.prod whiteNoiseLaw) {z |
        twoSidedStationarySHERestrictedMass ht F θ y (Ici 0) z <
          q*twoSidedStationarySHEPartition ht F θ y z} ≤ ENNReal.ofReal (C*exp (-c*m)) := by
  obtain ⟨C,c,hC,hc,hUpper⟩ := exists_fullStationarySHE_wrongMass_exp_upper_of_crossoverLaw F mF hLaw
  obtain ⟨D,d,hD,hd,hLower⟩ := exists_fullStationarySHE_totalMass_exp_lower_of_crossoverLaw F mF hLaw
  refine ⟨C+D,min c d,by positivity,lt_min hc hd,?_⟩
  intro t ht hκ y R m hR hy hm S θ q
  let ν := brownianPathPairLaw.prod whiteNoiseLaw
  let P := twoSidedStationarySHEPartition ht F θ y
  let M := twoSidedStationarySHERestrictedMass ht F θ y
  let U := exp (-t/24+(4*m+12)*S)
  let L := exp (-t/24+(m^2/4)*S)
  have hS : 0 < S := rpow_pos_of_pos ht _
  have hm₆₄ : 64 ≤ m := by linarith
  have hm₀ : 0 < m := by linarith
  have hθ : 1/S ≤ θ := div_le_div_of_nonneg_right (by linarith) hS.le
  have hU := hUpper ht hκ y m θ hm₀ hθ
  have hL := hLower ht hκ y R m hR hy hm
  let A := {z | U < M (Iio 0) z}
  let B := {z | P z < L}
  have hContain : ∀ᵐ z ∂ν, M (Ici 0) z < q*P z → z ∈ A ∪ B := by
    filter_upwards [(integrable_twoSidedStationarySHEIntegrand ht F mF θ y).prod_left_ae]
      with z hI hBad
    by_contra hn
    have hu : M (Iio 0) z ≤ U := le_of_not_gt fun h => hn (Or.inl h)
    have hl : L ≤ P z := le_of_not_gt fun h => hn (Or.inr h)
    let G (x : ℝ) := twoSidedBrownianInitialWeight θ x z.1*
      F.kernel ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩ z.2
    change Integrable G at hI
    have he : M (Iio 0) z+M (Ici 0) z = P z := by
      change (∫ x in Iio 0,G x)+(∫ x in Ici 0,G x) = ∫ x,G x
      rw [← setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₂) h₁)
        measurableSet_Ici hI.integrableOn hI.integrableOn,Iio_union_Ici,setIntegral_univ]
    have hNum : 4*m+12 ≤ m^2/8 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm₆₄) (show 0 ≤ m by positivity)]
    have hUL : U ≤ exp (-(m^2/8)*S)*L := by
      unfold U L
      rw [← exp_add,exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hNum hS.le]
    have hh := hu.trans (hUL.trans (mul_le_mul_of_nonneg_left hl (exp_nonneg _)))
    dsimp only [q] at hBad
    nlinarith
  have hE : ν {z | M (Ici 0) z < q*P z} ≤ ν (A ∪ B) :=
    measure_mono_ae (s := {z | M (Ici 0) z < q*P z}) (t := A ∪ B) hContain
  refine (hE.trans (measure_union_le _ _)).trans ?_
  refine (add_le_add hU hL).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C*exp (-(min c d)*m)+D*exp (-(min c d)*m) := by
      gcongr
      · exact min_le_left _ _
      · exact min_le_right _ _
    _ = _ := by ring

/-- Joint measurability after restricting the Brownian source integral. -/
theorem measurable_twoSidedStationarySHERestrictedMass {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (a y : ℝ) (A : Set ℝ) :
    Measurable (twoSidedStationarySHERestrictedMass ht F a y A) := by
  let e (x : ℝ) : SHEEndpointDomain univ := ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩
  have me : Measurable e := ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
  have hW : Measurable (fun p : (BrownianPathPair × (NoiseTests → ℝ)) × ℝ =>
      twoSidedBrownianInitialWeight a p.2 p.1.1 * F.kernel (e p.2) p.1.2) :=
    ((measurable_twoSidedBrownianInitialWeight a).comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (mF.comp ((me.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  exact (hW.stronglyMeasurable.integral_prod_right' (ν := volume.restrict A)).measurable

/-- Reflection exchanges the right and left source-mass retention events. -/
theorem measure_fullStationarySHE_leftRetention_eq_right {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (θ y q : ℝ) :
    let ν := brownianPathPairLaw.prod whiteNoiseLaw
    let P := twoSidedStationarySHEPartition ht F
    let M := twoSidedStationarySHERestrictedMass ht F
    ν {z | M (-θ) y (Iic 0) z < q*P (-θ) y z} =
      ν {z | M θ (-y) (Ici 0) z < q*P θ (-y) z} := by
  intro ν P M
  let E := BrownianPathPair × (NoiseTests → ℝ)
  let pe := measurePreserving_spatialAffineOnTime (show (-1:ℝ)^2=1 by norm_num) 0 0
  let ξ := reindexWhiteNoise pe
  let η : E → E := Prod.map Prod.swap ξ
  have hξ := measurePreserving_reindexWhiteNoise pe
  have hSwap : MeasurePreserving (@Prod.swap C(ℝ≥0,ℝ) C(ℝ≥0,ℝ))
      brownianPathPairLaw brownianPathPairLaw := Measure.measurePreserving_swap
  have hη : MeasurePreserving η ν ν := by
    refine ⟨hSwap.measurable.prodMap hξ.measurable,?_⟩
    change ν.map (Prod.map Prod.swap ξ) = ν
    rw [← Measure.map_prod_map _ _ hSwap.measurable hξ.measurable,hSwap.map_eq,hξ.map_eq]
  have hW (p : BrownianPathPair) (u : ℝ) :
      twoSidedBrownianInitialWeight (-θ) (-u) p.swap = twoSidedBrownianInitialWeight θ u p := by
    have hB : twoSidedBrownianPath p.swap (-u) = twoSidedBrownianPath p u := by
      by_cases hu : 0 ≤ u
      · have hu' : (u.toNNReal:ℝ) = u := Real.coe_toNNReal _ hu
        nth_rw 1 [← hu']
        rw [twoSidedBrownianPath_nonpos,← hu',twoSidedBrownianPath_nonneg,Real.toNNReal_coe]
        rfl
      · have hu' : ((-u).toNNReal:ℝ) = -u := Real.coe_toNNReal _ (by linarith)
        nth_rw 1 [← hu']
        have he : -(((-u).toNNReal:ℝ)) = u := by rw [hu',neg_neg]
        rw [twoSidedBrownianPath_nonneg,← he,twoSidedBrownianPath_nonpos,neg_neg,Real.toNNReal_coe]
        rfl
    rw [twoSidedBrownianInitialWeight,twoSidedBrownianInitialWeight,hB,neg_mul_neg]
  let e (u v : ℝ) : SHEEndpointDomain univ := ⟨((u,0),(v,t)),mem_univ _,mem_univ _,ht⟩
  let g (z : E) (x : ℝ) := twoSidedBrownianInitialWeight (-θ) x (η z).1*F.kernel (e x y) (η z).2
  let k (z : E) (x : ℝ) := twoSidedBrownianInitialWeight θ x z.1*F.kernel (e x (-y)) z.2
  have hK : ∀ᵐ z ∂ν, ∀ u, g z (-u) = k z u := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (F.ae_spatialAffineOnTime (show (-1:ℝ)^2=1 by norm_num) 0 0)] with z hz u
    have he : spatialAffineSHEEndpoint (-1) 0 0 (e u (-y)) = e (-u) y := by
      apply Subtype.ext
      simp [e,spatialAffineSHEEndpoint,spatialAffineOnTime]
    have hk : F.kernel (e (-u) y) (ξ z.2) = F.kernel (e u (-y)) z.2 := by
      simpa only [ξ,pe,he,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
        zero_div,neg_zero,sub_zero,exp_zero,one_mul] using hz (e u (-y))
    change twoSidedBrownianInitialWeight (-θ) (-u) z.1.swap * F.kernel (e (-u) y) (ξ z.2) = _
    rw [hW,hk]
  have hPre : (fun u : ℝ => -u) ⁻¹' Iic 0 = Ici 0 := by ext u; simp
  have hn : MeasurableEmbedding (fun u : ℝ => -u) := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hE : ∀ᵐ z ∂ν, P (-θ) y (η z) = P θ (-y) z ∧
      M (-θ) y (Iic 0) (η z) = M θ (-y) (Ici 0) z := by
    filter_upwards [hK] with z hz
    have h (A : Set ℝ) := ((Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      hn (g z) A).symm
    constructor
    · have hu := h univ
      simp only [preimage_univ,Measure.restrict_univ] at hu
      exact hu.trans (integral_congr_ae (ae_of_all _ hz))
    · have hu := h (Iic 0)
      rw [hPre] at hu
      exact hu.trans (setIntegral_congr_fun measurableSet_Ici (fun x _ => hz x))
  let A := {z | M (-θ) y (Iic 0) z < q*P (-θ) y z}
  let B := {z | M θ (-y) (Ici 0) z < q*P θ (-y) z}
  have mA : MeasurableSet A :=
    measurableSet_lt (measurable_twoSidedStationarySHERestrictedMass ht F mF _ _ _)
      ((measurable_twoSidedStationarySHEPartition ht F mF _ _).const_mul _)
  change ν A = ν B
  rw [← hη.measure_preimage mA.nullMeasurableSet]
  apply measure_congr
  filter_upwards [hE] with z hz
  change (M (-θ) y (Iic 0) (η z) < q*P (-θ) y (η z)) ↔ _
  rw [hz.1,hz.2]
  rfl

end HalfSpaceKPZ.Polymer
