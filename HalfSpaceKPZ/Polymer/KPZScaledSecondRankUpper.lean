module

public import HalfSpaceKPZ.Polymer.KPZScaledGibbsAcceptanceCriterion
public import HalfSpaceKPZ.Polymer.KPZRankedSoftGibbsDilation
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeWallOccupation
import Mathlib.Topology.ContinuousMap.Compact

/-! # A second-rank upper-tail estimate from scalar soft Gibbs resampling -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private def windowLength : ℝ≥0 := 2
private theorem windowLength_pos : 0 < windowLength := by norm_num [windowLength]

private abbrev E := BrownianCompactOneLowerParameters 0 windowLength
private abbrev Y := Fin 1 → C(Iic windowLength,ℝ)
private abbrev X := ℕ → C(ℝ,ℝ)

private def P := kpzScaledGibbsAcceptanceParameters 0 (-1) windowLength
private def I := oySpatialTopBlockWindow 0 (-1) windowLength
private def cap (M : ℝ) : Set Y := brownianCompactTopBridgeCap windowLength M
private def g (p : E) := brownianBridgeWindowExtend windowLength (fun _ : Fin 1 ↦ p.2) 0
private def U (M : ℝ) (p : E) := brownianSoftHighWallSet windowLength M 1 (g p)
private def L (M : ℝ) (p : E) := volume (U M p)

private theorem measurable_occupation (M : ℝ) : Measurable (L M) := by
  let A : Set (E × ℝ) := {z | z.2 ∈ U M z.1}
  have mg : Measurable g :=
    ((measurable_pi_apply 0).comp (measurable_brownianBridgeWindowExtend windowLength)).comp
      (Measurable.of_eval fun _ : Fin 1 ↦ measurable_snd)
  have mG : Measurable (fun z : E × ℝ ↦ g z.1 z.2.toNNReal) :=
    continuous_eval.measurable.comp ((mg.comp measurable_fst).prodMk
      (continuous_real_toNNReal.measurable.comp measurable_snd))
  have mA : MeasurableSet A := (measurable_snd measurableSet_Icc).inter
    (measurableSet_le measurable_const mG)
  have h (p : E) : L M p = ∫⁻ t : ℝ, A.indicator (fun _ : E × ℝ ↦ (1:ℝ≥0∞)) (p,t) := by
    have hInd (t : ℝ) : A.indicator (fun _ : E × ℝ ↦ (1:ℝ≥0∞)) (p,t) =
        (U M p).indicator (fun _ : ℝ ↦ (1:ℝ≥0∞)) t := by
      by_cases ht : t ∈ U M p
      · rw [indicator_of_mem (show (p,t) ∈ A from ht),indicator_of_mem ht]
      · rw [indicator_of_notMem (show (p,t) ∉ A from ht),indicator_of_notMem ht]
    simp_rw [hInd]
    exact (lintegral_indicator_one (measurableSet_brownianSoftHighWallSet _ _ _ _)).symm
  rw [show L M = _ from funext h]
  exact (measurable_const.indicator mA).lintegral_prod_right'

private theorem U_window (M : ℝ) (f : X) : U M (P f) =
    Icc (1/2:ℝ) (3/2:ℝ) ∩ {s | M+1 ≤ f 1 (s-1)} := by
  have hI : Icc ((windowLength:ℝ)/4) (3*(windowLength:ℝ)/4) = Icc (1/2:ℝ) (3/2:ℝ) := by
    norm_num [windowLength]
  unfold U brownianSoftHighWallSet
  rw [hI]
  ext s
  constructor <;> intro h
  · refine ⟨h.1,?_⟩
    have hs := h.1
    have hs₀ : 0 ≤ s := by linarith only [hs.1]
    have hsT : s ≤ (windowLength:ℝ) := by norm_num [windowLength]; linarith only [hs.2]
    have hsT' : s.toNNReal ≤ windowLength := (Real.toNNReal_le_iff_le_coe).2 hsT
    have he : g (P f) s.toNNReal = f 1 (s-1) := by
      change f 1 (-1+((min s.toNNReal windowLength:ℝ≥0):ℝ)) = f 1 (s-1)
      rw [min_eq_left hsT',Real.coe_toNNReal _ hs₀]
      congr 1
      ring
    change M+1 ≤ f 1 (s-1)
    rw [← he]
    exact h.2
  · refine ⟨h.1,?_⟩
    have hs := h.1
    have hs₀ : 0 ≤ s := by linarith only [hs.1]
    have hsT : s ≤ (windowLength:ℝ) := by norm_num [windowLength]; linarith only [hs.2]
    have hsT' : s.toNNReal ≤ windowLength := (Real.toNNReal_le_iff_le_coe).2 hsT
    have he : g (P f) s.toNNReal = f 1 (s-1) := by
      change f 1 (-1+((min s.toNNReal windowLength:ℝ≥0):ℝ)) = f 1 (s-1)
      rw [min_eq_left hsT',Real.coe_toNNReal _ hs₀]
      congr 1
      ring
    change M+1 ≤ g (P f) s.toNNReal
    rw [he]
    exact h.2

private theorem occupation_le_one (M : ℝ) (p : E) : L M p ≤ 1 := by
  have hSub : U M p ⊆ Icc (1/2:ℝ) (3/2:ℝ) := by
    unfold U brownianSoftHighWallSet
    convert (inter_subset_left : Icc (1/2:ℝ) (3/2:ℝ) ∩ {s | M+1 ≤ g p s.toNNReal} ⊆ _) using 1
    norm_num [windowLength]
  exact (measure_mono hSub).trans_eq (by rw [Real.volume_Icc]; norm_num)

private theorem cap_endpoints (M : ℝ) (f : X) (h : I f ∈ cap M) :
    |(P f).1.1 0| ≤ M ∧ |(P f).1.2 0| ≤ M := by
  have h0 : (0:ℝ≥0) ∈ Iic windowLength := by change (0:ℝ) ≤ (windowLength:ℝ); exact windowLength.property
  have h₁ := h ⟨0,h0⟩
  have h₂ := h ⟨windowLength,le_rfl⟩
  change |f 0 (-1+(0:ℝ≥0))| ≤ M at h₁
  change |f 0 (-1+(windowLength:ℝ))| ≤ M at h₂
  change |f 0 (-1)| ≤ M ∧ |f 0 (-1+(windowLength:ℝ))| ≤ M
  exact ⟨by simpa only [NNReal.coe_zero,add_zero] using h₁,h₂⟩

/-- A large occupation of rank two above the cap is uniformly incompatible
with a bounded top curve at large scale. -/
private theorem measure_kpzSecondRankHighOccupation_le
    (μ : ProbabilityMeasure X) (c : ℝ≥0) {M d : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior 0 0 (-1) windowLength
      μ.toMeasure.map (fun f ↦ (E f,I f)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 0 0 (-1) windowLength_pos c)) :
    μ.toMeasure {f | ENNReal.ofReal d ≤ L M (P f)} ≤
      μ.toMeasure {f | I f ∉ cap M} +
        brownianSoftWallOccupationBound windowLength (√2) 2 M 1 d c := by
  let B := {p : E | ENNReal.ofReal d ≤ L M p ∧ |p.1.1 0| ≤ M ∧ |p.1.2 0| ≤ M}
  let S := B ×ˢ cap M
  let K := brownianSoftNearestLowerCompactKernel 0 (√2) windowLength_pos
    (scaledPrefactorExponentialBridgeHamiltonian 2 c)
  let C := brownianSoftWallOccupationBound windowLength (√2) 2 M 1 d c
  let _ : IsMarkovKernel K := isMarkovKernel_brownianSoftNearestLowerCompactKernel 0 (√2) windowLength_pos _
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) _)
  have mEnd : MeasurableSet {g : Fin 1 → ℝ | |g 0| ≤ M} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply 0)) measurable_const
  have mB : MeasurableSet B := (measurableSet_le measurable_const (measurable_occupation M)).inter
    ((((measurable_fst : Measurable (Prod.fst : E → BrownianBridgeEndpointPair 1))).fst mEnd).inter
      (measurable_fst.snd mEnd))
  have mS : MeasurableSet S := mB.prod (measurableSet_brownianCompactTopBridgeCap _ _)
  have mPI : Measurable (fun f ↦ (P f,I f)) := (continuous_kpzScaledGibbsAcceptanceParameters _ _ _).measurable.prodMk
    (continuous_oySpatialTopBlockWindow _ _ _).measurable
  have hSub : {f | ENNReal.ofReal d ≤ L M (P f)} ⊆ {f | I f ∉ cap M} ∪ (fun f ↦ (P f,I f)) ⁻¹' S := by
    intro f hf
    by_cases h : I f ∈ cap M
    · exact Or.inr ⟨⟨hf,(cap_endpoints M f h).1,(cap_endpoints M f h).2⟩,h⟩
    · exact Or.inl h
  refine ((measure_mono hSub).trans (measure_union_le ..)).trans ?_
  apply add_le_add le_rfl
  rw [← Measure.map_apply mPI mS]
  have hLaw : μ.toMeasure.map (fun f ↦ (P f,I f)) = (μ.toMeasure.map P).compProd K :=
    map_kpzScaledGibbsAcceptanceParameters_window_eq_softNearestLower_of_prefix 0 (-1) windowLength_pos c hGibbs
  rw [hLaw]
  change ((μ.toMeasure.map P).compProd K) S ≤ C
  unfold S
  have mCap : MeasurableSet (cap M) := measurableSet_brownianCompactTopBridgeCap _ _
  rw [Measure.compProd_apply_prod mB mCap]
  have hK (p : E) (hp : p ∈ B) : K p (cap M) ≤ C := by
    have hVol : L M p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (occupation_le_one M p)
    have hD : d ≤ volume.real (U M p) := by
      have h := ENNReal.toReal_mono hVol hp.1
      rw [ENNReal.toReal_ofReal hd] at h
      exact h
    have h := brownianSoftNearestLowerCompactKernel_cap_le_of_highWallOccupation
      (by positivity : 0 < (√2:ℝ)) (by norm_num : 0 ≤ (2:ℝ)) hM hd windowLength_pos c p hp.2.1 hp.2.2 hD
    simpa only [C,K,cap,mul_one] using h
  refine (lintegral_mono_ae (g := fun _ ↦ C) ?_).trans ?_
  · filter_upwards [ae_restrict_mem mB (μ := μ.toMeasure.map P)] with p hp
    exact hK p hp
  · rw [setLIntegral_const]
    have hProb : IsProbabilityMeasure (μ.toMeasure.map P) := (Measure.isProbabilityMeasure_map_iff
      (continuous_kpzScaledGibbsAcceptanceParameters 0 (-1) windowLength).measurable.aemeasurable).2 inferInstance
    exact mul_le_of_le_one_right' prob_le_one

private theorem measure_kpzSecondRankHigh_le_lintegral_occupation
    (μ : ProbabilityMeasure X) (M : ℝ)
    (hStat : ∀ x : ℝ, μ.toMeasure {f | M+2 ≤ f 1 x+x^2} = μ.toMeasure {f | M+2 ≤ f 1 0}) :
    μ.toMeasure {f | M+2 ≤ f 1 0} ≤ ∫⁻ f, L M (P f) ∂μ.toMeasure := by
  let J : Set ℝ := Icc (1/2:ℝ) (3/2:ℝ)
  let A : Set (X × ℝ) := {z | M+1 ≤ z.1 1 (z.2-1)}
  let F (f : X) (s : ℝ) := A.indicator (fun _ ↦ (1:ℝ≥0∞)) (f,s)
  have mA : MeasurableSet A := measurableSet_le measurable_const
    (continuous_eval.measurable.comp (((measurable_pi_apply 1).comp measurable_fst).prodMk (measurable_snd.sub_const _)))
  have mF : Measurable (Function.uncurry F) := measurable_const.indicator mA
  have hL (f : X) : L M (P f) = ∫⁻ s in J, F f s := by
    have hJ : U M (P f) = J ∩ {s | M+1 ≤ f 1 (s-1)} := U_window M f
    have hF : F f = {s | M+1 ≤ f 1 (s-1)}.indicator (fun _ : ℝ ↦ (1:ℝ≥0∞)) := by
      funext s
      by_cases hs : M+1 ≤ f 1 (s-1)
      · rw [show F f s = _ from indicator_of_mem (show (f,s) ∈ A from hs) _,indicator_of_mem hs]
      · rw [show F f s = _ from indicator_of_notMem (show (f,s) ∉ A from hs) _,indicator_of_notMem hs]
    unfold L
    let B : Set ℝ := {s | M+1 ≤ f 1 (s-1)}
    have mB : MeasurableSet B := measurableSet_le measurable_const
      ((f 1).continuous.measurable.comp (measurable_id.sub_const _))
    rw [hJ,hF]
    change volume (J ∩ B) = ∫⁻ s in J, B.indicator (1:ℝ → ℝ≥0∞) s
    rw [lintegral_indicator_one mB,Measure.restrict_apply mB,inter_comm]
  rw [show (∫⁻ f, L M (P f) ∂μ.toMeasure) = ∫⁻ f, (∫⁻ s in J, F f s) ∂μ.toMeasure from lintegral_congr hL,
    lintegral_lintegral_swap mF.aemeasurable]
  have hJ : volume J = 1 := by unfold J; rw [Real.volume_Icc]; norm_num
  calc
    μ.toMeasure {f | M+2 ≤ f 1 0} = ∫⁻ _ in J, μ.toMeasure {f | M+2 ≤ f 1 0} := by
      rw [setLIntegral_const,hJ,mul_one]
    _ ≤ ∫⁻ s in J, ∫⁻ f, F f s ∂μ.toMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (1/2:ℝ)) (b := (3/2:ℝ)))] with s hs
      have hsSq : (s-1)^2 ≤ 1 := by nlinarith only [hs.1,hs.2,mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]
      rw [← hStat (s-1)]
      have hF (f : X) : F f s = {f : X | M+1 ≤ f 1 (s-1)}.indicator (fun _ ↦ (1:ℝ≥0∞)) f := by
        by_cases hf : M+1 ≤ f 1 (s-1)
        · rw [show F f s = _ from indicator_of_mem (show (f,s) ∈ A from hf) _,indicator_of_mem hf]
        · rw [show F f s = _ from indicator_of_notMem (show (f,s) ∉ A from hf) _,indicator_of_notMem hf]
      simp_rw [hF]
      let B : Set X := {f | M+1 ≤ f 1 (s-1)}
      have mB : MeasurableSet B := measurableSet_le measurable_const
        ((ContinuousMap.measurable_eval (s-1)).comp (measurable_pi_apply 1))
      change _ ≤ ∫⁻ f, B.indicator (1:X → ℝ≥0∞) f ∂μ.toMeasure
      rw [lintegral_indicator_one mB]
      apply measure_mono
      intro f hf
      change M+2 ≤ f 1 (s-1)+(s-1)^2 at hf
      change M+1 ≤ f 1 (s-1)
      linarith only [hf,hsSq]

private theorem lintegral_occupation_le (μ : ProbabilityMeasure X) (M : ℝ) {d : ℝ} (_hd : 0 ≤ d) :
    (∫⁻ f, L M (P f) ∂μ.toMeasure) ≤ ENNReal.ofReal d + μ.toMeasure {f | ENNReal.ofReal d ≤ L M (P f)} := by
  let B := {f | ENNReal.ofReal d ≤ L M (P f)}
  have mP : Measurable P := (continuous_kpzScaledGibbsAcceptanceParameters _ _ _).measurable
  have mB : MeasurableSet B := measurableSet_le measurable_const ((measurable_occupation M).comp mP)
  have hDom (f : X) : L M (P f) ≤ ENNReal.ofReal d + B.indicator (fun _ ↦ (1:ℝ≥0∞)) f := by
    by_cases hf : f ∈ B
    · rw [indicator_of_mem hf]
      exact (occupation_le_one M (P f)).trans (self_le_add_left _ _)
    · rw [indicator_of_notMem hf,add_zero]
      exact le_of_not_ge hf
  refine (lintegral_mono hDom).trans_eq ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact congrArg (fun q ↦ ENNReal.ofReal d + q) (lintegral_indicator_one (μ := μ.toMeasure) mB)

private theorem top_window_cap_of_tight (μ : ℕ → ProbabilityMeasure X)
    (hTop : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun f ↦ f 0)))
    {η : ℝ≥0∞} (hη : 0 < η) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, (μ n).toMeasure {f | I f ∉ cap M} ≤ η := by
  let _ : CompactSpace (Iic windowLength) := isCompact_iff_compactSpace.mp (by
    simpa only [Set.Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := windowLength)))
  let R : C(ℝ,ℝ) → C(Iic windowLength,ℝ) := fun f ↦ f.comp ⟨fun s ↦ -1+(s.val:ℝ),by fun_prop⟩
  have cR : Continuous R := ContinuousMap.continuous_precomp _
  have h := hTop.map cR
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h η hη
  obtain ⟨M,hM⟩ := (hK.image (continuous_norm : Continuous (fun f : C(Iic windowLength,ℝ) ↦ ‖f‖))).bddAbove
  let B := max 0 M
  refine ⟨B,le_max_left ..,fun n ↦ ?_⟩
  have mE : Measurable (fun f : X ↦ f 0) := measurable_pi_apply 0
  have hS : {f | I f ∉ cap B} ⊆ (R ∘ fun f : X ↦ f 0) ⁻¹' Kᶜ := by
    intro f hf hF
    apply hf
    intro s
    have hf' : R (f 0) ∈ K := hF
    exact (ContinuousMap.norm_coe_le_norm _ s).trans ((hM ⟨R (f 0),hf',rfl⟩).trans (le_max_right _ _))
  refine (measure_mono hS).trans ?_
  rw [← Measure.map_apply (cR.measurable.comp mE) hK.measurableSet.compl,← Measure.map_map cR.measurable mE]
  exact hTail _ ⟨_,mem_range_self n,rfl⟩

/-- The high-wall occupation bound and stationarity after adding the
parabola imply an eventual fixed-point upper tail for the second rank.
It uses tightness of the top path, with no lower-curve tightness or
inverse-normalizer assumption. -/
theorem exists_eventually_kpzScaledSecondRank_upperTail
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) {c : ℕ → ℝ≥0} (hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop)
    (hTop : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun f ↦ f 0)))
    (hGibbs : let E := oySpatialTopBlockPrefixExterior 0 0 (-1) (2:ℝ≥0)
      let I₂ := oySpatialTopBlockWindow 0 (-1) (2:ℝ≥0)
      ∀ᶠ n in atTop, (μ n).toMeasure.map (fun f ↦ (E f,I₂ f)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 0 0 (-1) (by norm_num : 0 < (2:ℝ≥0)) (c n)))
    (hStat : ∀ (n : ℕ) (x A : ℝ), (μ n).toMeasure {f | A ≤ f 1 x+x^2} =
      (μ n).toMeasure {f | A ≤ f 1 0})
    {η : ℝ} (hη : 0 < η) : ∃ M : ℝ, ∀ᶠ n in atTop, (μ n).toMeasure {f | M ≤ f 1 0} ≤ ENNReal.ofReal η := by
  let d := η/3
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨M,hM,hCap⟩ := top_window_cap_of_tight μ hTop (ENNReal.ofReal_pos.mpr hd)
  refine ⟨M+2,?_⟩
  have hDecay : Tendsto (fun n ↦ exp (-(c n:ℝ)*((√2)/2))) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    simpa only [Function.comp_def,neg_mul,mul_comm] using
      (tendsto_neg_atTop_atBot.comp (hc.const_mul_atTop (by positivity : (0:ℝ)<(√2)/2)))
  have hHalf : ∀ᶠ n in atTop, (1/2:ℝ) ≤ 1-exp (-(c n:ℝ)*((√2)/2)) := by
    filter_upwards [hDecay.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn
    linarith only [hn]
  have hBig : Tendsto (fun n ↦ (c n:ℝ)^2*exp (c n:ℝ)) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hc).atTop_mul_atTop₀
      (tendsto_exp_atTop.comp hc)
  have hGain : Tendsto (fun n ↦ d*(2*((c n:ℝ)^2*exp (c n:ℝ))*(1-exp (-(c n:ℝ)*((√2)/2))))) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (hBig.const_mul_atTop hd)
    filter_upwards [hHalf] with n hn
    have hPos : 0 ≤ d*((c n:ℝ)^2*exp (c n:ℝ)) := by positivity
    nlinarith only [mul_nonneg hPos (sub_nonneg.mpr hn)]
  let bin := gaussianReal 0 (windowLength/4) (Icc (2*M/(√2)+1) (2*M/(√2)+2))
  have hBin : bin ≠ 0 := (gaussianReal_midpoint_bin_pos windowLength_pos _).ne'
  have hExp := ENNReal.tendsto_ofReal_atTop.comp (tendsto_exp_atTop.comp hGain)
  have hProd := ENNReal.Tendsto.const_mul (a := bin) hExp (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.mul_top hBin] at hProd
  have hC : Tendsto (fun n ↦ brownianSoftWallOccupationBound windowLength (√2) 2 M 1 d (c n)) atTop (𝓝 0) := by
    simpa [brownianSoftWallOccupationBound,bin,mul_one] using
      (tendsto_inv_iff.2 hProd)
  filter_upwards [hGibbs,hC.eventually_lt_const (ENNReal.ofReal_pos.mpr hd)] with n hn hCn
  have hOcc := measure_kpzSecondRankHighOccupation_le (μ n) (c n) hM hd.le hn
  calc
    _ ≤ ∫⁻ f, L M (P f) ∂(μ n).toMeasure :=
      measure_kpzSecondRankHigh_le_lintegral_occupation (μ n) M (fun x ↦ hStat n x (M+2))
    _ ≤ ENNReal.ofReal d + (μ n).toMeasure {f | ENNReal.ofReal d ≤ L M (P f)} :=
      lintegral_occupation_le (μ n) M hd.le
    _ ≤ ENNReal.ofReal d + (ENNReal.ofReal d + ENNReal.ofReal d) :=
      add_le_add le_rfl (hOcc.trans (add_le_add (hCap n) hCn.le))
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hd.le hd.le,← ENNReal.ofReal_add hd.le (add_nonneg hd.le hd.le)]
      congr 1
      unfold d
      ring

/-- Under continuum soft Gibbs the actual second scaled curve has uniformly
small eventual upper tails at the origin. -/
theorem exists_eventually_oyLargeDurationRankedPaths_second_upperTail
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (T n) (hT n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, ∀ᶠ n in atTop,
      whiteNoiseLaw {ω | M ≤ oyLargeDurationRankedPaths (G n) ω 1 0} ≤ ENNReal.ofReal η := by
  let ν (n : ℕ) := whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))
  let mν (n : ℕ) : IsProbabilityMeasure (ν n) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_oyLargeDurationRankedPaths (G n)).aemeasurable).2 inferInstance
  let μ (n : ℕ) : ProbabilityMeasure X := @Measure.toProbabilityMeasure _ _ (ν n) (mν n)
  let c (n : ℕ) := (landscapeSHEInverseTemperature (T n)).toNNReal
  have hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop := by
    simpa only [c,Function.comp_def,Real.coe_toNNReal _ (landscapeSHEInverseTemperature_pos (hT _)).le] using
      tendsto_landscapeSHEInverseTemperature.comp hScale
  have hTop : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun f ↦ f 0)) := by
    have h (n : ℕ) : (μ n).toMeasure.map (fun f ↦ f 0) =
        whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω 0) :=
      Measure.map_map (measurable_pi_apply 0) (measurable_oyLargeDurationRankedPaths (G n))
    simp_rw [h]
    exact isTightMeasureSet_oyLargeDurationRankedPaths_top Z mZ T hT hScale G
  have hStat (n : ℕ) (x A : ℝ) : (μ n).toMeasure {f | A ≤ f 1 x+x^2} =
      (μ n).toMeasure {f | A ≤ f 1 0} := by
    let D : Set X := {f | A ≤ f 1 0}
    have mD : MeasurableSet D := measurableSet_le measurable_const
      ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply 1))
    have mR (a : ℝ) : Measurable (oyLargeDurationRestoredRankedPaths (G n) a) :=
      Measurable.of_eval fun m ↦ ContinuousMap.measurable_iff_eval.mpr fun y ↦
        ((ContinuousMap.measurable_eval (y+a)).comp
          ((measurable_pi_apply m).comp (measurable_oyLargeDurationRankedPaths (G n)))).add_const _
    have h := congrArg (fun μ : Measure X ↦ μ D) (map_oyLargeDurationRestoredRankedPaths_spatial_shift (G n) x)
    rw [Measure.map_apply (mR x) mD,Measure.map_apply (mR 0) mD] at h
    change (ν n) _ = (ν n) _
    unfold ν
    have mDx : MeasurableSet {f : X | A ≤ f 1 x+x^2} := by
      have mEval : Measurable (fun f : X ↦ f 1 x) :=
        (ContinuousMap.measurable_eval x).comp (measurable_pi_apply 1)
      exact measurableSet_le measurable_const (mEval.add_const _)
    rw [Measure.map_apply (measurable_oyLargeDurationRankedPaths (G n)) mDx,
      Measure.map_apply (measurable_oyLargeDurationRankedPaths (G n)) mD]
    have hLeft : oyLargeDurationRestoredRankedPaths (G n) x ⁻¹' D =
        oyLargeDurationRankedPaths (G n) ⁻¹' {f : X | A ≤ f 1 x+x^2} := by
      ext ω
      change A ≤ oyLargeDurationRankedPaths (G n) ω 1 (0+x)+(0+x)^2 ↔
        A ≤ oyLargeDurationRankedPaths (G n) ω 1 x+x^2
      rw [zero_add]
    have hRight : oyLargeDurationRestoredRankedPaths (G n) 0 ⁻¹' D =
        oyLargeDurationRankedPaths (G n) ⁻¹' D := by
      ext ω
      change A ≤ oyLargeDurationRankedPaths (G n) ω 1 (0+0)+(0+0)^2 ↔
        A ≤ oyLargeDurationRankedPaths (G n) ω 1 0
      norm_num
    rwa [hLeft,hRight] at h
  obtain ⟨M,hM⟩ := exists_eventually_kpzScaledSecondRank_upperTail μ hc hTop
    (Eventually.of_forall fun n ↦ oyLargeDurationRankedPaths_prefixScaledSoftGibbs (G n) (hG n) 0 0 (-1) 2 (by norm_num))
    hStat hη
  refine ⟨M,?_⟩
  filter_upwards [hM] with n hn
  change (ν n) {f | M ≤ f 1 0} ≤ _ at hn
  unfold ν at hn
  have mD : MeasurableSet {f : X | M ≤ f 1 0} := measurableSet_le measurable_const
    ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply 1))
  rw [Measure.map_apply (measurable_oyLargeDurationRankedPaths (G n)) mD] at hn
  exact hn

end HalfSpaceKPZ.Polymer
