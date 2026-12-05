module

public import HalfSpaceKPZ.Polymer.KPZScaledGibbsAcceptanceCriterion
public import HalfSpaceKPZ.Probability.BrownianSoftMidpointGap

/-! # Acceptance-free small-ball estimates for the top two scaled KPZ curves -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private abbrev Paths := ℕ → C(ℝ,ℝ)
private def T₂ : ℝ≥0 := 2
private theorem T₂pos : 0 < T₂ := by norm_num [T₂]

/-- Under the scalar top soft Gibbs law, the midpoint gap has a small-ball
bound depending only on the absolute top-tail probabilities at three
deterministic times. No control of the lower curve is required. -/
theorem measure_kpzScaledTopPairGap_le (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (x M ε : ℝ) (c : ℝ≥0)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior 0 0 (x-1) (2:ℝ≥0)
      let I := oySpatialTopBlockWindow 0 (x-1) (2:ℝ≥0)
      μ.toMeasure.map (fun f ↦ (E f,I f)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 0 0 (x-1) (by norm_num : 0 < (2:ℝ≥0)) c)) :
    μ.toMeasure {f | |f 0 x-f 1 x| ≤ ε} ≤
      (μ.toMeasure {f | M < |f 0 (x-1)|} + μ.toMeasure {f | M < |f 0 x|} +
        μ.toMeasure {f | M < |f 0 (x+1)|}) +
      (gaussianReal 0 (1/2) (Icc (2*M/(√2)+1) (2*M/(√2)+2)))⁻¹ *
        ENNReal.ofReal ((√π)⁻¹*(2*ε/(√2))) := by
  let T := T₂
  let hT : 0 < T := T₂pos
  let a := x-1
  let P := kpzScaledGibbsAcceptanceParameters 0 a T
  let I := oySpatialTopBlockWindow 0 a T
  let σ := √2
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  let K := brownianSoftNearestLowerCompactKernel 0 σ hT H
  let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  let C := (gaussianReal 0 (T/4) (Icc (2*M/σ+1) (2*M/σ+2)))⁻¹ *
    ENNReal.ofReal ((√(2*π*((T/4:ℝ≥0):ℝ)))⁻¹*(2*ε/σ))
  let S : Set (BrownianCompactOneLowerParameters 0 T × (Fin 1 → C(Iic T,ℝ))) :=
    {z | (|z.1.1.1 0| ≤ M ∧ |z.1.1.2 0| ≤ M) ∧ |z.2 0 s| ≤ M ∧ |z.2 0 s-z.1.2 s| ≤ ε}
  have hH (y : ℝ) : 0 ≤ H y := scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) c y
  let _ : IsMarkovKernel K := isMarkovKernel_brownianSoftNearestLowerCompactKernel 0 σ hT H hH
  have hMon : Monotone H := by
    intro u v huv
    change 2*((c:ℝ)^2*exp ((c:ℝ)*u)) ≤ 2*((c:ℝ)^2*exp ((c:ℝ)*v))
    gcongr
  have mP : Measurable P := (continuous_kpzScaledGibbsAcceptanceParameters _ _ _).measurable
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow _ _ _).measurable
  have mS : MeasurableSet S := by
    let X := BrownianCompactOneLowerParameters 0 T × (Fin 1 → C(Iic T,ℝ))
    have e₀ : Continuous (fun z : X ↦ z.1.1.1 0) :=
      (continuous_apply 0).comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have e₁ : Continuous (fun z : X ↦ z.1.1.2 0) :=
      (continuous_apply 0).comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
    have e₂ : Continuous (fun z : X ↦ z.2 0 s) :=
      (continuous_eval_const _).comp ((continuous_apply 0).comp continuous_snd)
    have e₃ : Continuous (fun z : X ↦ z.1.2 s) :=
      (continuous_eval_const _).comp (continuous_snd.comp continuous_fst)
    exact ((measurableSet_le e₀.abs.measurable measurable_const).inter
      (measurableSet_le e₁.abs.measurable measurable_const)).inter
      ((measurableSet_le e₂.abs.measurable measurable_const).inter
        (measurableSet_le (e₂.sub e₃).abs.measurable measurable_const))
  have hLaw : μ.toMeasure.map (fun f ↦ (P f,I f)) = (μ.toMeasure.map P).compProd K :=
    map_kpzScaledGibbsAcceptanceParameters_window_eq_softNearestLower_of_prefix 0 a hT c hGibbs
  have hSection (p : BrownianCompactOneLowerParameters 0 T) :
      K p (Prod.mk p ⁻¹' S) ≤ C := by
    by_cases hp : |p.1.1 0| ≤ M ∧ |p.1.2 0| ≤ M
    · have hE : Prod.mk p ⁻¹' S = {f | |f 0 s| ≤ M ∧ |f 0 s-p.2 s| ≤ ε} := by
        ext f
        exact ⟨fun h ↦ h.2,fun h ↦ ⟨hp,h⟩⟩
      rw [hE]
      exact brownianSoftNearestLowerCompactKernel_midpointGap_le (sqrt_pos.mpr two_pos) hT H hH hMon p hp.1 hp.2
    · have hE : Prod.mk p ⁻¹' S = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h ↦ hp h.1
      rw [hE,measure_empty]
      exact zero_le
  have hMass : μ.toMeasure ((fun f ↦ (P f,I f)) ⁻¹' S) ≤ C := by
    rw [← Measure.map_apply (mP.prodMk mI) mS,hLaw,Measure.compProd_apply mS]
    have hProb : IsProbabilityMeasure (μ.toMeasure.map P) := (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 inferInstance
    exact (lintegral_mono hSection).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  let B (z : ℝ) : Set Paths := {f | M < |f 0 z|}
  have hSub : {f : Paths | |f 0 x-f 1 x| ≤ ε} ⊆
      (B (x-1) ∪ B x ∪ B (x+1)) ∪ (fun f ↦ (P f,I f)) ⁻¹' S := by
    intro f hf
    by_cases h : f ∈ B (x-1) ∪ B x ∪ B (x+1)
    · exact Or.inl h
    have hL : |f 0 (x-1)| ≤ M := le_of_not_gt fun hl ↦ h (Or.inl (Or.inl hl))
    have hM : |f 0 x| ≤ M := le_of_not_gt fun hm ↦ h (Or.inl (Or.inr hm))
    have hR : |f 0 (x+1)| ≤ M := le_of_not_gt fun hr ↦ h (Or.inr hr)
    have eR : a+(T:ℝ) = x+1 := by dsimp [a,T,T₂]; ring
    have eM : a+(s.val:ℝ) = x := by dsimp [a,s,T,T₂]; norm_num
    refine Or.inr ⟨⟨hL,?_⟩,?_,?_⟩
    · change |f 0 (a+(T:ℝ))| ≤ M
      rwa [eR]
    · change |f 0 (a+(s.val:ℝ))| ≤ M
      rwa [eM]
    · change |f 0 (a+(s.val:ℝ))-f 1 (a+(s.val:ℝ))| ≤ ε
      rwa [eM]
  have h := (measure_mono hSub).trans ((measure_union_le ..).trans (add_le_add
    ((measure_union_le ..).trans (add_le_add (measure_union_le ..) le_rfl)) hMass))
  have hT₄ : T/4 = (1/2:ℝ≥0) := by norm_num [T,T₂]
  have hP : 2*π*((1/2:ℝ≥0):ℝ) = π := by push_cast; ring
  simpa only [B,C,σ,hT₄,hP] using h

/-- For a fixed spatial point, tight top profiles and scalar Gibbs give
uniformly small eventual probabilities of arbitrarily small gaps. -/
theorem exists_eventually_kpzScaledTopPairGap_le
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (c : ℕ → ℝ≥0)
    (hTop : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun f ↦ f 0)))
    (x : ℝ)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior 0 0 (x-1) (2:ℝ≥0)
      let I := oySpatialTopBlockWindow 0 (x-1) (2:ℝ≥0)
      ∀ᶠ n in atTop, (μ n).toMeasure.map (fun f ↦ (E f,I f)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 0 0 (x-1) (by norm_num : 0 < (2:ℝ≥0)) (c n)))
    {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, (μ n).toMeasure {f | |f 0 x-f 1 x| ≤ ε} ≤ ENNReal.ofReal η := by
  let d := η/4
  have hd : 0 < d := by dsimp [d]; positivity
  let F (f : C(ℝ,ℝ)) := max (|f (x-1)|) (max (|f x|) (|f (x+1)|))
  have cE (y : ℝ) : Continuous (fun f : C(ℝ,ℝ) ↦ |f y|) := (continuous_eval_const _).abs
  have cF : Continuous F := (cE (x-1)).max ((cE x).max (cE (x+1)))
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (hTop.map cF) (ENNReal.ofReal d) (ENNReal.ofReal_pos.mpr hd)
  obtain ⟨M,hM⟩ := hK.bddAbove
  have hCap (y : ℝ) (hy : ∀ f : C(ℝ,ℝ), |f y| ≤ F f) (n : ℕ) :
      (μ n).toMeasure {f | M < |f 0 y|} ≤ ENNReal.ofReal d := by
    have hSub : {f : Paths | M < |f 0 y|} ⊆ (F ∘ fun f : Paths ↦ f 0) ⁻¹' Kᶜ := by
      intro f hf hf'
      exact (show M < |f 0 y| from hf).not_ge ((hy _).trans (hM (show F (f 0) ∈ K from hf')))
    refine (measure_mono hSub).trans ?_
    rw [← Measure.map_apply (cF.measurable.comp (measurable_pi_apply (0:ℕ))) hK.measurableSet.compl,
      ← Measure.map_map cF.measurable (measurable_pi_apply (0:ℕ))]
    exact hTail _ ⟨_,mem_range_self n,rfl⟩
  let J := gaussianReal 0 (1/2) (Icc (2*M/(√2)+1) (2*M/(√2)+2))
  have hJ : J ≠ 0 := by
    have h := gaussianReal_midpoint_bin_pos T₂pos (2*M/(√2))
    have e : T₂/4 = (1/2:ℝ≥0) := by norm_num [T₂]
    rw [e] at h
    exact h.ne'
  let e (j : ℕ) := ((j:ℝ)+1)⁻¹
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hF : Tendsto (fun j ↦ (√π)⁻¹*(2*e j/(√2))) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using ((he.const_mul 2).div_const (√2)).const_mul (√π)⁻¹
  have hEN := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hF
  have hQ : Tendsto (fun j ↦ J⁻¹*ENNReal.ofReal ((√π)⁻¹*(2*e j/(√2)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero] using
      ENNReal.Tendsto.const_mul (a := J⁻¹) hEN (Or.inr (ENNReal.inv_ne_top.mpr hJ))
  obtain ⟨j,hj⟩ := (hQ.eventually_le_const (ENNReal.ofReal_pos.mpr hd)).exists
  refine ⟨e j,by dsimp [e]; positivity,?_⟩
  filter_upwards [hGibbs] with n hn
  refine (measure_kpzScaledTopPairGap_le (μ n) x M (e j) (c n) hn).trans ?_
  calc
    _ ≤ ENNReal.ofReal d + ENNReal.ofReal d + ENNReal.ofReal d + ENNReal.ofReal d :=
      add_le_add (add_le_add (add_le_add
        (hCap (x-1) (fun _ ↦ le_max_left ..) n)
        (hCap x (fun _ ↦ (le_max_left ..).trans (le_max_right ..)) n))
        (hCap (x+1) (fun _ ↦ (le_max_right ..).trans (le_max_right ..)) n)) hj
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hd.le hd.le,← ENNReal.ofReal_add (add_nonneg hd.le hd.le) hd.le,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hd.le hd.le) hd.le) hd.le]
      congr 1
      unfold d
      ring

end HalfSpaceKPZ.Polymer
