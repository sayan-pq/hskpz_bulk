module

public import HalfSpaceKPZ.Polymer.KPZScaledBlockTentForceMoment
public import HalfSpaceKPZ.Polymer.CompactOpenChartLawTightness
public import HalfSpaceKPZ.Polymer.KPZScaledTopPairOrder
public import HalfSpaceKPZ.Probability.BrownianSoftBlockMidpointGap

/-! # Uniform midpoint gap control at every adjacent KPZ rank -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Under the fixed-window scaled Gibbs identity, narrow midpoint gaps
between any two adjacent curves have probability at most linear in their
width after capping the three mean pins of the resampled prefix. -/
theorem measure_kpzScaledBlockMidpointGap_cap_le
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    {M ε : ℝ} (hGibbs : let E := oySpatialTopBlockPrefixExterior m 0 a T
      let I := oySpatialTopBlockWindow m a T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT c)) :
    let v := (T/4)/((m:ℝ≥0)+1)
    let x := a+((T/2:ℝ≥0):ℝ)
    μ.toMeasure (kpzScaledTentForceCap m a T M (gaussianVectorMean m) ∩
      {p | |p m x-p (m+1) x| ≤ ε}) ≤
        (gaussianReal 0 v (Icc (2*M/(√2)+1) (2*M/(√2)+2)))⁻¹ *
        ENNReal.ofReal ((√(2*π*(v:ℝ)))⁻¹*(2*ε/(√2))) := by
  intro v x
  let X := BrownianCompactOneLowerParameters m T
  let Y := Fin (m+1) → C(Iic T,ℝ)
  let P := kpzScaledGibbsAcceptanceParameters m a T
  let I := oySpatialTopBlockWindow m a T
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  let K := brownianSoftNearestLowerCompactKernel m (√2) hT H
  let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  let B : Set (X × Y) := {z | |gaussianVectorMean m z.1.1.1| ≤ M ∧
    |gaussianVectorMean m (fun i ↦ z.2 i s)| ≤ M ∧ |gaussianVectorMean m z.1.1.2| ≤ M ∧
    |z.2 (Fin.last m) s-z.1.2 s| ≤ ε}
  let D := (gaussianReal 0 v (Icc (2*M/(√2)+1) (2*M/(√2)+2)))⁻¹ *
    ENNReal.ofReal ((√(2*π*(v:ℝ)))⁻¹*(2*ε/(√2)))
  have hH := scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num : (0:ℝ) ≤ 2) c
  have hMon : Monotone H := by
    intro x y hxy
    change 2*((c:ℝ)^2*exp ((c:ℝ)*x)) ≤ 2*((c:ℝ)^2*exp ((c:ℝ)*y))
    gcongr
  let _ : IsMarkovKernel K := isMarkovKernel_brownianSoftNearestLowerCompactKernel m (√2) hT _ hH
  have cM := continuous_gaussianVectorMean m
  have cE : Continuous (fun f : Y ↦ fun i ↦ f i s) :=
    continuous_pi fun i ↦ (continuous_eval_const s).comp (continuous_apply i)
  have cG : Continuous (fun z : X × Y ↦ z.2 (Fin.last m) s-z.1.2 s) :=
    ((continuous_apply (Fin.last m)).comp (cE.comp continuous_snd)).sub
      ((continuous_eval_const s).comp continuous_fst.snd)
  have mB : MeasurableSet B :=
    (measurableSet_le (cM.comp continuous_fst.fst.fst).abs.measurable measurable_const).inter
      ((measurableSet_le (cM.comp (cE.comp continuous_snd)).abs.measurable measurable_const).inter
        ((measurableSet_le (cM.comp continuous_fst.fst.snd).abs.measurable measurable_const).inter
          (measurableSet_le cG.abs.measurable measurable_const)))
  have mP : Measurable P := (continuous_kpzScaledGibbsAcceptanceParameters _ _ _).measurable
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow _ _ _).measurable
  have hLaw : μ.toMeasure.map (fun p ↦ (P p,I p)) = (μ.toMeasure.map P).compProd K :=
    map_kpzScaledGibbsAcceptanceParameters_window_eq_softNearestLower_of_prefix m a hT c hGibbs
  have hRead : kpzScaledTentForceCap m a T M (gaussianVectorMean m) ∩ {p | |p m x-p (m+1) x| ≤ ε} =
      (fun p ↦ (P p,I p)) ⁻¹' B := by
    ext p
    change ((|gaussianVectorMean m (fun i ↦ p i.val a)| ≤ M ∧
      |gaussianVectorMean m (fun i ↦ p i.val x)| ≤ M ∧
      |gaussianVectorMean m (fun i ↦ p i.val (a+(T:ℝ)))| ≤ M) ∧ |p m x-p (m+1) x| ≤ ε) ↔
      |gaussianVectorMean m (fun i ↦ p i.val a)| ≤ M ∧
      |gaussianVectorMean m (fun i ↦ p i.val x)| ≤ M ∧
      |gaussianVectorMean m (fun i ↦ p i.val (a+(T:ℝ)))| ≤ M ∧ |p m x-p (m+1) x| ≤ ε
    tauto
  rw [hRead,← Measure.map_apply (mP.prodMk mI) mB,hLaw,Measure.compProd_apply mB]
  let _ : IsProbabilityMeasure (μ.toMeasure.map P) := (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 inferInstance
  refine (lintegral_mono (g := fun _ ↦ D) ?_).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  intro p
  change K p ((Prod.mk p) ⁻¹' B) ≤ D
  by_cases hp : |gaussianVectorMean m p.1.1| ≤ M ∧ |gaussianVectorMean m p.1.2| ≤ M
  · refine (measure_mono (t := {f : Y | |gaussianVectorMean m (fun i ↦ f i s)| ≤ M ∧
      |f (Fin.last m) s-p.2 s| ≤ ε}) ?_).trans ?_
    · intro f hf
      exact ⟨hf.2.1,hf.2.2.2⟩
    · exact brownianSoftNearestLowerCompactKernel_block_midpointGap_le m
        (sqrt_pos.mpr two_pos) hT H hH hMon p hp.1 hp.2
  · have hEmpty : (Prod.mk p) ⁻¹' B = ∅ := eq_empty_of_forall_notMem fun f hf ↦ hp ⟨hf.1,hf.2.2.1⟩
    rw [hEmpty,measure_empty]
    exact zero_le

/-- Tightness at the three evaluation times suffices to cap the block mean
simultaneously at all three pins with high probability. -/
theorem exists_kpzScaledTentForceCap_compl_le_of_pointwise_tightness
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) (a : ℝ) (T : ℝ≥0)
    (hPoint : ∀ (i : Fin (m+1)) (x : ℝ),
      IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p i.val x)))
    (w : (Fin (m+1) → ℝ) → ℝ) (cw : Continuous w) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, (μ n).toMeasure (kpzScaledTentForceCap m a T M w)ᶜ ≤ η := by
  let J := Fin (m+1) × Fin 3
  let t : Fin 3 → ℝ := ![a,a+((T/2:ℝ≥0):ℝ),a+(T:ℝ)]
  let F (p : ℕ → C(ℝ,ℝ)) (j : J) := p j.1.val (t j.2)
  let W (z : J → ℝ) (j : Fin 3) := |w (fun i ↦ z (i,j))|
  let R (z : J → ℝ) := max (W z 0) (max (W z 1) (W z 2))
  have cW (j : Fin 3) : Continuous (fun z ↦ W z j) :=
    (cw.comp (continuous_pi fun i ↦ continuous_apply (i,j))).abs
  have cR : Continuous R := (cW 0).max ((cW 1).max (cW 2))
  have mF : Measurable F := Measurable.of_eval fun j ↦
    (continuous_eval_const (t j.2)).measurable.comp (measurable_pi_apply j.1.val)
  have hF : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map F) := by
    apply isTightMeasureSet_pi_of_coordinate
    intro j
    have e (n : ℕ) : ((μ n).toMeasure.map F).map (fun z ↦ z j) =
        (μ n).toMeasure.map (fun p ↦ p j.1.val (t j.2)) := Measure.map_map (measurable_pi_apply j) mF
    simpa only [e] using hPoint j.1 (t j.2)
  have hR : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (R ∘ F)) := by
    have h := hF.map cR
    rw [← Set.range_comp'] at h
    change IsTightMeasureSet (range fun n ↦ ((μ n).toMeasure.map F).map R) at h
    simp_rw [Measure.map_map cR.measurable mF] at h
    exact h
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hR η hη
  obtain ⟨B,hB⟩ := hK.bddAbove
  let M := max 0 B
  refine ⟨M,le_max_left _ _,fun n ↦ ?_⟩
  have hSub : (kpzScaledTentForceCap m a T M w)ᶜ ⊆ (R ∘ F) ⁻¹' Kᶜ := by
    intro p hp hk
    have h : R (F p) ≤ M := (hB (show R (F p) ∈ K from hk)).trans (le_max_right _ _)
    have h' := max_le_iff.mp h
    have h'' := max_le_iff.mp h'.2
    exact hp ⟨h'.1,h''.1,h''.2⟩
  refine (measure_mono hSub).trans ?_
  rw [← Measure.map_apply (cR.measurable.comp mF) hK.measurableSet.compl]
  exact hTail _ (mem_range_self n)

/-- Pointwise tightness of the resampled prefix excludes narrow adjacent
gaps with high probability uniformly along the sequence. -/
theorem exists_eventually_kpzScaledBlockGap_le
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) (x : ℝ) (c : ℕ → ℝ≥0)
    (hPoint : ∀ (i : Fin (m+1)) (y : ℝ),
      IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p i.val y)))
    (hGibbs : let E := oySpatialTopBlockPrefixExterior m 0 (x-1) 2
      let I := oySpatialTopBlockWindow m (x-1) 2
      ∀ᶠ n in atTop, (μ n).toMeasure.map (fun p ↦ (E p,I p)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 (x-1) (by norm_num : 0 < (2:ℝ≥0)) (c n)))
    {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n in atTop, (μ n).toMeasure {p | |p m x-p (m+1) x| ≤ ε} ≤ ENNReal.ofReal η := by
  let r := η/2
  have hr : 0 < r := half_pos hη
  obtain ⟨M,_,hCap⟩ := exists_kpzScaledTentForceCap_compl_le_of_pointwise_tightness μ m (x-1) 2
    hPoint (gaussianVectorMean m) (continuous_gaussianVectorMean m) (ENNReal.ofReal_pos.mpr hr)
  let v : ℝ≥0 := (2/4)/((m:ℝ≥0)+1)
  let A := 2*M/(√2)
  let B := gaussianReal 0 v (Icc (A+1) (A+2))
  have hB : B ≠ 0 := by
    have hv : (0:ℝ≥0) < 2/((m:ℝ≥0)+1) := by positivity
    have hEq : (2/((m:ℝ≥0)+1))/4 = v := div_right_comm _ _ _
    simpa only [hEq] using (gaussianReal_midpoint_bin_pos hv A).ne'
  let f (ε : ℝ) := B⁻¹ * ENNReal.ofReal ((√(2*π*(v:ℝ)))⁻¹*(2*ε/(√2)))
  have hF : Tendsto f (𝓝 0) (𝓝 0) := by
    have cF : Continuous (fun ε : ℝ ↦ (√(2*π*(v:ℝ)))⁻¹*(2*ε/(√2))) := by fun_prop
    have h := ((ENNReal.continuous_ofReal.comp cF).continuousAt (x := (0:ℝ))).tendsto
    have he := ENNReal.Tendsto.const_mul (a := B⁻¹) h (Or.inr (ENNReal.inv_ne_top.mpr hB))
    simpa only [Function.comp_def,mul_zero,zero_div,ENNReal.ofReal_zero] using he
  have hSmall₀ : ∀ᶠ ε : ℝ in 𝓝 0, f ε < ENNReal.ofReal r := hF (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hr))
  have hSmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε < ENNReal.ofReal r := hSmall₀.filter_mono nhdsWithin_le_nhds
  have hPos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hSmallε⟩ := (hPos.and hSmall).exists
  refine ⟨ε,hε,?_⟩
  filter_upwards [hGibbs] with n hn
  let C := kpzScaledTentForceCap m (x-1) 2 M (gaussianVectorMean m)
  let D : Set (ℕ → C(ℝ,ℝ)) := {p | |p m x-p (m+1) x| ≤ ε}
  have hGap : (μ n).toMeasure (C ∩ D) ≤ f ε := by
    have h := measure_kpzScaledBlockMidpointGap_cap_le (μ n) m (x-1)
      (by norm_num : 0 < (2:ℝ≥0)) (c n) (M:=M) (ε:=ε) hn
    dsimp only at h
    have he : x-1+((2/2:ℝ≥0):ℝ) = x := by norm_num
    rw [he] at h
    exact h
  have hSub : D ⊆ Cᶜ ∪ (C ∩ D) := by
    intro p hp
    by_cases hc : p ∈ C
    · exact Or.inr ⟨hc,hp⟩
    · exact Or.inl hc
  refine ((measure_mono hSub).trans (measure_union_le ..)).trans ((add_le_add (hCap n) (hGap.trans hSmallε.le)).trans_eq ?_)
  rw [← ENNReal.ofReal_add hr.le hr.le]
  congr 1
  unfold r
  ring

/-- Exact adjacent evaluation at a fixed spatial point. -/
@[expose] def kpzAdjacentPairAt (m : ℕ) (x : ℝ) (p : ℕ → C(ℝ,ℝ)) : ℝ × ℝ :=
  (p m x,p (m+1) x)

/-- Once reversed order has vanishing probability, any weak limit of the
adjacent evaluation pair is strictly ordered. -/
theorem ae_strict_kpzScaledAdjacentPair_limit
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) (x : ℝ) (c : ℕ → ℝ≥0)
    (hPoint : ∀ (i : Fin (m+1)) (y : ℝ),
      IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p i.val y)))
    (hGibbs : let E := oySpatialTopBlockPrefixExterior m 0 (x-1) 2
      let I := oySpatialTopBlockWindow m (x-1) 2
      ∀ᶠ n in atTop, (μ n).toMeasure.map (fun p ↦ (E p,I p)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 (x-1) (by norm_num : 0 < (2:ℝ≥0)) (c n)))
    (hReverse : Tendsto (fun n ↦ (μ n).toMeasure {p | p m x ≤ p (m+1) x}) atTop (𝓝 0))
    {ν : ProbabilityMeasure (ℝ × ℝ)}
    (hν : Tendsto (fun n ↦ (μ n).map (kpzAdjacentPairAt m x)) atTop (𝓝 ν)) :
    ∀ᵐ p ∂ν.toMeasure, p.2 < p.1 := by
  let S (p : ℕ → C(ℝ,ℝ)) (j : ℕ) := p (m+j)
  have mS : Measurable S := Measurable.of_eval fun j ↦ measurable_pi_apply (m+j)
  let μ' (n : ℕ) := (μ n).map S
  apply ae_strict_kpzTopPair_limit μ' x ν
  · have h (n : ℕ) : (μ' n).map (kpzTopPairAt x) = (μ n).map (kpzAdjacentPairAt m x) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [μ',ProbabilityMeasure.toMeasure_map]
      exact Measure.map_map (continuous_kpzTopPairAt x).measurable mS
    simpa only [h] using hν
  · have h (n : ℕ) : (μ' n).toMeasure {p | p 0 x ≤ p 1 x} = (μ n).toMeasure {p | p m x ≤ p (m+1) x} := by
      have hM : MeasurableSet {p : ℕ → C(ℝ,ℝ) | p 0 x ≤ p 1 x} := measurableSet_le
        ((continuous_eval_const x).comp (continuous_apply 0)).measurable
        ((continuous_eval_const x).comp (continuous_apply 1)).measurable
      rw [show (μ' n).toMeasure = (μ n).toMeasure.map S from ProbabilityMeasure.toMeasure_map (μ n),
        Measure.map_apply mS hM]
      rfl
    simpa only [h] using hReverse
  · intro η hη
    obtain ⟨ε,hε,hGap⟩ := exists_eventually_kpzScaledBlockGap_le μ m x c hPoint hGibbs hη
    refine ⟨ε,hε,?_⟩
    filter_upwards [hGap] with n hn
    have mB : MeasurableSet {p : ℕ → C(ℝ,ℝ) | |p 0 x-p 1 x| ≤ ε} :=
      measurableSet_le (((continuous_eval_const x).comp (continuous_apply 0)).sub
        ((continuous_eval_const x).comp (continuous_apply 1))).abs.measurable measurable_const
    rw [show (μ' n).toMeasure = (μ n).toMeasure.map S from ProbabilityMeasure.toMeasure_map (μ n),
      Measure.map_apply mS mB]
    exact hn

end HalfSpaceKPZ.Polymer
