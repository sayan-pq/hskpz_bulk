import AggarwalHuang.SmallSupportDysonQuantileCountMean
import AggarwalHuang.SmallSupportDysonLeftEdge

/-!
# A uniform mass and endpoint margin for upper-half small-source quantiles

The height-graph density construction has a quantitative margin above
one half. Retaining it and the support width keeps upper-half quantiles
uniformly away from the lower endpoint.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

set_option maxHeartbeats 1000000

theorem exists_smallSupport_dysonDensity_of_heightGraph_with_margin {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {a b : ℝ} {v : ℝ → ℝ}
    (ha : a ≤ -(99/100:ℝ)) (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hv : Continuous v) (hvb : v b=0)
    (hMid : ∀ u ∈ Ioo a b, 0 < v u ∧ dysonHeightMass x u (v u) = criticalCount m)
    (hB : dysonHeightMass x b 0=criticalCount m) :
    let ξ (u : ℝ) := dysonGraphEdge (criticalCount m)⁻¹ x u (v u)
    let L := ξ (-(3/4:ℝ))
    let E := ξ b
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ u ∈ Icc (-(3/4:ℝ)) b, f (ξ u) = v u/Real.pi) ∧
      (∀ y ∈ Icc L E, 1/(Real.sqrt 30*Real.pi)*Real.sqrt (E-y) ≤ f y ∧
        f y ≤ (Real.sqrt 3/Real.pi)*Real.sqrt (E-y)) ∧
      501/1000 < ∫ y in L..E, f y := by
  classical
  intro ξ L E
  let l : ℝ := -(3/4:ℝ)
  let J := Icc l b
  have hlb : l < b := by unfold l; linarith [hb.1]
  have hX (u : ℝ) (hu : u ∈ J) : |u| ≤ 2 :=
    abs_le.mpr ⟨by have := hu.1; unfold l at this; linarith,by linarith [hu.2,hb.2]⟩
  have hGraph (u : ℝ) (hu : u ∈ J) :
      0 ≤ v u ∧ dysonHeightMass x u (v u) = criticalCount m ∧
        ∀ i, 0 < dysonDistanceSq (u-x i) (v u) := by
    rcases hu.2.eq_or_lt with rfl | h
    · simp only [hvb,le_refl,hB,true_and]
      intro i
      have hp : 0 < u-x i := by linarith [hb.1,(abs_le.mp (hx i)).2]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _)
    · have hu' : u ∈ Ioo a b := ⟨by have := hu.1; unfold l at this; linarith,h⟩
      obtain ⟨hP,hM⟩ := hMid u hu'
      exact ⟨hP.le,hM,fun i => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hP)⟩
  have hDiff {u w : ℝ} (hu : u ∈ J) (hw : w ∈ J) (huw : u ≤ w) :
      (19/10:ℝ)*(w-u) ≤ ξ w-ξ u ∧ ξ w-ξ u ≤ (21/10:ℝ)*(w-u) :=
    smallSupport_dysonGraphEdge_sub_bounds hx (hX u hu) (hX w hw) huw (hGraph u hu).2.2
      (hGraph w hw).2.2 (hGraph u hu).2.1 (hGraph w hw).2.1
  have hMono : StrictMonoOn ξ J := by
    intro u hu w hw huw
    have h := (hDiff hu hw huw.le).1
    exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ) < 19/10) (sub_pos.mpr huw)).trans_le h)
  have hCont : ContinuousOn ξ J := by
    have hTerm (i : Fin (m+1)) : ContinuousOn
        (fun u => (u-x i) / dysonDistanceSq (u-x i) (v u)) J := by
      exact (continuousOn_id.sub continuousOn_const).div
        (((continuousOn_id.sub continuousOn_const).pow 2).add (hv.continuousOn.pow 2))
        (fun u hu => ((hGraph u hu).2.2 i).ne')
    have hSum : ContinuousOn
        (fun u => ∑ i, (u-x i) / dysonDistanceSq (u-x i) (v u)) J :=
      continuousOn_finsetSum _ (fun i _ => hTerm i)
    have hScaled := (continuousOn_const (c := (criticalCount m)⁻¹)).mul hSum
    exact continuousOn_id.add hScaled
  have hlJ : l ∈ J := ⟨le_rfl,hlb.le⟩
  have hbJ : b ∈ J := ⟨hlb.le,le_rfl⟩
  have hLE : L ≤ E := (hMono hlJ hbJ hlb).le
  have hSurj (y : ℝ) (hy : y ∈ Icc L E) : ∃ u ∈ J, ξ u=y :=
    intermediate_value_Icc hlb.le hCont hy
  let g (y : Icc L E) := (hSurj y y.property).choose
  have hg (y : Icc L E) : g y ∈ J ∧ ξ (g y)=y := (hSurj y y.property).choose_spec
  have hLipschitz : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun y z => by
    change dist (g y) (g z) ≤ (1:ℝ)*dist (y:ℝ) (z:ℝ)
    rw [Real.dist_eq,Real.dist_eq,one_mul,← (hg y).2,← (hg z).2]
    rcases le_total (g y) (g z) with hyz | hzy
    · rw [abs_sub_comm (g y),abs_sub_comm (ξ (g y)),abs_of_nonneg (sub_nonneg.mpr hyz),
        abs_of_nonneg (sub_nonneg.mpr (hMono.monotoneOn (hg y).1 (hg z).1 hyz))]
      linarith only [(hDiff (hg y).1 (hg z).1 hyz).1,hyz]
    · rw [abs_of_nonneg (sub_nonneg.mpr hzy),
        abs_of_nonneg (sub_nonneg.mpr (hMono.monotoneOn (hg z).1 (hg y).1 hzy))]
      linarith only [(hDiff (hg z).1 (hg y).1 hzy).1,hzy]
  let f (y : ℝ) := v (g (Set.projIcc L E hLE y))/Real.pi
  have hf : Continuous f := (hv.comp (hLipschitz.continuous.comp continuous_projIcc)).div_const _
  have hMap {u : ℝ} (hu : u ∈ J) : ξ u ∈ Icc L E :=
    ⟨hMono.monotoneOn hlJ hu hu.1,hMono.monotoneOn hu hbJ hu.2⟩
  have hF (u : ℝ) (hu : u ∈ J) : f (ξ u) = v u/Real.pi := by
    have hEq : g ⟨ξ u,hMap hu⟩ = u :=
      hMono.injOn (hg ⟨ξ u,hMap hu⟩).1 hu (hg ⟨ξ u,hMap hu⟩).2
    unfold f
    rw [Set.projIcc_of_mem hLE (hMap hu),hEq]
  refine ⟨f,hf,hF,?_ ,?_⟩
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := hSurj y hy
    have hSq := smallSupport_dysonHeightSq_bounds hx hb hu (hGraph u hu).2.2 (hGraph u hu).2.1 hB
    change (dysonGraphEdge (criticalCount m)⁻¹ x b 0-ξ u)/30 ≤ (v u)^2 ∧
      (v u)^2 ≤ 3*(dysonGraphEdge (criticalCount m)⁻¹ x b 0-ξ u) at hSq
    have hE : E = dysonGraphEdge (criticalCount m)⁻¹ x b 0 := by dsimp [E,ξ]; rw [hvb]
    rw [← hE] at hSq
    have hNon : 0 ≤ v u := (hGraph u hu).1
    have hGap : 0 ≤ E-ξ u := sub_nonneg.mpr (hMap hu).2
    have hLo := Real.sqrt_le_sqrt hSq.1
    have hHi := Real.sqrt_le_sqrt hSq.2
    rw [Real.sqrt_div hGap,Real.sqrt_sq hNon] at hLo
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_sq hNon] at hHi
    rw [hF u hu]
    refine ⟨(div_le_div_of_nonneg_right hLo Real.pi_pos.le).trans_eq' ?_,
      (div_le_div_of_nonneg_right hHi Real.pi_pos.le).trans_eq ?_⟩
    · have hS : Real.sqrt 30 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hS,Real.pi_ne_zero]
    · ring
  · let p : ℝ := -(7/10:ℝ)
    let q : ℝ := 7/10
    have hp : p ∈ J := ⟨by norm_num [p,l],by unfold p; linarith [hb.1]⟩
    have hq : q ∈ J := ⟨by norm_num [q,l],by unfold q; linarith [hb.1]⟩
    have hpq : p < q := by norm_num [p,q]
    have hPQ : ξ p ≤ ξ q := (hMono hp hq hpq).le
    have hWidth : (133/50:ℝ) ≤ ξ q-ξ p := by
      have h := (hDiff hp hq hpq.le).1
      dsimp only [p,q] at h
      linarith only [h]
    have hDensity (y : ℝ) (hy : y ∈ Icc (ξ p) (ξ q)) : (3/5:ℝ)/Real.pi ≤ f y := by
      have hy' : y ∈ Icc L E := ⟨(hMap hp).1.trans hy.1,hy.2.trans (hMap hq).2⟩
      obtain ⟨u,hu,rfl⟩ := hSurj y hy'
      have hPU : p ≤ u := by
        by_contra! h
        exact hy.1.not_gt (hMono hu hp h)
      have hUQ : u ≤ q := by
        by_contra! h
        exact hy.2.not_gt (hMono hq hu h)
      have hUX : |u-x 0| ≤ (71/100:ℝ) := (abs_sub _ _).trans (by
        have hU : |u| ≤ (7/10:ℝ) := abs_le.mpr ⟨hPU,hUQ⟩
        linarith only [hU,hx 0])
      have hSq : (u-x 0)^2 ≤ (71/100:ℝ)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hUX 2
      have hD := (smallSupport_dysonDistanceSq_bounds hx (hX u hu) (hGraph u hu).2.2
        (hGraph u hu).2.1 0).1
      change (9/10:ℝ) ≤ (u-x 0)^2+(v u)^2 at hD
      have hV : (3/5:ℝ) ≤ v u := by
        have hS := Real.sqrt_le_sqrt (show (3/5:ℝ)^2 ≤ (v u)^2 by linarith only [hSq,hD])
        rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3/5),Real.sqrt_sq (hGraph u hu).1] at hS
      rw [hF u hu]
      exact div_le_div_of_nonneg_right hV Real.pi_pos.le
    have hSub : (ξ q-ξ p)*((3/5:ℝ)/Real.pi) ≤ ∫ y in ξ p..ξ q, f y := by
      have h := intervalIntegral.integral_mono_on hPQ
        (continuous_const.intervalIntegrable (μ := volume) (ξ p) (ξ q))
        (hf.intervalIntegrable (μ := volume) (ξ p) (ξ q)) (fun y hy => hDensity y hy)
      rw [intervalIntegral.integral_const,smul_eq_mul] at h
      exact h
    have hNon (y : ℝ) (hy : y ∈ Icc L E) : 0 ≤ f y := by
      obtain ⟨u,hu,rfl⟩ := hSurj y hy
      rw [hF u hu]
      exact div_nonneg (hGraph u hu).1 Real.pi_pos.le
    have hAll := intervalIntegral.integral_mono_interval (μ := volume) (hMap hp).1 hPQ (hMap hq).2
      (by
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := L) (b := E))] with y hy
        exact hNon y ⟨hy.1.le,hy.2⟩)
      (hf.intervalIntegrable (μ := volume) L E)
    have hMass : (501/1000:ℝ) < (ξ q-ξ p)*((3/5:ℝ)/Real.pi) := by
      rw [← mul_div_assoc,lt_div_iff₀ Real.pi_pos]
      linarith only [Real.pi_lt_d2,hWidth]
    exact hMass.trans_le (hSub.trans hAll)


theorem exists_smallSupport_actualDensity_with_margin {m : ℕ} {x : Fin (m+1) → ℝ}
    (hX : ∀ i, |x i| ≤ (1/100:ℝ)) :
    let N := criticalCount m
    let t := N⁻¹
    let hτ := mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m)
    let ρ := semicircleConvolutionDensity (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) hτ
    ∃ L E b : ℝ,b ∈ Icc (99/100:ℝ) (101/100:ℝ) ∧
      dysonHeightMass x b 0=N ∧ dysonGraphEdge t x b 0=E ∧
      L < E ∧ E-L ≤ 6 ∧ (∀ y ≥ E,ρ y=0) ∧
      (∀ y ∈ Icc L E,1/(Real.sqrt 30*Real.pi)*Real.sqrt (E-y) ≤ ρ y ∧
        ρ y ≤ (Real.sqrt 3/Real.pi)*Real.sqrt (E-y)) ∧
      501/1000 < ∫ y in L..E,ρ y := by
  intro N t hτ ρ
  obtain ⟨a,b,v,ha,hb,hInside,_,hBM,hv,_,hZero,hMid⟩ := exists_smallSupport_dysonHeightGraph x hX
  let ξ (u : ℝ) := dysonGraphEdge t x u (v u)
  let L := ξ (-(3/4:ℝ))
  let E := dysonGraphEdge t x b 0
  have hN : 0 < N := criticalCount_pos m
  have ht : 0 < t := inv_pos.mpr hN
  have htN : t*N = 1 := inv_mul_cancel₀ hN.ne'
  have hEdgeMass : dysonHeightMass x b 0 = N := (dysonHeightMass_zero x b).trans hBM
  obtain ⟨f,hf,hfGraph,hfBounds,hfMass⟩ := exists_smallSupport_dysonDensity_of_heightGraph_with_margin hX
    ha.2 hb hv hZero hMid hEdgeMass
  have hEb : ξ b = E := by dsimp only [ξ]; rw [hZero]
  have hBounds : ∀ y ∈ Icc L E,
      1/(Real.sqrt 30*Real.pi)*Real.sqrt (E-y) ≤ f y ∧
        f y ≤ (Real.sqrt 3/Real.pi)*Real.sqrt (E-y) := by
    simpa only [hZero] using hfBounds
  have hMass : 501/1000 < ∫ y in L..E, f y := by simpa only [hZero] using hfMass
  have hMono := strictMonoOn_dysonGraphEdge_along x ht hInside hv (by
    intro u hu
    simpa only [t,N,inv_inv] using hMid u hu)
  have hl : -(3/4:ℝ) ∈ Icc a b := ⟨by linarith only [ha.2],by linarith only [hb.1]⟩
  have hb' : b ∈ Icc a b := ⟨by linarith only [ha.2,hb.1],le_rfl⟩
  have hLE : L < E := by
    rw [← hEb]
    exact hMono hl hb' (by linarith only [hb.1])
  have hρGraph (u : ℝ) (hu : u ∈ Icc (-(3/4:ℝ)) b) : ρ (ξ u) = v u/Real.pi := by
    have hGraph : 0 ≤ v u ∧ (∀ i, 0 < dysonDistanceSq (u-x i) (v u)) ∧
        dysonHeightMass x u (v u) = t⁻¹ := by
      rcases hu.2.eq_or_lt with hEq | hLt
      · rw [hEq,hZero]
        refine ⟨le_rfl,fun i => ?_,?_⟩
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr (hInside i).2)) (sq_nonneg _)
        · simpa only [t,N,inv_inv] using hEdgeMass
      · have hU : a < u := by linarith only [ha.2,hu.1]
        obtain ⟨hPos,hMass⟩ := hMid u ⟨hU,hLt⟩
        exact ⟨hPos.le,fun _ => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hPos),
          by simpa only [t,N,inv_inv] using hMass⟩
    have h := semicircleConvolutionDensity_at_dysonGraphEdge x ht hGraph.1 hGraph.2.1 hGraph.2.2
    change ρ (ξ u) = v u/(t*N*Real.pi) at h
    rwa [htN,one_mul] at h
  have hρf : EqOn ρ f (Icc L E) := by
    intro y hy
    rcases hy.2.eq_or_lt with rfl | hyLt
    · rw [← hEb,hρGraph b ⟨by linarith only [hb.1],le_rfl⟩]
      exact (hfGraph b ⟨by linarith only [hb.1],le_rfl⟩).symm
    · obtain ⟨u,hu,hV,hM,hY⟩ := exists_smallSupport_saddle_of_graph_observation hX ha.2 hb
        hInside hv hZero hMid ⟨hy.1,hyLt⟩
      rw [hY,hρGraph u ⟨hu.1,hu.2.le⟩]
      exact (hfGraph u ⟨hu.1,hu.2.le⟩).symm
  have hAbove : ∀ y ≥ E, ρ y = 0 := by
    intro y hy
    exact semicircleConvolutionDensity_eq_zero_above_dysonEdge x ht
      (fun i => (hInside i).2) (by simpa only [t,N,inv_inv] using hEdgeMass) hy
  have hLMass : dysonHeightMass x (-(3/4:ℝ)) (v (-(3/4:ℝ)))=N :=
    (hMid (-(3/4:ℝ)) ⟨by linarith only [ha.2],by linarith only [hb.1]⟩).2
  have hLOffset := abs_le.mp (smallSupport_dysonGraphEdge_offset_abs_le_closed hX hLMass)
  have hEOffset := abs_le.mp (smallSupport_dysonGraphEdge_offset_abs_le_closed hX hEdgeMass)
  have hWidth : E-L ≤ 6 := by
    change -(1/100:ℝ) ≤ L-2*(-(3/4:ℝ)) ∧ L-2*(-(3/4:ℝ)) ≤ 1/100 at hLOffset
    change -(1/100:ℝ) ≤ E-2*b ∧ E-2*b ≤ 1/100 at hEOffset
    linarith only [hLOffset.1,hEOffset.2,hb.2]
  refine ⟨L,E,b,hb,hEdgeMass,rfl,hLE,hWidth,hAbove,fun y hy => ?_,?_⟩
  · rw [hρf hy]
    exact hBounds y hy
  · rw [intervalIntegral.integral_congr (fun y hy => hρf (by rwa [uIcc_of_le hLE.le] at hy))]
    exact hMass


theorem left_margin_of_upperHalf_edgeDensity {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    {L E γ : ℝ} (hWidth : E-L ≤ 6)
    (hBounds : ∀ y ∈ Icc L E,ρ y ≤ (Real.sqrt 3/Real.pi)*Real.sqrt (E-y))
    (hMass : (501/1000:ℝ) < ∫ y in L..E,ρ y)
    (hγ : γ ∈ Icc L E) (hTail : (∫ y in γ..E,ρ y) ≤ 1/2) :
    (1/10000:ℝ) ≤ γ-L := by
  have hCoefficient : Real.sqrt 3/Real.pi ≤ 1 := by
    apply (div_le_one Real.pi_pos).mpr
    have hSqrt : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    exact hSqrt.trans (by linarith only [Real.pi_gt_three])
  have hUpper (y : ℝ) (hy : y ∈ Icc L E) : ρ y ≤ 3 := by
    have hSqrt : Real.sqrt (E-y) ≤ 3 := Real.sqrt_le_iff.mpr
      ⟨by norm_num,by linarith only [hy.1,hWidth]⟩
    exact (hBounds y hy).trans ((mul_le_mul_of_nonneg_right hCoefficient (Real.sqrt_nonneg _)).trans
      (by simpa only [one_mul] using hSqrt))
  have hIntegral : (∫ y in L..γ,ρ y) ≤ (γ-L)*3 := by
    have h := intervalIntegral.integral_mono_on hγ.1 (hρ.intervalIntegrable L γ)
      (continuous_const.intervalIntegrable (μ:=volume) L γ)
      (fun y hy => hUpper y ⟨hy.1,hy.2.trans hγ.2⟩)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  have hSplit := intervalIntegral.integral_add_adjacent_intervals (hρ.intervalIntegrable (μ:=volume) L γ)
    (hρ.intervalIntegrable (μ:=volume) γ E)
  linarith only [hIntegral,hSplit,hMass,hTail]

end
end AggarwalHuang
