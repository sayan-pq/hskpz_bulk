module

public import HalfSpaceKPZ.Polymer.BrownianMelonMultipleDeletionEval

/-! # Compact Airy edge stability under a growing deletion count -/

noncomputable section
public section

open Filter MeasureTheory Set Real
open scoped NNReal ENNReal Topology Asymptotics

namespace HalfSpaceKPZ.Polymer

private def multipleDeletionChartParameters (n q : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  let p := (((n+1-q:ℕ):ℝ)+1)^(1/3:ℝ)
  let s := ((n:ℝ)+2)^(1/3:ℝ)
  (s^2/p^2, (q:ℝ)/(2*p^2), p/s, -(q:ℝ)/s)

private theorem multipleDeletionChartParameters_tendsto (q : ℕ → ℕ)
    (hq : Tendsto (fun n : ℕ ↦ (q n:ℝ)/((n:ℝ)+2)^(1/3:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ multipleDeletionChartParameters n (q n)) atTop (𝓝 (1,0,1,0)) := by
  let a (n : ℕ) : ℝ := ((n+1-q n:ℕ):ℝ)+1
  let b (n : ℕ) : ℝ := (n:ℝ)+2
  let p (n : ℕ) := (a n)^(1/3:ℝ)
  let s (n : ℕ) := (b n)^(1/3:ℝ)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hp (n : ℕ) : 0 < p n := Real.rpow_pos_of_pos (ha n) _
  have hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (hb n) _
  have hbT : Tendsto b atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsT : Tendsto s atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hbT
  have hWidth : Tendsto (fun n ↦ a n/b n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_brownianMelon_deletionCount_div_width q hq)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_brownianMelon_deletionCount_le q hq 0] with n hn
    have he : a n = b n-(q n:ℝ) := by
      dsimp [a,b]
      rw [Nat.cast_sub (by omega : q n ≤ n+1),Nat.cast_add,Nat.cast_one]
      ring
    change 1-(q n:ℝ)/b n = a n/b n
    rw [he,sub_div,div_self (hb n).ne']
  have hC : Tendsto (fun n ↦ p n/s n) atTop (𝓝 1) := by
    have h := (continuousAt_rpow_const 1 (1/3:ℝ) (Or.inl one_ne_zero)).tendsto.comp hWidth
    change Tendsto _ atTop (𝓝 ((1:ℝ)^(1/3:ℝ))) at h
    rw [one_rpow] at h
    exact h.congr fun n ↦ Real.div_rpow (ha n).le (hb n).le _
  have hA : Tendsto (fun n ↦ (s n)^2/(p n)^2) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one,one_pow,div_pow] using (hC.inv₀ one_ne_zero).pow 2
  have hB : Tendsto (fun n ↦ (q n:ℝ)/(2*(p n)^2)) atTop (𝓝 0) := by
    have h := ((hq.mul hA).mul hsT.inv_tendsto_atTop).div_const 2
    rw [zero_mul,zero_mul,zero_div] at h
    apply h.congr
    intro n
    change ((q n:ℝ)/s n*((s n)^2/(p n)^2)*(s n)⁻¹)/2 = _
    field_simp [(hp n).ne',(hs n).ne']
  have hD : Tendsto (fun n ↦ -(q n:ℝ)/s n) atTop (𝓝 0) := by
    simpa only [neg_div,neg_zero] using hq.neg
  exact hA.prodMk_nhds (hB.prodMk_nhds (hC.prodMk_nhds hD))

private theorem standardAiryEdgeBrownianMelonMultipleDeletedPaths_rechart
    (n q : ℕ) (hq : q ≤ n+1) (w : ℕ → C(ℝ≥0,ℝ)) :
    standardAiryEdgeBrownianMelonMultipleDeletedPaths n q w =
      deletionChart (multipleDeletionChartParameters n q)
        (standardAiryEdgeBrownianMelonPaths (n+1-q) (fun j ↦ w (q+j))) := by
  let a : ℝ := ((n+1-q:ℕ):ℝ)+1
  let b : ℝ := (n:ℝ)+2
  let p := a^(1/3:ℝ)
  let s := b^(1/3:ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hp : 0 < p := Real.rpow_pos_of_pos ha _
  have hs : 0 < s := Real.rpow_pos_of_pos hb _
  have hPow (u : ℝ) (hu : 0 < u) :
      (u^(1/3:ℝ))^2 = u^(2/3:ℝ) ∧ (u^(1/3:ℝ))^3 = u := by
    constructor
    · rw [← Real.rpow_mul_natCast hu.le]
      congr 1
      norm_num
    · rw [← Real.rpow_mul_natCast hu.le]
      rw [show (1/3)*(↑(3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  have hp2 := (hPow a ha).1
  have hs2 := (hPow b hb).1
  have hp3 := (hPow a ha).2
  have hs3 := (hPow b hb).2
  have hSize : b = a+q := by
    dsimp [a,b]
    rw [Nat.cast_sub hq,Nat.cast_add,Nat.cast_one]
    ring
  let f := lineEnsembleTropicalMelon (brownianMelonDriverLines (fun j ↦ w (q+j))) 0 (n+1-q) 0
  funext i
  ext y
  let v := (q:ℝ)/(2*p^2)+s^2/p^2*y
  have hTime : a+2*p^2*v = b+2*s^2*y := by
    unfold v
    rw [hSize]
    field_simp [hp.ne']
    ring
  change b^(-(1/3):ℝ)*f i (b+2*b^(2/3:ℝ)*y)+(-2*s)*y+(-2*b^(2/3:ℝ)) =
    (p/s)*(a^(-(1/3):ℝ)*f i (a+2*a^(2/3:ℝ)*v)+(-2*p)*v+(-2*a^(2/3:ℝ)))+0*y+(-(q:ℝ)/s)
  rw [Real.rpow_neg hb.le,Real.rpow_neg ha.le,← hp2,← hs2,hTime]
  change s⁻¹*f i (b+2*s^2*y)+(-2*s)*y+(-2*s^2) =
    (p/s)*(p⁻¹*f i (b+2*s^2*y)+(-2*p)*v+(-2*p^2))+0*y+(-(q:ℝ)/s)
  have hCube : s^3 = p^3+q := by
    change p^3 = a at hp3
    change s^3 = b at hs3
    rw [hp3,hs3,hSize]
  have hV : 2*p^2*v = (q:ℝ)+2*s^2*y := by linarith only [hTime,hSize]
  clear_value v
  field_simp [hp.ne',hs.ne']
  nlinarith only [hCube,hV]

/-- The suffix with a subcritical number of deleted drivers has the
same weak Airy limit in the original height and time chart. -/
theorem tendsto_standardAiryEdgeBrownianMelonMultipleDeletedLaw
    (q : ℕ → ℕ) (hq : Tendsto (fun n : ℕ ↦ (q n:ℝ)/((n:ℝ)+2)^(1/3:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (brownianMelonDriverLaw.map
      (standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n))).toProbabilityMeasure)
      atTop (𝓝 parabolicAiryRankedPathLaw.toProbabilityMeasure) := by
  let X := ℕ → C(ℝ,ℝ)
  let m (n : ℕ) := n+1-q n
  let F (n : ℕ) (f : X) := deletionChart (multipleDeletionChartParameters n (q n)) f
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_brownianMelon_deletionCount_le q hq 0,eventually_ge_atTop (2*b)] with n hqn hn
    dsimp [m]
    omega
  have mF (n : ℕ) : Measurable (F n) :=
    (continuous_deletionChart.comp (continuous_const.prodMk continuous_id)).measurable
  have hId (f : X) : deletionChart (1,0,1,0) f = f := by
    funext i
    ext y
    change (1:ℝ)*f i (0+1*y)+0*y+0 = _
    simp
  have hF : ∀ᵐ f ∂parabolicAiryRankedPathLaw, Tendsto (fun p : ℕ × X ↦ F p.1 p.2)
      (atTop ×ˢ 𝓝 f) (𝓝 (id f)) := by
    apply ae_of_all
    intro f
    have h := continuous_deletionChart.continuousAt (x := ((1,0,1,0),f))
    rw [ContinuousAt,hId] at h
    exact h.comp (((multipleDeletionChartParameters_tendsto q hq).comp tendsto_fst).prodMk_nhds tendsto_snd)
  have h := HalfSpaceKPZ.tendsto_probabilityMeasure_map_of_ae_varying_continuous
    (tendsto_standardAiryEdgeBrownianMelonLaw.comp hm) F id mF measurable_id hF
  have hMapId : parabolicAiryRankedPathLaw.toProbabilityMeasure.map id =
      parabolicAiryRankedPathLaw.toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  rw [hMapId] at h
  apply h.congr'
  filter_upwards [eventually_brownianMelon_deletionCount_le q hq 0] with n hn
  symm
  apply ProbabilityMeasure.toMeasure_injective
  let S (w : ℕ → C(ℝ≥0,ℝ)) (j : ℕ) := w (q n+j)
  have mS : Measurable S := Measurable.of_eval fun j ↦ measurable_pi_apply (q n+j)
  have hS : brownianMelonDriverLaw.map S = brownianMelonDriverLaw :=
    map_brownianMelonDriverLaw_shiftRank (q n)
  have hP : standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n) =
      F n ∘ standardAiryEdgeBrownianMelonPaths (m n) ∘ S :=
    funext (standardAiryEdgeBrownianMelonMultipleDeletedPaths_rechart n (q n) (by omega))
  change (brownianMelonDriverLaw.map
      (standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n))).toProbabilityMeasure.toMeasure =
    (brownianMelonDriverLaw.map (standardAiryEdgeBrownianMelonPaths (m n))).map (F n)
  rw [Measure.coe_toProbabilityMeasure,hP,
    ← Measure.map_map (mF n) ((measurable_standardAiryEdgeBrownianMelonPaths (m n)).comp mS),
    ← Measure.map_map (measurable_standardAiryEdgeBrownianMelonPaths (m n)) mS,hS]

/-- Removing (o(n^{1/3})) initial Brownian drivers has asymptotically
vanishing error in probability, uniformly over every fixed set of
highest ranks and every compact spatial window. -/
theorem tendstoInMeasure_standardAiryEdgeBrownianMelon_sub_multiple_deleted_compact
    (q : ℕ → ℕ) (hq : Tendsto (fun n : ℕ ↦ (q n:ℝ)/((n:ℝ)+2)^(1/3:ℝ)) atTop (𝓝 0))
    (m : ℕ) (l r : ℝ) :
    let W := brownianMelonRankWindow m l r
    TendstoInMeasure brownianMelonDriverLaw (fun n w ↦
      W (standardAiryEdgeBrownianMelonPaths (n+1) w)-
        W (standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n) w)) atTop (fun _ ↦ 0) := by
  intro W
  let Ω := ℕ → C(ℝ≥0,ℝ)
  let μ := brownianMelonDriverLaw
  let V := C(Fin (m+1) × Icc l r,ℝ)
  let X (n : ℕ) (w : Ω) := W (standardAiryEdgeBrownianMelonPaths (n+1) w)
  let Y (n : ℕ) (w : Ω) := W (standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n) w)
  have cW : Continuous W := (ContinuousMap.continuous_precomp _).comp (continuous_restrictRanks m)
  have mX (n : ℕ) : Measurable (X n) :=
    cW.measurable.comp (measurable_standardAiryEdgeBrownianMelonPaths (n+1))
  have mY (n : ℕ) : Measurable (Y n) :=
    cW.measurable.comp (measurable_standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n))
  let ν := parabolicAiryRankedPathLaw.toProbabilityMeasure.map W
  let σ (n : ℕ) : ProbabilityMeasure V := (standardAiryEdgeBrownianMelonLaw (n+1)).map W
  let ρ (n : ℕ) : ProbabilityMeasure V :=
    ((μ.map (standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n))).toProbabilityMeasure).map W
  have hσ : Tendsto σ atTop (𝓝 ν) := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_standardAiryEdgeBrownianMelonLaw.comp (tendsto_add_atTop_nat 1)) cW
  have hρ : Tendsto ρ atTop (𝓝 ν) := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_standardAiryEdgeBrownianMelonMultipleDeletedLaw q hq) cW
  have hTight (ψ : ℕ → ProbabilityMeasure V) (hψ : Tendsto ψ atTop (𝓝 ν)) :
      IsTightMeasureSet (range fun n ↦ (ψ n).toMeasure) := by
    have hCpt : IsCompact (closure (range ψ)) := hψ.isCompact_insert_range.of_isClosed_subset
      isClosed_closure (closure_minimal (subset_insert _ _) hψ.isCompact_insert_range.isClosed)
    have hEq : {(p : Measure V) | ∃ q ∈ range ψ, (q : Measure V) = p} =
        range fun n ↦ (ψ n).toMeasure := by
      ext p
      constructor
      · rintro ⟨q,⟨n,rfl⟩,rfl⟩
        exact mem_range_self n
      · rintro ⟨n,rfl⟩
        exact ⟨ψ n,mem_range_self n,rfl⟩
    rw [← hEq]
    exact isTightMeasureSet_of_isCompact_closure hCpt
  have hX (n : ℕ) : μ.map (X n) = (σ n).toMeasure := by
    change μ.map (X n) = (μ.map (standardAiryEdgeBrownianMelonPaths (n+1))).map W
    rw [Measure.map_map cW.measurable (measurable_standardAiryEdgeBrownianMelonPaths (n+1))]
    rfl
  have hY (n : ℕ) : μ.map (Y n) = (ρ n).toMeasure := by
    change μ.map (Y n) =
      (((μ.map (standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n))).toProbabilityMeasure).map W).toMeasure
    rw [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure,
      Measure.map_map cW.measurable (measurable_standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n))]
    rfl
  have hTX := hTight σ hσ
  have hTY := hTight ρ hρ
  rw [← congrArg Set.range (funext hX)] at hTX
  rw [← congrArg Set.range (funext hY)] at hTY
  refine HalfSpaceKPZ.tendstoInMeasure_sub_of_evaluation_and_tightness X Y mX mY hTX hTY ?_
  intro x a ha
  have h := (tendstoInMeasure_iff_norm.mp
    (tendstoInMeasure_standardAiryEdgeBrownianMelon_sub_multiple_deleted_eval q hq x.1.val x.2.val)) a ha
  simpa only [X,Y,W,brownianMelonRankWindow,ContinuousMap.comp_apply,restrictRankedPaths,
    ContinuousMap.coe_mk,sub_zero,Real.norm_eq_abs] using h

/-- The growing-deletion compact limit also holds under
(q(n)log(q(n)+1)=o(n^{1/3})). -/
theorem tendstoInMeasure_standardAiryEdgeBrownianMelon_sub_multiple_deleted_compact_of_log
    (q : ℕ → ℕ) (hq : (fun n : ℕ ↦ (q n:ℝ)*log ((q n:ℝ)+1)) =o[atTop]
      fun n : ℕ ↦ ((n:ℝ)+2)^(1/3:ℝ)) (m : ℕ) (l r : ℝ) :
    let W := brownianMelonRankWindow m l r
    TendstoInMeasure brownianMelonDriverLaw (fun n w ↦
      W (standardAiryEdgeBrownianMelonPaths (n+1) w)-
        W (standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n) w)) atTop (fun _ ↦ 0) :=
  tendstoInMeasure_standardAiryEdgeBrownianMelon_sub_multiple_deleted_compact q
    (tendsto_brownianMelon_deletionCount_of_log q hq) m l r

end HalfSpaceKPZ.Polymer
