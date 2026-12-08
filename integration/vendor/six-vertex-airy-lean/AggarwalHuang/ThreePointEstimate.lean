import AggarwalHuang.TopChordBounds
import SixVertexJams.BrownianBridgeGaussianTail

/-!
# The three-point estimate for the top line

The last high point in Section 6.1 is selected first on an arbitrary finite
mesh. Each selected-endpoint event is measurable outside a deterministic
resampling interval. Continuity then extends the bound to the full interval.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory TopologicalSpace SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

private def parabolicAt (ε C t : ℝ) : Set Ensemble :=
  {L | |parabolicResidual 0 t L| ≤ ε*t^2+C}

private theorem parabolicAt_measurable_exterior (a b ε C t : ℝ) (ht : t ∉ Ioo a b) :
    MeasurableSet[exteriorSigma 0 0 a b] (parabolicAt ε C t) := by
  letI : MeasurableSpace Ensemble := exteriorSigma 0 0 a b
  have hm := measurable_eval_exterior 0 0 0 a b t (fun h => ht h.2)
  simpa only [parabolicAt, parabolicResidual, zero_mul, sub_zero] using!
    measurableSet_le (hm.add (measurable_const (a := t^2 / Real.sqrt 2))).abs
      (measurable_const (a := ε*t^2 + C))

private theorem parabolicAt_endpoint_lower {ε C t : ℝ} {L : Ensemble}
    (h : L ∈ parabolicAt ε C t) :
    parabolicHeight t - (ε*t^2+C) ≤ L 0 t := by
  change |parabolicResidual 0 t L| ≤ ε*t^2+C at h
  have hh := (abs_le.mp h).1
  rw [parabolicResidual_eq_sub] at hh
  linarith only [hh]

private theorem parabolicAt_endpoint_upper {ε C t : ℝ} {L : Ensemble}
    (h : L ∈ parabolicAt ε C t) :
    L 0 t ≤ parabolicHeight t + ε*t^2 + C := by
  change |parabolicResidual 0 t L| ≤ ε*t^2+C at h
  have hh := (abs_le.mp h).2
  rw [parabolicResidual_eq_sub] at hh
  linarith only [hh]

private def highAt (b t : ℝ) : Set Ensemble :=
  {L | parabolicHeight t + b < L 0 t}

private theorem highAt_measurable_exterior (a b y t : ℝ) (ht : t ∉ Ioo a b) :
    MeasurableSet[exteriorSigma 0 0 a b] (highAt y t) :=
  measurableSet_lt measurable_const (measurable_eval_exterior 0 0 0 a b t (fun h => ht h.2))

private def deviationRadius (S : ℝ) := S^2 / Real.sqrt (6*S)

private theorem deviationRadius_nonneg (S : ℝ) : 0 ≤ deviationRadius S := by
  unfold deviationRadius
  positivity

private theorem bridgeRadius_le {S d : ℝ} (hS : 0 < S) (hd : d ≤ 6*S) :
    Real.sqrt d * deviationRadius S ≤ S^2 := by
  have h6 := Real.sqrt_pos.mpr (by positivity : 0 < 6*S)
  calc
    _ ≤ Real.sqrt (6*S) * deviationRadius S :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd) (deviationRadius_nonneg _)
    _ = S^2 := by rw [deviationRadius, mul_comm, div_mul_cancel₀ _ h6.ne']

private theorem bridgeTail_deviationRadius {C c : ℝ}
    (hTail : ∀ R ≥ 0, brownianUnitBridgeMeasure {p | R < ‖p‖} ≤
      ENNReal.ofReal (C * Real.exp (-c * R^2))) {S : ℝ} (hS : 0 < S) :
    brownianUnitBridgeMeasure {p | deviationRadius S < ‖p‖} ≤
      ENNReal.ofReal (C * Real.exp (-(c/6)*S^3)) := by
  refine (hTail _ (deviationRadius_nonneg _)).trans_eq ?_
  have h6 : 0 < 6*S := by positivity
  congr 2
  rw [deviationRadius, div_pow, Real.sq_sqrt h6.le]
  field_simp [hS.ne']

/-- Upper excursions on a finite set of times are controlled by resampling
from the first checkpoint to the last high time. -/
private theorem upper_crossing_finset_le
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A ε r T : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hε' : ε < 1/4) (hr : 0 < r)
    (hT : |T| ≤ 10*A*r) (J : Finset ℝ) (hJ : ∀ t ∈ J, t ∈ Icc (T-ε*r) (T+ε*r)) :
    let S := ε*r
    let a := T-5*S
    let t₂ := T-2*S
    let d := 1000*A^2*ε*r^2
    μ ((parabolicAt ε (ε*r^2) a ∩ parabolicAt ε (ε*r^2) t₂) ∩
      (⋃ R ∈ J, highAt d R)) ≤ brownianUnitBridgeMeasure {p | deviationRadius S < ‖p‖} := by
  classical
  intro S a t₂ d
  have hS : 0 < S := mul_pos hε hr
  let E (R : ℝ) :=
    parabolicAt ε (ε*r^2) a ∩ (highAt d R ∩
      ⋂ s ∈ J.filter (fun s => R < s), (highAt d s)ᶜ)
  let G (R : ℝ) := E R ∩ parabolicAt ε (ε*r^2) t₂
  let q := brownianUnitBridgeMeasure {p | deviationRadius S < ‖p‖}
  have hExt (R : ℝ) : MeasurableSet[exteriorSigma 0 0 a R] (E R) := by
    refine (parabolicAt_measurable_exterior a R _ _ a (by simp)).inter
      ((highAt_measurable_exterior a R d R (by simp)).inter ?_)
    apply MeasurableSet.biInter (Finset.finite_toSet _).countable
    intro s hs
    have hRs := (Finset.mem_filter.mp hs).2
    exact (highAt_measurable_exterior a R d s (fun h => (not_lt_of_ge hRs.le) h.2)).compl
  have hbound (R : ℝ) (hR : R ∈ J) : μ (G R) ≤ q * μ (E R) := by
    have hwin := hJ R hR
    have haR : a < R := by dsimp only [a]; linarith only [hwin.1, hS]
    have h₂ : t₂ ∈ Icc a R := by
      constructor <;> dsimp only [a,t₂] <;> linarith only [hwin.1,hS]
    let w := ContinuousMap.const ℝ (parabolicHeight t₂ + ε*t₂^2 + ε*r^2 + S^2)
    have hcross := gibbs_top_crossing_physical_le hG haR (hExt R) (D := {t₂})
      isClosed_singleton (singleton_nonempty t₂) (singleton_subset_iff.mpr h₂) w (R := deviationRadius S)
    apply (measure_mono ?_).trans (hcross ?_)
    · rintro L ⟨hE,hP⟩
      refine ⟨hE,t₂, rfl, ?_⟩
      have hP' := parabolicAt_endpoint_upper hP
      exact hP'.trans_lt (lt_add_of_pos_right _ (sq_pos_of_pos hS))
    · intro L hL t ht
      have ht' : t = t₂ := ht
      subst t
      have h₁ := upper_crossing_chord_bound hA hε hε' hr hT L hwin
        (parabolicAt_endpoint_lower hL.1) hL.2.1 haR h₂
      have hlen : R-a ≤ 6*S := by dsimp only [a]; linarith only [hwin.2]
      have h₂' := bridgeRadius_le hS hlen
      change parabolicHeight t₂ + ε*t₂^2 + ε*r^2 + S^2 + _ ≤ _
      exact (by linarith only [h₂'] : _ ≤ parabolicHeight t₂ + ε*t₂^2 + ε*r^2 + 2*S^2).trans h₁.le
  have hsub : (parabolicAt ε (ε*r^2) a ∩ parabolicAt ε (ε*r^2) t₂) ∩
      (⋃ R ∈ J, highAt d R) ⊆ ⋃ R ∈ J, G R := by
    rintro L ⟨hP,hHigh⟩
    let H := J.filter (fun R => L ∈ highAt d R)
    obtain ⟨s, hs⟩ := mem_iUnion.mp hHigh
    obtain ⟨hsJ, hsL⟩ := mem_iUnion.mp hs
    have hne : H.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hsJ,hsL⟩⟩
    let R := H.max' hne
    have hR := Finset.mem_filter.mp (H.max'_mem hne)
    refine mem_iUnion.mpr ⟨R, mem_iUnion.mpr ⟨hR.1, ⟨⟨hP.1, hR.2, ?_⟩,hP.2⟩⟩⟩
    simp only [mem_iInter, mem_compl_iff]
    intro s hs hL
    exact (not_lt_of_ge (H.le_max' s (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, hL⟩)))
      (Finset.mem_filter.mp hs).2
  have hd : PairwiseDisjoint (↑J : Set ℝ) E := by
    intro i hi j hj hij
    change Disjoint (E i) (E j)
    rw [disjoint_left]
    intro L hLi hLj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (mem_iInter.mp (mem_iInter.mp hLi.2.2 j) (Finset.mem_filter.mpr ⟨hj,hlt⟩)) hLj.2.1
    · exact (mem_iInter.mp (mem_iInter.mp hLj.2.2 i) (Finset.mem_filter.mpr ⟨hi,hgt⟩)) hLi.2.1
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [← Finset.mul_sum, ← measure_biUnion_finset hd
    (fun R _ => exteriorSigma_le 0 0 a R _ (hExt R))]
  exact mul_le_of_le_one_right' (prob_le_one : μ (⋃ R ∈ J, E R) ≤ 1)

private theorem upper_crossing_le
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A ε r T : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hε' : ε < 1/4) (hr : 0 < r)
    (hT : |T| ≤ 10*A*r) :
    let S := ε*r
    let a := T-5*S
    let t₂ := T-2*S
    let d := 1000*A^2*ε*r^2
    μ ((parabolicAt ε (ε*r^2) a ∩ parabolicAt ε (ε*r^2) t₂) ∩
      {L | ∃ R ∈ Icc (T-S) (T+S), L ∈ highAt d R}) ≤
      brownianUnitBridgeMeasure {p | deviationRadius S < ‖p‖} := by
  classical
  intro S a t₂ d
  let D := Icc (T-S) (T+S)
  let P := parabolicAt ε (ε*r^2) a ∩ parabolicAt ε (ε*r^2) t₂
  obtain ⟨s, hsD, hs, hDs⟩ := (IsSeparable.of_separableSpace D).exists_countable_dense_subset
  let f (j : Finset s) := P ∩ ⋃ R ∈ j, highAt d (R : ℝ)
  have hfmono : Monotone f := by
    intro i j hij L ⟨hP,hL⟩
    obtain ⟨R,hR⟩ := mem_iUnion.mp hL
    obtain ⟨hRi,hLR⟩ := mem_iUnion.mp hR
    exact ⟨hP,mem_iUnion.mpr ⟨R, mem_iUnion.mpr ⟨hij hRi,hLR⟩⟩⟩
  have hsub : P ∩ {L | ∃ R ∈ D, L ∈ highAt d R} ⊆ ⋃ j, f j := by
    rintro L ⟨hP,R,hR,hLR⟩
    let U := {t : ℝ | L ∈ highAt d t}
    have hU : IsOpen U :=
      isOpen_lt (((continuous_id.pow 2).neg.div_const _).add continuous_const) (L 0).continuous
    obtain ⟨t, ht⟩ := mem_closure_iff.mp (hDs hR) U hU hLR
    let j : Finset s := {⟨t, ht.2⟩}
    exact mem_iUnion.mpr ⟨j, hP, mem_iUnion.mpr ⟨⟨t,ht.2⟩,
      mem_iUnion.mpr ⟨Finset.mem_singleton_self _, ht.1⟩⟩⟩
  haveI : Countable s := hs.to_subtype
  refine (measure_mono hsub).trans ?_
  rw [hfmono.measure_iUnion]
  apply iSup_le
  intro j
  let J : Finset ℝ := j.image Subtype.val
  apply (measure_mono (t := P ∩ (⋃ R ∈ J, highAt d R)) ?_).trans
    (upper_crossing_finset_le hG hA hε hε' hr hT J ?_)
  · intro L hL
    obtain ⟨R,hR⟩ := mem_iUnion.mp hL.2
    obtain ⟨hj,hHigh⟩ := mem_iUnion.mp hR
    exact ⟨hL.1, mem_iUnion.mpr ⟨R, mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ hj, hHigh⟩⟩⟩
  · intro t ht
    obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp ht
    exact hsD R.property

private theorem lower_crossing_le
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A ε r T : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hε' : ε < 1/4) (hr : 0 < r)
    (hT : |T| ≤ 10*A*r) :
    let S := ε*r
    let a := T-2*S
    let b := T+3*S
    let d := 1000*A^2*ε*r^2
    μ ((parabolicAt ε (ε*r^2) a ∩ parabolicAt ε (ε*r^2) b) ∩
      {L | ∃ t ∈ Icc (T-S) (T+S), L 0 t < parabolicHeight t-d}) ≤
      brownianUnitBridgeMeasure {p | deviationRadius S < ‖p‖} := by
  intro S a b d
  have hS : 0 < S := mul_pos hε hr
  have hab : a < b := by dsimp only [a,b]; linarith only [hS]
  let D := Icc (T-S) (T+S)
  let E := parabolicAt ε (ε*r^2) a ∩ parabolicAt ε (ε*r^2) b
  let w := shiftedParabolicPath (-d)
  have hE : MeasurableSet[exteriorSigma 0 0 a b] E :=
    (parabolicAt_measurable_exterior a b _ _ a (by simp)).inter
    (parabolicAt_measurable_exterior a b _ _ b (by simp))
  have hD' : D.Nonempty := ⟨T, by exact ⟨by linarith only [hS], by linarith only [hS]⟩⟩
  have hsub : D ⊆ Icc a b := fun t ht => ⟨by dsimp only [a]; linarith only [ht.1,hS],
    by dsimp only [b]; linarith only [ht.2,hS]⟩
  have hcross := gibbs_top_crossing_physical_le hG hab hE isClosed_Icc hD' hsub w
    (R := deviationRadius S)
  have he : {L : Ensemble | ∃ t ∈ D, L 0 t < parabolicHeight t-d} =
      {L | ∃ t ∈ D, L 0 t < w t} := by
    ext L
    change (∃ t ∈ D, L 0 t < parabolicHeight t - d) ↔
      (∃ t ∈ D, L 0 t < parabolicHeight t + -d)
    simp only [sub_eq_add_neg]
  change μ (E ∩ _) ≤ _
  rw [he]
  refine (hcross ?_).trans (mul_le_of_le_one_right' prob_le_one)
  intro L hL t ht
  have hd : b-a ≤ 6*S := by dsimp only [a,b]; linarith only [hS]
  have h := lower_crossing_chord_bound hA hε hε' hr hT L ht hab (hsub ht)
    (parabolicAt_endpoint_lower hL.1) (parabolicAt_endpoint_lower hL.2)
  exact (add_le_add_right (bridgeRadius_le hS hd) (w t)).trans
    (by simpa only [w, shiftedParabolicPath, ContinuousMap.coe_mk, sub_eq_add_neg] using! h)

theorem onScaleTime_cube (k : ℕ) : onScaleTime k ^ 3 = k := by
  rw [onScaleTime, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- Lemma 6.1 with universal Gaussian tail constants from the Brownian
construction. This is sufficient for Proposition 3.3 with its stated width. -/
theorem exists_threePointTopEstimate_of_gibbs
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ) :
    ∃ C > 0, ∃ c > 0, HasThreePointTopEstimate μ C c := by
  obtain ⟨C, hC, c, hc, hTail⟩ := exists_brownianUnitBridgeMeasure_gaussianTail
  refine ⟨2*C, by positivity, c/6, by positivity, ?_⟩
  intro k hk ε A hε hε' hA T hT
  let r := onScaleTime k
  let S := ε*r
  let t₁ := T-5*S
  let t₂ := T-2*S
  let t₃ := T+3*S
  let D := Icc (T-S) (T+S)
  let d := 1000*A^2*ε*r^2
  let E := parabolicEvent ε (ε*r^2) (topCheckpoints T S)
  let U := {L | ∃ t ∈ D, L ∈ highAt d t}
  let V := {L : Ensemble | ∃ t ∈ D, L 0 t < parabolicHeight t - d}
  have hr : 0 < r := onScaleTime_pos hk
  have hS : 0 < S := mul_pos hε hr
  have ht : |T| ≤ 10*A*r := abs_le.mpr ⟨by convert hT.1 using 1; ring, hT.2⟩
  have hUpper := upper_crossing_le hG hA hε hε' hr ht
  have hLower := lower_crossing_le hG hA hε hε' hr ht
  have hsub : E ∩ (topEvent d D)ᶜ ⊆
      ((parabolicAt ε (ε*r^2) t₁ ∩ parabolicAt ε (ε*r^2) t₂) ∩ U) ∪
      ((parabolicAt ε (ε*r^2) t₂ ∩ parabolicAt ε (ε*r^2) t₃) ∩ V) := by
    rintro L ⟨hE,hBad⟩
    have hB : ¬ ∀ t ∈ D, |parabolicResidual 0 t L| ≤ d := fun h => hBad (mem_topEvent.mpr h)
    push_neg at hB
    obtain ⟨t, hDt, hB⟩ := hB
    have hv := lt_abs.mp hB
    rw [parabolicResidual_eq_sub] at hv
    rcases hv with hpos | hneg
    · exact Or.inl ⟨⟨hE t₁ (by simp [t₁, topCheckpoints]),hE t₂ (by simp [t₂, topCheckpoints])⟩,
        t,hDt, by change parabolicHeight t + d < L 0 t; simpa only [add_comm d (parabolicHeight t)] using (lt_sub_iff_add_lt.mp hpos)⟩
    · exact Or.inr ⟨⟨hE t₂ (by simp [t₂, topCheckpoints]),hE t₃ (by simp [t₃, topCheckpoints])⟩,
        t,hDt, by linarith only [hneg]⟩
  change μ (E ∩ (topEvent d D)ᶜ) ≤ _
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hUpper hLower).trans ?_)
  have h := bridgeTail_deviationRadius hTail hS
  refine (add_le_add h h).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change C * Real.exp (-(c/6)*(ε*r)^3) + C * Real.exp (-(c/6)*(ε*r)^3) = _
  rw [mul_pow, show r^3 = k from onScaleTime_cube k]
  ring_nf

/-- Corollary 3.4 for the actual Brownian Gibbs law. -/
theorem eventually_topEvent_compl_le_of_gibbs
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ) (hμ : HasParabolicDecay μ)
    {B ϑ ρ : ℝ} (hϑ : 0 < ϑ) (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in atTop,
      μ (topEvent (ϑ * onScaleTime k^2) (Icc (-B*onScaleTime k) (B*onScaleTime k)))ᶜ ≤
        ENNReal.ofReal ρ := by
  obtain ⟨C, _, c, hc, h⟩ := exists_threePointTopEstimate_of_gibbs hG
  exact eventually_topEvent_compl_le h hc hμ hϑ hρ

end

end AggarwalHuang
