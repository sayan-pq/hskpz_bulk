module

public import HalfSpaceKPZ.Polymer.BrownianMelonRectanglePath
public import HalfSpaceKPZ.Polymer.BrownianRectangleReversal

/-! # A two-variable Brownian rectangle field coupled to the ranked melon -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private def rectN (n : ℕ) : ℝ := (n:ℝ)+1
private def rectTimeScale (n : ℕ) : ℝ := 2*(rectN n)^(2/3:ℝ)
private def rectSpaceScale (n : ℕ) : ℝ := (rectN n)^(-(1/3):ℝ)
private def rectSlope (n : ℕ) : ℝ := -2*(rectN n)^(1/3:ℝ)
private def rectCenter (n : ℕ) : ℝ := -2*(rectN n)^(2/3:ℝ)
private def rectBuffer (n : ℕ) : ℝ≥0 := (rectTimeScale n * (n:ℝ)).toNNReal

private theorem rectN_pos (n : ℕ) : 0 < rectN n := by unfold rectN; positivity
private theorem rectTimeScale_pos (n : ℕ) : 0 < rectTimeScale n := by
  unfold rectTimeScale
  positivity [rectN_pos n]
private theorem rectSpaceScale_nonneg (n : ℕ) : 0 ≤ rectSpaceScale n :=
  rpow_nonneg (rectN_pos n).le _
private theorem coe_rectBuffer (n : ℕ) : (rectBuffer n:ℝ) = rectTimeScale n * n :=
  Real.coe_toNNReal _ (mul_nonneg (rectTimeScale_pos n).le (Nat.cast_nonneg _))

private def rectRawStart (n : ℕ) (x : ℝ) : ℝ := max 0 ((rectBuffer n:ℝ)+rectTimeScale n*x)
private def rectRawEnd (n : ℕ) (y : ℝ) : ℝ := (rectBuffer n:ℝ)+rectN n+rectTimeScale n*y

private def rectDuration (n : ℕ) (x y : ℝ) : ℝ := max 0 (rectRawEnd n y-rectRawStart n x)

private theorem rectDuration_nonneg (n : ℕ) (x y : ℝ) : 0 ≤ rectDuration n x y := le_max_left _ _

private theorem continuous_rectRawStart (n : ℕ) : Continuous (rectRawStart n) := by
  unfold rectRawStart
  fun_prop

private theorem continuous_rectRawEnd (n : ℕ) : Continuous (rectRawEnd n) := by
  unfold rectRawEnd
  fun_prop

private theorem continuous_rectDuration (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ rectDuration n p.1 p.2) :=
  continuous_const.max (((continuous_rectRawEnd n).comp continuous_snd).sub
    ((continuous_rectRawStart n).comp continuous_fst))

private def rectDurationChart (n : ℕ) (d : ℝ) : ℝ := (d-rectN n)/rectTimeScale n

private theorem continuous_rectDurationChart (n : ℕ) : Continuous (rectDurationChart n) :=
  (continuous_id.sub continuous_const).div_const _

/-- The raw buffer allows negative source coordinates on every fixed
window for large dimensions. Clipping gives a continuous field at all
dimensions and all endpoint pairs. -/
def standardBrownianRectangleSheet (n : ℕ) (p : ℕ → C(ℝ≥0,ℝ)) : C(ℝ×ℝ,ℝ) :=
  ⟨fun w ↦ rectSpaceScale n *
    lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n
      (rectRawStart n w.1) (rectRawStart n w.1+rectDuration n w.1 w.2) +
    rectSlope n*rectDurationChart n (rectDuration n w.1 w.2)+rectCenter n, by
      have hS : Continuous (fun w : ℝ × ℝ ↦ rectRawStart n w.1) :=
        (continuous_rectRawStart n).comp continuous_fst
      have hD := continuous_rectDuration n
      exact (((continuous_lineEnsembleLastPassage 0 n).comp
        (continuous_const.prodMk (hS.prodMk (hS.add hD)))).const_mul _).add
          (((continuous_rectDurationChart n).comp hD).const_mul _) |>.add_const _⟩

theorem measurable_standardBrownianRectangleSheet (n : ℕ) :
    Measurable (standardBrownianRectangleSheet n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro w
  have m : Measurable (fun p : ℕ → C(ℝ≥0,ℝ) ↦ (brownianMelonDriverLines p,
      (rectRawStart n w.1,rectRawStart n w.1+rectDuration n w.1 w.2))) :=
    measurable_brownianMelonDriverLines.prodMk measurable_const
  exact (((continuous_lineEnsembleLastPassage 0 n).measurable.comp m).const_mul _).add_const _ |>.add_const _

private def standardBrownianRectangleDriverShift (n : ℕ) (p : ℕ → C(ℝ≥0,ℝ)) :=
  fun i ↦ shiftedBrownianPath (rectBuffer n) (p i)

/-- The actual edge-ranked Brownian melon from the same drivers, beginning
at the buffer time. -/
def standardBrownianRectangleRanked (n : ℕ) (p : ℕ → C(ℝ≥0,ℝ)) : ℕ → C(ℝ,ℝ) :=
  brownianMelonRescaledPaths n (rectN n) (rectTimeScale n) (rectSpaceScale n)
    (rectSlope n) (rectCenter n) (standardBrownianRectangleDriverShift n p)

theorem measurable_standardBrownianRectangleRanked (n : ℕ) :
    Measurable (standardBrownianRectangleRanked n) :=
  (measurable_brownianMelonRescaledPaths ..).comp
    (Measurable.of_eval fun i ↦ (measurable_shiftedBrownianPath _).comp (measurable_pi_apply i))

theorem map_standardBrownianRectangleRanked (n : ℕ) :
    brownianMelonDriverLaw.map (standardBrownianRectangleRanked n) =
      (standardAiryEdgeBrownianMelonLaw n).toMeasure := by
  let P := brownianMelonRescaledPaths n (rectN n) (rectTimeScale n) (rectSpaceScale n)
    (rectSlope n) (rectCenter n)
  let Q := standardBrownianRectangleDriverShift n
  have mP : Measurable P := measurable_brownianMelonRescaledPaths ..
  have mQ : Measurable Q := Measurable.of_eval fun _ ↦
    (measurable_shiftedBrownianPath _).comp (measurable_pi_apply _)
  change Measure.map (P ∘ Q) brownianMelonDriverLaw = Measure.map P brownianMelonDriverLaw
  have hQ : brownianMelonDriverLaw.map Q = brownianMelonDriverLaw :=
    map_brownianMelonDriverLaw_shift (rectBuffer n)
  rw [← Measure.map_map mP mQ,hQ]

private theorem rectLastPassage_shift_arbitrary (n : ℕ) (p : ℕ → C(ℝ≥0,ℝ)) (q : ℝ≥0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n ((q:ℝ)+s) ((q:ℝ)+t) =
      lineEnsembleLastPassage (brownianMelonDriverLines (fun i ↦ shiftedBrownianPath q (p i))) 0 n s t := by
  let f := brownianMelonDriverLines p
  let g := lineEnsembleAffineRescale f q 1 1 0 (fun i ↦ -p i q)
  have h := lineEnsembleLastPassage_affineRescale f q (τ := 1) (scale := 1)
    (by norm_num) (by norm_num) 0 (fun i ↦ -p i q) 0 n hst
  have he : lineEnsembleLastPassage g 0 n s t = lineEnsembleLastPassage f 0 n ((q:ℝ)+s) ((q:ℝ)+t) := by
    simpa only [g,one_mul,mul_zero,zero_mul,add_zero] using h
  rw [← he]
  apply lineEnsembleLastPassage_congr_on_interval _ _ _ _ hst
  intro i x hx
  change 1*p i ((q:ℝ)+1*x).toNNReal+0*x+(-p i q) = (shiftedBrownianPath q (p i)) x.toNNReal
  simp only [one_mul,zero_mul,add_zero,shiftedBrownianPath,ContinuousMap.coe_mk,sub_eq_add_neg]
  rw [Real.toNNReal_add q.coe_nonneg (hs.trans hx.1),Real.toNNReal_coe]

/-- Positive sources in the raw rectangle field and the same-noise
normalized melon endpoint paths agree wherever their endpoint is legal. -/
theorem standardBrownianRectangleSheet_apply_of_posSource (n : ℕ) (p : ℕ → C(ℝ≥0,ℝ))
    {x y : ℝ} (hx : 0 ≤ x) (hy : standardAiryEdgeBrownianSource x n ≤ y) :
    standardBrownianRectangleSheet n p (x,y) =
      standardBrownianRectangleEndpointPath x n (standardBrownianRectangleRanked n p) y := by
  let N := rectN n
  let τ := rectTimeScale n
  let v := rectSpaceScale n
  let b := rectSlope n
  let c := rectCenter n
  let s := standardAiryEdgeBrownianSource x n
  let q := rectBuffer n
  let Q := standardBrownianRectangleDriverShift n p
  have hτ := rectTimeScale_pos n
  have hs : s = x-N/τ := rfl
  have hX : τ*x ≤ N+τ*y := by
    have h := (le_div_iff₀ hτ).mp (show x-y ≤ N/τ by
      have hy' : x-N/τ ≤ y := hy
      linarith only [hy'])
    linarith only [h]
  have hL := brownianMelonRescaledPaths_fullDepth Q n N τ v b c (τ*x) y hτ
    (rectSpaceScale_nonneg n) (mul_nonneg hτ.le hx) hX
  dsimp only at hL
  have hs' : (τ*x-N)/τ = s := by
    rw [hs,sub_div,mul_div_cancel_left₀ _ hτ.ne']
  rw [hs'] at hL
  have hStart : rectRawStart n x = (q:ℝ)+τ*x :=
    max_eq_right (by positivity [mul_nonneg hτ.le hx] : 0 ≤ (q:ℝ)+τ*x)
  have hD : rectDuration n x y = N+τ*y-τ*x := by
    change max 0 ((q:ℝ)+N+τ*y-rectRawStart n x) = _
    rw [hStart,show (q:ℝ)+N+τ*y-((q:ℝ)+τ*x) = N+τ*y-τ*x by ring,
      max_eq_right (sub_nonneg.mpr hX)]
  have hChart : rectDurationChart n (rectDuration n x y) = y-x := by
    unfold rectDurationChart
    rw [hD,show N+τ*y-τ*x-N = τ*(y-x) by ring,mul_div_cancel_left₀ _ hτ.ne']
  rw [standardBrownianRectangleEndpointPath_apply_of_source_le x n _ hy]
  change v*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n
      (rectRawStart n x) (rectRawStart n x+rectDuration n x y)+b*rectDurationChart n (rectDuration n x y)+c =
    lineEnsembleLastPassage (brownianMelonRescaledPaths n N τ v b c Q) 0 n s y-(b*(x-s)-c)
  rw [hChart,hL,hStart,hD,
    show (q:ℝ)+τ*x+(N+τ*y-τ*x) = (q:ℝ)+(N+τ*y) by ring,
    rectLastPassage_shift_arbitrary n p q (mul_nonneg hτ.le hx) hX]
  change v*lineEnsembleLastPassage (brownianMelonDriverLines Q) 0 n (τ*x) (N+τ*y)+b*(y-x)+c =
    v*lineEnsembleLastPassage (brownianMelonDriverLines Q) 0 n (τ*x) (N+τ*y)+b*(y-s)-(b*(x-s)-c)
  ring



/-- The rectangle at source zero is the top of the same ranked melon
whenever its target is beyond the initial clock. -/
theorem standardBrownianRectangleSheet_zeroSource (n : ℕ) (p : ℕ → C(ℝ≥0,ℝ))
    {y : ℝ} (hy : standardAiryEdgeBrownianSource 0 n ≤ y) :
    standardBrownianRectangleSheet n p (0,y) = standardBrownianRectangleRanked n p 0 y := by
  let N := rectN n
  let τ := rectTimeScale n
  let q := rectBuffer n
  let Q := standardBrownianRectangleDriverShift n p
  have hτ := rectTimeScale_pos n
  have hTime : 0 ≤ N+τ*y := by
    change 0-N/τ ≤ y at hy
    have h : -(N/τ) ≤ y := by simpa only [zero_sub] using hy
    have h' := mul_le_mul_of_nonneg_left h hτ.le
    rw [mul_neg, mul_div_cancel₀ _ hτ.ne'] at h'
    linarith only [h']
  have hStart : rectRawStart n 0 = q := by
    unfold rectRawStart
    rw [mul_zero,add_zero,max_eq_right q.coe_nonneg]
  have hDur : rectDuration n 0 y = N+τ*y := by
    change max 0 ((q:ℝ)+N+τ*y-rectRawStart n 0) = _
    rw [hStart,show (q:ℝ)+N+τ*y-q = N+τ*y by ring,max_eq_right hTime]
  have hChart : rectDurationChart n (rectDuration n 0 y) = y := by
    unfold rectDurationChart
    rw [hDur,show N+τ*y-N = τ*y by ring,mul_div_cancel_left₀ _ hτ.ne']
  have hShift := rectLastPassage_shift_arbitrary n p q (s := 0) (t := N+τ*y) le_rfl hTime
  have hZero : Q n 0 = 0 := by
    unfold Q standardBrownianRectangleDriverShift shiftedBrownianPath
    simp
  change rectSpaceScale n * lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n
      (rectRawStart n 0) (rectRawStart n 0+rectDuration n 0 y) +
      rectSlope n * rectDurationChart n (rectDuration n 0 y) + rectCenter n =
    brownianMelonRescaledPaths n N τ (rectSpaceScale n) (rectSlope n) (rectCenter n) Q 0 y
  rw [hChart,hStart,hDur]
  rw [show lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n q ((q:ℝ)+(N+τ*y)) =
    lineEnsembleLastPassage (brownianMelonDriverLines Q) 0 n 0 (N+τ*y) by
      have hQ : Q = fun i ↦ shiftedBrownianPath q (p i) := rfl
      rw [hQ]
      simpa only [add_zero] using hShift]
  unfold brownianMelonRescaledPaths lineEnsembleAffineRescale
  simp only [ContinuousMap.coe_mk,lineEnsembleTropicalMelon_top _ 0 n hTime,Nat.zero_add,
    brownianMelonDriverLines,Real.toNNReal_zero,hZero,add_zero]

private def rectDriverDurationPath (n : ℕ) (q : ℝ≥0) (d : C(ℝ,ℝ))
    (p : ℕ → C(ℝ≥0,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun y ↦ rectSpaceScale n *
    lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n q ((q:ℝ)+d y) +
    rectSlope n*rectDurationChart n (d y)+rectCenter n, by
      have h : Continuous (fun y : ℝ ↦ (q:ℝ)+d y) := continuous_const.add d.continuous
      exact (((continuous_lineEnsembleLastPassage 0 n).comp
        (continuous_const.prodMk (continuous_const.prodMk h))).const_mul _).add
          (((continuous_rectDurationChart n).comp d.continuous).const_mul _) |>.add_const _⟩

private theorem measurable_rectDriverDurationPath (n : ℕ) (q : ℝ≥0) (d : C(ℝ,ℝ)) :
    Measurable (rectDriverDurationPath n q d) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  have m : Measurable (fun p : ℕ → C(ℝ≥0,ℝ) ↦ (brownianMelonDriverLines p,((q:ℝ),(q:ℝ)+d y))) :=
    measurable_brownianMelonDriverLines.prodMk measurable_const
  exact (((continuous_lineEnsembleLastPassage 0 n).measurable.comp m).const_mul _).add_const _ |>.add_const _

private def rectTopDurationPath (n : ℕ) (d : C(ℝ,ℝ)) (f : ℕ → C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  (f 0).comp ⟨fun y ↦ rectDurationChart n (d y), (continuous_rectDurationChart n).comp d.continuous⟩

private theorem continuous_rectTopDurationPath (n : ℕ) (d : C(ℝ,ℝ)) :
    Continuous (rectTopDurationPath n d) :=
  (ContinuousMap.continuous_precomp _).comp (continuous_apply 0)

private theorem map_rectDriverDurationPath_eq_top (n : ℕ) (q : ℝ≥0) (d : C(ℝ,ℝ))
    (hd : ∀ y, 0 ≤ d y) :
    brownianMelonDriverLaw.map (rectDriverDurationPath n q d) =
      (standardAiryEdgeBrownianMelonLaw n).toMeasure.map (rectTopDurationPath n d) := by
  let S (p : ℕ → C(ℝ≥0,ℝ)) i := shiftedBrownianPath q (p i)
  have mS : Measurable S := Measurable.of_eval fun _ ↦
    (measurable_shiftedBrownianPath _).comp (measurable_pi_apply _)
  have hS : brownianMelonDriverLaw.map S = brownianMelonDriverLaw :=
    map_brownianMelonDriverLaw_shift q
  have hShift : rectDriverDurationPath n q d = rectDriverDurationPath n 0 d ∘ S := by
    funext p
    ext y
    change _ * lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n q ((q:ℝ)+d y) + _ + _ =
      _ * lineEnsembleLastPassage (brownianMelonDriverLines (S p)) 0 n 0 (0+d y) + _ + _
    have h := rectLastPassage_shift_arbitrary n p q (s := 0) (t := d y) le_rfl (hd y)
    simp only [add_zero] at h
    rw [zero_add,h]
  rw [hShift, ← Measure.map_map (measurable_rectDriverDurationPath ..) mS, hS]
  let P := brownianMelonRescaledPaths n (rectN n) (rectTimeScale n) (rectSpaceScale n) (rectSlope n) (rectCenter n)
  have mP : Measurable P := measurable_brownianMelonRescaledPaths ..
  change _ = (brownianMelonDriverLaw.map P).map (rectTopDurationPath n d)
  rw [Measure.map_map (continuous_rectTopDurationPath n d).measurable mP]
  have hMap : brownianMelonDriverLaw.map (fun p ↦ p n) = brownianPathLaw :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ brownianPathLaw) n
  have hEvent : ∀ᵐ p ∂brownianPathLaw, p 0 = 0 :=
    isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
  rw [← hMap] at hEvent
  apply Measure.map_congr
  filter_upwards [ae_of_ae_map (measurable_pi_apply n).aemeasurable hEvent] with p hp
  ext y
  have htime : rectN n+rectTimeScale n*rectDurationChart n (d y) = d y := by
    rw [rectDurationChart,mul_div_cancel₀ _ (rectTimeScale_pos n).ne',add_sub_cancel]
  change _ = P p 0 (rectDurationChart n (d y))
  unfold P brownianMelonRescaledPaths lineEnsembleAffineRescale
  simp only [ContinuousMap.coe_mk,htime, lineEnsembleTropicalMelon_top _ 0 n (hd y),Nat.zero_add,
    brownianMelonDriverLines,Real.toNNReal_zero,hp,add_zero]
  simp only [rectDriverDurationPath, ContinuousMap.coe_mk, NNReal.coe_zero, zero_add]

/-- Continuous restriction to the row through a fixed source. -/
@[expose] def brownianRectangleRow (x : ℝ) (f : C(ℝ×ℝ,ℝ)) : C(ℝ,ℝ) :=
  f.comp ⟨fun y ↦ (x,y),continuous_const.prodMk continuous_id⟩

theorem continuous_brownianRectangleRow (x : ℝ) : Continuous (brownianRectangleRow x) :=
  ContinuousMap.continuous_precomp _

/-- Continuous restriction to the column through a fixed endpoint. -/
@[expose] def brownianRectangleColumn (y : ℝ) (f : C(ℝ×ℝ,ℝ)) : C(ℝ,ℝ) :=
  f.comp ⟨fun x ↦ (x,y),continuous_id.prodMk continuous_const⟩

theorem continuous_brownianRectangleColumn (y : ℝ) : Continuous (brownianRectangleColumn y) :=
  ContinuousMap.continuous_precomp _

private def rectRowDurationPath (n : ℕ) (x : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y ↦ rectDuration n x y, (continuous_rectDuration n).comp (continuous_const.prodMk continuous_id)⟩

private def rectColumnDurationPath (n : ℕ) (y : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x ↦ rectDuration n x y, (continuous_rectDuration n).comp (continuous_id.prodMk continuous_const)⟩

private theorem map_standardBrownianRectangleRow_eq_top (n : ℕ) (x : ℝ) :
    brownianMelonDriverLaw.map (brownianRectangleRow x ∘ standardBrownianRectangleSheet n) =
      (standardAiryEdgeBrownianMelonLaw n).toMeasure.map (rectTopDurationPath n (rectRowDurationPath n x)) := by
  have hq : ((rectRawStart n x).toNNReal:ℝ) = rectRawStart n x :=
    Real.coe_toNNReal _ (le_max_left _ _)
  have he : brownianRectangleRow x ∘ standardBrownianRectangleSheet n =
      rectDriverDurationPath n (rectRawStart n x).toNNReal (rectRowDurationPath n x) := by
    funext p
    ext y
    change rectSpaceScale n * lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n
      (rectRawStart n x) (rectRawStart n x+rectDuration n x y) + _ + _ =
      rectSpaceScale n * lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n
      (rectRawStart n x).toNNReal ((rectRawStart n x).toNNReal+rectDuration n x y) + _ + _
    rw [hq]
    rfl
  rw [he,map_rectDriverDurationPath_eq_top _ _ _ (rectDuration_nonneg n x)]

private theorem lineEnsembleLastPassage_same (f : ℕ → C(ℝ,ℝ)) (n : ℕ) (s : ℝ) :
    lineEnsembleLastPassage f 0 n s s = 0 := by
  obtain ⟨p,hp,he,_⟩ := exists_lineEnsembleLastPassage_maximizer f 0 n (s := s) (t := s) le_rfl
  have h (i : Fin (n+2)) : p i = s :=
    le_antisymm (hp.2.2 ▸ hp.1 (Fin.le_last _)) (hp.2.1 ▸ hp.1 (Fin.zero_le _))
  rw [he, lineEnsemblePathWeight]
  simp only [h,sub_self,Finset.sum_const_zero]

private theorem map_standardBrownianRectangleColumn_eq_top (n : ℕ) (y : ℝ) (hy : 0 ≤ rectRawEnd n y) :
    brownianMelonDriverLaw.map (brownianRectangleColumn y ∘ standardBrownianRectangleSheet n) =
      (standardAiryEdgeBrownianMelonLaw n).toMeasure.map (rectTopDurationPath n (rectColumnDurationPath n y)) := by
  let u : ℝ≥0 := (rectRawEnd n y).toNNReal
  have hu : (u:ℝ) = rectRawEnd n y := Real.coe_toNNReal _ hy
  let R := reversedBrownianRectangleDrivers n u
  have he : brownianRectangleColumn y ∘ standardBrownianRectangleSheet n =
      rectDriverDurationPath n 0 (rectColumnDurationPath n y) ∘ R := by
    funext p
    ext x
    let s := rectRawStart n x
    let t := rectRawEnd n y
    change rectSpaceScale n * lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n s (s+max 0 (t-s)) +
      _ + _ = rectSpaceScale n * lineEnsembleLastPassage (brownianMelonDriverLines (R p)) 0 n
      ((0:ℝ≥0):ℝ) (0+max 0 (t-s)) + _ + _
    rw [zero_add,NNReal.coe_zero]
    have hL : lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n s (s+max 0 (t-s)) =
      lineEnsembleLastPassage (brownianMelonDriverLines (R p)) 0 n 0 (max 0 (t-s)) := by
      by_cases hst : s ≤ t
      · rw [max_eq_right (sub_nonneg.mpr hst),add_sub_cancel]
        have h := brownianMelonDriverLastPassage_reverseRectangle p n u (s := s) (t := t)
          (le_max_left _ _) hst (by rw [hu])
        rw [hu]
          at h
        change lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n s t =
          lineEnsembleLastPassage (brownianMelonDriverLines (R p)) 0 n (t-t) (t-s) at h
        simpa only [sub_self] using h
      · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hst)),add_zero,
          lineEnsembleLastPassage_same,lineEnsembleLastPassage_same]
    rw [hL]
    rfl
  rw [he, ← Measure.map_map (measurable_rectDriverDurationPath ..) (measurable_reversedBrownianRectangleDrivers ..),
    map_reversedBrownianRectangleDrivers_eq,
    map_rectDriverDurationPath_eq_top _ _ _ (fun x ↦ rectDuration_nonneg n x y)]



/-- The probability law of the actual two-variable edge rectangle field. -/
@[expose] def standardBrownianRectangleSheetLaw (n : ℕ) : ProbabilityMeasure C(ℝ×ℝ,ℝ) :=
  ⟨brownianMelonDriverLaw.map (standardBrownianRectangleSheet n),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_standardBrownianRectangleSheet n).aemeasurable).mpr inferInstance⟩

private theorem eventually_rectRawOrdered (R : ℝ) (_hR : 0 ≤ R) :
    ∀ᶠ n in atTop, (∀ x ∈ Icc (-R) R, rectRawStart n x = (rectBuffer n:ℝ)+rectTimeScale n*x) ∧
      (∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, rectRawStart n x ≤ rectRawEnd n y) := by
  have hn : ∀ᶠ n : ℕ in atTop, R ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop R
  have h0 := (tendsto_standardAiryEdgeBrownianSource 0).eventually_le_atBot (-2*R)
  filter_upwards [hn,h0] with n hn h0
  have hs (x : ℝ) (hx : x ∈ Icc (-R) R) : rectRawStart n x = (rectBuffer n:ℝ)+rectTimeScale n*x := by
    unfold rectRawStart
    apply max_eq_right
    rw [coe_rectBuffer,← mul_add]
    exact mul_nonneg (rectTimeScale_pos n).le (by linarith only [hn,hx.1])
  refine ⟨hs,fun x hx y hy ↦ ?_⟩
  have hT : rectTimeScale n*(2*R) ≤ rectN n := by
    have h := (div_le_iff₀ (rectTimeScale_pos n)).mp
      (show -(rectN n)/rectTimeScale n ≤ -2*R by
        simpa only [rectN,rectTimeScale,standardAiryEdgeBrownianSource,zero_sub,neg_div] using h0)
    linarith only [h]
  have hXY := mul_le_mul_of_nonneg_left (show x-y ≤ 2*R by
    linarith only [hx.2,hy.1]) (rectTimeScale_pos n).le
  rw [hs _ hx,rectRawEnd]
  linarith only [hT,hXY]

private theorem rectDurationChart_eq_of_ordered (n : ℕ) (x y : ℝ)
    (hs : rectRawStart n x = (rectBuffer n:ℝ)+rectTimeScale n*x)
    (ht : rectRawStart n x ≤ rectRawEnd n y) :
    rectDurationChart n (rectDuration n x y) = y-x := by
  unfold rectDurationChart rectDuration
  rw [max_eq_right (sub_nonneg.mpr ht),rectRawEnd,hs]
  have h : ((rectBuffer n:ℝ)+rectN n+rectTimeScale n*y-
      ((rectBuffer n:ℝ)+rectTimeScale n*x)-rectN n) = rectTimeScale n*(y-x) := by ring
  rw [h,mul_div_cancel_left₀ _ (rectTimeScale_pos n).ne']

/-- On any fixed box, the directed rectangle inequality holds eventually
and deterministically for the actual continuous fields. -/
theorem eventually_standardBrownianRectangle_fourPoint (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ n in atTop, ∀ p, ∀ x₁ ∈ Icc (-R) R, ∀ x₂ ∈ Icc (-R) R,
      ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R, x₁ ≤ x₂ → y₁ ≤ y₂ →
        standardBrownianRectangleSheet n p (x₁,y₂)+standardBrownianRectangleSheet n p (x₂,y₁) ≤
        standardBrownianRectangleSheet n p (x₁,y₁)+standardBrownianRectangleSheet n p (x₂,y₂) := by
  filter_upwards [eventually_rectRawOrdered R hR] with n h p x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  let F := brownianMelonDriverLines p
  have hStart : rectRawStart n x₁ ≤ rectRawStart n x₂ := by
    rw [h.1 _ hx₁,h.1 _ hx₂]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hx (rectTimeScale_pos n).le) _
  have hEnd : rectRawEnd n y₁ ≤ rectRawEnd n y₂ :=
    add_le_add_right (mul_le_mul_of_nonneg_left hy (rectTimeScale_pos n).le) _
  have hi := lineEnsembleLastPassage_add_le_ordered F 0 n hStart (h.2 _ hx₂ _ hy₁) hEnd
  have he (x y : ℝ) (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) :
      standardBrownianRectangleSheet n p (x,y) =
        rectSpaceScale n*lineEnsembleLastPassage F 0 n (rectRawStart n x) (rectRawEnd n y) +
          rectSlope n*(y-x)+rectCenter n := by
    change rectSpaceScale n*lineEnsembleLastPassage F 0 n (rectRawStart n x)
      (rectRawStart n x+rectDuration n x y)+rectSlope n*rectDurationChart n (rectDuration n x y)+rectCenter n = _
    rw [rectDurationChart_eq_of_ordered n x y (h.1 _ hx) (h.2 _ hx _ hy),
      rectDuration,max_eq_right (sub_nonneg.mpr (h.2 _ hx _ hy)),add_sub_cancel]
  rw [he _ _ hx₁ hy₂,he _ _ hx₂ hy₁,he _ _ hx₁ hy₁,he _ _ hx₂ hy₂]
  have hh := mul_le_mul_of_nonneg_left hi (rectSpaceScale_nonneg n)
  linarith only [hh]

private theorem eventually_map_standardBrownianRectangleSheetLaw_grid_shift_nonneg
    {ι : Type*} [Finite ι] (w : ι → ℝ × ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ n in atTop,
      ((standardBrownianRectangleSheetLaw n).map (fun f i ↦ f (a+(w i).1,a+(w i).2))) =
        (standardBrownianRectangleSheetLaw n).map (fun f i ↦ f (w i)) := by
  let B (i : ι) := max (max |(w i).1| |(w i).2|) (max |a+(w i).1| |a+(w i).2|)
  obtain ⟨b,hb⟩ := (Set.finite_range B).bddAbove
  let R := max b 0
  have hR : 0 ≤ R := le_max_right _ _
  have hB (i : ι) : B i ≤ R := (hb (mem_range_self i)).trans (le_max_left _ _)
  filter_upwards [eventually_rectRawOrdered R hR] with n hOrd
  let τ := rectTimeScale n
  let q := (τ*a).toNNReal
  let Q (p : ℕ → C(ℝ≥0,ℝ)) i := shiftedBrownianPath q (p i)
  have hq : (q:ℝ) = τ*a := Real.coe_toNNReal _ (mul_nonneg (rectTimeScale_pos n).le ha)
  have mQ : Measurable Q := .of_eval fun i ↦
    (measurable_shiftedBrownianPath q).comp (measurable_pi_apply i)
  let E (f : C(ℝ×ℝ,ℝ)) (i : ι) := f (w i)
  let H (f : C(ℝ×ℝ,ℝ)) (i : ι) := f (a+(w i).1,a+(w i).2)
  have mE : Measurable E := .of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have mH : Measurable H := .of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have hP : H ∘ standardBrownianRectangleSheet n = E ∘ standardBrownianRectangleSheet n ∘ Q := by
    funext p i
    let x := (w i).1
    let y := (w i).2
    let s := rectRawStart n x
    let t := rectRawEnd n y
    have hx : x ∈ Icc (-R) R := abs_le.mp ((le_max_left _ _).trans ((le_max_left _ _).trans (hB i)))
    have hy : y ∈ Icc (-R) R := abs_le.mp ((le_max_right _ _).trans ((le_max_left _ _).trans (hB i)))
    have hxa : a+x ∈ Icc (-R) R := abs_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans (hB i)))
    have hya : a+y ∈ Icc (-R) R := abs_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans (hB i)))
    have hs : 0 ≤ s := le_max_left _ _
    have hst : s ≤ t := hOrd.2 x hx y hy
    have hs' : rectRawStart n (a+x) = q+s := by
      rw [hOrd.1 _ hxa,hq,show s = (rectBuffer n:ℝ)+τ*x from hOrd.1 _ hx]
      ring
    have ht' : rectRawEnd n (a+y) = q+t := by
      dsimp only [t,rectRawEnd]
      rw [hq]
      ring
    have hd : rectDuration n x y = t-s := max_eq_right (sub_nonneg.mpr hst)
    have hd' : rectDuration n (a+x) (a+y) = t-s := by
      change max 0 (rectRawEnd n (a+y)-rectRawStart n (a+x)) = _
      rw [ht',hs',add_sub_add_left_eq_sub,max_eq_right (sub_nonneg.mpr hst)]
    change rectSpaceScale n * lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n
        (rectRawStart n (a+x)) (rectRawStart n (a+x)+rectDuration n (a+x) (a+y)) +
        rectSlope n * rectDurationChart n (rectDuration n (a+x) (a+y)) + rectCenter n =
      rectSpaceScale n * lineEnsembleLastPassage (brownianMelonDriverLines (Q p)) 0 n
        s (s+rectDuration n x y) +
        rectSlope n * rectDurationChart n (rectDuration n x y) + rectCenter n
    rw [hs',hd',hd,show (q:ℝ)+s+(t-s) = q+t by ring,add_sub_cancel]
    rw [rectLastPassage_shift_arbitrary n p q hs hst]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change (brownianMelonDriverLaw.map (standardBrownianRectangleSheet n)).map H =
    (brownianMelonDriverLaw.map (standardBrownianRectangleSheet n)).map E
  rw [Measure.map_map mH (measurable_standardBrownianRectangleSheet n),
    Measure.map_map mE (measurable_standardBrownianRectangleSheet n),hP]
  change brownianMelonDriverLaw.map ((E ∘ standardBrownianRectangleSheet n) ∘ Q) = _
  rw [← Measure.map_map (mE.comp (measurable_standardBrownianRectangleSheet n)) mQ,
    show brownianMelonDriverLaw.map Q = brownianMelonDriverLaw from map_brownianMelonDriverLaw_shift q]

/-- Every fixed endpoint grid has exact diagonal translation invariance in
all sufficiently large Brownian rectangles. -/
theorem eventually_map_standardBrownianRectangleSheetLaw_grid_shift
    {ι : Type*} [Finite ι] (w : ι → ℝ × ℝ) (a : ℝ) :
    ∀ᶠ n in atTop,
      ((standardBrownianRectangleSheetLaw n).map (fun f i ↦ f (a+(w i).1,a+(w i).2))) =
        (standardBrownianRectangleSheetLaw n).map (fun f i ↦ f (w i)) := by
  rcases le_total 0 a with ha|ha
  · exact eventually_map_standardBrownianRectangleSheetLaw_grid_shift_nonneg w ha
  · have h := eventually_map_standardBrownianRectangleSheetLaw_grid_shift_nonneg
      (fun i ↦ (a+(w i).1,a+(w i).2)) (neg_nonneg.mpr ha)
    exact h.mono fun n hn ↦ by
      simpa only [neg_add_cancel_left] using hn.symm

/-- Reversing time and active ranks preserves the law of every fixed grid
of rectangle values under `(x,y) ↦ (-y,-x)`. -/
theorem eventually_map_standardBrownianRectangleSheetLaw_grid_reverse
    {ι : Type*} [Finite ι] (w : ι → ℝ × ℝ) :
    ∀ᶠ n in atTop,
      (standardBrownianRectangleSheetLaw n).map (fun f i ↦ f (-(w i).2,-(w i).1)) =
        (standardBrownianRectangleSheetLaw n).map (fun f i ↦ f (w i)) := by
  let B (i : ι) := max |(w i).1| |(w i).2|
  obtain ⟨b,hb⟩ := (Set.finite_range B).bddAbove
  let R := max b 0
  have hR : 0 ≤ R := le_max_right _ _
  filter_upwards [eventually_rectRawOrdered R hR] with n hOrd
  let u : ℝ≥0 := (2*(rectBuffer n:ℝ)+rectN n).toNNReal
  have hu : (u:ℝ) = 2*(rectBuffer n:ℝ)+rectN n := Real.coe_toNNReal _
    (add_nonneg (mul_nonneg zero_le_two (NNReal.coe_nonneg _)) (rectN_pos n).le)
  let Q := reversedBrownianRectangleDrivers n u
  let E (f : C(ℝ×ℝ,ℝ)) (i : ι) := f (w i)
  let H (f : C(ℝ×ℝ,ℝ)) (i : ι) := f (-(w i).2,-(w i).1)
  have mE : Measurable E := .of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have mH : Measurable H := .of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have hP : H ∘ standardBrownianRectangleSheet n = E ∘ standardBrownianRectangleSheet n ∘ Q := by
    funext p i
    let x := (w i).1
    let y := (w i).2
    let s := rectRawStart n x
    let t := rectRawEnd n y
    have hB : B i ≤ R := (hb (mem_range_self i)).trans (le_max_left _ _)
    have hx : x ∈ Icc (-R) R := abs_le.mp ((le_max_left _ _).trans hB)
    have hy : y ∈ Icc (-R) R := abs_le.mp ((le_max_right _ _).trans hB)
    have hy' : -y ∈ Icc (-R) R := abs_le.mp (by rw [abs_neg]; exact (le_max_right _ _).trans hB)
    have hs' : rectRawStart n (-y) = (u:ℝ)-t := by
      rw [hOrd.1 _ hy',hu]
      unfold t rectRawEnd
      ring
    have ht' : rectRawEnd n (-x) = (u:ℝ)-s := by
      rw [hu,show s = (rectBuffer n:ℝ)+rectTimeScale n*x from hOrd.1 _ hx]
      unfold rectRawEnd
      ring
    have hst : s ≤ t := hOrd.2 x hx y hy
    have ht : t ≤ (u:ℝ) := sub_nonneg.mp (hs' ▸ (show 0 ≤ rectRawStart n (-y) from le_max_left _ _))
    have hd : rectDuration n x y = t-s := max_eq_right (sub_nonneg.mpr hst)
    have hd' : rectDuration n (-y) (-x) = t-s := by
      unfold rectDuration
      rw [hs',ht',show (u:ℝ)-s-((u:ℝ)-t) = t-s by ring,max_eq_right (sub_nonneg.mpr hst)]
    change rectSpaceScale n * lineEnsembleLastPassage (brownianMelonDriverLines p) 0 n
        (rectRawStart n (-y)) (rectRawStart n (-y)+rectDuration n (-y) (-x)) +
        rectSlope n * rectDurationChart n (rectDuration n (-y) (-x)) + rectCenter n =
      rectSpaceScale n * lineEnsembleLastPassage (brownianMelonDriverLines (Q p)) 0 n
        s (s+rectDuration n x y) + rectSlope n * rectDurationChart n (rectDuration n x y) + rectCenter n
    rw [hs',hd',hd,show (u:ℝ)-t+(t-s) = (u:ℝ)-s by ring,add_sub_cancel]
    have hRev' := brownianMelonDriverLastPassage_reverseRectangle p n u
      (s := (u:ℝ)-t) (t := (u:ℝ)-s) (sub_nonneg.mpr ht) (sub_le_sub_left hst _)
      (sub_le_self _ (le_max_left _ _))
    rw [sub_sub_cancel,sub_sub_cancel] at hRev'
    rw [hRev']
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change (brownianMelonDriverLaw.map (standardBrownianRectangleSheet n)).map H =
    (brownianMelonDriverLaw.map (standardBrownianRectangleSheet n)).map E
  rw [Measure.map_map mH (measurable_standardBrownianRectangleSheet n),
    Measure.map_map mE (measurable_standardBrownianRectangleSheet n),hP]
  change brownianMelonDriverLaw.map ((E ∘ standardBrownianRectangleSheet n) ∘ Q) = _
  rw [← Measure.map_map (mE.comp (measurable_standardBrownianRectangleSheet n))
    (measurable_reversedBrownianRectangleDrivers _ _),map_reversedBrownianRectangleDrivers_eq]

private theorem tendsto_rectTopDurationPath_map (d : ℕ → C(ℝ,ℝ)) (g : C(ℝ,ℝ))
    (h : ∀ K : Set ℝ, IsCompact K → ∀ᶠ n in atTop, ∀ y ∈ K, rectDurationChart n (d n y) = g y) :
    Tendsto (fun n ↦ (standardAiryEdgeBrownianMelonLaw n).map (rectTopDurationPath n (d n)))
      atTop (𝓝 (parabolicAiryRankedPathLaw.toProbabilityMeasure.map (fun f ↦ (f 0).comp g))) := by
  have cG : Continuous (fun f : ℕ → C(ℝ,ℝ) ↦ (f 0).comp g) :=
    (ContinuousMap.continuous_precomp _).comp (continuous_apply 0)
  refine HalfSpaceKPZ.tendsto_probabilityMeasure_map_of_ae_varying_continuous
    tendsto_standardAiryEdgeBrownianMelonLaw _ _ (fun _ ↦ (continuous_rectTopDurationPath ..).measurable)
    cG.measurable (ae_of_all _ fun f ↦ ?_)
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  have hFixed : Tendsto (fun p : ℕ × (ℕ → C(ℝ,ℝ)) ↦ (p.2 0).comp g)
      (atTop ×ˢ 𝓝 f) (𝓝 ((f 0).comp g)) := cG.continuousAt.tendsto.comp tendsto_snd
  apply (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hFixed K hK).congr
  have he : ∀ᶠ p : ℕ × (ℕ → C(ℝ,ℝ)) in atTop ×ˢ 𝓝 f,
      ∀ y ∈ K, rectDurationChart p.1 (d p.1 y) = g y := tendsto_fst.eventually (h K hK)
  filter_upwards [he] with p hp y hy
  change p.2 0 (g y) = p.2 0 (rectDurationChart p.1 (d p.1 y))
  rw [hp y hy]

/-- Every fixed-source Brownian rectangle row converges as a continuous
path to the top parabolic Airy curve at the translated times. -/
theorem tendsto_standardBrownianRectangleSheetLaw_row (x : ℝ) :
    Tendsto (fun n ↦ (standardBrownianRectangleSheetLaw n).map (brownianRectangleRow x))
      atTop (𝓝 (parabolicAiryRankedPathLaw.toProbabilityMeasure.map (shiftedTopPath x))) := by
  have hEq (n : ℕ) : (standardBrownianRectangleSheetLaw n).map (brownianRectangleRow x) =
      (standardAiryEdgeBrownianMelonLaw n).map (rectTopDurationPath n (rectRowDurationPath n x)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
    change Measure.map (brownianRectangleRow x) (brownianMelonDriverLaw.map (standardBrownianRectangleSheet n)) = _
    rw [Measure.map_map (continuous_brownianRectangleRow x).measurable (measurable_standardBrownianRectangleSheet _)]
    exact map_standardBrownianRectangleRow_eq_top n x
  simp_rw [hEq]
  change Tendsto _ _ (𝓝 (parabolicAiryRankedPathLaw.toProbabilityMeasure.map
    (fun f : ℕ → C(ℝ,ℝ) ↦ (f 0).comp ⟨fun y ↦ y-x,continuous_id.sub continuous_const⟩)))
  apply tendsto_rectTopDurationPath_map (fun n ↦ rectRowDurationPath n x) _
  intro K hK
  obtain ⟨B,hB⟩ := hK.isBounded.subset_closedBall (0:ℝ)
  let R := max B |x|
  have hR : 0 ≤ R := (abs_nonneg _).trans (le_max_right _ _)
  have hx : x ∈ Icc (-R) R := abs_le.mp (le_max_right _ _)
  filter_upwards [eventually_rectRawOrdered R hR] with n h y hy
  have hy' : y ∈ Icc (-R) R := abs_le.mp
    (by simpa only [Real.dist_eq,sub_zero] using (Metric.mem_closedBall.mp (hB hy)).trans (le_max_left _ _))
  exact rectDurationChart_eq_of_ordered n x y (h.1 x hx) (h.2 x hx y hy')

/-- Each fixed-target column is the convergent reverse-time top path. -/
theorem tendsto_standardBrownianRectangleSheetLaw_column (y : ℝ) :
    Tendsto (fun n ↦ (standardBrownianRectangleSheetLaw n).map (brownianRectangleColumn y))
      atTop (𝓝 (parabolicAiryRankedPathLaw.toProbabilityMeasure.map
        (fun f ↦ (f 0).comp ⟨fun x ↦ y-x,continuous_const.sub continuous_id⟩))) := by
  have hEq : ∀ᶠ n in atTop, (standardBrownianRectangleSheetLaw n).map (brownianRectangleColumn y) =
      (standardAiryEdgeBrownianMelonLaw n).map (rectTopDurationPath n (rectColumnDurationPath n y)) := by
    filter_upwards [eventually_rectRawOrdered |y| (abs_nonneg y)] with n hn
    have hy : 0 ≤ rectRawEnd n y := (le_max_left _ _).trans
      (hn.2 0 (abs_le.mp (show |(0:ℝ)| ≤ |y| by simp))
        y (abs_le.mp le_rfl))
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
    change Measure.map (brownianRectangleColumn y) (brownianMelonDriverLaw.map (standardBrownianRectangleSheet n)) = _
    rw [Measure.map_map (continuous_brownianRectangleColumn y).measurable (measurable_standardBrownianRectangleSheet _)]
    exact map_standardBrownianRectangleColumn_eq_top n y hy
  refine Filter.Tendsto.congr' (hEq.mono fun _ h ↦ h.symm) ?_
  apply tendsto_rectTopDurationPath_map (fun n ↦ rectColumnDurationPath n y) _
  intro K hK
  obtain ⟨B,hB⟩ := hK.isBounded.subset_closedBall (0:ℝ)
  let R := max B |y|
  have hR : 0 ≤ R := (abs_nonneg _).trans (le_max_right _ _)
  have hy : y ∈ Icc (-R) R := abs_le.mp (le_max_right _ _)
  filter_upwards [eventually_rectRawOrdered R hR] with n h x hx
  have hx' : x ∈ Icc (-R) R := abs_le.mp
    (by simpa only [Real.dist_eq,sub_zero] using (Metric.mem_closedBall.mp (hB hx)).trans (le_max_left _ _))
  exact rectDurationChart_eq_of_ordered n x y (h.1 x hx') (h.2 x hx' y hy)

end HalfSpaceKPZ.Polymer
