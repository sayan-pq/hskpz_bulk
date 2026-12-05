module

public import HalfSpaceKPZ.Polymer.LineEnsembleAffineRescaling
public import HalfSpaceKPZ.Polymer.LineEnsembleTropicalMelon
public import HalfSpaceKPZ.Probability.BrownianStationaryIncrements
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The one-point law of a translated Brownian melon rectangle -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Independent Brownian drivers on the positive half-line, one per rank. -/
@[expose] def brownianMelonDriverLaw : Measure (ℕ → C(ℝ≥0,ℝ)) :=
  Measure.infinitePi fun _ ↦ brownianPathLaw

instance : IsProbabilityMeasure brownianMelonDriverLaw :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ brownianPathLaw))

/-- Extend the positive Brownian array constantly to negative times. -/
@[expose] def brownianMelonDriverLines (p : ℕ → C(ℝ≥0,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  ⟨fun t ↦ p i t.toNNReal,(p i).continuous.comp continuous_real_toNNReal⟩

theorem measurable_brownianMelonDriverLines : Measurable brownianMelonDriverLines :=
  Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (ContinuousMap.measurable_eval t.toNNReal).comp (measurable_pi_apply i)

private theorem measurable_lineEnsembleTropicalPitmanPair (base : ℕ) (a : ℝ) :
    Measurable (fun f ↦ lineEnsembleTropicalPitmanPair f base a) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hM : Continuous (fun f : ℕ → C(ℝ,ℝ) ↦ pitmanRunningMaximum (f (base+1)-f base) a t) := by
    unfold pitmanRunningMaximum
    apply isCompact_Icc.continuous_sSup
    have ht (j : ℕ) : Continuous (fun p : (ℕ → C(ℝ,ℝ)) × ℝ ↦ p.1 j (a+(max a t-a)*p.2)) :=
      ((continuous_apply j).comp continuous_fst).eval (by fun_prop)
    exact (ht (base+1)).sub (ht base)
  have hEval : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ f i t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  change Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ f i t +
    (if i = base then pitmanRunningMaximum (f (base+1)-f base) a t
     else if i = base+1 then -pitmanRunningMaximum (f (base+1)-f base) a t else 0))
  apply hEval.add
  split_ifs
  · exact hM.measurable
  · exact hM.measurable.neg
  · exact measurable_const

theorem measurable_lineEnsembleTropicalMelon (d : ℕ) :
    Measurable (fun f ↦ lineEnsembleTropicalMelon f 0 d 0) := by
  unfold lineEnsembleTropicalMelon lineEnsembleTropicalPitmanSequence
  generalize lineEnsembleTropicalMelonOrder 0 d = L
  induction L with
  | nil => exact measurable_id
  | cons x L ih => exact ih.comp (measurable_lineEnsembleTropicalPitmanPair x 0)

/-- The fixed-width rescaled Brownian melon in the chosen time and height chart. -/
@[expose] def brownianMelonRescaledPaths (d : ℕ) (u τ scale b c : ℝ) (p : ℕ → C(ℝ≥0,ℝ)) :
    ℕ → C(ℝ,ℝ) :=
  lineEnsembleAffineRescale (lineEnsembleTropicalMelon (brownianMelonDriverLines p) 0 d 0)
    u τ scale b (fun _ ↦ c)

theorem measurable_brownianMelonRescaledPaths (d : ℕ) (u τ scale b c : ℝ) :
    Measurable (brownianMelonRescaledPaths d u τ scale b c) := by
  have mA : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ lineEnsembleAffineRescale f u τ scale b (fun _ ↦ c)) := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ scale*f i (u+τ*t)+b*t+c)
    exact ((((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).const_mul scale).add_const _).add_const _
  exact mA.comp ((measurable_lineEnsembleTropicalMelon d).comp measurable_brownianMelonDriverLines)

/-- The law of the rescaled Brownian melon in this chart. -/
@[expose] def brownianMelonRescaledLaw (d : ℕ) (u τ scale b c : ℝ) : ProbabilityMeasure (ℕ → C(ℝ,ℝ)) :=
  ⟨brownianMelonDriverLaw.map (brownianMelonRescaledPaths d u τ scale b c),
    (Measure.isProbabilityMeasure_map_iff (measurable_brownianMelonRescaledPaths ..).aemeasurable).2 inferInstance⟩

theorem measurable_brownianMelonDriverLastPassage (d : ℕ) (s t : ℝ) :
    Measurable (fun p ↦ lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d s t) := by
  have mp : Measurable (fun p ↦ (brownianMelonDriverLines p,(s,t))) :=
    measurable_brownianMelonDriverLines.prodMk measurable_const
  exact (continuous_lineEnsembleLastPassage 0 d).measurable.comp mp

theorem map_brownianMelonDriverLaw_shift (q : ℝ≥0) :
    brownianMelonDriverLaw.map (fun p i ↦ shiftedBrownianPath q (p i)) = brownianMelonDriverLaw := by
  unfold brownianMelonDriverLaw
  have h := Measure.infinitePi_map_pi (fun _ : ℕ ↦ brownianPathLaw)
    (f := fun _ ↦ shiftedBrownianPath q) (fun _ ↦ measurable_shiftedBrownianPath q)
  rw [h]
  congr 1
  funext i
  exact (hasLaw_shiftedBrownianPath q).map_eq

theorem brownianMelonDriverLastPassage_shift (p : ℕ → C(ℝ≥0,ℝ)) (d : ℕ)
    (q : ℝ≥0) {t : ℝ} (hqt : (q:ℝ) ≤ t) :
    lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d q t =
      lineEnsembleLastPassage (brownianMelonDriverLines (fun i ↦ shiftedBrownianPath q (p i))) 0 d 0 (t-q) := by
  let f := brownianMelonDriverLines p
  let g := lineEnsembleAffineRescale f q 1 1 0 (fun i ↦ -p i q)
  have hRescale := lineEnsembleLastPassage_affineRescale f q (τ := 1) (scale := 1)
    (by norm_num) (by norm_num) 0 (fun i ↦ -p i q) 0 d (sub_nonneg.mpr hqt)
  have hT : (q:ℝ)+(t-q) = t := by ring
  have hg : lineEnsembleLastPassage g 0 d 0 (t-q) = lineEnsembleLastPassage f 0 d q t := by
    simpa only [g,one_mul,mul_zero,zero_mul,add_zero,hT] using hRescale
  change lineEnsembleLastPassage f 0 d q t = _
  rw [← hg]
  apply lineEnsembleLastPassage_congr_on_interval _ _ _ _ (sub_nonneg.mpr hqt)
  intro i x hx
  change 1*p i ((q:ℝ)+1*x).toNNReal+0*x+(-p i q) = (shiftedBrownianPath q (p i)) x.toNNReal
  simp only [one_mul,zero_mul,add_zero,shiftedBrownianPath,ContinuousMap.coe_mk,sub_eq_add_neg]
  rw [Real.toNNReal_add q.coe_nonneg hx.1,Real.toNNReal_coe]

/-- Raw Brownian last passage on a rectangle has the same one-point law
as the same-width rectangle shifted to the origin. -/
theorem map_brownianMelonDriverLastPassage_eq_of_shift (d : ℕ) (q : ℝ≥0) {t : ℝ} (hqt : (q:ℝ) ≤ t) :
    brownianMelonDriverLaw.map (fun p ↦ lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d q t) =
      brownianMelonDriverLaw.map (fun p ↦ lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d 0 (t-q)) := by
  let S (p : ℕ → C(ℝ≥0,ℝ)) := fun i ↦ shiftedBrownianPath q (p i)
  let R (p : ℕ → C(ℝ≥0,ℝ)) := lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d 0 (t-q)
  have mS : Measurable S := Measurable.of_eval fun i ↦ (measurable_shiftedBrownianPath q).comp (measurable_pi_apply i)
  have h : (fun p ↦ lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d q t) = R ∘ S :=
    funext fun p ↦ brownianMelonDriverLastPassage_shift p d q hqt
  rw [h,← Measure.map_map (measurable_brownianMelonDriverLastPassage d 0 (t-q)) mS,
    map_brownianMelonDriverLaw_shift q]

theorem brownianMelonRescaledPaths_fullDepth (p : ℕ → C(ℝ≥0,ℝ)) (d : ℕ)
    (u τ scale b c q y : ℝ) (hτ : 0 < τ) (hscale : 0 ≤ scale)
    (hq : 0 ≤ q) (hy : q ≤ u+τ*y) :
    let s := (q-u)/τ
    lineEnsembleLastPassage (brownianMelonRescaledPaths d u τ scale b c p) 0 d s y =
      scale*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d q (u+τ*y)+b*(y-s) := by
  intro s
  have hqS : u+τ*s = q := by
    unfold s
    rw [mul_div_cancel₀ _ hτ.ne',add_sub_cancel]
  have hsy : s ≤ y := by
    apply le_of_mul_le_mul_left _ hτ
    linarith only [hqS,hy]
  unfold brownianMelonRescaledPaths
  rw [lineEnsembleLastPassage_affineRescale _ _ hτ hscale _ _ _ _ hsy,hqS,
    lineEnsembleLastPassage_tropicalMelon _ _ _ hq hy]

theorem ae_brownianMelonRescaledPaths_top (d : ℕ) (u τ scale b c y : ℝ)
    (hy : 0 ≤ u+τ*y) :
    (fun p ↦ brownianMelonRescaledPaths d u τ scale b c p 0 y) =ᵐ[brownianMelonDriverLaw]
      fun p ↦ scale*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d 0 (u+τ*y)+b*y+c := by
  have hMap : brownianMelonDriverLaw.map (fun p ↦ p d) = brownianPathLaw :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ brownianPathLaw) d
  have hEvent : ∀ᵐ p ∂brownianPathLaw, p 0 = 0 :=
    isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
  rw [← hMap] at hEvent
  have h0 : ∀ᵐ p ∂brownianMelonDriverLaw, p d 0 = 0 :=
    ae_of_ae_map (measurable_pi_apply d).aemeasurable hEvent
  filter_upwards [h0] with p hp
  unfold brownianMelonRescaledPaths lineEnsembleAffineRescale
  simp only [ContinuousMap.coe_mk,lineEnsembleTropicalMelon_top _ 0 d hy,Nat.zero_add]
  simp only [brownianMelonDriverLines,ContinuousMap.coe_mk,Real.toNNReal_zero,hp,add_zero]

/-- Exact marginal comparison for the full-depth rescaled Brownian
rectangle. The difference in intercepts is independent of the endpoint. -/
theorem map_rescaledBrownianMelon_fullDepth_eq_shiftedTop (d : ℕ) (u b c : ℝ)
    {τ scale x' y : ℝ} (hτ : 0 < τ) (hscale : 0 ≤ scale) (hx' : 0 ≤ x') (hy : τ*x' ≤ u+τ*y) :
    let s := x'-u/τ
    let ν := (brownianMelonRescaledLaw d u τ scale b c).toMeasure
    ν.map (fun f ↦ lineEnsembleLastPassage f 0 d s y - (b*(x'-s)-c)) =
      ν.map (fun f ↦ f 0 (y-x')) := by
  intro s ν
  let G := brownianMelonRescaledPaths d u τ scale b c
  let μ := brownianMelonDriverLaw
  let q : ℝ≥0 := (τ*x').toNNReal
  let t := u+τ*y
  let L (p : ℕ → C(ℝ≥0,ℝ)) := lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d q t
  let R (p : ℕ → C(ℝ≥0,ℝ)) := lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d 0 (t-q)
  let F (w : ℝ) := scale*w+b*(y-x')+c
  let A (f : ℕ → C(ℝ,ℝ)) := lineEnsembleLastPassage f 0 d s y-(b*(x'-s)-c)
  let B (f : ℕ → C(ℝ,ℝ)) := f 0 (y-x')
  have mF : Measurable F := by unfold F; fun_prop
  have mG : Measurable G := measurable_brownianMelonRescaledPaths d u τ scale b c
  have mL : Measurable L := measurable_brownianMelonDriverLastPassage d q t
  have mR : Measurable R := measurable_brownianMelonDriverLastPassage d 0 (t-q)
  have mA : Measurable A := by
    unfold A
    have h : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ (f,(s,y))) := measurable_id.prodMk measurable_const
    exact ((continuous_lineEnsembleLastPassage 0 d).measurable.comp h).sub_const _
  have mB : Measurable B := (ContinuousMap.measurable_eval _).comp (measurable_pi_apply 0)
  have hQ : (q:ℝ) = τ*x' := Real.coe_toNNReal _ (mul_nonneg hτ.le hx')
  have hqY : (q:ℝ) ≤ t := by rw [hQ]; exact hy
  have hS : ((q:ℝ)-u)/τ = s := by
    unfold s
    rw [hQ,sub_div,mul_div_cancel_left₀ _ hτ.ne']
  have hY : u+τ*(y-x') = t-q := by rw [hQ]; unfold t; ring
  have hLeft : A ∘ G = F ∘ L := by
    funext p
    have h := brownianMelonRescaledPaths_fullDepth p d u τ scale b c q y hτ hscale q.coe_nonneg hqY
    dsimp only at h
    rw [hS] at h
    change lineEnsembleLastPassage (G p) 0 d s y-(b*(x'-s)-c) = F (L p)
    rw [h]
    unfold F L t
    ring
  have hRight : B ∘ G =ᵐ[μ] F ∘ R := by
    have h := ae_brownianMelonRescaledPaths_top d u τ scale b c (y-x') (hY.symm ▸ sub_nonneg.mpr hqY)
    rw [hY] at h
    exact h
  have hLaw : μ.map L = μ.map R := map_brownianMelonDriverLastPassage_eq_of_shift d q hqY
  change (μ.map G).map A = (μ.map G).map B
  calc
    _ = μ.map (A ∘ G) := Measure.map_map mA mG
    _ = μ.map (F ∘ L) := congrArg (fun H ↦ μ.map H) hLeft
    _ = (μ.map L).map F := (Measure.map_map mF mL).symm
    _ = (μ.map R).map F := congrArg (fun ρ ↦ ρ.map F) hLaw
    _ = μ.map (F ∘ R) := Measure.map_map mF mR
    _ = μ.map (B ∘ G) := Measure.map_congr hRight.symm
    _ = _ := (Measure.map_map mB mG).symm

end HalfSpaceKPZ.Polymer
