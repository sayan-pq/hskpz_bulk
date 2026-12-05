module

public import HalfSpaceKPZ.Polymer.BrownianMelonGlobalSweepBound
import HalfSpaceKPZ.Polymer.BrownianMelonSweepRecordObstruction
import HalfSpaceKPZ.Polymer.BrownianRectangleSheetTightness
import HalfSpaceKPZ.Polymer.OConnellYorTropicalComparisonScale

/-! # Brownian scaling of the contribution from bounded sweep depths -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

theorem measurable_brownianMelonDriverBottomSweepFrontier (k q : ℕ) (T : ℝ) :
    Measurable (brownianMelonDriverBottomSweepFrontier k q T) := by
  have m (r j : ℕ) : Measurable (fun w ↦ lineEnsembleLastPassage (brownianMelonDriverLines w) r j 0 T) :=
    (continuous_lineEnsembleLastPassage r j).measurable.comp
      (measurable_brownianMelonDriverLines.prodMk (measurable_const (a := ((0:ℝ),T))))
  exact (m (k-q) q).sub (m k 0)

/-- The bottom contribution with a fixed number of steps has exactly
Brownian scale, uniformly in its location in the original array. -/
theorem map_brownianMelonDriverBottomSweepFrontier_scale
    {q k : ℕ} (hq : q ≤ k) {T : ℝ} (hT : 0 < T) :
    brownianMelonDriverLaw.map (brownianMelonDriverBottomSweepFrontier k q T) =
      brownianMelonDriverLaw.map (fun p ↦ √T*brownianMelonDriverBottomSweepFrontier q q 1 p) := by
  let μ := brownianMelonDriverLaw
  let S (p : ℕ → C(ℝ≥0,ℝ)) (i : ℕ) := p (k-q+i)
  have mS : Measurable S := Measurable.of_eval fun i ↦ measurable_pi_apply (k-q+i)
  have hS : μ.map S = μ := map_brownianMelonDriverLaw_shiftRank (k-q)
  have hRead : brownianMelonDriverBottomSweepFrontier k q T = brownianMelonDriverBottomSweepFrontier q q T ∘ S := by
    funext p
    let f := brownianMelonDriverLines p
    let F := brownianMelonDriverLines (S p)
    simp only [brownianMelonDriverBottomSweepFrontier,Function.comp_apply,Nat.sub_self]
    change lineEnsembleLastPassage f (k-q) q 0 T-lineEnsembleLastPassage f k 0 0 T =
      lineEnsembleLastPassage F 0 q 0 T-lineEnsembleLastPassage F q 0 0 T
    rw [lineEnsembleLastPassage_reindex_rank f (k-q) q hT.le,
      lineEnsembleLastPassage_zero f k hT.le,lineEnsembleLastPassage_zero F q hT.le]
    have h : k-q+q = k := by omega
    simp only [F,S,brownianMelonDriverLines,ContinuousMap.coe_mk,h]
    rfl
  rw [hRead,← Measure.map_map (measurable_brownianMelonDriverBottomSweepFrontier q q T) mS,hS]
  let c : ℝ≥0 := (√T).toNNReal
  have hc : 0 < c := Real.toNNReal_pos.mpr (sqrt_pos.mpr hT)
  have hC : (c:ℝ) = √T := Real.coe_toNNReal _ (sqrt_nonneg _)
  have hT' : (c:ℝ)^2*1 = T := by rw [hC,sq_sqrt hT.le,mul_one]
  let U (p : ℕ → C(ℝ≥0,ℝ)) (i : ℕ) := scaledBrownianPath c (p i)
  have mU : Measurable U := Measurable.of_eval fun i ↦ (measurable_scaledBrownianPath c).comp (measurable_pi_apply i)
  have hU : μ.map U = μ := map_brownianMelonDriverLaw_scale c hc
  have hPoint (p : ℕ → C(ℝ≥0,ℝ)) :
      brownianMelonDriverBottomSweepFrontier q q 1 (U p) =
        (c:ℝ)⁻¹*brownianMelonDriverBottomSweepFrontier q q T p := by
    let f := brownianMelonDriverLines p
    let F := brownianMelonDriverLines (U p)
    simp only [brownianMelonDriverBottomSweepFrontier,Nat.sub_self]
    change lineEnsembleLastPassage F 0 q 0 1-lineEnsembleLastPassage F q 0 0 1 =
      (c:ℝ)⁻¹*(lineEnsembleLastPassage f 0 q 0 T-lineEnsembleLastPassage f q 0 0 T)
    rw [brownianMelonLastPassage_scaledPath p q hc zero_le_one,hT',
      lineEnsembleLastPassage_reindex_rank F q 0 zero_le_one,
      lineEnsembleLastPassage_reindex_rank f q 0 hT.le]
    change (c:ℝ)⁻¹*lineEnsembleLastPassage f 0 q 0 T-
      lineEnsembleLastPassage (brownianMelonDriverLines (fun i ↦ scaledBrownianPath c (p (q+i)))) 0 0 0 1 = _
    rw [brownianMelonLastPassage_scaledPath (fun i ↦ p (q+i)) 0 hc zero_le_one,hT',mul_sub]
    have hEq : brownianMelonDriverLines (fun i ↦ p (q+i)) = fun i ↦ f (q+i) := by
      funext i
      rfl
    rw [hEq]
  let F (p : ℕ → C(ℝ≥0,ℝ)) := √T*brownianMelonDriverBottomSweepFrontier q q 1 p
  have mF : Measurable F := (measurable_brownianMelonDriverBottomSweepFrontier q q 1).const_mul _
  have hComp : F ∘ U = brownianMelonDriverBottomSweepFrontier q q T := by
    funext p
    change √T*brownianMelonDriverBottomSweepFrontier q q 1 (U p) = _
    rw [hPoint,← hC,mul_inv_cancel_left₀ (NNReal.coe_pos.mpr hc).ne']
  change μ.map (brownianMelonDriverBottomSweepFrontier q q T) = μ.map F
  rw [← hComp,← Measure.map_map mF mU,hU]

/-- A fixed finite bottom frontier is negligible on any scale growing
faster than the square root of Brownian time. -/
theorem tendsto_measure_brownianMelonDriverBottomSweepFrontier_ge_zero
    (q : ℕ) {k : ℕ → ℕ} {T a : ℕ → ℝ} (hK : ∀ᶠ d in atTop, q ≤ k d)
    (hT : ∀ᶠ d in atTop, 0 < T d) (ha : Tendsto (fun d ↦ a d/√(T d)) atTop atTop) :
    Tendsto (fun d ↦ brownianMelonDriverLaw {p | a d ≤ brownianMelonDriverBottomSweepFrontier (k d) q (T d) p})
      atTop (𝓝 0) := by
  let μ := brownianMelonDriverLaw
  let F := brownianMelonDriverBottomSweepFrontier q q 1
  let ν := μ.map F
  have mF : Measurable F := measurable_brownianMelonDriverBottomSweepFrontier q q 1
  have hp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).mpr inferInstance
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨A,hA⟩ := exists_eventually_measure_abs_ge_le_of_weakLimit
    (tendsto_const_nhds (x := ν.toProbabilityMeasure)) hε
  have hA' : ν {z : ℝ | (A:ℝ) ≤ |z|} ≤ ε := hA.exists.choose_spec
  filter_upwards [hK,hT,ha.eventually_ge_atTop A] with d hk ht hd
  let J := Ici (a d)
  change μ (brownianMelonDriverBottomSweepFrontier (k d) q (T d) ⁻¹' J) ≤ ε
  rw [← Measure.map_apply (measurable_brownianMelonDriverBottomSweepFrontier (k d) q (T d)) measurableSet_Ici,
    map_brownianMelonDriverBottomSweepFrontier_scale hk ht]
  change (μ.map ((fun z : ℝ ↦ √(T d)*z) ∘ F)) J ≤ ε
  rw [← Measure.map_map (measurable_const_mul _) mF,Measure.map_apply (measurable_const_mul _) measurableSet_Ici]
  refine (measure_mono (t := {z : ℝ | (A:ℝ) ≤ |z|}) ?_).trans hA'
  intro z hz
  change a d ≤ √(T d)*z at hz
  exact hd.trans (((div_le_iff₀ (sqrt_pos.mpr ht)).mpr (by rw [mul_comm]; exact hz)).trans (le_abs_self _))

end HalfSpaceKPZ.Polymer
