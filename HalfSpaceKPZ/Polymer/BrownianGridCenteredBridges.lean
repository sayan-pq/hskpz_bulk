module

public import HalfSpaceKPZ.Polymer.BrownianChamberDisintegration
public import HalfSpaceKPZ.Probability.BrownianPinnedResidual
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Independent centered bridge paths on adjacent Brownian grid intervals -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

variable {m : ℕ}

/-- The centered path on a grid interval, with the time origin its left endpoint. -/
@[expose] def gridCenteredBrownianSegment (τ : Fin (m+1) → ℝ≥0) (j : Fin m) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  continuousCenteredBrownianBridge (τ j.succ-τ j.castSucc) (shiftedBrownianPath (τ j.castSucc) p)

theorem measurable_gridCenteredBrownianSegment (τ : Fin (m+1) → ℝ≥0) (j : Fin m) :
    Measurable (gridCenteredBrownianSegment τ j) :=
  (measurable_continuousCenteredBrownianBridge _).comp (measurable_shiftedBrownianPath _)

private def gridSegmentTime (τ : Fin (m+1) → ℝ≥0) (j : Fin m) (u : ℝ≥0) : ℝ≥0 :=
  τ j.castSucc+min u (τ j.succ-τ j.castSucc)

private theorem gridSegmentTime_mem_Icc (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ)
    (j : Fin m) (u : ℝ≥0) : gridSegmentTime τ j u ∈ Icc (τ j.castSucc) (τ j.succ) := by
  have hle : τ j.castSucc ≤ τ j.succ := hτ.monotone (Fin.castSucc_le_succ j)
  refine ⟨le_self_add,?_⟩
  calc
    gridSegmentTime τ j u ≤ τ j.castSucc+(τ j.succ-τ j.castSucc) := by
      unfold gridSegmentTime
      gcongr
      exact min_le_right _ _
    _ = τ j.succ := add_tsub_cancel_of_le hle

private theorem gridCenteredBrownianSegment_eval (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ)
    (j : Fin m) (p : C(ℝ≥0,ℝ)) (u : ℝ≥0) : gridCenteredBrownianSegment τ j p u =
      brownianAffineResidual (τ j.castSucc) (τ j.succ) (gridSegmentTime τ j u) p := by
  let a := τ j.castSucc
  let b := τ j.succ
  have hab : a ≤ b := (hτ Fin.castSucc_lt_succ).le
  have hTime : τ j.castSucc+(τ j.succ-τ j.castSucc) = τ j.succ := add_tsub_cancel_of_le hab
  simp only [gridCenteredBrownianSegment,continuousCenteredBrownianBridge,shiftedBrownianPath,
    ContinuousMap.coe_mk,brownianAffineResidual,gridSegmentTime,NNReal.coe_add,add_sub_cancel_left,hTime]
  rw [NNReal.coe_sub hab]
  ring

private theorem covariance_centeredSegments_zero (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ)
    {i j : Fin m} (hij : i ≠ j) (u v : ℝ≥0) :
    cov[(fun p ↦ gridCenteredBrownianSegment τ i p u),
      (fun p ↦ gridCenteredBrownianSegment τ j p v); brownianPathLaw] = 0 := by
  let a := τ i.castSucc
  let b := τ i.succ
  let s := gridSegmentTime τ i u
  let c := τ j.castSucc
  let d := τ j.succ
  let t := gridSegmentTime τ j v
  let θ := ((t:ℝ)-(c:ℝ))/((d:ℝ)-(c:ℝ))
  let X := brownianAffineResidual a b s
  let Y (r : ℝ≥0) (p : C(ℝ≥0,ℝ)) := p r
  have hs : s ∈ Icc a b := gridSegmentTime_mem_Icc τ hτ i u
  have ht : t ∈ Icc c d := gridSegmentTime_mem_Icc τ hτ j v
  have ha : a < b := hτ Fin.castSucc_lt_succ
  have hd : c ≤ d := hτ.monotone (Fin.castSucc_le_succ j)
  have hOutside (w : ℝ≥0) (hw : w ∈ Icc c d) : w ≤ a ∨ b ≤ w := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inr ((hτ.monotone (Fin.succ_le_castSucc_iff.mpr h)).trans hw.1)
    · exact Or.inl (hw.2.trans (hτ.monotone (Fin.succ_le_castSucc_iff.mpr h)))
  have hCov (w : ℝ≥0) (hw : w ∈ Icc c d) : cov[X,Y w;brownianPathLaw] = 0 :=
    covariance_brownianAffineResidual_zero ha hs.1 hs.2 (hOutside w hw)
  have h₂ (w : ℝ≥0) : MemLp (Y w) 2 brownianPathLaw :=
    (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval w).memLp_two
  have iX : MemLp X 2 brownianPathLaw :=
    ((h₂ s).sub ((h₂ a).const_mul _)).sub ((h₂ b).const_mul _)
  simp_rw [gridCenteredBrownianSegment_eval τ hτ]
  change cov[X,((Y t - fun p ↦ (1-θ)*Y c p) - fun p ↦ θ*Y d p);brownianPathLaw] = 0
  rw [covariance_sub_right iX ((h₂ t).sub ((h₂ c).const_mul (1-θ))) ((h₂ d).const_mul θ),
    covariance_sub_right iX (h₂ t) ((h₂ c).const_mul (1-θ)),covariance_const_mul_right,
    covariance_const_mul_right,hCov t ht,hCov c ⟨le_rfl,hd⟩,hCov d ⟨hd,le_rfl⟩]
  ring

private theorem comap_continuousMap_eval_all :
    MeasurableSpace.comap ((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) inferInstance =
      (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) := by
  change MeasurableSpace.comap ((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) MeasurableSpace.pi =
    ContinuousMap.measurableSpace
  rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup,ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.comap_comp,Function.comp_def]

/-- Centered bridge paths in distinct intervals of an increasing grid are independent. -/
theorem iIndepFun_gridCenteredBrownianSegment (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ) :
    iIndepFun (gridCenteredBrownianSegment τ) brownianPathLaw := by
  let X (j : Fin m) (s : ℝ≥0) (p : C(ℝ≥0,ℝ)) := gridCenteredBrownianSegment τ j p s
  have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  have hG : IsGaussianProcess (fun (q : (j : Fin m) × ℝ≥0) ↦ X q.1 q.2) brownianPathLaw := by
    classical
    apply hB.isGaussianProcess.of_isGaussianProcess
    intro q
    let a := τ q.1.castSucc
    let b := τ q.1.succ
    let s := gridSegmentTime τ q.1 q.2
    let θ := ((s:ℝ)-(a:ℝ))/((b:ℝ)-(a:ℝ))
    refine ⟨{s,a,b},
      { toFun := fun f ↦ f ⟨s,by simp⟩-(1-θ)*f ⟨a,by simp⟩-θ*f ⟨b,by simp⟩
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun c x ↦ by simp; ring }, ?_⟩
    intro p
    exact gridCenteredBrownianSegment_eval τ hτ _ _ _
  have mX (j : Fin m) (s : ℝ≥0) : Measurable (X j s) :=
    (ContinuousMap.measurable_eval s).comp (measurable_gridCenteredBrownianSegment τ j)
  have h := hG.iIndepFun_of_covariance_eq_zero (fun j s ↦ (mX j s).aemeasurable)
    (fun i j hij u v ↦ covariance_centeredSegments_zero τ hτ hij u v)
  change iIndepFun (fun j ↦ ((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) ∘ gridCenteredBrownianSegment τ j) brownianPathLaw at h
  unfold iIndepFun ProbabilityTheory.Kernel.iIndepFun at h ⊢
  simpa only [← MeasurableSpace.comap_comp,comap_continuousMap_eval_all] using h

/-- Every centered segment is independent of the common vector of all knot values. -/
theorem indepFun_gridCenteredBrownianSegments_knots (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ) :
    IndepFun (fun p j ↦ gridCenteredBrownianSegment τ j p)
      (fun (p : C(ℝ≥0,ℝ)) i ↦ p (τ i)) brownianPathLaw := by
  let G (p : C(ℝ≥0,ℝ)) (j : Fin m) := gridCenteredBrownianSegment τ j p
  let C (v : Fin m → C(ℝ≥0,ℝ)) (s : Fin m × ℝ≥0) := v s.1 s.2
  have hC : MeasurableSpace.comap C inferInstance = (inferInstance : MeasurableSpace (Fin m → C(ℝ≥0,ℝ))) := by
    have he : (inferInstance : MeasurableSpace (Fin m → C(ℝ≥0,ℝ))) =
        ⨆ j : Fin m, MeasurableSpace.comap (fun w : Fin m → C(ℝ≥0,ℝ) ↦ w j)
          (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) := rfl
    rw [he]
    change MeasurableSpace.comap C MeasurableSpace.pi = _
    rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup]
    simp_rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    apply le_antisymm
    · apply iSup_le
      intro s
      exact le_iSup_of_le s.1 (le_iSup_of_le s.2 le_rfl)
    · refine iSup_le fun j ↦ iSup_le fun u ↦ ?_
      exact le_iSup_of_le (j,u) le_rfl
  have h := indepFun_brownianAffineResidual_grid τ hτ
    (fun s : Fin m × ℝ≥0 ↦ gridSegmentTime τ s.1 s.2) Prod.fst
    (fun s ↦ (gridSegmentTime_mem_Icc τ hτ s.1 s.2).1)
    (fun s ↦ (gridSegmentTime_mem_Icc τ hτ s.1 s.2).2)
  have hEq : (fun p s ↦ brownianAffineResidual (τ s.1.castSucc) (τ s.1.succ)
      (gridSegmentTime τ s.1 s.2) p) = C ∘ G := by
    funext p s
    exact (gridCenteredBrownianSegment_eval τ hτ _ _ _).symm
  rw [hEq] at h
  change IndepFun G _ _
  unfold IndepFun ProbabilityTheory.Kernel.IndepFun at h ⊢
  simpa only [← MeasurableSpace.comap_comp,hC] using h

/-- The joint law of the grid observations and all centered bridge pieces.
The centered pieces are independent and have the centered bridge law for
their own individual durations. -/
theorem map_brownianGrid_knots_and_centeredSegments (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ) :
    brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦ ((fun i ↦ p (τ i)),(fun j ↦ gridCenteredBrownianSegment τ j p))) =
      (brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦ fun i ↦ p (τ i))).prod
        (Measure.pi fun j ↦ brownianPathLaw.map (continuousCenteredBrownianBridge (τ j.succ-τ j.castSucc))) := by
  have mh : Measurable (fun p : C(ℝ≥0,ℝ) ↦ fun i ↦ p (τ i)) :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (τ i)
  have mg (j : Fin m) := measurable_gridCenteredBrownianSegment τ j
  have h := (indepFun_gridCenteredBrownianSegments_knots τ hτ).symm.map_prod_eq_prod_map_map mh.aemeasurable
    (Measurable.of_eval mg).aemeasurable
  rw [h,(iIndepFun_gridCenteredBrownianSegment τ hτ).map_fun_eq_pi_map (fun j ↦ (mg j).aemeasurable)]
  have hseg (j : Fin m) : brownianPathLaw.map (gridCenteredBrownianSegment τ j) =
      brownianPathLaw.map (continuousCenteredBrownianBridge (τ j.succ-τ j.castSucc)) := by
    change brownianPathLaw.map (continuousCenteredBrownianBridge _ ∘ shiftedBrownianPath _) = _
    rw [← Measure.map_map (measurable_continuousCenteredBrownianBridge _) (measurable_shiftedBrownianPath _),
      (hasLaw_shiftedBrownianPath _).map_eq]
  simp_rw [hseg]

end HalfSpaceKPZ.Polymer
