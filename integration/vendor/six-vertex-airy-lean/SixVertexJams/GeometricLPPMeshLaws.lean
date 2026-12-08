import SixVertexJams.GeometricLPPBoundaryFDD
import SixVertexJams.GeometricExitMeshComparison
import SixVertexJams.AiryBrownianCompactMaximum

/-!
# Independent boundary and bulk observation laws
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory Probe Brownian LineEnsemble
open scoped ENNReal Topology

noncomputable section

def diagonalBulkParameter (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q * ENNReal.ofReal q

theorem diagonalBulkParameter_lt_one {q : ℝ} (h₁ : q < 1) : diagonalBulkParameter q < 1 := by
  have hQ := ENNReal.ofReal_lt_one.mpr h₁
  exact (mul_le_of_le_one_right' hQ.le).trans_lt hQ

def geometricBulkObservationLaw {ι : Type*} [Fintype ι]
    (q : ℝ) (h₁ : q < 1) {n : ℕ} (a : ι → AxisEntrance n n) : ProbabilityMeasure (ι → ℝ) :=
  let d := diagonalBulkParameter q
  haveI := isProbabilityMeasure_geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter_lt_one h₁)
  ⟨(geometricBulkLaw (n+1) (n+1) d).map (fun w i => centeredExitBulk q w (a i)),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

def limitingBulkObservationLaw {ι : Type*} [Fintype ι] (A : ProbabilityMeasure Ensemble) (t : ι → ℝ) :
    ProbabilityMeasure (ι → ℝ) :=
  let f (L : Ensemble) (i : ι) := L 0 (t i) - (t i)^2
  have h : Continuous f := continuous_pi fun _ =>
    ((continuous_eval_const _).comp (continuous_apply 0)).sub continuous_const
  A.map h.measurable.aemeasurable

def meshTotal {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) (z : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => z.1 i + c * z.2 i)

theorem continuous_meshTotal {ι : Type*} [Fintype ι] [Nonempty ι] :
    Continuous (fun z : ℝ × ((ι → ℝ) × (ι → ℝ)) => meshTotal z.1 z.2) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).add
      (continuous_fst.mul ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))

def meshTotalLaw {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ)
    (B D : ProbabilityMeasure (ι → ℝ)) : ProbabilityMeasure ℝ :=
  let f (z : (ι → ℝ) × (ι → ℝ)) := meshTotal c z
  have hf : Continuous f := continuous_meshTotal.comp (continuous_const.prodMk continuous_id)
  (B.prod D).map hf.measurable.aemeasurable

theorem tendsto_meshTotalLaw {ι : Type*} [Fintype ι] [Nonempty ι]
    {Bs Ds : ℕ → ProbabilityMeasure (ι → ℝ)} {B D : ProbabilityMeasure (ι → ℝ)}
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    (hB : Tendsto Bs atTop (𝓝 B)) (hD : Tendsto Ds atTop (𝓝 D)) :
    Tendsto (fun n => meshTotalLaw (c n) (Bs n) (Ds n)) atTop
      (𝓝 (meshTotalLaw c₀ B D)) := by
  have hBD := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hB.prodMk_nhds hD)
  have hC := continuous_pointLaw.continuousAt.tendsto.comp hc
  have hPair := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hC.prodMk_nhds hBD)
  have hMap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPair continuous_meshTotal
  have he (s : ℝ) (b d : ProbabilityMeasure (ι → ℝ)) :
      ((pointLaw s).prod (b.prod d)).map continuous_meshTotal.measurable.aemeasurable =
        meshTotalLaw s b d := by
    apply Subtype.ext
    change ((Measure.dirac s).prod ((b : Measure (ι → ℝ)).prod (d : Measure (ι → ℝ)))).map _ = _
    rw [Measure.dirac_prod, Measure.map_map continuous_meshTotal.measurable measurable_prodMk_left]
    rfl
  rw [he c₀ B D] at hMap
  exact hMap.congr (fun n => he (c n) (Bs n) (Ds n))

def criticalRectangleLaw (q : ℝ) (hq : 0 < q) (h₁ : q < 1) (rL rR : ℝ) (n : ℕ) :
    ProbabilityMeasure (Rectangle (n+1) (n+1)) :=
  let p := criticalBoundaryParameter q rL (n+1)
  let v := criticalBoundaryParameter q rR (n+1)
  let d := diagonalBulkParameter q
  ⟨rectangleLaw (n+1) (n+1) p v d, isProbabilityMeasure_rectangleLaw _ _ _ _ _
    (criticalBoundaryParameter_lt_one hq h₁ rL (n+1))
    (criticalBoundaryParameter_lt_one hq h₁ rR (n+1)) (diagonalBulkParameter_lt_one h₁)⟩

theorem criticalRectangleLaw_group_boundaries (q : ℝ) (hq : 0 < q) (h₁ : q < 1)
    (rL rR : ℝ) (n : ℕ) :
    (criticalRectangleLaw q hq h₁ rL rR n : Measure (Rectangle (n+1) (n+1))).map
      (MeasurableEquiv.prodAssoc.symm :
        Rectangle (n+1) (n+1) ≃ᵐ (((Fin (n+1) → ℕ) × (Fin (n+1) → ℕ)) ×
          (Fin (n+1) → Fin (n+1) → ℕ))) =
      ((criticalBoundaryPairLaw q hq h₁ rL rR (n+1) (n+1)).toMeasure.prod
        (geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter q))) := by
  let p := criticalBoundaryParameter q rL (n+1)
  let v := criticalBoundaryParameter q rR (n+1)
  let d := diagonalBulkParameter q
  let hP := criticalBoundaryParameter_lt_one hq h₁ rL (n+1)
  let hV := criticalBoundaryParameter_lt_one hq h₁ rR (n+1)
  let hD := diagonalBulkParameter_lt_one h₁
  haveI := isProbabilityMeasure_geometricVectorLaw (n+1) hP
  haveI := isProbabilityMeasure_geometricVectorLaw (n+1) hV
  haveI := isProbabilityMeasure_geometricBulkLaw (n+1) (n+1) hD
  change (rectangleLaw _ _ p v d).map _ = _
  rw [rectangleLaw_eq_prod _ _ hP hV hD]
  exact (measurePreserving_prodAssoc
    (geometricVectorLaw (n+1) p) (geometricVectorLaw (n+1) v)
    (geometricBulkLaw (n+1) (n+1) d)).symm.map_eq

/-- Actual observation maxima in the ordinary square, expressed as the
sum of the independent boundary and bulk vectors. -/
theorem criticalRectangleLaw_map_meshTotal {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : ℝ) (hq : 0 < q) (h₁ : q < 1) (rL rR : ℝ)
    {n : ℕ} (a : ι → AxisEntrance n n) :
    (criticalRectangleLaw q hq h₁ rL rR n : Measure (Rectangle (n+1) (n+1))).map
      (fun x => Finset.univ.sup' Finset.univ_nonempty (fun i => centeredExitScore q x (a i))) =
      (meshTotalLaw 1 (boundaryObservationLaw q hq h₁ rL rR a)
        (geometricBulkObservationLaw q h₁ a) : Measure ℝ) := by
  let F (w : (Fin (n+1) → ℕ) × (Fin (n+1) → ℕ)) (i : ι) := centeredExitBoundary q w.1 w.2 (a i)
  let G (w : Fin (n+1) → Fin (n+1) → ℕ) (i : ι) := centeredExitBulk q w (a i)
  let H := meshTotal (ι := ι) 1
  have hH : Measurable H := (continuous_meshTotal.comp (continuous_const.prodMk continuous_id)).measurable
  let u := (MeasurableEquiv.prodAssoc :
    (((Fin (n+1) → ℕ) × (Fin (n+1) → ℕ)) × (Fin (n+1) → Fin (n+1) → ℕ))
      ≃ᵐ Rectangle (n+1) (n+1))
  let f (x : Rectangle (n+1) (n+1)) :=
    Finset.univ.sup' Finset.univ_nonempty (fun i => centeredExitScore q x (a i))
  change Measure.map f _ = _
  rw [show f = (f ∘ u) ∘ u.symm by ext x; simp [u, Function.comp_def],
    ← Measure.map_map (measurable_of_countable (f ∘ u)) u.symm.measurable,
    criticalRectangleLaw_group_boundaries]
  change Measure.map _ _ = (((criticalBoundaryPairLaw q hq h₁ rL rR (n+1) (n+1)).toMeasure.map F).prod
    ((geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter q)).map G)).map H
  rw [Measure.map_prod_map _ _ (measurable_of_countable F) (measurable_of_countable G),
    Measure.map_map hH ((measurable_of_countable F).prodMap (measurable_of_countable G))]
  congr 1
  funext x
  change (Finset.univ.sup' Finset.univ_nonempty
    (fun i => centeredExitBoundary q x.1.1 x.1.2 (a i) + centeredExitBulk q x.2 (a i))) =
    Finset.univ.sup' Finset.univ_nonempty (fun i => F x.1 i + 1 * G x.2 i)
  simp only [one_mul, F, G]

end

end SixVertexJams.GeometricLPP
