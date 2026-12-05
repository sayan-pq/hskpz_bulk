module

public import HalfSpaceKPZ.Probability.BridgeSegmentDensity

/-! # Projective bridge laws with variable endpoints -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

private theorem measurable_inhomogeneousBridgeDensity_parameter
    {E : Type*} [MeasurableSpace E] {K : E → SpaceTime → SpaceTime → ℝ≥0∞}
    (hK : Measurable (fun p : E × (SpaceTime × SpaceTime) ↦ K p.1 p.2.1 p.2.2))
    {a b : E → SpaceTime} (ha : Measurable a) (hb : Measurable b)
    {n : ℕ} (τ : Fin n → ℝ) :
    Measurable (fun p : E × (Fin n → ℝ) ↦ inhomogeneousBridgeDensity (K p.1) (a p.1) (b p.1) τ p.2) := by
  exact ((measurable_bridgeChain hK n).comp
    (measurable_fst.prodMk ((ha.comp measurable_fst).prodMk
      ((hb.comp measurable_fst).prodMk (Measurable.of_eval fun i ↦
        ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const))))).div
    (hK.comp (measurable_fst.prodMk ((ha.comp measurable_fst).prodMk (hb.comp measurable_fst))))

/-- For fixed observation dates, the product-coordinate path law depends
measurably on the kernel and endpoint parameters. -/
theorem exists_inhomogeneousBridgeProductKernel
    {E I : Type*} [MeasurableSpace E] [LinearOrder I]
    (K : E → SpaceTime → SpaceTime → ℝ≥0∞)
    (hK : Measurable (fun p : E × (SpaceTime × SpaceTime) ↦ K p.1 p.2.1 p.2.2))
    (hComp : ∀ u, ComposesInSpace (K u))
    (a b : E → SpaceTime) (ha : Measurable a) (hb : Measurable b)
    (h0 : ∀ u, K u (a u) (b u) ≠ 0) (hTop : ∀ u, K u (a u) (b u) ≠ ⊤)
    (time : I → ℝ) (htime : StrictMono time) (hbetween : ∀ u i, time i ∈ Ioo (a u).2 (b u).2) :
    ∃ P : Kernel E (I → ℝ), IsMarkovKernel P ∧
      ∀ u, IsProjectiveLimit (α := fun _ : I ↦ ℝ) (P u)
        (inhomogeneousBridgeFiniteLaw (K u) (a u) (b u) time) := by
  have hM (u : E) : Measurable (Function.uncurry (K u)) :=
    hK.comp (measurable_const.prodMk measurable_id)
  have hExist (u : E) : ∃ P : Measure (I → ℝ), IsProbabilityMeasure P ∧
      IsProjectiveLimit (α := fun _ : I ↦ ℝ) P
        (inhomogeneousBridgeFiniteLaw (K u) (a u) (b u) time) :=
    exists_projectiveLimit_inhomogeneousBridgeFiniteLaw (hComp u) (hM u) (a u) (b u)
      (h0 u) (hTop u) time htime (hbetween u)
  choose P hP using hExist
  let _ (u : E) : IsProbabilityMeasure (P u) := (hP u).1
  refine ⟨⟨P,?_⟩,⟨fun u ↦ (hP u).1⟩,fun u ↦ (hP u).2⟩
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro A hA
  obtain ⟨J,V,hV,rfl⟩ := (mem_measurableCylinders A).mp hA
  have hEval (u : E) : P u (cylinder J V) =
      inhomogeneousBridgeFiniteLaw (K u) (a u) (b u) time J V := by
    rw [cylinder, ← Measure.map_apply (J.measurable_restrict (X := fun _ : I ↦ ℝ)) hV, (hP u).2 J]
  simp only [hEval]
  exact ((Measure.measurable_coe hV).comp
    (Measure.measurable_map _ (inhomogeneousBridgeCoordinates J).measurable)).comp
      (measurable_withDensity (μ := volume)
        (measurable_inhomogeneousBridgeDensity_parameter hK ha hb
          (fun i ↦ time ((J.orderIsoOfFin rfl) i).val)))

end HalfSpaceKPZ
