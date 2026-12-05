module

public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetTightness
public import HalfSpaceKPZ.Polymer.LandscapeFixedCutLaw
public import HalfSpaceKPZ.Probability.PathLaws
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Identification of the unit sheet from finite laws on a rational grid -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Evaluate a continuous field on a finite or countable vector of points. -/
@[expose] def landscapeVectorEval {D : Type*} [TopologicalSpace D] {ι : Type*} (x : ι → D)
    (F : C(D,ℝ)) : ι → ℝ := fun i => F (x i)

theorem continuous_landscapeVectorEval {D : Type*} [TopologicalSpace D] {ι : Type*} (x : ι → D) :
    Continuous (landscapeVectorEval x) := continuous_pi (fun i => continuous_eval_const (x i))

/-- Finite evaluation laws at points in any dense range determine a
continuous field law. -/
theorem measure_eq_of_map_landscapeVectorEval_dense_eq
    {D Q : Type*} [TopologicalSpace D] [SecondCountableTopology D] [LocallyCompactSpace D]
    [FirstCountableTopology D] (d : Q → D) (hd : DenseRange d) (μ ν : ProbabilityMeasure C(D,ℝ))
    (h : ∀ (k : ℕ) (x : Fin k → Q),
      μ.map (landscapeVectorEval (d ∘ x)) =
        ν.map (landscapeVectorEval (d ∘ x))) : μ = ν := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_map_finset_eval_eq
  intro s
  let k := s.card
  let e : s ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  have happrox (i : Fin k) : ∃ x : ℕ → Q, Tendsto (d ∘ x) atTop (𝓝 ((e.symm i).val : D)) := by
    obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (hd (e.symm i).val)
    choose w hw using hv
    exact ⟨w,ht.congr (fun n => (hw n).symm)⟩
  choose x hx using happrox
  let E (n : ℕ) := landscapeVectorEval (fun i => d (x i n))
  let F := landscapeVectorEval (fun i : Fin k => (e.symm i).val)
  have hLim (ρ : ProbabilityMeasure C(D,ℝ)) :
      TendstoInDistribution E atTop F (fun _ => (ρ : Measure C(D,ℝ))) (ρ : Measure C(D,ℝ)) := by
    refine tendstoInDistribution_of_ae_tendsto (fun n => (continuous_landscapeVectorEval _).measurable.aemeasurable)
      (continuous_landscapeVectorEval _).measurable.aemeasurable (Eventually.of_forall fun f => ?_)
    apply tendsto_pi_nhds.mpr
    intro i
    exact f.continuous.continuousAt.tendsto.comp (hx i)
  have hEq : (μ : Measure C(D,ℝ)).map F = (ν : Measure C(D,ℝ)).map F := by
    have heq (n : ℕ) : ((μ : Measure C(D,ℝ)).map (E n)).toProbabilityMeasure =
        ((ν : Measure C(D,ℝ)).map (E n)).toProbabilityMeasure := h k (fun i => x i n)
    have hν := (hLim ν).tendsto.congr (fun n => (heq n).symm)
    exact congrArg (fun p : ProbabilityMeasure (Fin k → ℝ) => (p : Measure (Fin k → ℝ)))
      (tendsto_nhds_unique (hLim μ).tendsto hν)
  let R (v : Fin k → ℝ) (i : s) := v (e i)
  have mR : Measurable R := Measurable.of_eval (fun i => measurable_pi_apply (e i))
  have hR : (fun f : C(D,ℝ) => s.restrict (⇑f)) = R ∘ F := by
    funext f i
    change f i.val = f (e.symm (e i)).val
    rw [e.symm_apply_apply]
  rw [hR,← Measure.map_map mR (continuous_landscapeVectorEval _).measurable,
    ← Measure.map_map mR (continuous_landscapeVectorEval _).measurable,hEq]

/-- Tightness and the convergence of finite vectors at dense test points
imply compact-open weak convergence. -/
theorem tendsto_pathLaw_of_isTightMeasureSet_of_denseVectorEval_tendsto
    {D Q J : Type*} [TopologicalSpace D] [SecondCountableTopology D] [LocallyCompactSpace D]
    [FirstCountableTopology D] {l : Filter J} (d : Q → D) (hd : DenseRange d)
    {μ : J → ProbabilityMeasure C(D,ℝ)} {ν : ProbabilityMeasure C(D,ℝ)}
    (hT : IsTightMeasureSet (range fun j => (μ j : Measure C(D,ℝ))))
    (h : ∀ (k : ℕ) (x : Fin k → Q), Tendsto
      (fun j => (μ j).map (landscapeVectorEval (d ∘ x))) l
      (𝓝 (ν.map (landscapeVectorEval (d ∘ x))))) :
    Tendsto μ l (𝓝 ν) := by
  obtain rfl | _ := l.eq_or_neBot
  · exact tendsto_bot
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hT using 1
    ext ρ
    constructor
    · rintro ⟨q,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨μ j,mem_range_self j,rfl⟩
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have hmem : Filter.map μ (U : Filter J) ≤ 𝓟 (range μ) :=
    le_principal_iff.mpr (mem_map.2 (Eventually.of_forall fun j => mem_range_self j))
  obtain ⟨ν',_,hν' : Tendsto μ _ _⟩ := hc.ultrafilter_le_nhds (U.map μ)
    (hmem.trans (monotone_principal subset_closure))
  have hEq : ν' = ν := by
    apply measure_eq_of_map_landscapeVectorEval_dense_eq d hd
    intro k x
    exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν' hν' (continuous_landscapeVectorEval _))
      ((h k x).comp hU)
  exact hEq ▸ hν'

/-- The canonical inclusion of the rational spatial grid. -/
@[expose] def landscapeRationalPoint (q : ℚ × ℚ) : ℝ × ℝ := (q.1,q.2)

/-- The exact finite-dimensional identification needed on the rational
grid, stated directly for the normalized actual full-space SHE. -/
@[expose] def LandscapeUnitSheetRationalLimit (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) : Prop :=
  ∀ (T : ℕ → ℝ) (hT : ∀ n, 0 < T n), Tendsto T atTop atTop →
    ∀ (k : ℕ) (q : Fin k → ℚ × ℚ),
      TendstoInDistribution (fun n ω i =>
        let x := landscapeRationalPoint (q i)
        landscapeSHEHeight Z (hT n) ⟨((x.1,0),(x.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
        atTop (landscapeVectorEval (landscapeRationalPoint ∘ q)) (fun _ => whiteNoiseLaw)
        (σ : Measure C(ℝ × ℝ,ℝ))

/-- The scalar crossover provides tightness. Rational finite-dimensional
identification with a prescribed sheet then suffices for SHEET. -/
theorem landscapeUnitSheetLimit_of_crossoverLaw_and_rationalLimit
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hRat : LandscapeUnitSheetRationalLimit Z σ) : LandscapeUnitSheetLimit Z σ := by
  intro T hT hScale Y mY hY
  have hTight := isTightMeasureSet_landscapeUnitSheet_of_crossoverLaw Z mZ hLaw T hT hScale Y hY
  have hre (n : ℕ) : IsProbabilityMeasure (whiteNoiseLaw.map (Y n)) :=
    (Measure.isProbabilityMeasure_map_iff (mY n).aemeasurable).2 inferInstance
  let p (n : ℕ) : ProbabilityMeasure C(ℝ × ℝ,ℝ) := (whiteNoiseLaw.map (Y n)).toProbabilityMeasure
  have hP : IsTightMeasureSet (range fun n => (p n : Measure C(ℝ × ℝ,ℝ))) := by
    simpa only [p,Measure.coe_toProbabilityMeasure] using hTight
  have hd : DenseRange landscapeRationalPoint := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  refine ⟨fun n => (mY n).aemeasurable,measurable_id.aemeasurable,?_⟩
  have hConv : Tendsto p atTop (𝓝 σ) :=
    tendsto_pathLaw_of_isTightMeasureSet_of_denseVectorEval_tendsto landscapeRationalPoint hd hP ?_
  · simpa only [p,Measure.map_id,ProbabilityMeasure.toProbabilityMeasure_coe] using hConv
  intro k q
  let E := landscapeVectorEval (landscapeRationalPoint ∘ q)
  have hE : Continuous E := continuous_landscapeVectorEval _
  have hf : TendstoInDistribution (fun n => E ∘ Y n) atTop E (fun _ => whiteNoiseLaw)
      (σ : Measure C(ℝ × ℝ,ℝ)) := by
    apply (hRat T hT hScale k q).congr (fun n => ?_) EventuallyEq.rfl
    filter_upwards [hY n] with ω hω
    funext i
    exact (hω (landscapeRationalPoint (q i))).symm
  refine hf.tendsto.congr (fun n => ?_)
  apply Subtype.ext
  change (whiteNoiseLaw.map (E ∘ Y n)) = (whiteNoiseLaw.map (Y n)).map E
  rw [Measure.map_map hE.measurable (mY n)]

end HalfSpaceKPZ.Polymer
