import SixVertexJams.BrownianGibbsKernel
import SixVertexJams.BrownianBlockAcceptance
import Mathlib.MeasureTheory.Measure.GiryMonad

namespace SixVertexJams.LineEnsemble

open Set Filter MeasureTheory
open scoped ENNReal

noncomputable section

/-- An evaluation visible outside the open resampling region. -/
def ExteriorIndex (k m : ℕ) (a b : ℝ) :=
  {p : ℕ × ℝ // ¬ (p.1 ∈ Icc k (k + m) ∧ p.2 ∈ Ioo a b)}

def exteriorEvaluations {k m : ℕ} {a b : ℝ} (I : Finset (ExteriorIndex k m a b))
    (L : Ensemble) : I → ℝ := fun i => L i.val.val.1 i.val.val.2

theorem exterior_measurable_evaluations {k m : ℕ} {a b : ℝ}
    (I : Finset (ExteriorIndex k m a b)) :
    Measurable[exteriorSigma k m a b, inferInstance] (exteriorEvaluations I) := by
  letI : MeasurableSpace Ensemble := exteriorSigma k m a b
  exact Measurable.of_eval (fun i => exterior_measurable_eval a b k m _ _ i.val.property)

def exteriorCylinders (k m : ℕ) (a b : ℝ) : Set (Set Ensemble) :=
  {E | ∃ (I : Finset (ExteriorIndex k m a b)) (F : Set (I → ℝ)),
      MeasurableSet F ∧ exteriorEvaluations I ⁻¹' F = E}

private theorem exteriorCylinders_univ (a b : ℝ) (k m : ℕ) :
    univ ∈ exteriorCylinders k m a b :=
  ⟨∅, univ, MeasurableSet.univ, preimage_univ⟩

private theorem isPiSystem_exteriorCylinders (a b : ℝ) (k m : ℕ) :
    IsPiSystem (exteriorCylinders k m a b) := by
  classical
  rintro _ ⟨I, F, hF, rfl⟩ _ ⟨J, G, hG, rfl⟩ _
  let rI : ((I ∪ J : Finset (ExteriorIndex k m a b)) → ℝ) → (I → ℝ) :=
    fun f i => f ⟨i.val, Finset.mem_union_left J i.property⟩
  let rJ : ((I ∪ J : Finset (ExteriorIndex k m a b)) → ℝ) → (J → ℝ) :=
    fun f j => f ⟨j.val, Finset.mem_union_right I j.property⟩
  have hI : Measurable rI := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hJ : Measurable rJ := Measurable.of_eval (fun _ => measurable_pi_apply _)
  exact ⟨I ∪ J, (rI ⁻¹' F) ∩ (rJ ⁻¹' G), (hI hF).inter (hJ hG), rfl⟩

theorem exteriorSigma_eq_generateFrom_cylinders (a b : ℝ) (k m : ℕ) :
    exteriorSigma k m a b = MeasurableSpace.generateFrom (exteriorCylinders k m a b) := by
  classical
  apply le_antisymm
  · unfold exteriorSigma
    refine iSup_le fun i => iSup_le fun t => iSup_le fun h => ?_
    rw [MeasurableSpace.comap_eq_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨E, hE, rfl⟩
    let p : ExteriorIndex k m a b := ⟨(i, t), h⟩
    let I : Finset (ExteriorIndex k m a b) := {p}
    let j : I := ⟨p, Finset.mem_singleton_self p⟩
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨I, Function.eval j ⁻¹' E, measurable_pi_apply j hE, rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨I, E, hE, rfl⟩
    exact exterior_measurable_evaluations I hE

theorem exterior_measurable_avoidanceBlockKernel (diffusion a b : ℝ) (k m : ℕ) :
    Measurable[exteriorSigma k m a b, inferInstance] (avoidanceBlockMeasure diffusion a b k m) := by
  letI : MeasurableSpace Ensemble := exteriorSigma k m a b
  exact Measure.measurable_of_measurable_coe _ fun F hF =>
    exterior_measurable_avoidanceBlockMeasure diffusion a b k m F hF

/-- It suffices to establish the integrated Brownian resampling identity for
finite exterior cylinders. All measurable exterior events then follow. -/
theorem hasBrownianGibbs_of_exterior_cylinders {diffusion : ℝ} {μ : Measure Ensemble}
    [IsFiniteMeasure μ] (hd : 0 < diffusion) (hOrder : ∀ᵐ L ∂μ, StrictlyOrdered L)
    (hCylinder : ∀ (a b : ℝ) (k m : ℕ), a < b → ∀ E ∈ exteriorCylinders k m a b,
      ∀ F : Set (Block m), MeasurableSet F →
      μ (E ∩ extractBlock a b k m ⁻¹' F) = ∫⁻ L in E, avoidanceBlockMeasure diffusion a b k m L F ∂μ) :
    HasBrownianGibbs diffusion μ := by
  refine ⟨hd, hOrder, fun a b k m hab => ⟨?_, fun F hF => ⟨?_, ?_⟩⟩⟩
  · filter_upwards [hOrder] with L hL
    exact blockBridgeMeasure_acceptance_pos hd hab k m L hL
  · exact exterior_measurable_avoidanceBlockMeasure diffusion a b k m F hF
  · intro E hE
    let σ := exteriorSigma k m a b
    have hσ : σ ≤ (MeasurableSpace.pi : MeasurableSpace Ensemble) := exteriorSigma_le k m a b
    let A := extractBlock a b k m ⁻¹' F
    let w (L : Ensemble) := avoidanceBlockMeasure diffusion a b k m L F
    let m₁ := μ.restrict A
    let m₂ := μ.withDensity w
    have heq (G : Set Ensemble) (hG : MeasurableSet[σ] G) :
        m₁ G = m₂ G ↔ μ (G ∩ A) = ∫⁻ L in G, w L ∂μ := by
      rw [show m₁ G = μ (G ∩ A) from Measure.restrict_apply (hσ _ hG),
        show m₂ G = ∫⁻ L in G, w L ∂μ from withDensity_apply _ (hσ _ hG)]
    haveI : IsFiniteMeasure (m₁.trim hσ) := inferInstance
    have hTrim : m₁.trim hσ = m₂.trim hσ := by
      apply ext_of_generate_finite (exteriorCylinders k m a b)
        (exteriorSigma_eq_generateFrom_cylinders a b k m) (isPiSystem_exteriorCylinders a b k m)
      · intro G hG
        have hM : MeasurableSet[σ] G := by
          obtain ⟨I, B, hB, rfl⟩ := hG
          exact exterior_measurable_evaluations I hB
        rw [trim_measurableSet_eq hσ hM, trim_measurableSet_eq hσ hM]
        exact (heq G hM).mpr (hCylinder a b k m hab G hG F hF)
      · rw [trim_measurableSet_eq hσ MeasurableSet.univ, trim_measurableSet_eq hσ MeasurableSet.univ]
        exact (heq univ MeasurableSet.univ).mpr (hCylinder a b k m hab univ (exteriorCylinders_univ a b k m) F hF)
    apply (heq E hE).mp
    have hh := congrArg (fun u : @Measure Ensemble σ => u E) hTrim
    change (m₁.trim hσ) E = (m₂.trim hσ) E at hh
    rwa [trim_measurableSet_eq hσ hE, trim_measurableSet_eq hσ hE] at hh

end

end SixVertexJams.LineEnsemble
