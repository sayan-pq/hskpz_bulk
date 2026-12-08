import AggarwalHuang.ContinuousCouplingUpdate
import SixVertexJams.DysonZeroBridgeDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Compactly supported source limits for continuous probability mixtures

The Markov kernel is constructed from the continuous probability-valued
map.  Mixing is continuous in the source law, so a weak limit of mixtures
whose source laws stay in one compact set is itself an actual mixture
over a compactly supported limiting source law.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory SixVertexJams
open SixVertexJams.Dyson
open scoped ENNReal Topology ProbabilityTheory

noncomputable section

set_option maxHeartbeats 1000000

section ContinuousMixture

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [HasOuterApproxClosed Y]

def continuousProbabilityMixture (K : X → ProbabilityMeasure Y) (hK : Continuous K)
    (R : ProbabilityMeasure X) : ProbabilityMeasure Y :=
  mixtureProbability R (probKernel K (continuous_probMeasurable K hK))

theorem continuousProbabilityMixture_apply (K : X → ProbabilityMeasure Y) (hK : Continuous K)
    (R : ProbabilityMeasure X) {E : Set Y} (hE : MeasurableSet E) :
    (continuousProbabilityMixture K hK R : Measure Y) E =
      ∫⁻ x, (K x : Measure Y) E ∂(R : Measure X) :=
  Measure.bind_apply hE (probKernel K (continuous_probMeasurable K hK)).aemeasurable

theorem lintegral_continuousProbabilityMixture (K : X → ProbabilityMeasure Y) (hK : Continuous K)
    (R : ProbabilityMeasure X) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y ∂(continuousProbabilityMixture K hK R : Measure Y)) =
      ∫⁻ x, ∫⁻ y, f y ∂(K x : Measure Y) ∂(R : Measure X) :=
  Measure.lintegral_bind (probKernel K (continuous_probMeasurable K hK)).aemeasurable hf.aemeasurable

theorem integral_continuousProbabilityMixture (K : X → ProbabilityMeasure Y) (hK : Continuous K)
    (R : ProbabilityMeasure X) (f : BoundedContinuousFunction Y ℝ) :
    (∫ y, f y ∂(continuousProbabilityMixture K hK R : Measure Y)) =
      ∫ x, ∫ y, f y ∂(K x : Measure Y) ∂(R : Measure X) := by
  let κ := probKernel K (continuous_probMeasurable K hK)
  let g (p : X×Y) := f p.2
  have hg : Integrable g ((R : Measure X) ⊗ₘ κ) := by
    apply (integrable_const ‖f‖).mono'
      (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    exact ae_of_all _ fun p => f.norm_coe_le_norm p.2
  have hS : ((R : Measure X) ⊗ₘ κ).map Prod.snd=κ ∘ₘ (R : Measure X) := by
    ext E hE
    rw [Measure.map_apply measurable_snd hE,Measure.compProd_apply (measurable_snd hE),
      Measure.bind_apply hE κ.aemeasurable]
    rfl
  change (∫ y, f y ∂(κ ∘ₘ (R : Measure X))) = _
  rw [←hS,integral_map measurable_snd.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    Measure.integral_compProd hg]
  rfl

theorem continuous_continuousProbabilityMixture (K : X → ProbabilityMeasure Y) (hK : Continuous K) :
    Continuous (continuousProbabilityMixture K hK) := by
  rw [continuous_iff_continuousAt]
  intro R
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let a (x : X) := ∫ y, f y ∂(K x : Measure Y)
  have ha : Continuous a := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hK
  have hBound (x : X) : ‖a x‖ ≤ ‖f‖ := by
    have h := norm_integral_le_of_norm_le_const
      (ae_of_all (K x : Measure Y) fun y => f.norm_coe_le_norm y)
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using h
  let g : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup a ha ‖f‖ hBound
  simp_rw [integral_continuousProbabilityMixture]
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt

end ContinuousMixture

section CompactSource

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [PolishSpace X] [BorelSpace X] in
theorem tight_probabilitySequence_of_compact_support (R : ℕ → ProbabilityMeasure X)
    {C : Set X} (hC : IsCompact C) (hSupport : ∀ j, ∀ᵐ x ∂(R j : Measure X), x ∈ C) :
    IsTightMeasureSet (range fun j => (R j : Measure X)) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  refine ⟨C,hC,?_⟩
  rintro _ ⟨j,rfl⟩
  rw [show (R j : Measure X) Cᶜ=0 from ae_iff.mp (hSupport j)]
  exact zero_le

theorem exists_compact_source_mixture_limit_with_subsequence
    (K : X → ProbabilityMeasure Y) (hK : Continuous K) (R : ℕ → ProbabilityMeasure X)
    {C : Set X} (hC : IsCompact C) (hSupport : ∀ j, ∀ᵐ x ∂(R j : Measure X), x ∈ C)
    {Q : ProbabilityMeasure Y}
    (hMix : Tendsto (fun j => continuousProbabilityMixture K hK (R j)) atTop (𝓝 Q)) :
    ∃ S : ProbabilityMeasure X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (R ∘ φ) atTop (𝓝 S) ∧
      (∀ᵐ x ∂(S : Measure X), x ∈ C) ∧ continuousProbabilityMixture K hK S=Q := by
  obtain ⟨S,φ,hφ,hS⟩ := exists_weakSubsequence_of_tight R
    (tight_probabilitySequence_of_compact_support R hC hSupport)
  have hClosed : IsClosed C := hC.isClosed
  have hEv : ∀ᶠ j in atTop, ((R ∘ φ) j : Measure X) Cᶜ=0 :=
    Eventually.of_forall fun j => ae_iff.mp (hSupport (φ j))
  have hLimit := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hS hClosed.isOpen_compl
  rw [liminf_congr hEv,liminf_const] at hLimit
  have hSupportS : ∀ᵐ x ∂(S : Measure X), x ∈ C :=
    ae_iff.mpr (nonpos_iff_eq_zero.mp hLimit)
  have hMixture := (continuous_continuousProbabilityMixture K hK).continuousAt.tendsto.comp hS
  have hTarget := hMix.comp hφ.tendsto_atTop
  exact ⟨S,φ,hφ,hS,hSupportS,tendsto_nhds_unique hMixture hTarget⟩

theorem exists_compact_source_mixture_limit
    (K : X → ProbabilityMeasure Y) (hK : Continuous K) (R : ℕ → ProbabilityMeasure X)
    {C : Set X} (hC : IsCompact C) (hSupport : ∀ j, ∀ᵐ x ∂(R j : Measure X), x ∈ C)
    {Q : ProbabilityMeasure Y}
    (hMix : Tendsto (fun j => continuousProbabilityMixture K hK (R j)) atTop (𝓝 Q)) :
    ∃ S : ProbabilityMeasure X, (∀ᵐ x ∂(S : Measure X), x ∈ C) ∧
      continuousProbabilityMixture K hK S=Q := by
  obtain ⟨S,φ,hφ,hS,hSupportS,hLaw⟩ :=
    exists_compact_source_mixture_limit_with_subsequence K hK R hC hSupport hMix
  exact ⟨S,hSupportS,hLaw⟩

end CompactSource

theorem measurable_dysonMotionMeasure_source {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Measurable (fun x : closedChamber n => dysonMotionMeasure t x) :=
  continuous_probMeasurable (dysonMotionLaw ht) (continuous_dysonMotionLaw ht)

theorem measurable_dysonMotionMeasure_source_apply {n : ℕ} {t : ℝ} (ht : 0 < t)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    Measurable (fun x : closedChamber n => dysonMotionMeasure t x E) :=
  (probKernel (dysonMotionLaw ht) (measurable_dysonMotionMeasure_source ht)).measurable_coe hE

def dysonSourceMixture {n : ℕ} {t : ℝ} (ht : 0 < t)
    (R : ProbabilityMeasure (closedChamber n)) : ProbabilityMeasure (Fin n → ℝ) :=
  continuousProbabilityMixture (dysonMotionLaw ht) (continuous_dysonMotionLaw ht) R

theorem dysonSourceMixture_apply {n : ℕ} {t : ℝ} (ht : 0 < t)
    (R : ProbabilityMeasure (closedChamber n)) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    (dysonSourceMixture ht R : Measure (Fin n → ℝ)) E=
      ∫⁻ x, dysonMotionMeasure t x E ∂(R : Measure (closedChamber n)) :=
  continuousProbabilityMixture_apply (dysonMotionLaw ht) (continuous_dysonMotionLaw ht) R hE

theorem continuous_dysonSourceMixture {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (dysonSourceMixture (n:=n) ht) :=
  continuous_continuousProbabilityMixture (dysonMotionLaw ht) (continuous_dysonMotionLaw ht)

theorem exists_compact_dysonSourceMixture_limit {n : ℕ} {t : ℝ} (ht : 0 < t)
    (R : ℕ → ProbabilityMeasure (closedChamber n))
    {C : Set (closedChamber n)} (hC : IsCompact C)
    (hSupport : ∀ j, ∀ᵐ x ∂(R j : Measure (closedChamber n)), x ∈ C)
    {Q : ProbabilityMeasure (Fin n → ℝ)}
    (hMix : Tendsto (fun j => dysonSourceMixture ht (R j)) atTop (𝓝 Q)) :
    ∃ S : ProbabilityMeasure (closedChamber n),
      (∀ᵐ x ∂(S : Measure (closedChamber n)), x ∈ C) ∧ dysonSourceMixture ht S=Q := by
  letI : PolishSpace (closedChamber n) := (isClosed_monotone : IsClosed (closedChamber n)).polishSpace
  exact exists_compact_source_mixture_limit (dysonMotionLaw ht) (continuous_dysonMotionLaw ht)
    R hC hSupport hMix

end
end AggarwalHuang
