import AHPortCompat
import SixVertexJams.RowBridgeNormalizedPath
import SixVertexJams.BrownianBlockLimits

namespace SixVertexJams.RowBridge

open Set MeasureTheory Brownian
open scoped ENNReal

noncomputable section

def rescaledDrawLaw {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (h : ∀ j, 0 < partition W o (D.rankBridge j)) (a v R : ℝ) :
    ProbabilityMeasure (LineEnsemble.Block m) :=
  ⟨(independentDrawMeasure W o D h).map (rescaledArray o a v R),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

def rescaledBridgeLaw {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (h : 0 < partition W o D) (a v R : ℝ) : ProbabilityMeasure (LineEnsemble.Block m) :=
  ⟨(probabilityMeasure W o D h).map (rescaledArray o a v R),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

/-- Extend the interaction from lattice interpolants to the whole path space. -/
def rescaledInteraction {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (a v R : ℝ) (f : LineEnsemble.Block m) : ℝ≥0∞ := by
  classical
  exact if hf : f ∈ range (rescaledArray (B := B) (n := n) o a v R) then
    ENNReal.ofReal (interactionWeight W o D hf.choose)
  else 0

theorem measurable_rescaledInteraction {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (a v R : ℝ) : Measurable (rescaledInteraction W o D a v R) := by
  apply (measurable_const (a := (0 : ℝ≥0∞))).measurable_of_countable_ne
  apply (Set.finite_range (rescaledArray (m := m) (n := n) (B := B) o a v R)).countable.mono
  intro f hf
  by_contra h
  exact hf (by simp [rescaledInteraction, h])

theorem rescaledInteraction_le_one {m n B : ℕ} (W : Weights) (hW : W.admissible) (o : ℤ)
    (D : Data m n B) (a v R : ℝ) : rescaledInteraction W o D a v R ≤ 1 := by
  intro f
  unfold rescaledInteraction
  split
  · exact (ENNReal.ofReal_le_ofReal (interactionWeight_le_one W hW o D _)).trans_eq ENNReal.ofReal_one
  · exact zero_le_one

@[simp] theorem rescaledInteraction_rescaledArray {m n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data m n B) (a v : ℝ) {R : ℝ} (hn : 0 < n) (hR : R ≠ 0) (x : Array m n B) :
    rescaledInteraction W o D a v R (rescaledArray o a v R x) =
      ENNReal.ofReal (interactionWeight W o D x) := by
  have hf : rescaledArray o a v R x ∈ range (rescaledArray o a v R) := mem_range_self x
  have he := injective_rescaledArray hn o a v hR hf.choose_spec
  simp only [rescaledInteraction, dif_pos hf, he]

theorem ae_rescaledDrawLaw_mem_range {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (h : ∀ j, 0 < partition W o (D.rankBridge j)) (a v R : ℝ) :
    ∀ᵐ f ∂(rescaledDrawLaw W o D h a v R : Measure (LineEnsemble.Block m)),
      f ∈ range (rescaledArray (n := n) (B := B) o a v R) := by
  have hm : Measurable (rescaledArray (m := m) (n := n) (B := B) o a v R) := measurable_of_countable _
  apply (ae_map_iff hm.aemeasurable (Set.finite_range _).measurableSet).mpr
  exact Filter.Eventually.of_forall mem_range_self

private theorem map_withDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {w : Y → ℝ≥0∞} (hw : Measurable w) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by
  ext1 S hS
  rw [Measure.map_apply hf hS, withDensity_apply _ (hf hS), withDensity_apply _ hS,
    Measure.restrict_map hf hS, lintegral_map hw hf]
  rfl

set_option maxHeartbeats 650000 in
theorem rescaledBridgeLaw_eq_weighted_drawLaw {m n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data m n B) (h : 0 < partition W o D) (hRank : ∀ j, 0 < partition W o (D.rankBridge j))
    (a v : ℝ) {R : ℝ} (hn : 0 < n) (hR : R ≠ 0) :
    (rescaledBridgeLaw W o D h a v R : Measure (LineEnsemble.Block m)) =
      ENNReal.ofReal ((∏ j, partition W o (D.rankBridge j)) / partition W o D) •
        (rescaledDrawLaw W o D hRank a v R : Measure (LineEnsemble.Block m)).withDensity
          (rescaledInteraction W o D a v R) := by
  let f := rescaledArray (m := m) (n := n) (B := B) o a v R
  let w := rescaledInteraction W o D a v R
  have hf : Measurable f := measurable_of_countable _
  change (probabilityMeasure W o D h).map f = _ • ((independentDrawMeasure W o D hRank).map f).withDensity w
  have he : (fun x => ENNReal.ofReal (interactionWeight W o D x)) = w ∘ f :=
    funext fun x => (rescaledInteraction_rescaledArray W o D a v hn hR x).symm
  rw [probabilityMeasure_eq_weighted_independentDraw W o D h hRank, Measure.map_smul _ hf.aemeasurable, he,
    map_withDensity_comp _ hf (measurable_rescaledInteraction W o D a v R)]

theorem finiteMeasure_normalize_of_proportional_probability {X : Type*} [MeasurableSpace X] [Nonempty X]
    (ρ : FiniteMeasure X) (μ : ProbabilityMeasure X) (z : ℝ≥0∞)
    (h : (μ : Measure X) = z • (ρ : Measure X)) :
    ρ.normalize = μ := by
  have hu : z * (ρ : Measure X) univ = 1 := by
    have he := congrArg (fun m : Measure X => m univ) h
    simpa only [measure_univ, Measure.smul_apply, smul_eq_mul] using he.symm
  have hρ : ρ ≠ 0 := by
    intro hh
    rw [hh] at hu
    simp at hu
  have hz := ENNReal.eq_inv_of_mul_eq_one_left hu
  apply Subtype.ext
  change (ρ.normalize : Measure X) = (μ : Measure X)
  rw [ρ.toMeasure_normalize_eq_of_nonzero hρ, h, hz]
  ext1 S _
  rw [Measure.coe_nnreal_smul_apply, Measure.smul_apply, smul_eq_mul,
    ENNReal.coe_inv (ρ.mass_nonzero_iff.mpr hρ), ρ.ennreal_mass]

end

end SixVertexJams.RowBridge
