import AHPortCompat
import SixVertexJams.MultiBridgeMarginal
import SixVertexJams.RowBridgePathLaw
import Mathlib.MeasureTheory.Measure.WithDensity

namespace SixVertexJams.RowBridge

open Set MeasureTheory
open scoped ENNReal

noncomputable section

def probabilityPMF {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (h : 0 < partition W o D) : PMF (Array m n B) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (mass W o D x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => mass_nonneg W o D x), sum_mass h, ENNReal.ofReal_one])

def probabilityMeasure {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (h : 0 < partition W o D) : Measure (Array m n B) :=
  (probabilityPMF W o D h).toMeasure

instance probabilityMeasure_isProbability {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (h : 0 < partition W o D) : IsProbabilityMeasure (probabilityMeasure W o D h) := by
  unfold probabilityMeasure
  infer_instance

theorem probabilityMeasure_singleton {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (h : 0 < partition W o D) (x : Array m n B) :
    probabilityMeasure W o D h {x} = ENNReal.ofReal (mass W o D x) := by
  rw [probabilityMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

theorem probabilityMeasure_real_apply {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (h : 0 < partition W o D) (E : Set (Array m n B)) :
    (probabilityMeasure W o D h).real E =
      (by classical exact eventProbability W o D (· ∈ E)) := by
  classical
  rw [Measure.real, probabilityMeasure, PMF.toMeasure_apply_fintype _ E, ENNReal.toReal_sum,
    eventProbability_eq_sum_mass, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ E <;> simp [Set.indicator, hx, probabilityPMF, mass_nonneg W o D x]
  · intro x _
    by_cases hx : x ∈ E <;> simp [Set.indicator, hx, probabilityPMF]

/-- Assemble independent scalar bridges in a single array. -/
def independentDrawMeasure {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (h : ∀ j, 0 < partition W o (D.rankBridge j)) : Measure (Array m n B) :=
  (Measure.pi fun j => probabilityMeasure W o (D.rankBridge j) (h j)).map
    (rankPathEquiv m n B).symm

instance independentDrawMeasure_isProbability {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (h : ∀ j, 0 < partition W o (D.rankBridge j)) : IsProbabilityMeasure (independentDrawMeasure W o D h) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

theorem independentDrawMeasure_singleton {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (h : ∀ j, 0 < partition W o (D.rankBridge j)) (x : Array m n B) :
    independentDrawMeasure W o D h {x} = ∏ j, ENNReal.ofReal (mass W o (D.rankBridge j) (rankPath x j)) := by
  rw [independentDrawMeasure, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hEq : (rankPathEquiv m n B).symm ⁻¹' {x} =
      univ.pi (fun j => {rankPath x j}) := by
    ext ys
    simp only [mem_preimage, mem_singleton_iff, mem_univ_pi]
    exact ⟨fun he j => congrFun ((rankPathEquiv m n B).symm_apply_eq.mp he) j,
      fun he => (rankPathEquiv m n B).symm_apply_eq.mpr (funext he)⟩
  rw [hEq, Measure.pi_pi]
  simp_rw [probabilityMeasure_singleton]

/-- The finite Gibbs bridge is exactly a normalized reweighting of the
independent draws by their own internal and external interaction weights. -/
theorem probabilityMeasure_eq_weighted_independentDraw {m n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data m n B) (h : 0 < partition W o D) (hRank : ∀ j, 0 < partition W o (D.rankBridge j)) :
    probabilityMeasure W o D h =
      ENNReal.ofReal ((∏ j, partition W o (D.rankBridge j)) / partition W o D) •
        (independentDrawMeasure W o D hRank).withDensity (fun x => ENNReal.ofReal (interactionWeight W o D x)) := by
  apply Measure.ext_of_singleton
  intro x
  rw [probabilityMeasure_singleton, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    independentDrawMeasure_singleton, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => mass_nonneg W o (D.rankBridge j) _),
    ← ENNReal.ofReal_mul (interactionWeight_nonneg W o D x),
    ← ENNReal.ofReal_mul (div_nonneg (Finset.prod_nonneg fun j _ => (hRank j).le) h.le)]
  apply congrArg ENNReal.ofReal
  unfold mass
  rw [weight_eq_rankWeights_mul_interaction, Finset.prod_div_distrib]
  have hProd : 0 < ∏ j, partition W o (D.rankBridge j) := Finset.prod_pos fun j _ => hRank j
  field_simp

end

end SixVertexJams.RowBridge
