import SixVertexJams.ProbeLocalLimit
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Densities obtained by filling the cells of a rescaled lattice

Each lattice atom becomes a constant density on the interval to its right.
The cell widths tend to zero under the walk normalization.
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators

noncomputable section

/-- Location of a lattice atom after centering by (a) and scaling by (ρ). -/
def latticePoint (ρ a : ℝ) (j : ℕ) : ℝ := ((j : ℝ) - a) / ρ

def latticeCell (ρ a : ℝ) (j : ℕ) : Set ℝ := Ico (latticePoint ρ a j) (latticePoint ρ a (j + 1))

/-- Discrete probability with arbitrary shifted and rescaled lattice. -/
def latticeMeasure (ρ a : ℝ) (p : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun j => ENNReal.ofReal (p j) • Measure.dirac (latticePoint ρ a j)

/-- Lebesgue density obtained by filling each occupied lattice cell. -/
def latticeDensity (ρ a : ℝ) (p : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, (latticeCell ρ a j).indicator (fun _ => ρ * p j) x

theorem latticePoint_strictMono {ρ a : ℝ} (hρ : 0 < ρ) : StrictMono (latticePoint ρ a) :=
  fun i j hij => div_lt_div_of_pos_right (sub_lt_sub_right (by exact_mod_cast hij) a) hρ

theorem latticeCell_pairwise_disjoint {ρ a : ℝ} (hρ : 0 < ρ) :
    Pairwise (fun i j => Disjoint (latticeCell ρ a i) (latticeCell ρ a j)) := by
  have hM := (latticePoint_strictMono (a := a) hρ).monotone
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hi.2.not_ge (le_trans (hM (Nat.succ_le_of_lt h)) hj.1)
  · exact hj.2.not_ge (le_trans (hM (Nat.succ_le_of_lt h)) hi.1)

theorem latticeCell_width {ρ a : ℝ} (j : ℕ) :
    latticePoint ρ a (j + 1) - latticePoint ρ a j = ρ⁻¹ := by
  unfold latticePoint
  rw [← sub_div, Nat.cast_add, Nat.cast_one]
  have h : (j : ℝ) + 1 - a - ((j : ℝ) - a) = 1 := by ring
  rw [h, one_div]

theorem latticeDensity_of_mem {ρ a : ℝ} (hρ : 0 < ρ) (p : ℕ → ℝ) {j : ℕ} {x : ℝ}
    (hx : x ∈ latticeCell ρ a j) : latticeDensity ρ a p x = ρ * p j := by
  classical
  unfold latticeDensity
  rw [tsum_eq_single j, indicator_of_mem hx]
  intro i hij
  exact indicator_of_notMem (fun hi => Set.disjoint_left.mp (latticeCell_pairwise_disjoint hρ hij) hi hx) _

theorem latticeDensity_of_notMem {ρ a x : ℝ} (p : ℕ → ℝ) (hx : ∀ j, x ∉ latticeCell ρ a j) :
    latticeDensity ρ a p x = 0 := by
  unfold latticeDensity
  simp only [indicator_of_notMem (hx _), tsum_zero]

theorem latticeCell_floor {ρ a x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ ρ * x + a) :
    x ∈ latticeCell ρ a ⌊ρ * x + a⌋₊ := by
  obtain ⟨hlo, hhi⟩ := (Nat.floor_eq_iff hx).mp rfl
  change ((⌊ρ * x + a⌋₊ : ℝ) - a) / ρ ≤ x ∧ x < (((⌊ρ * x + a⌋₊ + 1 : ℕ) : ℝ) - a) / ρ
  rw [div_le_iff₀ hρ, lt_div_iff₀ hρ, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith

theorem measurable_latticeDensity {ρ a : ℝ} (hρ : 0 < ρ) (p : ℕ → ℝ) : Measurable (latticeDensity ρ a p) := by
  let f (x : ℝ) := if 0 ≤ ρ * x + a then ρ * p ⌊ρ * x + a⌋₊ else 0
  have he : latticeDensity ρ a p = f := by
    funext x
    unfold f
    split_ifs with hx
    · exact latticeDensity_of_mem hρ p (latticeCell_floor hρ hx)
    · apply latticeDensity_of_notMem
      intro j hj
      have h : latticePoint ρ a j ≤ x := hj.1
      rw [latticePoint, div_le_iff₀ hρ] at h
      exact hx (by linarith only [h, Nat.cast_nonneg (α := ℝ) j])
  rw [he]
  have h : Measurable (fun x : ℝ => ρ * x + a) := by fun_prop
  have hf : Measurable (fun x : ℝ => ρ * p ⌊ρ * x + a⌋₊) :=
    measurable_const.mul ((measurable_of_countable p).comp (Nat.measurable_floor.comp h))
  exact hf.piecewise (measurableSet_le measurable_const h) measurable_const

theorem latticeDensity_nonneg {ρ a : ℝ} (hρ : 0 < ρ) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (x : ℝ) :
    0 ≤ latticeDensity ρ a p x :=
  tsum_nonneg fun j => indicator_nonneg (fun _ _ => mul_nonneg hρ.le (hp j)) _

private theorem ofReal_latticeDensity {ρ a : ℝ} (hρ : 0 < ρ) (p : ℕ → ℝ) (x : ℝ) :
    ENNReal.ofReal (latticeDensity ρ a p x) =
      ∑' j : ℕ, (latticeCell ρ a j).indicator (fun _ => ENNReal.ofReal (ρ * p j)) x := by
  classical
  by_cases hx : ∃ j, x ∈ latticeCell ρ a j
  · obtain ⟨j, hj⟩ := hx
    rw [latticeDensity_of_mem hρ p hj, tsum_eq_single j, indicator_of_mem hj]
    intro i hij
    exact indicator_of_notMem (fun hi => Set.disjoint_left.mp (latticeCell_pairwise_disjoint hρ hij) hi hj) _
  · rw [latticeDensity_of_notMem p (not_exists.mp hx), ENNReal.ofReal_zero]
    simp only [indicator_of_notMem ((not_exists.mp hx) _), tsum_zero]

theorem lintegral_latticeDensity {ρ a : ℝ} (hρ : 0 < ρ) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hSum : HasSum p 1) :
    ∫⁻ x, ENNReal.ofReal (latticeDensity ρ a p x) = 1 := by
  simp_rw [ofReal_latticeDensity hρ p]
  have hM (j : ℕ) : AEMeasurable ((latticeCell ρ a j).indicator (fun _ => ENNReal.ofReal (ρ * p j))) volume :=
    (measurable_const.indicator measurableSet_Ico).aemeasurable
  rw [lintegral_tsum hM]
  have he (j : ℕ) : (∫⁻ x, (latticeCell ρ a j).indicator (fun _ => ENNReal.ofReal (ρ * p j)) x) = ENNReal.ofReal (p j) := by
    have hC : MeasurableSet (latticeCell ρ a j) := measurableSet_Ico
    rw [lintegral_indicator hC, lintegral_const, Measure.restrict_apply_univ, latticeCell, Real.volume_Ico,
      latticeCell_width, ← ENNReal.ofReal_mul (mul_nonneg hρ.le (hp j))]
    congr 1
    field_simp
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp hSum.summable, hSum.tsum_eq, ENNReal.ofReal_one]

theorem integrable_latticeDensity {ρ a : ℝ} (hρ : 0 < ρ) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hSum : HasSum p 1) :
    Integrable (latticeDensity ρ a p) := by
  refine ⟨(measurable_latticeDensity hρ p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (latticeDensity_nonneg hρ hp _), lintegral_latticeDensity hρ hp hSum]
  exact ENNReal.one_lt_top

theorem integral_latticeDensity {ρ a : ℝ} (hρ : 0 < ρ) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hSum : HasSum p 1) :
    ∫ x, latticeDensity ρ a p x = 1 := by
  have h := lintegral_latticeDensity (a := a) hρ hp hSum
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_latticeDensity hρ hp hSum)
    (ae_of_all _ (latticeDensity_nonneg hρ hp)), ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (latticeDensity_nonneg hρ hp)) zero_le_one).mp h

open Classical in
theorem latticeMeasure_apply {ρ a : ℝ} (p : ℕ → ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    latticeMeasure ρ a p B = ∑' j, if latticePoint ρ a j ∈ B then ENNReal.ofReal (p j) else 0 := by
  classical
  unfold latticeMeasure
  rw [Measure.sum_apply _ hB]
  apply tsum_congr
  intro j
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
  by_cases h : latticePoint ρ a j ∈ B <;> simp [h]

theorem latticeMeasure_isProbability (ρ a : ℝ) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hSum : HasSum p 1) :
    IsProbabilityMeasure (latticeMeasure ρ a p) := by
  constructor
  rw [latticeMeasure_apply p MeasurableSet.univ]
  simp only [mem_univ, if_true]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp hSum.summable, hSum.tsum_eq, ENNReal.ofReal_one]

/-- Filling the lattice cells moves mass by at most the common cell width. -/
theorem latticeMeasure_le_lintegral_thickening {ρ a δ : ℝ} (hρ : 0 < ρ) (hδ : ρ⁻¹ < δ)
    {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) {B : Set ℝ} (hB : MeasurableSet B) :
    latticeMeasure ρ a p B ≤ ∫⁻ x in Metric.thickening δ B, ENNReal.ofReal (latticeDensity ρ a p x) := by
  classical
  rw [latticeMeasure_apply p hB]
  simp_rw [ofReal_latticeDensity hρ p]
  have hM (j : ℕ) : AEMeasurable ((latticeCell ρ a j).indicator (fun _ => ENNReal.ofReal (ρ * p j)))
      (volume.restrict (Metric.thickening δ B)) :=
    (measurable_const.indicator measurableSet_Ico).aemeasurable
  rw [lintegral_tsum hM]
  apply ENNReal.tsum_le_tsum
  intro j
  split_ifs with hj
  · have hj' : latticeCell ρ a j ⊆ Metric.thickening δ B := by
      intro x hx
      apply Metric.mem_thickening_iff.mpr
      refine ⟨latticePoint ρ a j, hj, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have h := sub_lt_sub_right hx.2 (latticePoint ρ a j)
      rw [latticeCell_width] at h
      exact h.trans hδ
    have hC : MeasurableSet (latticeCell ρ a j) := measurableSet_Ico
    rw [lintegral_indicator hC, Measure.restrict_restrict_of_subset hj', lintegral_const, Measure.restrict_apply_univ,
      latticeCell, Real.volume_Ico, latticeCell_width, ← ENNReal.ofReal_mul (mul_nonneg hρ.le (hp j))]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    exact le_rfl
  · exact bot_le

end

end SixVertexJams.Probe
