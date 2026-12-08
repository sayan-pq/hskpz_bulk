import SixVertexJams.OrderedHeatRatio
import SixVertexJams.KarlinMcGregorSemigroup
import SixVertexJams.BrownianBridgeMeshPositions

/-!
# Iterated heat determinant convolution in the open chamber
-/

namespace SixVertexJams.Dyson

open Matrix Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

open SixVertexJams.Brownian

/-- The positive heat determinant extended by zero out of the increasing chamber. -/
def chamberHeat {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : ℝ≥0∞ :=
  if StrictMono x ∧ StrictMono y then ENNReal.ofReal (heatMatrix t x y).det else 0

theorem continuous_heatDet_comp {n : ℕ} {X : Type*} [TopologicalSpace X] {t : ℝ}
    {x y : X → Fin n → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun u => (heatMatrix t (x u) (y u)).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  dsimp only [heatMatrix, heatDensity]
  fun_prop

theorem measurable_chamberHeat_pair {n : ℕ} {t : ℝ} :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => chamberHeat t p.1 p.2) := by
  classical
  let C := (strictChamber n) ×ˢ (strictChamber n)
  let f (p : (Fin n → ℝ) × (Fin n → ℝ)) := ENNReal.ofReal (heatMatrix t p.1 p.2).det
  have hC : MeasurableSet C :=
    (isOpen_strictChamber n).measurableSet.prod (isOpen_strictChamber n).measurableSet
  have hf : Measurable f :=
    (continuous_heatDet_comp continuous_fst continuous_snd).measurable.ennreal_ofReal
  have eq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => chamberHeat t p.1 p.2) =
      C.indicator f := by
    funext p
    by_cases h : p ∈ C
    · rw [chamberHeat, if_pos (show StrictMono p.1 ∧ StrictMono p.2 from h), Set.indicator_of_mem h]
    · rw [chamberHeat, if_neg (show ¬ (StrictMono p.1 ∧ StrictMono p.2) from h), Set.indicator_of_notMem h]
  rw [eq]
  exact hf.indicator hC

theorem measurable_chamberHeat_comp {n : ℕ} {X : Type*} [MeasurableSpace X] {t : ℝ}
    {x y : X → Fin n → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun u => chamberHeat t (x u) (y u) :=
  (measurable_chamberHeat_pair (t := t)).comp (hx.prodMk hy)

theorem lintegral_chamberHeat_mul {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : Fin n → ℝ) :
    (∫⁻ z, chamberHeat s x z * chamberHeat t z y) = chamberHeat (s + t) x y := by
  by_cases hx : StrictMono x
  · by_cases hy : StrictMono y
    · have he : (fun z => chamberHeat s x z * chamberHeat t z y) =
          (strictChamber n).indicator (fun z => ENNReal.ofReal
            ((heatMatrix s x z).det * (heatMatrix t z y).det)) := by
        funext z
        by_cases hz : z ∈ strictChamber n
        · change StrictMono z at hz
          simp only [chamberHeat, hx, hy, hz, and_self, if_true,
            Set.indicator_of_mem (show z ∈ strictChamber n from hz)]
          exact (ENNReal.ofReal_mul (det_heatMatrix_pos hs hx hz).le).symm
        · simp [chamberHeat, hx, hy, show ¬ StrictMono z from hz, hz]
      rw [he, lintegral_indicator (isOpen_strictChamber n).measurableSet,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_heatDet_product hs ht x y).restrict]
      · rw [integral_strictChamber_heatDet_product hs ht, chamberHeat, if_pos ⟨hx, hy⟩]
      · apply (ae_restrict_iff' (isOpen_strictChamber n).measurableSet).mpr
        exact ae_of_all _ fun z hz => mul_nonneg (det_heatMatrix_pos hs hx hz).le
          (det_heatMatrix_pos ht hz hy).le
    · simp [chamberHeat, hy]
  · simp [chamberHeat, hx]

/-- Heat path density with no intermediate points integrated out. -/
def chamberHeatChain {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) :
    (m : ℕ) → (Fin m → (Fin n → ℝ)) → ℝ≥0∞
  | 0, _ => chamberHeat t x y
  | m + 1, z => chamberHeat t x (z 0) * chamberHeatChain t (z 0) y m (fun i => z i.succ)

theorem chamberHeatChain_eq_prod {n m : ℕ} (t : ℝ) (x y : Fin n → ℝ)
    (z : Fin m → Fin n → ℝ) :
    chamberHeatChain t x y m z =
      ∏ j : Fin (m + 1), chamberHeat t
        (meshWithEndpoints x y z j.castSucc) (meshWithEndpoints x y z j.succ) := by
  induction m generalizing x with
  | zero =>
    rw [chamberHeatChain, Fin.prod_univ_one]
    rw [show (0 : Fin 1).castSucc = 0 from Fin.ext rfl, meshWithEndpoints_zero,
      show (0 : Fin 1).succ = Fin.last 1 from Fin.ext rfl, meshWithEndpoints_last]
  | succ m ih =>
    rw [chamberHeatChain, Fin.prod_univ_succ, ih]
    have hz : ∀ i : Fin (m + 2), meshWithEndpoints x y z i.succ =
        meshWithEndpoints (z 0) y (fun j : Fin m => z j.succ) i := by
      intro i
      cases i using Fin.lastCases with
      | last =>
        rw [show (Fin.last (m + 1)).succ = Fin.last (m + 2) from Fin.ext rfl,
          meshWithEndpoints_last, meshWithEndpoints_last]
      | cast i =>
        cases i using Fin.cases with
        | zero =>
          rw [show (0 : Fin (m + 1)).castSucc.succ = (0 : Fin (m + 1)).succ.castSucc from Fin.ext rfl,
            meshWithEndpoints_interior, show (0 : Fin (m + 1)).castSucc = 0 from Fin.ext rfl,
            meshWithEndpoints_zero]
        | succ i =>
          rw [show i.succ.castSucc.succ = i.succ.succ.castSucc from Fin.ext rfl,
            meshWithEndpoints_interior, meshWithEndpoints_interior]
    have hhead : meshWithEndpoints x y z (0 : Fin (m + 2)).succ = z 0 := by
      rw [hz, meshWithEndpoints_zero]
    rw [show (0 : Fin (m + 2)).castSucc = 0 from Fin.ext rfl, meshWithEndpoints_zero, hhead]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl, hz, hz]

theorem measurable_chamberHeatChain {n : ℕ} {X : Type*} [MeasurableSpace X] {t : ℝ}
    {x y : X → Fin n → ℝ} (hx : Measurable x) (hy : Measurable y)
    {m : ℕ} {z : X → Fin m → Fin n → ℝ} (hz : Measurable z) :
    Measurable fun u => chamberHeatChain t (x u) (y u) m (z u) := by
  induction m generalizing x with
  | zero => exact measurable_chamberHeat_comp hx hy
  | succ m ih =>
    exact (measurable_chamberHeat_comp hx ((measurable_pi_apply 0).comp hz)).mul
      (ih ((measurable_pi_apply 0).comp hz)
        (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hz))

/-- Integrating out the entire equally spaced chamber mesh leaves the
single heat determinant at the total elapsed time. -/
theorem lintegral_chamberHeatChain {n : ℕ} {t : ℝ} (ht : 0 < t) (m : ℕ) (x y : Fin n → ℝ) :
    (∫⁻ z : Fin m → Fin n → ℝ, chamberHeatChain t x y m z) =
      chamberHeat ((m + 1 : ℕ) * t) x y := by
  induction m generalizing x with
  | zero =>
    haveI : Unique (Fin 0 → Fin n → ℝ) := Pi.uniqueOfIsEmpty _
    simp [chamberHeatChain, MeasureTheory.volume_pi]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) 0
    let f (z : (Fin n → ℝ) × (Fin m → Fin n → ℝ)) :=
      chamberHeat t x z.1 * chamberHeatChain t z.1 y m z.2
    have hf : Measurable f := (measurable_chamberHeat_comp measurable_const measurable_fst).mul
      (measurable_chamberHeatChain measurable_fst measurable_const measurable_snd)
    have hv : MeasurePreserving e volume
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin m → Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove _ _
    change (∫⁻ z, f (e z)) = _
    rw [← hv.lintegral_map_equiv f e, lintegral_prod _ hf.aemeasurable]
    have hInner (z : Fin n → ℝ) : (∫⁻ w : Fin m → Fin n → ℝ, f (z, w)) =
        chamberHeat t x z * chamberHeat ((m + 1 : ℕ) * t) z y := by
      change (∫⁻ w, chamberHeat t x z * chamberHeatChain t z y m w) = _
      have hM : Measurable (fun w => chamberHeatChain t z y m w) :=
        measurable_chamberHeatChain measurable_const measurable_const measurable_id
      rw [lintegral_const_mul _ hM, ih]
    simp only [hInner]
    rw [lintegral_chamberHeat_mul ht (by positivity)]
    congr 1
    push_cast
    ring

end

end SixVertexJams.Dyson
