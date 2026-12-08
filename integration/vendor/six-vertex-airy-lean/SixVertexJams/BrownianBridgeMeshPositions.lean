import SixVertexJams.BrownianBridgeMeshDensity
import SixVertexJams.FiniteProductDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Brownian bridge mesh density in position coordinates
-/

namespace SixVertexJams.Brownian

open Set MeasureTheory Filter ProbabilityTheory Matrix
open scoped Topology BigOperators NNReal ENNReal

noncomputable section

open SixVertexJams.Dyson

/-- Prepend the left endpoint and append the right endpoint to a mesh. -/
def meshWithEndpoints {E : Type*} {m : ℕ} (x y : E) (z : Fin m → E) : Fin (m + 2) → E :=
  Fin.snoc (Fin.cons x z) y

@[simp] theorem meshWithEndpoints_zero {E : Type*} {m : ℕ} (x y : E) (z : Fin m → E) :
    meshWithEndpoints x y z 0 = x := by
  rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from Fin.ext rfl]
  simp only [meshWithEndpoints, Fin.snoc_castSucc, Fin.cons_zero]

@[simp] theorem meshWithEndpoints_last {E : Type*} {m : ℕ} (x y : E) (z : Fin m → E) :
    meshWithEndpoints x y z (Fin.last (m + 1)) = y := Fin.snoc_last _ _

@[simp] theorem meshWithEndpoints_interior {E : Type*} {m : ℕ} (x y : E) (z : Fin m → E)
    (i : Fin m) : meshWithEndpoints x y z i.succ.castSucc = z i := by
  simp only [meshWithEndpoints, Fin.snoc_castSucc, Fin.cons_succ]

def bridgeMeshPositions (m : ℕ) (p : UnitPath) : Fin m → ℝ :=
  fun i => p (heatMeshTime (m + 1) i.succ.castSucc)

theorem continuous_bridgeMeshPositions (m : ℕ) : Continuous (bridgeMeshPositions m) :=
  continuous_pi fun i => continuous_eval_const (heatMeshTime (m + 1) i.succ.castSucc)

private def cumulativeMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if j ≤ i then 1 else 0

private theorem det_cumulativeMatrix (m : ℕ) : (cumulativeMatrix m).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [cumulativeMatrix]
  · intro i j h
    change i < j at h
    simp [cumulativeMatrix, not_le.mpr h]

private def accumulatedPositions {m : ℕ} (x : ℝ) (d : Fin m → ℝ) : Fin m → ℝ :=
  (cumulativeMatrix m).toLin' d + fun _ => x

private theorem continuous_accumulatedPositions {m : ℕ} (x : ℝ) :
    Continuous (@accumulatedPositions m x) :=
  (cumulativeMatrix m).toLin'.continuous_of_finiteDimensional.add continuous_const

private theorem accumulatedPositions_volume {m : ℕ} (x : ℝ) :
    (volume : Measure (Fin m → ℝ)).map (accumulatedPositions x) = volume := by
  let A := (cumulativeMatrix m).toLin'
  let T (z : Fin m → ℝ) := z + fun _ => x
  have hT : Measurable T := (continuous_id.add continuous_const).measurable
  change (volume : Measure (Fin m → ℝ)).map (T ∘ A) = volume
  rw [← Measure.map_map hT A.continuous_of_finiteDimensional.measurable]
  change Measure.map T (Measure.map (cumulativeMatrix m).mulVecLin volume) = volume
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi
      (show (cumulativeMatrix m).det ≠ 0 by simp [det_cumulativeMatrix]),
    det_cumulativeMatrix, inv_one, abs_one, ENNReal.ofReal_one, one_smul]
  exact map_add_right_eq_self _ _

private theorem accumulatedPositions_eq_sum {m : ℕ} (x : ℝ) (d : Fin m → ℝ) (i : Fin m) :
    accumulatedPositions x d i = (∑ j with j ≤ i, d j) + x := by
  change ((cumulativeMatrix m).toLin' d) i + x = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_eq_sum, Finset.sum_filter]
  simp [cumulativeMatrix]

private theorem sum_meshPrefix {m : ℕ} (z : Fin (m + 1) → ℝ) (i : Fin m) :
    (∑ j : Fin m with j ≤ i, (z j.succ - z j.castSucc)) = z i.succ - z 0 := by
  let Z (k : ℕ) := if h : k < m + 1 then z ⟨k, h⟩ else 0
  have hZ (j : Fin (m + 1)) : Z j = z j := dif_pos j.isLt
  simp only [Finset.sum_filter]
  have hA : (∑ j : Fin m, if j ≤ i then z j.succ - z j.castSucc else 0) =
      ∑ k ∈ Finset.range m, if k ≤ i.val then Z (k + 1) - Z k else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    change (if j.val ≤ i.val then z j.succ - z j.castSucc else 0) = _
    by_cases h : j.val ≤ i.val
    · rw [if_pos h, if_pos h]
      exact congrArg₂ (· - ·) (hZ j.succ).symm (hZ j.castSucc).symm
    · rw [if_neg h, if_neg h]
  rw [hA, ← Finset.sum_filter]
  have hrange : (Finset.range m).filter (fun k => k ≤ i.val) = Finset.range (i.val + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => Nat.lt_succ_of_le h.2, fun h => ⟨lt_of_lt_of_le h i.isLt, Nat.lt_succ_iff.mp h⟩⟩
  rw [hrange, Finset.sum_range_sub]
  exact congrArg₂ (· - ·) (hZ i.succ) (hZ (0 : Fin (m + 1)))

private theorem accumulatedPositions_mesh {m : ℕ} (x : ℝ) (p : UnitPath)
    (hx : p unitTimeZero = x) :
    accumulatedPositions x (bridgeMeshIncrements m p) = bridgeMeshPositions m p := by
  funext i
  rw [accumulatedPositions_eq_sum]
  let z (i : Fin (m + 1)) := p (heatMeshTime (m + 1) i.castSucc)
  change (∑ j : Fin m with j ≤ i, (z j.succ - z j.castSucc)) + x = z i.succ
  have hzero : heatMeshTime (m + 1) (0 : Fin (m + 1)).castSucc = unitTimeZero := by
    apply Subtype.ext
    simp [heatMeshTime, unitTimeZero]
  rw [sum_meshPrefix, show z 0 = x from (congrArg p hzero).trans hx, sub_add_cancel]

private theorem accumulatedPositions_step {m : ℕ} (x y : ℝ) (d : Fin m → ℝ) (j : Fin m) :
    meshWithEndpoints x y (accumulatedPositions x d) j.castSucc.succ -
      meshWithEndpoints x y (accumulatedPositions x d) j.castSucc.castSucc = d j := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    have h1 : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    rw [h1, meshWithEndpoints_interior, accumulatedPositions_eq_sum]
    cases j using Fin.cases with
    | zero =>
      rw [show (0 : Fin (_ + 1)).castSucc.castSucc = 0 from Fin.ext rfl, meshWithEndpoints_zero]
      simp [Finset.filter_eq']
    | succ i =>
      rw [show i.succ.castSucc.castSucc = i.castSucc.succ.castSucc from Fin.ext rfl, meshWithEndpoints_interior,
        accumulatedPositions_eq_sum]
      have hsplit : (Finset.univ.filter (fun k : Fin (_ + 1) => k ≤ i.succ)) =
          insert i.succ (Finset.univ.filter (fun k : Fin (_ + 1) => k ≤ i.castSucc)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [show k = i.succ ↔ k.val = i.val + 1 from Fin.ext_iff]
        change k.val ≤ i.val + 1 ↔ k.val = i.val + 1 ∨ k.val ≤ i.val
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      ring

private theorem accumulatedPositions_last {m : ℕ} (x y : ℝ) (d : Fin m → ℝ) :
    meshWithEndpoints x y (accumulatedPositions x d) (Fin.last m).succ -
      meshWithEndpoints x y (accumulatedPositions x d) (Fin.last m).castSucc = y - x - ∑ i, d i := by
  rw [show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext rfl, meshWithEndpoints_last]
  cases m with
  | zero =>
    rw [show (Fin.last 0).castSucc = 0 from Fin.ext rfl, meshWithEndpoints_zero]
    simp
  | succ m =>
    rw [show (Fin.last (m + 1)).castSucc = (Fin.last m).succ.castSucc from Fin.ext rfl,
      meshWithEndpoints_interior, accumulatedPositions_eq_sum]
    simp only [Fin.le_last, Finset.filter_true]
    ring

/-- Density of the interior position vector of an equal-mesh Brownian bridge. -/
def bridgeMeshPositionDensity {m : ℕ} (x y : ℝ) (z : Fin m → ℝ) : ℝ :=
  let a := meshWithEndpoints x y z
  (∏ j : Fin (m + 1), heatDensity (1 / ((m + 1 : ℕ) : ℝ)) (a j.succ - a j.castSucc)) /
    heatDensity 1 (y - x)

theorem bridgeMeshPositionDensity_nonneg {m : ℕ} (x y : ℝ) (z : Fin m → ℝ) :
    0 ≤ bridgeMeshPositionDensity x y z := by
  unfold bridgeMeshPositionDensity
  exact div_nonneg (Finset.prod_nonneg fun _ _ => (heatDensity_pos (by positivity) _).le)
    (heatDensity_pos zero_lt_one _).le

theorem measurable_bridgeMeshPositionDensity {m : ℕ} (x y : ℝ) :
    Measurable (@bridgeMeshPositionDensity m x y) := by
  apply Measurable.div_const
  apply Finset.measurable_fun_prod
  intro j _
  rw [show (fun z : Fin m → ℝ => heatDensity _ _) =
      (gaussianPDFReal 0 (1 / ((m + 1 : ℕ) : ℝ)).toNNReal) ∘
        (fun z => meshWithEndpoints x y z j.succ - meshWithEndpoints x y z j.castSucc) by
    funext z
    exact heatDensity_eq_gaussianPDFReal (by positivity) _]
  apply (measurable_gaussianPDFReal _ _).comp
  have h (i : Fin (m + 2)) : Measurable (fun z : Fin m → ℝ => meshWithEndpoints x y z i) := by
    cases i using Fin.lastCases with
    | last => simpa only [meshWithEndpoints_last] using (measurable_const (a := y) :
        Measurable (fun _ : Fin m → ℝ => y))
    | cast i =>
      cases i using Fin.cases with
      | zero => simpa only [show (0 : Fin (m + 1)).castSucc = 0 from Fin.ext rfl,
          meshWithEndpoints_zero] using (measurable_const (a := x) : Measurable (fun _ : Fin m → ℝ => x))
      | succ i => simpa only [meshWithEndpoints_interior] using (measurable_pi_apply i :
          Measurable (fun z : Fin m → ℝ => z i))
  exact (h j.succ).sub (h j.castSucc)

/-- The product of the step heat densities, divided by the full-time heat
density, is the actual position law of a scalar Brownian bridge at the
interior points of an equal mesh. -/
theorem brownianUnitBridgeMeshPositions_law {m : ℕ} (hm : 0 < m) (x y : ℝ) :
    (brownianUnitBridgeFromTo x y).map (bridgeMeshPositions m) =
      volume.withDensity (fun z => ENNReal.ofReal (bridgeMeshPositionDensity x y z)) := by
  let E := bridgeMeshIncrements m
  let A := @accumulatedPositions m x
  let F := @bridgeMeshPositionDensity m x y
  let Δ := 1 / ((m + 1 : ℕ) : ℝ)
  have hΔ : 0 < Δ := by positivity
  have hΔ' : Δ.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hΔ)
  have hA := (continuous_accumulatedPositions (m := m) x).measurable
  have hE := (continuous_bridgeMeshIncrements m).measurable
  have hF : Measurable F := measurable_bridgeMeshPositionDensity x y
  have hAE : bridgeMeshPositions m =ᶠ[ae (brownianUnitBridgeFromTo x y)] A ∘ E := by
    filter_upwards [brownianUnitBridgeFromTo_endpoints_ae x y] with p hp
    exact (accumulatedPositions_mesh x p hp.1).symm
  rw [Measure.map_congr hAE, ← Measure.map_map hA hE, brownianUnitBridgeMeshIncrements_law hm]
  let g := gaussianPDFReal 0 Δ.toNNReal
  let q (d : Fin m → ℝ) := g (y - x - ∑ i, d i) / gaussianPDFReal 0 1 (y - x)
  have hg : Measurable g := measurable_gaussianPDFReal _ _
  have hq : Measurable q := (hg.comp (measurable_const.sub
    (Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)))).div_const _
  change ((Measure.pi (fun _ : Fin m => gaussianReal 0 Δ.toNNReal)).withDensity
    (fun d => ENNReal.ofReal (q d))).map A = _
  simp_rw [gaussianReal_of_var_ne_zero _ hΔ', gaussianPDF_def]
  rw [pi_withDensity_ofReal (fun _ : Fin m => (volume : Measure ℝ)) (fun _ => g)
    (fun _ => integrable_gaussianPDFReal _ _) (fun _ => gaussianPDFReal_nonneg _ _),
    ← MeasureTheory.volume_pi, ← withDensity_mul _ (by exact (Finset.measurable_fun_prod _
      (fun i _ => hg.comp (measurable_pi_apply i))).ennreal_ofReal) hq.ennreal_ofReal]
  have hD : (fun d : Fin m → ℝ => ENNReal.ofReal (∏ i, g (d i)) * ENNReal.ofReal (q d)) =
      (fun z => ENNReal.ofReal (F z)) ∘ A := by
    funext d
    change _ = ENNReal.ofReal (bridgeMeshPositionDensity x y (accumulatedPositions x d))
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]
    congr 1
    unfold q bridgeMeshPositionDensity
    dsimp only
    rw [Fin.prod_univ_castSucc, accumulatedPositions_last]
    simp_rw [accumulatedPositions_step]
    rw [heatDensity_eq_gaussianPDFReal (t := 1) zero_le_one, Real.toNNReal_one]
    change _ = ((∏ i, heatDensity Δ (d i)) * heatDensity Δ (y - x - ∑ i, d i)) / _
    simp_rw [heatDensity_eq_gaussianPDFReal hΔ.le]
    change (∏ i, g (d i)) * (g (y - x - ∑ i, d i) / _) = _
    unfold g
    ring
  change (volume.withDensity (fun d => ENNReal.ofReal (∏ i, g (d i)) * ENNReal.ofReal (q d))).map A = _
  rw [hD, map_withDensity_comp _ hA hF.ennreal_ofReal, accumulatedPositions_volume]

end

end SixVertexJams.Brownian
