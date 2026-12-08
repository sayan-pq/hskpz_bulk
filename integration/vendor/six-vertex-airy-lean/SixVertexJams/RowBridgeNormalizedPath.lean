import SixVertexJams.RowBridgeDrawMeasure
import SixVertexJams.AnchoredProbePath
import SixVertexJams.BridgeSeparation

namespace SixVertexJams.RowBridge

open Set Brownian Probe MeasureTheory

noncomputable section

def bridgeGrid (n : ℕ) (t : Fin (n + 1)) : UnitTime :=
  ⟨(t.val : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
    by_cases hn : n = 0
    · simp [hn]
    · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr (by exact_mod_cast Nat.le_of_lt_succ t.isLt)⟩

/-- The scalar interpolation in a common affine vertical frame. -/
def rescaledColumnPath {n : ℕ} (a v R : ℝ) (cols : Fin (n + 1) → ℤ) : UnitPath :=
  ContinuousMap.const UnitTime (((cols 0 : ℝ) - a) / R) + R⁻¹ •
    walkInterpolation (fun i => (cols i.succ : ℝ) - (cols i.castSucc : ℝ) - v)

theorem rescaledColumnPath_grid {n : ℕ} (hn : 0 < n) (a v R : ℝ)
    (cols : Fin (n + 1) → ℤ) (t : Fin (n + 1)) :
    rescaledColumnPath a v R cols (bridgeGrid n t) = rescaleColumn a v R t (cols t) := by
  let z (i : Fin n) := (cols i.succ : ℝ) - (cols i.castSucc : ℝ) - v
  have he (j : ℕ) (hj : j ≤ n) :
      realPrefix z j = (cols ⟨j, Nat.lt_succ_of_le hj⟩ : ℝ) - (cols 0 : ℝ) - v * j := by
    induction j with
    | zero => simp [realPrefix_zero]
    | succ j ih =>
      rw [realPrefix_succ z (⟨j, hj⟩ : Fin n), ih (Nat.le_of_succ_le hj)]
      simp only [z, Fin.succ_mk, Fin.castSucc_mk, Nat.cast_succ]
      ring
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hMul : (n : ℝ) * (bridgeGrid n t : ℝ) = t.val :=
    mul_div_cancel₀ _ hn'
  simp only [rescaledColumnPath, ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
    smul_eq_mul, rescaleColumn]
  change ((cols 0 : ℝ) - a) / R + R⁻¹ * walkInterpolation z (bridgeGrid n t) = _
  rw [← rawWalkInterpolation_eq_walkInterpolation, hMul, rawWalkInterpolation_nat,
    he _ (Nat.le_of_lt_succ t.isLt)]
  ring

theorem injective_rescaledColumnPath {n : ℕ} (hn : 0 < n) (a v : ℝ) {R : ℝ} (hR : R ≠ 0) :
    Function.Injective (rescaledColumnPath (n := n) a v R) := by
  intro x y h
  funext t
  have ht := congrArg (fun f : UnitPath => f (bridgeGrid n t)) h
  change rescaledColumnPath a v R x (bridgeGrid n t) = rescaledColumnPath a v R y (bridgeGrid n t) at ht
  rw [rescaledColumnPath_grid hn, rescaledColumnPath_grid hn] at ht
  unfold rescaleColumn at ht
  rw [div_left_inj' hR] at ht
  exact_mod_cast (show (x t : ℝ) = (y t : ℝ) by linarith only [ht])

/-- Interpolate an array of lattice columns in the common unit-interval coordinates. -/
def rescaledArray {m n B : ℕ} (o : ℤ) (a v R : ℝ) (x : Array m n B) : Fin (m + 1) → UnitPath :=
  fun j => rescaledColumnPath a v R (scalarColumns o (rankPath x j))

theorem rescaledArray_grid {m n B : ℕ} (hn : 0 < n) (o : ℤ) (a v R : ℝ) (x : Array m n B)
    (j : Fin (m + 1)) (t : Fin (n + 1)) :
    rescaledArray o a v R x j (bridgeGrid n t) = rescaleColumn a v R t (column o (x (j, t))) :=
  rescaledColumnPath_grid hn _ _ _ _ _

theorem injective_rescaledArray {m n B : ℕ} (hn : 0 < n) (o : ℤ) (a v : ℝ) {R : ℝ} (hR : R ≠ 0) :
    Function.Injective (rescaledArray (m := m) (n := n) (B := B) o a v R) := by
  intro x y he
  funext p
  have hCols := injective_rescaledColumnPath hn a v hR (congrFun he p.1)
  have h := congrFun hCols p.2
  change column o (x p) = column o (y p) at h
  simp only [column, add_right_inj] at h
  apply Fin.ext
  exact_mod_cast h

/-- With cumulative nonnegative increments, the common-frame path is the
unit-variance centered probe path times its deterministic scale, plus its start. -/
theorem rescaledColumnPath_columnsOfSteps (W : Weights) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 0 < n)
    (a R : ℝ) (start : ℤ) (s : Fin n → ℕ) :
    rescaledColumnPath a (stepMean W lam) R (columnsOfSteps start s) =
      ContinuousMap.const UnitTime (((start : ℝ) - a) / R) +
        (probeBlockScale W lam n / R) • scaledProbePath W lam s := by
  have hScale : probeBlockScale W lam n ≠ 0 := (mul_pos
    (Real.sqrt_pos.mpr (rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hlam))
    (Real.sqrt_pos.mpr (by exact_mod_cast hn))).ne'
  have hDiff (i : Fin n) : ((columnsOfSteps start s) i.succ : ℝ) -
      ((columnsOfSteps start s) i.castSucc : ℝ) = s i := by
    simp only [columnsOfSteps, Fin.val_succ, Fin.coe_castSucc, Int.cast_add, Int.cast_natCast,
      partialDisplacement_succ s i.isLt, Nat.cast_add]
    ring
  have hZero : columnsOfSteps start s (0 : Fin (n + 1)) = start := by
    simp [columnsOfSteps, partialDisplacement]
  simp only [rescaledColumnPath, hZero, hDiff, scaledProbePath, smul_smul]
  rw [show (probeBlockScale W lam n / R) * (probeBlockScale W lam n)⁻¹ = R⁻¹ by
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hScale, one_mul]]

end

end SixVertexJams.RowBridge
