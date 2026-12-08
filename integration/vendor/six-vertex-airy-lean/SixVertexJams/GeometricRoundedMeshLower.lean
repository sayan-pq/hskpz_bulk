import SixVertexJams.GeometricRoundedMeshGeometry

/-! # A vanishing continuation budget for the dyadic mesh -/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

def roundedMeshContinuationBudget (q A : ℝ) (j : ℕ) : ℝ :=
  A / geometricCubicScale q * roundedMeshFraction j ^ (1/3:ℝ)

theorem tendsto_roundedMeshContinuationBudget_zero (q A : ℝ) :
    Tendsto (roundedMeshContinuationBudget q A) atTop (𝓝 0) := by
  unfold roundedMeshContinuationBudget
  have hp : 0 < (1/3:ℝ) := by norm_num
  have h := ((Real.continuousAt_rpow_const (0:ℝ) (1/3) (Or.inr hp.le)).tendsto.comp
    tendsto_roundedMeshFraction_zero).const_mul (A/geometricCubicScale q)
  simpa only [Real.zero_rpow hp.ne', mul_zero, Function.comp_def] using h

private theorem tendsto_roundedMeshFreshSize (j : ℕ) :
    Tendsto (fun n => roundedMeshFuture j n - n - 1) atTop atTop := by
  let η := roundedMeshFraction j
  have h := (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop
    (roundedMeshFraction_pos j)
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [h.eventually (eventually_ge_atTop (((N+1:ℕ):ℝ)))] with n hn
  have hFloor : N+1 ≤ ⌊η*((n:ℝ)+1)⌋₊ := Nat.le_floor hn
  change N ≤ n + ⌊η*((n:ℝ)+1)⌋₊ - n - 1
  omega

/-- For every fixed dyadic mesh, a single lower quantile for fresh
near-diagonal rectangles controls all compact-window exits. Its budget
in the old height normalization tends to zero with mesh refinement. -/
theorem exists_roundedMesh_continuation_budget {q T : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (hT : 0 < T)
    {hd : ENNReal.ofReal q * ENNReal.ofReal q < 1}
    (hWeak : HasOneTimeBulkExitLimit q hd) {p : ℝ≥0∞} (hp : p < 1) :
    ∃ A ≥ 0, ∀ j : ℕ, ∀ᶠ n in atTop,
      ∃ hm : n < roundedMeshFuture j n, ∀ a : AxisEntrance n n, |exitTime q n a| ≤ T →
        p ≤ freshCellLaw (n+1) (roundedMeshFuture j n+1) (ENNReal.ofReal q * ENNReal.ofReal q)
          {post | -roundedMeshContinuationBudget q A j ≤
            (geometricRoundedExitMesh q T j n).centeredContinuation hm q post a} := by
  let Υ := 2 * geometricHorizontalScale q
  let χ := geometricCubicScale q
  have hΥ : 0 < Υ := mul_pos (by norm_num) (geometricHorizontalScale_pos hq hq₁)
  have hχ : 0 < χ := geometricCubicScale_pos hq hq₁
  let B := 4*T*Υ
  have hB : 0 < B := by dsimp [B]; positivity
  let L (n : ℕ) := ⌈B*exitFluctuationUnit n^2⌉₊
  have hWidth : ∀ᶠ n in atTop, (L n:ℝ) ≤ (B+1)*exitFluctuationUnit n^2 := by
    apply Eventually.of_forall
    intro n
    have h := Nat.ceil_lt_add_one (mul_nonneg hB.le (sq_nonneg (exitFluctuationUnit n)))
    have hX : 1 ≤ exitFluctuationUnit n^2 := one_le_pow₀ (exitFluctuationUnit_one_le n)
    dsimp only [L]
    nlinarith only [h,hX]
  obtain ⟨A,hA,hLow⟩ := exists_eventually_lowerContinuation_of_oneTimeBulkExitLimit
    hq hq₁ hWeak L (by positivity : 0 < B+1) hWidth hp
  refine ⟨A,hA,?_⟩
  intro j
  let η := roundedMeshFraction j
  have hη : 0 < η := roundedMeshFraction_pos j
  have hη₁ : η ≤ 1 := roundedMeshFraction_le_one j
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hEta := (hN.const_mul_atTop hη).eventually (eventually_ge_atTop (2:ℝ))
  have hMesh := ((tendsto_geometricEdgeHorizontal_succ hq hq₁).const_mul_atTop
    (roundedMeshSpacing_pos hT j)).eventually (eventually_ge_atTop (1:ℝ))
  filter_upwards [eventually_roundedMeshFuture_gt j, (tendsto_roundedMeshFreshSize j).eventually hLow,
    hEta, hMesh] with n hm hL hEn hD
  refine ⟨hm,?_⟩
  intro a ha
  let m := roundedMeshFuture j n
  let s := m-n-1
  let X := exitFluctuationUnit n
  let Y := exitFluctuationUnit s
  have hm' : n < m := hm
  have hX : 0 < X := zero_lt_one.trans_le (exitFluctuationUnit_one_le n)
  have hY : 0 < Y := zero_lt_one.trans_le (exitFluctuationUnit_one_le s)
  have hSize : (s:ℝ)+1 = (⌊η*((n:ℝ)+1)⌋₊:ℝ) := by
    have h := (Nat.sub_add_cancel (show 1 ≤ m-n by omega))
    have he : m-n = ⌊η*((n:ℝ)+1)⌋₊ := by
      change n + ⌊η*((n:ℝ)+1)⌋₊ - n = _
      exact Nat.add_sub_cancel_left _ _
    exact_mod_cast h.trans he
  have hYCube : Y^3 = (⌊η*((n:ℝ)+1)⌋₊:ℝ) :=
    (exitFluctuationUnit_cube s).trans hSize
  have hXCube : X^3 = (n:ℝ)+1 := exitFluctuationUnit_cube n
  have hHalf : η/2*X^3 ≤ Y^3 := by
    rw [hYCube,hXCube]
    have hf := Nat.lt_floor_add_one (η*((n:ℝ)+1))
    change 2 ≤ η*((n:ℝ)+1) at hEn
    nlinarith only [hf,hEn]
  have hXY : η/2*X^2 ≤ Y^2 := by
    have h1 : 0 ≤ η/2 := by positivity
    have h2 : η/2 ≤ 1 := by linarith
    have hCub : (η/2*X^2)^3 ≤ (Y^2)^3 := by
      calc
        _ = (η/2)^3 * (X^3)^2 := by ring
        _ ≤ (η/2)^2 * (X^3)^2 := mul_le_mul_of_nonneg_right
          (by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) h2) (sq_nonneg _)
        _ = (η/2*X^3)^2 := by ring
        _ ≤ (Y^3)^2 := pow_le_pow_left₀ (by positivity) hHalf _
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hCub
  have hHoriz : geometricEdgeHorizontal q (n+1) = Υ*X^2 := by
    simp only [geometricEdgeHorizontal, Υ, X, exitFluctuationUnit, Nat.cast_add, Nat.cast_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hStep : (roundedMeshStep q T j n:ℝ) ≤ B*Y^2 := by
    have hC := Nat.ceil_lt_add_one (mul_nonneg (roundedMeshSpacing_pos hT j).le
      (geometricEdgeHorizontal_pos hq hq₁ (Nat.succ_pos n)).le)
    change 1 ≤ roundedMeshSpacing T j * geometricEdgeHorizontal q (n+1) at hD
    have hD' : (roundedMeshStep q T j n:ℝ) ≤ 2 * (T*η) * (Υ*X^2) := by
      dsimp only [roundedMeshStep]
      rw [hHoriz] at hC hD
      change 1 ≤ T*η*(Υ*X^2) at hD
      change (⌈T*η*(Υ*X^2)⌉₊:ℝ) < T*η*(Υ*X^2)+1 at hC
      change (⌈T*η*geometricEdgeHorizontal q (n+1)⌉₊:ℝ) ≤ _
      rw [hHoriz]
      linarith only [hC,hD]
    have h' := mul_le_mul_of_nonneg_left hXY (show 0 ≤ 4*T*Υ by positivity)
    dsimp only [B]
    nlinarith only [hD', h']
  have hGap : (geometricRoundedExitMesh q T j n).continuationGap a ≤ L s := by
    refine (roundedMesh_continuationGap_le_step hq hq₁ hT j n a ha).trans ?_
    have h := hStep.trans (Nat.le_ceil (B*Y^2))
    exact_mod_cast h
  have hYu : Y ≤ η^(1/3:ℝ) * X := by
    have hF := Nat.floor_le (show 0 ≤ η*((n:ℝ)+1) by positivity)
    have h : (s:ℝ)+1 ≤ η*((n:ℝ)+1) := hSize.le.trans hF
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ (s:ℝ)+1) h
      (show 0 ≤ (1/3:ℝ) by norm_num)
    rw [Real.mul_rpow hη.le (by positivity)] at hp
    exact hp
  have hBudget : A*Y ≤ roundedMeshContinuationBudget q A j * geometricEdgeVertical q (n+1) := by
    have h := mul_le_mul_of_nonneg_left hYu hA
    have hX' : geometricEdgeVertical q (n+1) = χ*X := by
      simp only [geometricEdgeVertical, χ, X, exitFluctuationUnit, Nat.cast_add, Nat.cast_one]
    rw [hX']
    unfold roundedMeshContinuationBudget
    change _ ≤ A/χ * η^(1/3:ℝ) * (χ*X)
    exact h.trans_eq (by field_simp [hχ.ne'])
  exact (geometricRoundedExitMesh q T j n).continuation_lower_of_continuation hm a hq hq₁
    (L s) hGap hBudget hL

end

end SixVertexJams.GeometricLPP
