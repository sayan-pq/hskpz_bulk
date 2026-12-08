import AggarwalHuang.GibbsChordSnapshot

/-!
# Centered bottom bridges near either endpoint

The Brownian variance at the test site controls the one-sided scales
of Lemma 7.3. A strictly positive padding permits the same proof
at the two endpoint times and for closed tail events.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

private theorem snapshotScale_bounds {a b : ℝ} (hab : a < b) (t : UnitTime) (n : ℕ) :
    Real.sqrt (b-a)*bridgePointDeviation t*Real.sqrt (n:ℝ) ≤
      Real.sqrt ((n:ℝ)*(physicalTime a b t-a)) ∧
    Real.sqrt (b-a)*bridgePointDeviation t*Real.sqrt (n:ℝ) ≤
      Real.sqrt ((n:ℝ)*(b-physicalTime a b t)) := by
  let u := (t:ℝ)
  have hu : u ∈ Icc (0:ℝ) 1 := t.property
  have hba : 0 ≤ b-a := sub_nonneg.mpr hab.le
  have hσ : 0 ≤ bridgePointDeviation t := Real.sqrt_nonneg _
  have h₁ : physicalTime a b t - a = (b-a)*u := by rw [physicalTime_apply]; dsimp only [u]; ring
  have h₂ : b - physicalTime a b t = (b-a)*(1-u) := by rw [physicalTime_apply]; dsimp only [u]; ring
  have hSq : (Real.sqrt (b-a)*bridgePointDeviation t*Real.sqrt (n:ℝ))^2 =
      (b-a)*(u*(1-u))*(n:ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hba, Real.sq_sqrt (Nat.cast_nonneg n)]
    change (b-a) * (Real.sqrt (u*(1-u)))^2 * _ = _
    rw [Real.sq_sqrt (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))]
  have hL : 0 ≤ Real.sqrt (b-a)*bridgePointDeviation t*Real.sqrt (n:ℝ) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hσ) (Real.sqrt_nonneg _)
  constructor
  · apply (Real.le_sqrt hL ?_).mpr
    · rw [hSq,h₁]
      have hU := mul_le_mul_of_nonneg_left (show 1-u ≤ 1 by linarith only [hu.1]) hu.1
      have hV := mul_le_mul_of_nonneg_left hU (mul_nonneg hba (Nat.cast_nonneg (α := ℝ) n))
      nlinarith only [hV]
    · rw [h₁]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hba hu.1)
  · apply (Real.le_sqrt hL ?_).mpr
    · rw [hSq,h₂]
      have hU := mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.mpr hu.2)
      have hV := mul_le_mul_of_nonneg_left hU (mul_nonneg hba (Nat.cast_nonneg (α := ℝ) n))
      nlinarith only [hV]
    · rw [h₂]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hba (sub_nonneg.mpr hu.2))

/-- The bottom-bridge estimate used in Lemma 7.3 follows from the
fixed-time Hermitian spectral radius estimate. -/
theorem hasCenteredBottomBridgeTails_of_snapshot {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hSpec : ∀ (n : ℕ) (t : UnitTime),
      hermitianBridgeEigenMeasure n {p | bridgePointDeviation t*((15/4)*Real.sqrt (n:ℝ)) < ‖p t‖} ≤
        ENNReal.ofReal (C*Real.exp (-c*(n:ℝ)))) :
    HasCenteredBottomBridgeTails := by
  obtain ⟨K,hK,hLog⟩ := exists_exp_le_exp_neg_logCube_tail hc
  let D := 1+2*C*K
  have hD : 1 < D := lt_add_of_pos_right _ (by positivity)
  refine ⟨D,hD,?_⟩
  intro i a b hab L hOrder ha hb hAcc t
  let σ := Real.sqrt (b-a)
  let q := ((i:ℝ)+1) ^ (-(50:ℝ))
  let τ := bridgePointDeviation t
  let R := (15/4)*Real.sqrt ((i+1 : ℕ):ℝ)
  let r := 4*τ*Real.sqrt ((i+1 : ℕ):ℝ)+q/(2*σ)
  let δ := C*Real.exp (-c*((i+1 : ℕ):ℝ))
  have hσ : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hq : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  have hτ : 0 ≤ τ := Real.sqrt_nonneg _
  have hGap : bridgePointDeviation t*R < r := by
    have hPos : 0 < q/(2*σ) := div_pos hq (by positivity)
    have hP := mul_nonneg hτ (Real.sqrt_nonneg ((i+1 : ℕ):ℝ))
    change τ*((15/4)*Real.sqrt ((i+1 : ℕ):ℝ)) <
      4*τ*Real.sqrt ((i+1 : ℕ):ℝ)+q/(2*σ)
    nlinarith only [hP,hPos]
  have hδ : 0 < δ := mul_pos hC (Real.exp_pos _)
  have hTail := avoidanceBlockMeasure_bottom_snapshot_tail_of_gap hab hOrder ha hb hAcc
    t hGap hδ (hSpec (i+1) t)
  have hRate : ENNReal.ofReal (2*δ) ≤
      ENNReal.ofReal (D*Real.exp (-(Real.log (i+1 : ℕ))^3)) := by
    apply ENNReal.ofReal_le_ofReal
    dsimp only [δ]
    rw [← mul_assoc 2 C]
    have h := mul_le_mul_of_nonneg_left (hLog (i+1)) (show 0 ≤ 2*C by positivity)
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_nonneg _)
  have hFactor : σ*r = 4*(σ*τ*Real.sqrt ((i+1 : ℕ):ℝ))+q/2 := by
    dsimp only [r]
    field_simp [hσ.ne']
  have hLeft := (snapshotScale_bounds hab t (i+1)).1
  have hRight := (snapshotScale_bounds hab t (i+1)).2
  simp only [Nat.cast_add, Nat.cast_one] at hLeft hRight
  constructor
  · refine (measure_mono ?_).trans (hTail.trans hRate)
    intro Z hz
    change Z (Fin.last i) t ≤
      -4*Real.sqrt (((i:ℝ)+1)*(physicalTime a b t-a))-q at hz
    change Z (Fin.last i) t < -σ*r
    rw [neg_mul, hFactor]
    dsimp only [σ,τ]
    push_cast
    linarith only [hLeft,hz,hq]
  · refine (measure_mono ?_).trans (hTail.trans hRate)
    intro Z hz
    change Z (Fin.last i) t ≤
      -4*Real.sqrt (((i:ℝ)+1)*(b-physicalTime a b t))-q at hz
    change Z (Fin.last i) t < -σ*r
    rw [neg_mul, hFactor]
    dsimp only [σ,τ]
    push_cast
    linarith only [hRight,hz,hq]

theorem hasCenteredBottomBridgeTails : HasCenteredBottomBridgeTails :=
  hasCenteredBottomBridgeTails_of_snapshot (C := 2) (c := 761/800)
    (by norm_num) (by norm_num) hermitianBridgeEigenMeasure_snapshot_tail_fifteen_fourths

/-- Lemma 7.3 for diffusion-one Brownian Gibbs ensembles. -/
theorem hasOnePairRegularity_of_brownianGibbs {μ : Measure Ensemble}
    [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ) : HasOnePairRegularity μ :=
  hasOnePairRegularity_of_bottomBridgeTails hG hasCenteredBottomBridgeTails

end

end AggarwalHuang
