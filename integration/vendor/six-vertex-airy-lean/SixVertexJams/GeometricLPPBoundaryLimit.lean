import SixVertexJams.GeometricLPPBoundaryWindow

/-!
# Critical boundary walks and their Airy-scale drift
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory Probe Brownian
open scoped ENNReal Topology

noncomputable section

def geometricWalkWeights : Weights := ⟨1, 1, 1, one_pos, one_pos, one_pos⟩

def geometricEdgeVertical (q : ℝ) (n : ℕ) : ℝ :=
  geometricCubicScale q * (n : ℝ) ^ (1/3 : ℝ)

def geometricEdgeHorizontal (q : ℝ) (n : ℕ) : ℝ :=
  2 * geometricHorizontalScale q * (n : ℝ) ^ (2/3 : ℝ)

def geometricEdgeTilt (q r : ℝ) (n : ℕ) : ℝ :=
  r / geometricCubicScale q * (n : ℝ) ^ (-(1/3 : ℝ))

def geometricBoundaryTilt (q r : ℝ) (n : ℕ) : ℝ :=
  max (-Real.log q / 2) (-Real.log q - geometricEdgeTilt q r n)

theorem geometricBoundaryTilt_pos {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (r : ℝ) (n : ℕ) :
    0 < geometricBoundaryTilt q r n :=
  (half_pos (neg_pos.mpr (Real.log_neg hq h₁))).trans_le (le_max_left _ _)

theorem tendsto_geometricEdgeTilt (q r : ℝ) : Tendsto (geometricEdgeTilt q r) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1/3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  simpa only [geometricEdgeTilt, mul_zero] using h.const_mul (r / geometricCubicScale q)

theorem tendsto_geometricBoundaryTilt {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (r : ℝ) :
    Tendsto (geometricBoundaryTilt q r) atTop (𝓝 (-Real.log q)) := by
  have h := (tendsto_geometricEdgeTilt q r).const_sub (-Real.log q)
  have hL : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq h₁)
  simpa only [geometricBoundaryTilt, sub_zero, max_eq_right (show -Real.log q / 2 ≤ -Real.log q by linarith)]
    using (tendsto_const_nhds (x := -Real.log q / 2)).max h

theorem eventually_geometricBoundaryTilt_exact {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (r : ℝ) :
    ∀ᶠ n in atTop, Real.exp (-geometricBoundaryTilt q r n) = q * Real.exp (geometricEdgeTilt q r n) := by
  have hL : 0 < -Real.log q / 2 := half_pos (neg_pos.mpr (Real.log_neg hq h₁))
  filter_upwards [(tendsto_geometricEdgeTilt q r).eventually_lt_const hL] with n hn
  unfold geometricBoundaryTilt
  rw [max_eq_right (show -Real.log q / 2 ≤ -Real.log q - geometricEdgeTilt q r n by linarith),
    neg_sub, show geometricEdgeTilt q r n - -Real.log q = Real.log q + geometricEdgeTilt q r n by ring,
    Real.exp_add, Real.exp_log hq]

theorem geometricEdgeVertical_pos {q : ℝ} (hq : 0 < q) (h₁ : q < 1) {n : ℕ} (hn : 0 < n) :
    0 < geometricEdgeVertical q n :=
  mul_pos (geometricCubicScale_pos hq h₁) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

theorem geometricEdgeHorizontal_pos {q : ℝ} (hq : 0 < q) (h₁ : q < 1) {n : ℕ} (hn : 0 < n) :
    0 < geometricEdgeHorizontal q n :=
  mul_pos (mul_pos (by norm_num) (geometricHorizontalScale_pos hq h₁))
    (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

theorem tendsto_geometricEdgeBoundaryDrift {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (r : ℝ) :
    Tendsto (fun n : ℕ =>
      (stepMean geometricWalkWeights (geometricBoundaryTilt q r n) - geometricBoundaryMean q) *
        geometricEdgeHorizontal q n / geometricEdgeVertical q n) atTop (𝓝 (2*r)) := by
  apply (tendsto_geometricBoundaryDrift hq h₁ r).congr'
  filter_upwards [eventually_ge_atTop 1, eventually_geometricBoundaryTilt_exact hq h₁ r] with n hn hp
  rw [stepMean_eq_geometricBoundaryMean geometricWalkWeights rfl (geometricBoundaryTilt_pos hq h₁ r n), hp]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hRatio : (n : ℝ) ^ (2/3 : ℝ) / (n : ℝ) ^ (1/3 : ℝ) = (n : ℝ) ^ (1/3 : ℝ) := by
    rw [← Real.rpow_sub hn']
    norm_num
  dsimp only [geometricEdgeHorizontal, geometricEdgeVertical, geometricEdgeTilt]
  calc
    _ = (geometricBoundaryMean (q * Real.exp (r / geometricCubicScale q * (n : ℝ) ^ (-(1/3 : ℝ)))) -
        geometricBoundaryMean q) * (2 * geometricHorizontalScale q / geometricCubicScale q) *
          ((n : ℝ) ^ (2/3 : ℝ) / (n : ℝ) ^ (1/3 : ℝ)) := by rw [hRatio]
    _ = _ := by ring

theorem tendsto_geometricEdgeBoundaryScale {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (r : ℝ)
    (M : ℕ → ℕ) {S : ℝ}
    (hS : Tendsto (fun n => (M n : ℝ) / geometricEdgeHorizontal q n) atTop (𝓝 S)) :
    Tendsto (fun n => probeBlockScale geometricWalkWeights (geometricBoundaryTilt q r n) (M n) /
      geometricEdgeVertical q n) atTop (𝓝 (Real.sqrt (2*S))) := by
  let X := geometricCubicScale q
  let C := geometricHorizontalScale q
  let V (n : ℕ) := geometricBoundaryVariance (Real.exp (-geometricBoundaryTilt q r n))
  have hv : Tendsto V atTop (𝓝 (geometricBoundaryVariance q)) := by
    have hExp := Real.continuous_exp.continuousAt.tendsto.comp (tendsto_geometricBoundaryTilt hq h₁ r).neg
    rw [neg_neg, Real.exp_log hq] at hExp
    have hV : ContinuousAt geometricBoundaryVariance q := by
      apply ContinuousAt.div continuous_id.continuousAt ((continuous_const.sub continuous_id).pow _).continuousAt
      exact pow_ne_zero _ (sub_pos.mpr h₁).ne'
    exact hV.tendsto.comp hExp
  have hX : 0 < X := geometricCubicScale_pos hq h₁
  have hC : 0 < C := geometricHorizontalScale_pos hq h₁
  have hVariance : geometricBoundaryVariance q * (S * (2*C / X^2)) = 2*S := by
    have h := geometricHorizontalScale_mul_variance hq h₁
    change C * geometricBoundaryVariance q = X ^ 2 at h
    calc
      _ = (2*S * (C * geometricBoundaryVariance q)) / X ^ 2 := by ring
      _ = _ := by rw [h, mul_div_cancel_right₀ _ (pow_ne_zero _ hX.ne')]
  have hLim := Real.continuous_sqrt.continuousAt.tendsto.comp
    (hv.mul (hS.mul_const (2*C/X^2)))
  rw [hVariance] at hLim
  apply hLim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hQ := geometricEdgeVertical_pos hq h₁ (Nat.pos_of_ne_zero (by omega : n ≠ 0))
  have hH := geometricEdgeHorizontal_pos hq h₁ (Nat.pos_of_ne_zero (by omega : n ≠ 0))
  have hPow : ((n : ℝ) ^ (1/3 : ℝ)) ^ 2 = (n : ℝ) ^ (2/3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have hSq : (geometricEdgeVertical q n) ^ 2 = X ^ 2 * (n : ℝ) ^ (2/3 : ℝ) := by
    simp only [geometricEdgeVertical, X, mul_pow, hPow]
  have hRel : (M n : ℝ) / geometricEdgeHorizontal q n * (2*C / X^2) =
      (M n : ℝ) / (geometricEdgeVertical q n)^2 := by
    rw [hSq]
    dsimp only [geometricEdgeHorizontal]
    change ↑(M n) / (2 * C * (n : ℝ) ^ (2/3 : ℝ)) * (2*C/X^2) = _
    field_simp [hC.ne', hX.ne', (Real.rpow_pos_of_pos hN _).ne']
    <;> ring
  have hV0 : 0 ≤ V n :=
    (geometricBoundaryVariance_pos (Real.exp_pos _) (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (geometricBoundaryTilt_pos hq h₁ r n)))).le
  change Real.sqrt (V n * ((M n : ℝ) / geometricEdgeHorizontal q n * (2*C / X^2))) = _
  rw [hRel, Real.sqrt_mul hV0, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hQ.le,
    probeBlockScale, rowVariance_eq_geometricBoundaryVariance geometricWalkWeights rfl
      (geometricBoundaryTilt_pos hq h₁ r n)]
  unfold V
  ring

/-- The boundary laws, on a finite horizon whose length in edge
coordinates converges to `S`. The signed arguments `rL, rR` give
the two exponential perturbations of the boundary parameters. -/
def criticalBoundaryWindowLaw (q : ℝ) (hq : 0 < q) (h₁ : q < 1) (rL rR T S : ℝ)
    (hS : 0 < S) (m n : ℕ) : ProbabilityMeasure C(Icc (-T) T, ℝ) :=
  let lamL := geometricBoundaryTilt q rL n
  let lamR := geometricBoundaryTilt q rR n
  let H := geometricEdgeHorizontal q n
  let Q := geometricEdgeVertical q n
  boundaryWindowLaw T
    (⟨max (S/2) ((m : ℝ)/H), (half_pos hS).trans_le (le_max_left _ _)⟩,
      probeBlockScale geometricWalkWeights lamL m/Q, probeBlockScale geometricWalkWeights lamR m/Q,
      (stepMean geometricWalkWeights lamL - geometricBoundaryMean q)*H/Q,
      (stepMean geometricWalkWeights lamR - geometricBoundaryMean q)*H/Q)
    (scaledGeometricBoundaryLaw geometricWalkWeights rfl (geometricBoundaryTilt_pos hq h₁ rL n) m)
    (scaledGeometricBoundaryLaw geometricWalkWeights rfl (geometricBoundaryTilt_pos hq h₁ rR n) m)

theorem tendsto_criticalBoundaryWindowLaw {q : ℝ} (hq : 0 < q) (h₁ : q < 1)
    (rL rR T : ℝ) {S : ℝ} (hS : 0 < S) (M : ℕ → ℕ)
    (hM : Tendsto M atTop atTop)
    (hMH : Tendsto (fun n => (M n : ℝ) / geometricEdgeHorizontal q n) atTop (𝓝 S)) :
    Tendsto (fun n => criticalBoundaryWindowLaw q hq h₁ rL rR T S hS (M n) n) atTop
      (𝓝 (boundaryWindowLaw T (⟨S,hS⟩, Real.sqrt (2*S), Real.sqrt (2*S), 2*rL, 2*rR)
        brownianUnitLaw brownianUnitLaw)) := by
  have hP : Tendsto (fun n => (⟨max (S/2) ((M n : ℝ)/geometricEdgeHorizontal q n),
      (half_pos hS).trans_le (le_max_left _ _)⟩ : Ioi (0 : ℝ))) atTop
      (𝓝 (⟨S,hS⟩ : Ioi (0 : ℝ))) := by
    apply tendsto_subtype_rng.mpr
    simpa only [max_eq_right (show S/2 ≤ S by linarith)] using
      (tendsto_const_nhds (x := S/2)).max hMH
  let L := -Real.log q
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hq h₁)
  have hK : (Icc (L/2) (2*L)) ⊆ Ioi (0 : ℝ) := fun _ hz => (half_pos hL).trans_le hz.1
  have hN : Icc (L/2) (2*L) ∈ 𝓝 L := Icc_mem_nhds (by linarith) (by linarith)
  have hLeft := tendsto_scaledGeometricBoundaryLaw geometricWalkWeights rfl isCompact_Icc hK
    (geometricBoundaryTilt q rL) M (geometricBoundaryTilt_pos hq h₁ rL)
    ((tendsto_geometricBoundaryTilt hq h₁ rL).eventually hN) hM
  have hRight := tendsto_scaledGeometricBoundaryLaw geometricWalkWeights rfl isCompact_Icc hK
    (geometricBoundaryTilt q rR) M (geometricBoundaryTilt_pos hq h₁ rR)
    ((tendsto_geometricBoundaryTilt hq h₁ rR).eventually hN) hM
  exact tendsto_boundaryWindowLaw
    (hP.prodMk_nhds ((tendsto_geometricEdgeBoundaryScale hq h₁ rL M hMH).prodMk_nhds
      ((tendsto_geometricEdgeBoundaryScale hq h₁ rR M hMH).prodMk_nhds
        ((tendsto_geometricEdgeBoundaryDrift hq h₁ rL).prodMk_nhds
          (tendsto_geometricEdgeBoundaryDrift hq h₁ rR)))))
    hLeft hRight T

end

end SixVertexJams.GeometricLPP
