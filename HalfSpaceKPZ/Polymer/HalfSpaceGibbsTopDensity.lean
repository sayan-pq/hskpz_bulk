module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsTopCharacter
public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsTopEnergy
public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsBlock

/-! # The top-line soft log-gamma bridge density -/

public section

open Real MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The alternating log-gamma edge density tilted by the soft energy
of the fixed second line. -/
@[expose] noncomputable def halfSpaceTopSoftDensity (T : ℕ) (θ : ℝ)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) : ℝ≥0∞ :=
  zigzagLogGammaEdgeProduct θ (2*T) (fun i ↦ triangularLogLineValue T x i 0) *
    ENNReal.ofReal (exp (-∑ i ∈ Finset.range (2*T+1), halfSpaceTopNeighborEnergyAt T x i))

private noncomputable def topLogWeight (T : ℕ) (θ : ℝ)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) : ℝ :=
  -(2*θ)*(∑ i ∈ Finset.range (2*T), zigzagSign i*triangularLogLineValue T x i 0)-
    (∑ i ∈ Finset.range (2*T), exp (zigzagIncrement (fun j ↦ triangularLogLineValue T x j 0) i))-
    (∑ i ∈ Finset.range (2*T+1), halfSpaceTopNeighborEnergyAt T x i)

private noncomputable def topEndpointDensity (T : ℕ) (θ : ℝ)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) : ℝ :=
  (Gamma θ)⁻¹^(2*T)*exp (θ*(triangularLogLineValue T x 0 0-
    zigzagSign (2*T)*triangularLogLineValue T x (2*T) 0))

private theorem topEndpointDensity_pos (T : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) : 0 < topEndpointDensity T θ x := by
  unfold topEndpointDensity
  exact mul_pos (pow_pos (inv_pos.mpr (Gamma_pos_of_pos hθ)) _) (exp_pos _)

private theorem halfSpaceTopSoftDensity_eq (T : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) :
    halfSpaceTopSoftDensity T θ x = ENNReal.ofReal (topEndpointDensity T θ x*exp (topLogWeight T θ x)) := by
  rw [halfSpaceTopSoftDensity,zigzagLogGammaEdgeProduct_fixed_endpoints hθ]
  change ENNReal.ofReal (topEndpointDensity T θ x) * _ * _ = _
  rw [mul_assoc,← ENNReal.ofReal_mul (exp_nonneg _),← exp_add,
    ← ENNReal.ofReal_mul (topEndpointDensity_pos T hθ x).le]
  rfl

private theorem exp_density_mul_ratio (C x y : ℝ) (hC : 0 ≤ C) :
    ENNReal.ofReal (C*exp x) = ENNReal.ofReal (C*exp y)*ENNReal.ofReal (exp (x-y)) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg hC (exp_nonneg _)),mul_assoc,← exp_add]
  rw [show y+(x-y) = x by ring]

/-- On each fiber with both top endpoints and all lower lines fixed, the
actual array density is a positive finite constant times the soft
log-gamma bridge density. -/
theorem grskTriangleLogDensity_factor_top {T : ℕ} (hT : 0 < T) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) (x y : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (hLower : ∀ z : HalfSpaceZigzagIndex T, 0 < z.val.2 →
      x (halfSpaceZigzagEquiv T z) = y (halfSpaceZigzagEquiv T z))
    (hWall : triangularLogLineValue T x 0 0 = triangularLogLineValue T y 0 0)
    (hTip : triangularLogLineValue T x (2*T) 0 = triangularLogLineValue T y (2*T) 0) :
    let F := grskTrapezoidLogOutputDensity (T := (T:ℤ)) (m := 0) le_rfl (Int.natCast_nonneg T) θ α
    F x = F y / halfSpaceTopSoftDensity T θ y * halfSpaceTopSoftDensity T θ x := by
  intro F
  let X (z : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) := expArray (triangleReflectedLogs T z)
  let j := grskReflectedTrapezoidLastDiagonal (T := (T:ℤ)) (m := 0) le_rfl (Int.natCast_nonneg T)
  let E (z : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) :=
    -grskEnergyOn (grskReflectedTrapezoid (T := (T:ℤ)) 0) (X z)/2-
      θ*grskTrapezoidLogType (T:ℤ) 0 (X z)-α*(grskAlternatingLog (X z) j-2*(((j.val+1)/2:ℕ):ℝ)*log 2)
  let C := ∏ p : GRSKTrapezoidLowerIndex (T:ℤ) 0,
    grskSymmetricScale p.val ^ grskSymmetricShape θ α p.val / Gamma (grskSymmetricShape θ α p.val)
  have hF (z : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) : F z = ENNReal.ofReal (C*exp (E z)) := rfl
  have hC : 0 ≤ C := Finset.prod_nonneg fun p _ ↦ div_nonneg
    (rpow_nonneg (grskSymmetricScale_pos p.val).le _) (Gamma_pos_of_pos (grskSymmetricShape_pos hθ hα p.val)).le
  have hEnergy := halfSpaceZigzag_energyDifference_eq_top T x y hLower
  rw [Finset.sum_sub_distrib,halfSpaceTopEnergy_eq_free_add_neighbor hT,halfSpaceTopEnergy_eq_free_add_neighbor hT,
    ← grskTriangle_energy_eq_zigzag T x,← grskTriangle_energy_eq_zigzag T y,
    ← triangleReflectedLogs_expArray,← triangleReflectedLogs_expArray] at hEnergy
  have hType := grskTriangle_logType_difference_fixedEndpoints T x y hLower hWall hTip
  have hWallType := grskTriangle_alternatingLog_eq_fixedWall T x y hLower hWall
  have hE : E x-E y = topLogWeight T θ x-topLogWeight T θ y := by
    dsimp only [E,X,topLogWeight]
    rw [hWallType]
    simp only [mul_sub,Finset.sum_sub_distrib] at hType
    linarith only [hEnergy,congrArg (θ*·) hType]
  have hFRel : F x = F y*ENNReal.ofReal (exp (topLogWeight T θ x-topLogWeight T θ y)) := by
    rw [hF x,hF y,exp_density_mul_ratio C (E x) (E y) hC,hE]
  have hEndpoints : topEndpointDensity T θ x = topEndpointDensity T θ y := by
    simp only [topEndpointDensity,hWall,hTip]
  have hBRel : halfSpaceTopSoftDensity T θ x = halfSpaceTopSoftDensity T θ y *
      ENNReal.ofReal (exp (topLogWeight T θ x-topLogWeight T θ y)) := by
    rw [halfSpaceTopSoftDensity_eq T hθ,halfSpaceTopSoftDensity_eq T hθ,hEndpoints]
    exact exp_density_mul_ratio _ _ _ (topEndpointDensity_pos T hθ y).le
  have hB0 : halfSpaceTopSoftDensity T θ y ≠ 0 := by
    rw [halfSpaceTopSoftDensity_eq T hθ]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (topEndpointDensity_pos T hθ y) (exp_pos _))).ne'
  have hBTop : halfSpaceTopSoftDensity T θ y ≠ ∞ := by
    rw [halfSpaceTopSoftDensity_eq T hθ]
    exact ENNReal.ofReal_ne_top
  rw [hFRel,hBRel,← mul_assoc,ENNReal.div_mul_cancel hB0 hBTop]

end HalfSpaceKPZ.Polymer
