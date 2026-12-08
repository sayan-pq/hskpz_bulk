import AggarwalHuang.CriticalWatermelonLimits
import AggarwalHuang.HermitianCoordinateCount
import AggarwalHuang.GUERankRigidity

/-!
# Applying the spectral modulus to the critical reference watermelon
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem closedWatermelonLaw_rank_failure_eq {m : ℕ} (i : Fin (m+1))
    (f : UnitPath) (ε : ℝ) :
    (closedWatermelonLaw m : Measure (Block m)) {p | ε ≤ ‖p i-f‖} =
      hermitianBridgeEigenMeasure (m+1) {p | ∃ t : UnitTime,
        ε ≤ |p t (i.cast (Fintype.card_fin (m+1)).symm)-f t|} := by
  let j := i.cast (Fintype.card_fin (m+1)).symm
  let E : Set (HermitianEigenPath (m+1)) := {p | ∃ t : UnitTime, ε ≤ |p t j-f t|}
  have hNorm (p : UnitPath) : ε ≤ ‖p-f‖ ↔ ∃ t : UnitTime, ε ≤ |p t-f t| := by
    rw [← not_lt,ContinuousMap.norm_lt_iff_of_nonempty]
    push_neg
    simp only [ContinuousMap.sub_apply,Real.norm_eq_abs]
  let X : C(Fin (Fintype.card (Fin (m+1))) → ℝ, ℝ) := ⟨fun x => x j,continuous_apply _⟩
  let P (p : HermitianEigenPath (m+1)) : UnitPath := X.comp p
  have hP : Continuous P := ContinuousMap.continuous_postcomp X
  have hE : MeasurableSet E := by
    have hEq : E = {p | ε ≤ ‖P p-f‖} := by
      ext p
      exact (hNorm (P p)).symm
    rw [hEq]
    exact measurableSet_le measurable_const ((hP.sub continuous_const).norm.measurable)
  have hBlock : MeasurableSet ({p : Block m | ε ≤ ‖p i-f‖}) :=
    measurableSet_le measurable_const (((continuous_apply i).sub continuous_const).norm.measurable)
  have hPreimage : reverseBlock ⁻¹' {p : Block m | ε ≤ ‖p i-f‖} =
      bridgeFamilyToDescendingEigenPath ⁻¹' E := by
    ext p
    simp only [mem_preimage,mem_setOf_eq,E,reverseBlock,hNorm,bridgeFamilyToDescendingEigenPath,
      ContinuousMap.coe_mk]
    have hCast : (finCongr (Fintype.card_fin (m+1))) j.rev = i.rev := by
      apply Fin.ext
      simp [j,Fin.val_rev]
    rw [hCast]
  unfold closedWatermelonLaw
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply_of_aemeasurable (continuous_reverseBlock m).measurable.aemeasurable hBlock,
    hPreimage,← Measure.map_apply continuous_bridgeFamilyToDescendingEigenPath.measurable hE,
    closedNonintersectingUnitBridgeLaw_zero_map_descending]

/-- A fixed-time ordered eigenvalue tail controls the whole reference wall. -/
theorem closedWatermelonLaw_rank_failure_le {m K : ℕ} (hK : 0 < K) (i : Fin (m+1))
    (f : UnitPath) (γ : ℝ) {ε Q η d : ℝ} (hε : 0 ≤ ε) (hQ : 5 ≤ Q)
    (hApprox : ∀ t : UnitTime, |bridgeSnapshotScale t*γ-f t| ≤ d)
    (hRoom : ε+18*Q*((m+1:ℕ):ℝ)*((K:ℝ)⁻¹)^(1/3:ℝ)+
      |γ| * Real.sqrt ((K:ℝ)⁻¹)+d < η)
    {q : ℝ≥0∞}
    (hGUE : standardGaussianCoordinates (HermitianCoordinate (m+1))
      {z | 2*ε < |sortedEigenvalues (hermitianOfCoordinates z)
        (i.cast (Fintype.card_fin (m+1)).symm)-γ|} ≤ q) :
    (closedWatermelonLaw m : Measure (Block m)) {p | η ≤ ‖p i-f‖} ≤
      ENNReal.ofReal (((m+1:ℕ):ℝ)^2*8*Real.exp (-Q^2/2))+(K+1:ℕ)*q := by
  let j := i.cast (Fintype.card_fin (m+1)).symm
  rw [closedWatermelonLaw_rank_failure_eq]
  have hTail := hermitianBridge_uniform_location_tail_of_GUE hK j γ hε hQ hGUE
  dsimp only at hTail
  rw [card_hermitianCoordinate_eq_sq,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)] at hTail
  refine (measure_mono ?_).trans hTail
  rintro p ⟨t,ht⟩
  refine ⟨t,?_⟩
  have hTri := (abs_sub_le (p t j) (bridgeSnapshotScale t*γ) (f t)).trans
    (add_le_add_right (hApprox t) |p t j-bridgeSnapshotScale t*γ|)
  change η ≤ |p t j-f t| at ht
  linarith

/-- The deterministic semicircle profile after normalizing the time window. -/
theorem normalizedSemicircleWall_zero_apply {T : ℝ} (hT : 0 < T) (C : ℝ) (t : UnitTime) :
    normalizedSemicircleWall T C 0 (Real.sqrt (T-(-T))) t =
      bridgeSnapshotScale t * (C*T*Real.sqrt T) := by
  let u := (t:ℝ)
  have h₀ : 0 ≤ u*(1-u) := mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
  have hroot : Real.sqrt (T^2-(physicalTime (-T) T t)^2) = 2*T*Real.sqrt (u*(1-u)) := by
    rw [physicalTime_apply]
    change Real.sqrt (T^2-(-T+(T- -T)*u)^2) = _
    rw [show T^2-(-T+(T- -T)*u)^2 = (2*T)^2*(u*(1-u)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2*T)]
  have hDen : Real.sqrt 2 * Real.sqrt (T-(-T)) * Real.sqrt T = 2*T := by
    rw [show T-(-T) = 2*T by ring,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [show Real.sqrt 2*(Real.sqrt 2*Real.sqrt T)*Real.sqrt T =
      (Real.sqrt 2)^2*(Real.sqrt T)^2 by ring,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt hT.le]
  change (C*T/Real.sqrt 2*Real.sqrt (T^2-(physicalTime (-T) T t)^2)-0)/
    Real.sqrt (T-(-T)) = Real.sqrt (u*(1-u))*(C*T*Real.sqrt T)
  rw [hroot,sub_zero,← hDen]
  let D := Real.sqrt (T-(-T))
  let B := Real.sqrt 2
  have hD : D ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  have hB : B ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  change (C*T/B*(B*D*Real.sqrt T*Real.sqrt (u*(1-u))))/D = _
  field_simp

/-- The integer floor in the watermelon size costs at most one inverse
semicircle amplitude, uniformly over the time interval. -/
theorem criticalWatermelonWall_profile_error {m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4))
    (t : UnitTime) :
    let T := criticalRadius m δ
    let N := criticalSemicircleCount m δ
    let q := criticalSemicircleRank m δ
    let A := criticalSemicircleStretch δ*T*Real.sqrt T
    let γ := Real.sqrt (N:ℝ)*semicircleLocation q
    |bridgeSnapshotScale t*γ-
      normalizedSemicircleWall T (criticalSemicircleCoefficient m δ) 0 (Real.sqrt (T-(-T))) t| ≤ A⁻¹ := by
  intro T N q A γ
  have hT : 0 < T := div_pos (criticalTimeScale_pos m) hδ.1
  have hA : 0 < A := by
    change 0 < (1+Real.sqrt δ)*T*Real.sqrt T
    positivity
  have hAsq : A^2 = (criticalSemicircleStretch δ)^2*T^3 := by
    unfold A
    rw [mul_pow,mul_pow,Real.sq_sqrt hT.le]
    ring
  have hFloorUpper : (N:ℝ) ≤ A^2 := by
    rw [hAsq]
    exact Nat.floor_le (by positivity)
  have hFloorLower : A^2 < (N:ℝ)+1 := by
    rw [hAsq]
    exact Nat.lt_floor_add_one _
  have hN : Real.sqrt (N:ℝ) ≤ A := by
    exact (Real.sqrt_le_sqrt hFloorUpper).trans_eq (Real.sqrt_sq hA.le)
  have hDiff : A-Real.sqrt (N:ℝ) ≤ A⁻¹ := by
    rw [← one_div,le_div_iff₀ hA]
    have hMul : (A-Real.sqrt (N:ℝ))*(A+Real.sqrt (N:ℝ)) ≤ 1 := by
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg N),hFloorLower]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (sub_nonneg.mpr hN)).trans hMul
  have hq : q ∈ Icc (0:ℝ) 1 := by
    have hh := (criticalSemicircleRank_le (m := m) hδ).1
    have hCube := pow_le_pow_left₀ hδ.1.le hδ.2.le 3
    refine ⟨hh.1,hh.2.trans ?_⟩
    norm_num at hCube
    linarith
  have hLoc : |semicircleLocation q| ≤ 2 := abs_le.mpr (semicircleLocation_spec hq).1
  rw [normalizedSemicircleWall_zero_apply hT]
  have heq : criticalSemicircleCoefficient m δ*T*Real.sqrt T = A*semicircleLocation q := by
    unfold A criticalSemicircleCoefficient
    change criticalSemicircleStretch δ*semicircleLocation q*T*Real.sqrt T = _
    ring
  rw [heq,show γ = Real.sqrt (N:ℝ)*semicircleLocation q from rfl,← mul_sub,← sub_mul,
    abs_mul,abs_mul,abs_of_nonneg (bridgeSnapshotScale_nonneg _),abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hN)]
  calc
    _ ≤ (1/2)*(A⁻¹*2) :=
      mul_le_mul (bridgeSnapshotScale_le_half _) (mul_le_mul hDiff hLoc
        (abs_nonneg _) (inv_nonneg.mpr hA.le))
        (mul_nonneg (sub_nonneg.mpr hN) (abs_nonneg _)) (by norm_num)
    _ = _ := by ring

/-- The number of Gaussian coordinates along the critical reference cut is
the prescribed semicircle size, including its integer rounding. -/
theorem criticalWatermelon_dimension {m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    (m+1)+criticalWatermelonLowerCount m δ+1 = criticalSemicircleCount m δ := by
  rw [criticalWatermelonLowerCount_spec (m := m) hδ, Nat.add_assoc]

/-- The wall under comparison in Section 19.1 is the first excluded rank. -/
def criticalWatermelonWallRank (m : ℕ) (δ : ℝ) :
    Fin ((m+1)+criticalWatermelonLowerCount m δ+1) :=
  Fin.natAdd (m+1) (0 : Fin (criticalWatermelonLowerCount m δ+1))

/-- One-site rigidity at the actual critical rank yields a uniform bound
for the deterministic semicircle wall used in the lower comparison. -/
theorem criticalWatermelonFloorFailure_le {m K : ℕ} (hK : 0 < K)
    {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4)) {ε Q : ℝ} (hε : 0 ≤ ε) (hQ : 5 ≤ Q)
    {q : ℝ≥0∞} :
    let T := criticalRadius m δ
    let N := (m+1)+criticalWatermelonLowerCount m δ+1
    let A := criticalSemicircleStretch δ*T*Real.sqrt T
    let γ := Real.sqrt (N:ℝ)*semicircleLocation (criticalSemicircleRank m δ)
    let i := (criticalWatermelonWallRank m δ).cast (Fintype.card_fin N).symm
    (ε+18*Q*(N:ℝ)*((K:ℝ)⁻¹)^(1/3:ℝ)+ |γ| * Real.sqrt ((K:ℝ)⁻¹)+A⁻¹ <
      criticalCount m^(-(1/6:ℝ))/Real.sqrt (T-(-T))) →
    (standardGaussianCoordinates (HermitianCoordinate N)
      {z | 2*ε < |sortedEigenvalues (hermitianOfCoordinates z) i-γ|} ≤ q) →
    criticalWatermelonFloorFailure m δ ≤
      ENNReal.ofReal ((N:ℝ)^2*8*Real.exp (-Q^2/2))+(K+1:ℕ)*q := by
  intro T N A γ i hRoom hGUE
  unfold criticalWatermelonFloorFailure
  have hApprox (t : UnitTime) : |bridgeSnapshotScale t*γ-
      normalizedSemicircleWall T (criticalSemicircleCoefficient m δ) 0 (Real.sqrt (T-(-T))) t| ≤ A⁻¹ := by
    dsimp only [γ,N]
    rw [criticalWatermelon_dimension hδ]
    exact criticalWatermelonWall_profile_error hδ t
  exact closedWatermelonLaw_rank_failure_le hK (criticalWatermelonWallRank m δ) _ γ hε hQ
    hApprox hRoom hGUE

end
end AggarwalHuang
