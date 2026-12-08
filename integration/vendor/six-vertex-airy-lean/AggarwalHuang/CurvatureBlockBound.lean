import AggarwalHuang.CurvatureLocalReduction
import AggarwalHuang.CurvatureProfileC1Bound

/-!
# Uniform value and first-derivative bounds for the middle block
-/

namespace AggarwalHuang

open MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

theorem curvatureBoundaryProfile_bounds {n : ℕ} {A t : ℝ} (hA : 0 ≤ A)
    (ht : t ∈ Icc (-(A*onScaleTime n)) (A*onScaleTime n)) :
    -(A^2+2*airyRankConstant)*onScaleTime n^2 ≤ curvatureBoundaryProfile t (2*n) ∧
      curvatureBoundaryProfile t n ≤ 0 := by
  have hr : 0 ≤ onScaleTime n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have htAbs : |t| ≤ A*onScaleTime n := abs_le.mpr ht
  have htSquare := sq_le_sq₀ (abs_nonneg t) (mul_nonneg hA hr) |>.mpr htAbs
  rw [sq_abs,mul_pow] at htSquare
  have hSqrt : 1 ≤ Real.sqrt 2 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    nlinarith only [h,Real.sqrt_nonneg 2]
  have htDiv : t^2/Real.sqrt 2 ≤ t^2 := div_le_self (sq_nonneg t) hSqrt
  have hRank : (2*(n:ℝ))^(2/3:ℝ) ≤ 2*onScaleTime n^2 := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg n),onScaleTime_sq]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤2) (by norm_num : (2/3:ℝ)≤1))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hDepth := mul_le_mul_of_nonneg_left hRank airyRankConstant_nonneg
  have hDepth₀ := mul_nonneg airyRankConstant_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) (2/3:ℝ))
  constructor
  · unfold curvatureBoundaryProfile
    nlinarith only [htSquare,htDiv,hDepth]
  · unfold curvatureBoundaryProfile
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (div_nonneg (sq_nonneg t)
      (Real.sqrt_nonneg 2))) hDepth₀)

theorem normalizedCurvatureBlockPath_bound {m : ℕ} {A η : ℝ}
    (hA : 0 ≤ A) {L : Ensemble}
    (hL : L ∈ curvatureBoundaryGood (m+1) A η) {Z : Block m}
    (hZ : AcceptsBlock (-(A*onScaleTime (m+1))) (A*onScaleTime (m+1)) (m+1) m L Z) :
    ∀ (j : Fin (m+1)) (s : ℝ),
      |normalizedCurvatureBlockPath A j Z s| ≤ A^2+2*airyRankConstant+η := by
  intro j s
  let n := m+1
  let r := onScaleTime n
  let T := A*r
  let u := projIcc 0 1 zero_le_one ((s/A+1)/2)
  let t := physicalTime (-T) T u
  have hr : 0 < r := onScaleTime_pos (Nat.succ_pos m)
  have hT : 0 ≤ T := mul_nonneg hA hr.le
  have ht : t ∈ Icc (-T) T := by
    dsimp only [t]
    rw [physicalTime_apply]
    constructor <;> nlinarith only [u.property.1,u.property.2,hT]
  obtain ⟨hProfileLower,hProfileUpper⟩ := curvatureBoundaryProfile_bounds hA ht
  have hUpper := (abs_le.mp (hL.2.1 t ht)).2
  have hLower := (abs_le.mp (hL.2.2 t ht)).1
  have hOrder : Antitone (fun i : Fin (m+1) => Z i u) :=
    (Fin.strictAnti_iff_succ_lt.mpr (fun i => hZ.1 i u)).antitone
  have hTop := hOrder (Fin.zero_le j)
  have hBottom := hOrder (Fin.le_last j)
  have hAvoidTop := hZ.2.2 (Nat.succ_pos m) u
  have hAvoidBottom := hZ.2.1 u
  have hIndex : m+1+m+1 = 2*(m+1) := by omega
  rw [hIndex] at hAvoidBottom
  have hValue : |Z j u| ≤ (A^2+2*airyRankConstant+η)*r^2 := by
    apply abs_le.mpr
    constructor
    · change -(A^2+2*airyRankConstant)*r^2 ≤ curvatureBoundaryProfile t (2*n) at hProfileLower
      change -(η*r^2) ≤ L (2*n) t-curvatureBoundaryProfile t (2*n) at hLower
      change L (2*n) t < Z (Fin.last m) u at hAvoidBottom
      nlinarith only [hProfileLower,hLower,hAvoidBottom,hBottom]
    · change curvatureBoundaryProfile t n ≤ 0 at hProfileUpper
      change L (n-1) t-curvatureBoundaryProfile t n ≤ η*r^2 at hUpper
      change Z 0 u < L (n-1) t at hAvoidTop
      have hNonneg : 0 ≤ A^2+2*airyRankConstant :=
        add_nonneg (sq_nonneg A) (mul_nonneg (by norm_num) airyRankConstant_nonneg)
      nlinarith only [hProfileUpper,hUpper,hAvoidTop,hTop,mul_nonneg hNonneg (sq_nonneg r)]
  change |(r^2)⁻¹*Z j u| ≤ _
  rw [abs_mul,abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr))]
  have h := mul_le_mul_of_nonneg_left hValue (inv_nonneg.mpr (sq_nonneg r))
  convert h using 1
  field_simp [hr.ne']

theorem ae_acceptsBlock_avoidanceBlockMeasure (diffusion a b : ℝ) (k m : ℕ) (L : Ensemble) :
    ∀ᵐ Z ∂avoidanceBlockMeasure diffusion a b k m L, AcceptsBlock a b k m L Z := by
  unfold avoidanceBlockMeasure
  exact Measure.ae_smul_measure (ae_restrict_mem (isOpen_acceptsBlock a b k m L).measurableSet) _

theorem ae_normalizedCurvatureBlockPath_bound {m : ℕ} {A η : ℝ}
    (hA : 0 ≤ A) {L : Ensemble}
    (hL : L ∈ curvatureBoundaryGood (m+1) A η) :
    ∀ᵐ Z ∂avoidanceBlockMeasure 1 (-(A*onScaleTime (m+1)))
      (A*onScaleTime (m+1)) (m+1) m L,
      ∀ (j : Fin (m+1)) (s : ℝ),
        |normalizedCurvatureBlockPath A j Z s| ≤ A^2+2*airyRankConstant+η := by
  filter_upwards [ae_acceptsBlock_avoidanceBlockMeasure 1
    (-(A*onScaleTime (m+1))) (A*onScaleTime (m+1)) (m+1) m L] with Z hZ
  exact normalizedCurvatureBlockPath_bound hA hL hZ

theorem curvatureBlock_globalApproximation_exists_C1Bound {m : ℕ} {A η : ℝ}
    (hA : 0 < A) (hη : 0 ≤ η) (hηOne : η ≤ 1)
    (hLog : 1 ≤ Real.log ((m+1:ℕ):ℝ)) {L : Ensemble}
    (hL : L ∈ curvatureBoundaryGood (m+1) A η) {Z : Block m}
    (hZ : AcceptsBlock (-(A*onScaleTime (m+1))) (A*onScaleTime (m+1)) (m+1) m L Z)
    (j : Fin (m+1))
    (hApprox : Z ∈ curvatureGlobalApproximationEvent (normalizedCurvatureBlockPath A j) A η (m+1)) :
    let M := A^2+2*airyRankConstant+η
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
      (∀ s ∈ Icc (-A/2) (A/2),
        |g s-normalizedCurvatureBlockPath A j Z s| < ((m+1:ℕ):ℝ)^(-(13/15:ℝ)) ∧
        |deriv (deriv g) s+Real.sqrt 2| ≤ η^(1/8:ℝ)+(Real.log ((m+1:ℕ):ℝ))^(-(1/4:ℝ))) ∧
      ∀ s ∈ Icc (-A/2) (A/2), |g s| ≤ M+1 ∧
        |deriv g s| ≤ 2*(M+1)/A+2*(2+Real.sqrt 2)*A := by
  exact curvatureGlobalApproximation_exists_C1Bound hA hη hηOne
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)) hLog
    (fun s _ => normalizedCurvatureBlockPath_bound hA.le hL hZ j s) hApprox

end

end AggarwalHuang
