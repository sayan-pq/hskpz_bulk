import AggarwalHuang.CriticalCurvatureInput
import AggarwalHuang.CurvatureLocalProbability

/-!
# The bridge curvature theorem reduced to local approximation
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def normalizedCurvatureBlockPath {m : ℕ} (A : ℝ) (j : Fin (m+1))
    (Z : Block m) (s : ℝ) : ℝ :=
  (onScaleTime (m+1)^2)⁻¹ *
    Z j (projIcc 0 1 zero_le_one ((s/A+1)/2))

theorem normalizedBridgeCurvature_of_globalApproximation {m : ℕ} {A δ : ℝ}
    (hA : 0 < A) (j : Fin (m+1)) :
    curvatureGlobalApproximationEvent (normalizedCurvatureBlockPath A j) A δ (m+1) ⊆
      normalizedBridgeCurvatureEvent A
        (δ^(1/8:ℝ)+(Real.log ((m+1:ℕ):ℝ))^(-(1/4:ℝ))) j := by
  rintro Z ⟨g,hg,hApprox⟩
  let n := m+1
  let r := onScaleTime n
  let T := A*r
  have hr : 0 < r := onScaleTime_pos (Nat.succ_pos m)
  have hn : 0 < (n:ℝ) := by dsimp only [n]; positivity
  have hScale : r^2*(n:ℝ)^(-(13/15:ℝ)) = (n:ℝ)^(-(1/5:ℝ)) := by
    rw [onScaleTime_sq,← Real.rpow_add hn]
    norm_num
  refine ⟨g,⟨hg.continuous.continuousOn,fun s hs =>
    ⟨hg.differentiable (by norm_num) s,hg.differentiable_deriv_two s,
      (hApprox s ⟨by simpa only [neg_div] using hs.1.le,hs.2.le⟩).2⟩⟩,?_⟩
  intro u hu
  let s := r⁻¹*physicalTime (-T) T u
  have hs : s ∈ Icc (-A/2) (A/2) := by
    rw [show -A/2 = -(A/2) by ring]
    apply abs_le.mp
    change |r⁻¹*physicalTime (-T) T u| ≤ A/2
    rw [abs_mul,abs_of_pos (inv_pos.mpr hr)]
    have H := mul_le_mul_of_nonneg_left hu (inv_pos.mpr hr).le
    have hId : r⁻¹*(T/2) = A/2 := by dsimp only [T]; field_simp [hr.ne']
    exact H.trans_eq hId
  have hTime : (s/A+1)/2 = (u:ℝ) := by
    dsimp only [s,T]
    rw [physicalTime_apply]
    field_simp [hA.ne',hr.ne']
    ring
  have hObserve : normalizedCurvatureBlockPath A j Z s = (r^2)⁻¹ * Z j u := by
    unfold normalizedCurvatureBlockPath
    rw [hTime]
    have hU : projIcc 0 1 zero_le_one (u:ℝ) = u := projIcc_of_mem _ u.property
    rw [hU]
  have H := (hApprox s hs).1
  rw [hObserve,abs_sub_comm] at H
  have hM := mul_lt_mul_of_pos_left H (sq_pos_of_pos hr)
  rw [hScale,← abs_of_pos (sq_pos_of_pos hr),← abs_mul,
    mul_sub,← mul_assoc,abs_of_nonneg (sq_nonneg r),
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_mul] at hM
  exact hM

theorem exists_normalizedCurvature_localProbability_budget :
    ∃ δ₀ > 0, ∀ A > 0, ∀ δ ∈ Ioo (0:ℝ) δ₀, ∀ᶠ m : ℕ in atTop,
      ∀ μ : Measure (Block m), ∀ j : Fin (m+1),
        (∀ s₀ ∈ Icc (-A/2) (A/2),
          μ (curvatureLocalApproximationEvent (normalizedCurvatureBlockPath A j)
            A δ (m+1) s₀)ᶜ ≤ ENNReal.ofReal (((m+1:ℕ):ℝ)^(-(15:ℝ)))) →
        μ (normalizedBridgeCurvatureEvent A
          (δ^(1/8:ℝ)+(Real.log ((m+1:ℕ):ℝ))^(-(1/4:ℝ))) j)ᶜ ≤
          ENNReal.ofReal (((m+1:ℕ):ℝ)^(-(10:ℝ))) := by
  obtain ⟨δ₀,hδ₀,hBudget⟩ := exists_curvatureLocalProbability_budget
  refine ⟨δ₀,hδ₀,fun A hA δ hδ => ?_⟩
  have H := (tendsto_add_atTop_nat 1).eventually (hBudget A hA δ hδ)
  filter_upwards [H] with m hm
  intro μ j hLocal
  exact (measure_mono (compl_subset_compl.mpr
    (normalizedBridgeCurvature_of_globalApproximation hA j))).trans
    (hm (Block m) μ (normalizedCurvatureBlockPath A j) hLocal)

/-- The local curvature estimate of Proposition 17.2, on the actual
middle bridge block and with its fixed-time smooth-profile input. -/
def HasNormalizedLocalBridgeCurvature : Prop :=
  ∀ (A B : ℝ), 1 < A → 1 < B →
    ∃ η₀ > 0, ∀ η ∈ Ioo (0:ℝ) η₀, ∀ᶠ m : ℕ in atTop,
      let n := m+1
      let T := A*onScaleTime n
      let V (L : Ensemble) := avoidanceBlockMeasure 1 (-T) T n m L
      ∀ L ∈ curvatureBoundaryGood n A η,
        (∀ t ∈ Icc (-T) T, L (2*n) t < L (n-1) t) →
        (∀ i ≤ m, L (n+i+1) (-T) < L (n+i) (-T) ∧
          L (n+i+1) T < L (n+i) T) →
        L n (-T) < L (n-1) (-T) → L n T < L (n-1) T →
        IsProbabilityMeasure (V L) →
        (∀ t : UnitTime, ∃ F : Set (Block m), MeasurableSet F ∧
          V L Fᶜ ≤ ENNReal.ofReal ((n:ℝ)^(-(20:ℝ))) ∧
          ∀ Z ∈ F, ∃ g : ℝ → ℝ, spatialProfileClass B g ∧
            ∀ i : Fin (m+1), |(n:ℝ)^(-(2/3:ℝ))*Z i t -
              g (((i.val:ℝ)+1)/(n:ℝ))| ≤ (n:ℝ)^(-(19/20:ℝ))) →
        ∀ j : Fin (m+1), (n:ℝ)/3 ≤ (j.val:ℝ)+1 → (j.val:ℝ)+1 ≤ 2*(n:ℝ)/3 →
          ∀ s₀ ∈ Icc (-A/2) (A/2),
            V L (curvatureLocalApproximationEvent (normalizedCurvatureBlockPath A j)
              A η n s₀)ᶜ ≤ ENNReal.ofReal ((n:ℝ)^(-(15:ℝ)))

theorem hasNormalizedBridgeCurvature_of_local
    (hLocal : HasNormalizedLocalBridgeCurvature) : HasNormalizedBridgeCurvature := by
  obtain ⟨δ₀,hδ₀,hBudget⟩ := exists_normalizedCurvature_localProbability_budget
  intro A B hA hB
  obtain ⟨η₀,hη₀,hApprox⟩ := hLocal A B hA hB
  refine ⟨min η₀ δ₀,lt_min hη₀ hδ₀,1,zero_lt_one,?_⟩
  intro η hη
  have hη' : η ∈ Ioo (0:ℝ) η₀ := ⟨hη.1,hη.2.trans_le (min_le_left _ _)⟩
  have hη'' : η ∈ Ioo (0:ℝ) δ₀ := ⟨hη.1,hη.2.trans_le (min_le_right _ _)⟩
  filter_upwards [hApprox η hη',hBudget A (zero_lt_one.trans hA) η hη'']
    with m hm hBnd
  intro n T V L hL hBoundary hEndpoints hStart hFinish hProb hSmooth j hj₁ hj₂
  have H := hBnd (V L) j (hm L hL hBoundary hEndpoints hStart hFinish hProb hSmooth j hj₁ hj₂)
  simpa only [one_mul] using H

end

end AggarwalHuang
