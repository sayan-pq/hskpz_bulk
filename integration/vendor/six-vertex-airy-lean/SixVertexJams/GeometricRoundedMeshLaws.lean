import SixVertexJams.GeometricLPPBulkLimit
import SixVertexJams.GeometricRoundedMeshWindow

/-!
# Finite maxima on the old and enlarged geometric meshes
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory LineEnsemble
open scoped ENNReal Topology

noncomputable section

local instance (j : ℕ) : Nonempty (RoundedMeshLabel j) :=
  ⟨Sum.inr ⟨0, roundedMeshCount_pos j⟩⟩

def roundedMeshAmplitude (j : ℕ) : ℝ := (1+roundedMeshFraction j)^(1/3:ℝ)

def roundedMeshTimeScale (j : ℕ) : ℝ := ((1+roundedMeshFraction j)^(2/3:ℝ))⁻¹

theorem tendsto_roundedMeshAmplitude : Tendsto roundedMeshAmplitude atTop (𝓝 1) := by
  have h := tendsto_roundedMeshFraction_zero.const_add 1
  rw [add_zero] at h
  simpa only [Function.comp_apply, roundedMeshAmplitude, Real.one_rpow] using
    (Real.continuousAt_rpow_const (1:ℝ) (1/3) (Or.inr (by norm_num))).tendsto.comp h

theorem tendsto_roundedMeshTimeScale : Tendsto roundedMeshTimeScale atTop (𝓝 1) := by
  have h := tendsto_roundedMeshFraction_zero.const_add 1
  rw [add_zero] at h
  have hp := (Real.continuousAt_rpow_const (1:ℝ) (2/3) (Or.inr (by norm_num))).tendsto.comp h
  rw [Real.one_rpow] at hp
  simpa only [Function.comp_apply, roundedMeshTimeScale, inv_one] using hp.inv₀ one_ne_zero

def roundedLowerMeshLaw (q : ℝ) (hq : 0 < q) (h₁ : q < 1) (r T : ℝ) (j n : ℕ) :
    ProbabilityMeasure ℝ :=
  meshTotalLaw 1 (boundaryObservationLaw q hq h₁ (-r) 0 (roundedMeshOldTarget q T j n))
    (geometricBulkObservationLaw q h₁ (roundedMeshOldTarget q T j n))

def roundedUpperMeshLaw (q : ℝ) (hq : 0 < q) (h₁ : q < 1) (r T : ℝ) (j n : ℕ) :
    ProbabilityMeasure ℝ :=
  meshTotalLaw (geometricEdgeVertical q (roundedMeshFuture j n+1) / geometricEdgeVertical q (n+1))
    (boundaryObservationLaw q hq h₁ (-r) 0 (roundedMeshOldTarget q T j n))
    (geometricBulkObservationLaw q h₁ (roundedMeshFutureTarget q T j n))

private theorem centeredExitBulk_eq_zeroAxes (q : ℝ) {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℕ) :
    centeredExitBulk q w (.inl 0) = centeredExitBulk q w (.inr 0) := by
  simp only [centeredExitBulk, exitIndex, exitBulkHeight, Sum.elim_inl, Sum.elim_inr,
    Fin.val_zero, Nat.sub_zero]

private theorem roundedMesh_duplicate_cases {T : ℝ} (hT : 0 < T) {j : ℕ} (i k : RoundedMeshLabel j)
    (h : roundedMeshLimitTime T j i = roundedMeshLimitTime T j k) :
    i = k ∨ ∃ x y : Fin (roundedMeshCount j), x.val = 0 ∧ y.val = 0 ∧
      ((i = .inl x ∧ k = .inr y) ∨ (i = .inr x ∧ k = .inl y)) := by
  have hs := roundedMeshSpacing_pos hT j
  cases i with
  | inl i =>
    cases k with
    | inl k =>
      left
      simp only [roundedMeshLimitTime, Sum.elim_inl, neg_inj, mul_left_inj' hs.ne'] at h
      exact congrArg Sum.inl (Fin.ext (by exact_mod_cast h))
    | inr k =>
      right
      simp only [roundedMeshLimitTime, Sum.elim_inl, Sum.elim_inr, ← neg_mul, mul_left_inj' hs.ne'] at h
      have hi : 0 ≤ (i.val:ℝ) := by positivity
      have hk : 0 ≤ (k.val:ℝ) := by positivity
      exact ⟨i,k,by exact_mod_cast (show (i.val:ℝ)=0 by linarith),
        by exact_mod_cast (show (k.val:ℝ)=0 by linarith),Or.inl ⟨rfl,rfl⟩⟩
  | inr i =>
    cases k with
    | inl k =>
      right
      simp only [roundedMeshLimitTime, Sum.elim_inl, Sum.elim_inr, ← neg_mul, mul_left_inj' hs.ne'] at h
      have hi : 0 ≤ (i.val:ℝ) := by positivity
      have hk : 0 ≤ (k.val:ℝ) := by positivity
      exact ⟨i,k,by exact_mod_cast (show (i.val:ℝ)=0 by linarith),
        by exact_mod_cast (show (k.val:ℝ)=0 by linarith),Or.inr ⟨rfl,rfl⟩⟩
    | inr k =>
      left
      simp only [roundedMeshLimitTime, Sum.elim_inr, mul_left_inj' hs.ne'] at h
      exact congrArg Sum.inr (Fin.ext (by exact_mod_cast h))

private theorem roundedMesh_dup_old {q T : ℝ} (hT : 0 < T) (j n : ℕ)
    (i k : RoundedMeshLabel j) (h : roundedMeshLimitTime T j i = roundedMeshLimitTime T j k)
    (w : Fin (n+1) → Fin (n+1) → ℕ) :
    centeredExitBulk q w (roundedMeshOldTarget q T j n i) =
      centeredExitBulk q w (roundedMeshOldTarget q T j n k) := by
  rcases roundedMesh_duplicate_cases hT i k h with rfl | ⟨x,y,hx,hy,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rfl
  · simpa only [roundedMeshOldTarget, Sum.map_inl, Sum.map_inr, roundedMeshOldPoint,
      hx, hy, zero_mul, Nat.min_zero] using centeredExitBulk_eq_zeroAxes q w
  · simpa only [roundedMeshOldTarget, Sum.map_inl, Sum.map_inr, roundedMeshOldPoint,
      hx, hy, zero_mul, Nat.min_zero] using (centeredExitBulk_eq_zeroAxes q w).symm

private theorem roundedMesh_dup_future {q T : ℝ} (hT : 0 < T) (j n : ℕ)
    (i k : RoundedMeshLabel j) (h : roundedMeshLimitTime T j i = roundedMeshLimitTime T j k)
    (w : Fin (roundedMeshFuture j n+1) → Fin (roundedMeshFuture j n+1) → ℕ) :
    centeredExitBulk q w (roundedMeshFutureTarget q T j n i) =
      centeredExitBulk q w (roundedMeshFutureTarget q T j n k) := by
  rcases roundedMesh_duplicate_cases hT i k h with rfl | ⟨x,y,hx,hy,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rfl
  · simpa only [roundedMeshFutureTarget, Sum.map_inl, Sum.map_inr, roundedMeshFuturePoint,
      roundedMeshOldPoint, hx, hy, zero_mul, Nat.min_zero, Fin.castLE_mk] using
        centeredExitBulk_eq_zeroAxes q w
  · simpa only [roundedMeshFutureTarget, Sum.map_inl, Sum.map_inr, roundedMeshFuturePoint,
      roundedMeshOldPoint, hx, hy, zero_mul, Nat.min_zero, Fin.castLE_mk] using
        (centeredExitBulk_eq_zeroAxes q w).symm

theorem tendsto_roundedLowerMeshLaw_of_bandComparison
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (hGap : BulkGapBandComparison q h₁)
    (r : ℝ) {T : ℝ} (hT : 0 < T) (j : ℕ) :
    Tendsto (roundedLowerMeshLaw q hq h₁ r T j) atTop
      (𝓝 (Airy.brownianVariationalWindowMeshLaw A r T 1 1
        (roundedMeshWindowPoints hT j) (roundedMeshWindowPoints_nonempty hT j))) := by
  let τ := roundedMeshLimitTime T j
  let a (n : ℕ) := roundedMeshOldTarget q T j n
  have hTime := tendsto_roundedMeshOldTarget_time hq h₁ hT j
  have hB := tendsto_boundaryObservationLaw_of_times hq h₁ (-r) 0 a hTime
  have hD := tendsto_geometricBulkObservationLaw_of_bandComparison hA hq h₁ hGap id a τ
    tendsto_id hTime (Eventually.of_forall fun n => roundedMesh_dup_old hT j n)
  have h := tendsto_meshTotalLaw (c := fun _ => 1) (c₀ := 1) tendsto_const_nhds hB hD
  have he := meshTotalLaw_limiting_eq_windowMeshLaw A r 1 1 (roundedMeshLimitPoint hT j)
  simp only [one_mul] at he
  convert h using 1
  exact congrArg nhds he.symm

theorem tendsto_roundedUpperMeshLaw_of_bandComparison
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (hGap : BulkGapBandComparison q h₁)
    (r : ℝ) {T : ℝ} (hT : 0 < T) (j : ℕ) :
    Tendsto (roundedUpperMeshLaw q hq h₁ r T j) atTop
      (𝓝 (Airy.brownianVariationalWindowMeshLaw A r T (roundedMeshAmplitude j) (roundedMeshTimeScale j)
        (roundedMeshWindowPoints hT j) (roundedMeshWindowPoints_nonempty hT j))) := by
  let τ := roundedMeshLimitTime T j
  let a (n : ℕ) := roundedMeshOldTarget q T j n
  let b (n : ℕ) := roundedMeshFutureTarget q T j n
  let s := roundedMeshTimeScale j
  have hTime := tendsto_roundedMeshOldTarget_time hq h₁ hT j
  have hTime' (i : RoundedMeshLabel j) :
      Tendsto (fun n => exitTime q (roundedMeshFuture j n) (b n i)) atTop (𝓝 (s * τ i)) := by
    simpa only [s, τ, roundedMeshTimeScale, div_eq_mul_inv, mul_comm] using
      tendsto_roundedMeshFutureTarget_time hq h₁ hT j i
  have hSize : Tendsto (roundedMeshFuture j) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) tendsto_id
  have hB := tendsto_boundaryObservationLaw_of_times hq h₁ (-r) 0 a hTime
  have hs : s ≠ 0 := by
    unfold s roundedMeshTimeScale
    exact inv_ne_zero (Real.rpow_pos_of_pos (by linarith [roundedMeshFraction_pos j]) _).ne'
  have hD := tendsto_geometricBulkObservationLaw_of_bandComparison hA hq h₁ hGap (roundedMeshFuture j)
    b (fun i => s * τ i) hSize hTime' (Eventually.of_forall fun n i k h =>
      roundedMesh_dup_future hT j n i k (mul_left_cancel₀ hs h))
  have h := tendsto_meshTotalLaw (tendsto_roundedMeshFuture_vertical_ratio hq h₁ j) hB hD
  convert h using 1
  exact congrArg nhds
    (meshTotalLaw_limiting_eq_windowMeshLaw A r (roundedMeshAmplitude j) s (roundedMeshLimitPoint hT j)).symm

end

end SixVertexJams.GeometricLPP
