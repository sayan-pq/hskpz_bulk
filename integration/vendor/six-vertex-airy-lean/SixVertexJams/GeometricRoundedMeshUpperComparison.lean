import SixVertexJams.GeometricRoundedMeshLower
import SixVertexJams.GeometricLPPBoundaryModulus

/-! # Compact exit maxima are bounded by enlarged dyadic meshes -/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

def compactExitUpperEvent (q T b : ℝ) (n : ℕ) : Set (Rectangle (n+1) (n+1)) :=
  {x | ∃ a : AxisEntrance n n, |exitTime q n a| ≤ T ∧ b < centeredExitScore q x a}

private theorem roundedMeshLabel_nonempty (j : ℕ) : Nonempty (RoundedMeshLabel j) :=
  ⟨Sum.inl ⟨0,roundedMeshCount_pos j⟩⟩

def roundedMeshEnlargedMaximum (q T : ℝ) (j n : ℕ)
    (y : Rectangle (n+1) (n+1) × (FreshCell (n+1) (roundedMeshFuture j n+1) → ℕ)) : ℝ :=
  letI := roundedMeshLabel_nonempty j
  Finset.univ.sup' Finset.univ_nonempty (fun i : RoundedMeshLabel j =>
    enlargedMeshScore q y.1 (joinSquareBulk y.1.2.2 y.2) (roundedMeshFutureTarget q T j n i))

private theorem oldBoundaryAtMesh_roundedMeshFutureTarget (q T : ℝ) (j n : ℕ)
    (x : Rectangle (n+1) (n+1)) (i : RoundedMeshLabel j) :
    oldBoundaryAtMesh q x (roundedMeshFutureTarget q T j n i) =
      centeredExitBoundary q x.1 x.2.1 (roundedMeshOldTarget q T j n i) := by
  cases i <;> rfl

private theorem roundedMeshOldTarget_abs_le {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (T : ℝ) (j n : ℕ) (a : AxisEntrance n n) :
    |exitTime q n (roundedMeshOldTarget q T j n (roundedMeshObservedLabel q T j n a))| ≤
      |exitTime q n a| := by
  rw [abs_exitTime hq hq₁, abs_exitTime hq hq₁]
  apply div_le_div_of_nonneg_right _ (geometricEdgeHorizontal_pos hq hq₁ (Nat.succ_pos n)).le
  have h := (geometricRoundedExitMesh q T j n).target_le a
  have he : exitIndex
      (roundedMeshOldTarget q T j n (roundedMeshObservedLabel q T j n a)) =
        exitIndex ((geometricRoundedExitMesh q T j n).target a) := by cases a <;> rfl
  exact_mod_cast he.trans_le h

/-- The upper-tail probability for the old exits in a compact window is
bounded by that of the enlarged mesh at a lower threshold. The error
can be made arbitrarily small by choosing success probability in the
fresh continuation close to one. -/
theorem eventually_measure_compactExitUpper_le_roundedMeshEnlarged {q T a b : ℝ}
    (hq : 0 < q) (hq₁ : q < 1)
    {hd : diagonalBulkParameter q < 1} (hWeak : HasOneTimeBulkExitLimit q hd)
    (rL rR : ℝ) (hT : 0 < T) (hab : a < b) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      let μ := (criticalRectangleLaw q hq hq₁ rL rR n : Measure (Rectangle (n+1) (n+1)))
      μ (compactExitUpperEvent q T b n) ≤
        (μ.prod (freshCellLaw (n+1) (roundedMeshFuture j n+1) (diagonalBulkParameter q)))
          {y | a < roundedMeshEnlargedMaximum q T j n y} + ε := by
  classical
  let ρ := (b-a)/4
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  let η : ℝ≥0∞ := ε/2
  have hη : 0 < η := ENNReal.div_pos hε.ne' (by simp)
  let p : ℝ≥0∞ := 1-η
  have hp : p < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hη.ne'
  obtain ⟨δ,hδ,hOsc⟩ := exists_eventually_boundaryOscillationBad_le hq hq₁ rL rR hT hρ hη
  obtain ⟨A,_,hContinuation⟩ := exists_roundedMesh_continuation_budget hq hq₁ hT hWeak hp
  have hStepLimit : Tendsto (roundedMeshSpacing T) atTop (𝓝 0) := by
    simpa only [roundedMeshSpacing,mul_zero] using tendsto_roundedMeshFraction_zero.const_mul T
  filter_upwards [(tendsto_roundedMeshContinuationBudget_zero q A).eventually_lt_const hρ,
    hStepLimit.eventually_lt_const hδ] with j hBudget hClose
  let C := roundedMeshContinuationBudget q A j
  filter_upwards [hOsc,hContinuation j,
    (tendsto_roundedMeshStep_div_horizontal hq hq₁ hT j).eventually_lt_const hClose]
    with n hOscN hLow hStep
  obtain ⟨hm,hCont⟩ := hLow
  let m := roundedMeshFuture j n
  let mesh := geometricRoundedExitMesh q T j n
  let μ := (criticalRectangleLaw q hq hq₁ rL rR n : Measure (Rectangle (n+1) (n+1)))
  let ν := freshCellLaw (n+1) (m+1) (diagonalBulkParameter q)
  let I : Set (AxisEntrance n n) := {s | |exitTime q n s| ≤ T}
  let B := boundaryOscillationBad q T δ ρ n
  let G : Set (Rectangle (n+1) (n+1)) :=
    {x | x ∈ Bᶜ ∧ ∃ s ∈ I, b ≤ centeredExitScore q x s}
  letI := roundedMeshLabel_nonempty j
  let J := Finset.univ.image (roundedMeshFutureTarget q T j n)
  have hJ : J.Nonempty := Finset.univ_nonempty.image _
  have hTarget : ∀ s ∈ I, mesh.target s ∈ J := by
    intro s _
    exact Finset.mem_image.mpr ⟨roundedMeshObservedLabel q T j n s, Finset.mem_univ _,
      (geometricRoundedExitMesh_target q T j n s).symm⟩
  have hBoundary : ∀ x ∈ Bᶜ, ∀ s ∈ I,
      centeredExitBoundary q x.1 x.2.1 s ≤ oldBoundaryAtMesh q x (mesh.target s) + ρ := by
    intro x hx s hs
    let t := roundedMeshOldTarget q T j n (roundedMeshObservedLabel q T j n s)
    have ht : |exitTime q n t| ≤ T := (roundedMeshOldTarget_abs_le hq hq₁ T j n s).trans hs
    have hdist : dist (exitTime q n s) (exitTime q n t) < δ := by
      rw [Real.dist_eq]
      exact (roundedMesh_old_time_distance_le_step hq hq₁ hT j n s hs).trans_lt hStep
    have hbd : dist (centeredExitBoundary q x.1 x.2.1 s)
        (centeredExitBoundary q x.1 x.2.1 t) ≤ ρ := by
      by_contra! hh
      exact hx ⟨s,t,abs_le.mp hs,abs_le.mp ht,hdist,hh⟩
    rw [geometricRoundedExitMesh_target, oldBoundaryAtMesh_roundedMeshFutureTarget]
    rw [Real.dist_eq] at hbd
    have hh := (abs_le.mp hbd).2
    change centeredExitBoundary q x.1 x.2.1 s ≤ centeredExitBoundary q x.1 x.2.1 t + ρ
    linarith only [hh]
  have hFresh : ∀ s ∈ I, p ≤ ν {post | -C ≤ mesh.centeredContinuation hm q post s} := hCont
  have hcmp := measure_centeredExitScore_upper_mesh hq hq₁ mesh hm μ (diagonalBulkParameter q)
    I Bᶜ J hJ hTarget (z := b) hBoundary hFresh
  let D : Set (Rectangle (n+1) (n+1) × (FreshCell (n+1) (m+1) → ℕ)) :=
    {y | a < roundedMeshEnlargedMaximum q T j n y}
  have hGood : p * μ G ≤ (μ.prod ν) D := by
    refine hcmp.trans (measure_mono ?_)
    intro y hy
    have hJ_le : J.sup' hJ (enlargedMeshScore q y.1 (joinSquareBulk y.1.2.2 y.2)) ≤
        roundedMeshEnlargedMaximum q T j n y := by
      apply Finset.sup'_le
      intro s hs
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.le_sup' (fun i => enlargedMeshScore q y.1 (joinSquareBulk y.1.2.2 y.2)
        (roundedMeshFutureTarget q T j n i)) (Finset.mem_univ i)
    change b - (C+ρ) ≤ _ at hy
    have hb' : a < b - (C+ρ) := by
      change C < ρ at hBudget
      dsimp only [ρ] at hBudget ⊢
      linarith only [hBudget,hab]
    exact hb'.trans_le (hy.trans hJ_le)
  have hG : μ G ≤ 1 := by
    change (criticalRectangleLaw q hq hq₁ rL rR n : Measure _) G ≤ 1
    exact prob_le_one
  have hG' : μ G ≤ (μ.prod ν) D + η := calc
    μ G = 1 * μ G := (one_mul _).symm
    _ ≤ (p+η)*μ G := mul_le_mul_right' le_tsub_add _
    _ = p*μ G + η*μ G := add_mul _ _ _
    _ ≤ (μ.prod ν) D + η := add_le_add hGood (mul_le_of_le_one_right' hG)
  have hSplit : compactExitUpperEvent q T b n ⊆ G ∪ B := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inr h
    · obtain ⟨s,hs,hx'⟩ := hx
      exact Or.inl ⟨h,s,hs,hx'.le⟩
  change μ (compactExitUpperEvent q T b n) ≤ (μ.prod ν) D + ε
  calc
    _ ≤ μ (G ∪ B) := measure_mono hSplit
    _ ≤ μ G + μ B := measure_union_le _ _
    _ ≤ ((μ.prod ν) D + η) + η := add_le_add hG' hOscN
    _ = (μ.prod ν) D + ε := by rw [add_assoc, ENNReal.add_halves]

end

end SixVertexJams.GeometricLPP
