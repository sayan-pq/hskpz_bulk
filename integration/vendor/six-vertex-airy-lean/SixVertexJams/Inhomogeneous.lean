import SixVertexJams.DeletionIdentity

open scoped BigOperators

namespace SixVertexJams.Inhomogeneous

noncomputable section

/-- The vertex weight product for arbitrary real row and column shifts. -/
def weight {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (σ : Configuration N) : ℝ :=
  ∏ r, ∏ c, Deletion.spectralWeight P (xi r + zeta c) (σ.val.occupation r c)

/-- The signed spectral partition function. Arbitrary shifts need no
positivity assumptions. -/
def partition {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) : ℝ :=
  ∑ σ : Configuration N, weight P xi zeta σ

theorem weight_homogeneous {N : ℕ} (P : Spectral.Parameters) (σ : Configuration N) :
    weight P (fun _ => 0) (fun _ => 0) σ = Configuration.weight P.weights σ := by
  simp only [weight, zero_add, Deletion.spectralWeight_zero, Configuration.weight,
    Fintype.prod_prod_type]

theorem partition_homogeneous (P : Spectral.Parameters) (N : ℕ) :
    partition P (fun _ : Fin N => 0) (fun _ => 0) = Configuration.partition N P.weights := by
  simp only [partition, Configuration.partition, weight_homogeneous]

theorem partition_twoShift (P : Spectral.Parameters) (N : ℕ) (x y : ℝ) :
    partition P (fun r : Fin (N + 1) => if r = 0 then x else 0)
      (fun c => if c = Fin.last N then y else 0) =
    Deletion.twoShiftPartition N P x y :=
  rfl

/-- The boundary product acquired from the frozen added corner and its two
adjacent strips. -/
def freezeFactor {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin (N + 1) → ℝ) : ℝ :=
  P.c * (∏ c : Fin N, P.bAt (xi 0 + zeta c.castSucc)) *
    ∏ r : Fin N, P.bAt (xi r.succ + zeta (Fin.last N))

theorem weight_eq_zero_of_emptyCorner {N : ℕ} (P : Spectral.Parameters)
    (xi zeta : Fin (N + 1) → ℝ) (hf : xi 0 + zeta (Fin.last N) = P.gammaMinus)
    (σ : Configuration (N + 1))
    (hCorner : σ.val.occupation 0 (Fin.last N) = Vertex.empty.occupation) :
    weight P xi zeta σ = 0 := by
  unfold weight
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, hCorner, Deletion.spectralWeight_empty,
    hf, Spectral.Parameters.aAt, sub_self, Spectral.sine_zero]
  simp

private theorem occupation_base_of_startsRight {N : ℕ} (E : Deletion.Extension N)
    (hRight : E.outer 0 = Fin.last N) (r c : Fin N) :
    E.enlarged.val.occupation r.succ c.castSucc = E.baseConfiguration.val.occupation r c := by
  rw [E.occupation_enlarged_base, E.constant_outer_of_startsRight hRight,
    E.constant_outer_of_startsRight hRight]
  cases E.baseConfiguration.val.occupation r c
  simp [oldSegmentVertex, Fin.castSucc_ne_last, Probe.merge, Vertex.occupation]

/-- The inhomogeneous product of the frozen strips, followed by the
unmodified product over the retained grid. -/
theorem weight_startsRight {N : ℕ} (P : Spectral.Parameters)
    (xi zeta : Fin (N + 1) → ℝ) (E : Deletion.Extension N)
    (hRight : E.outer 0 = Fin.last N) :
    weight P xi zeta E.enlarged =
      freezeFactor P xi zeta *
        weight P (fun r : Fin N => xi r.succ) (fun c => zeta c.castSucc) E.baseConfiguration := by
  unfold weight freezeFactor
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  have hBottom (c : Fin N) :
      E.enlarged.val.occupation 0 c.castSucc = Vertex.horizontal.occupation := by
    apply BoundaryTransform.occupation_bottom_left
    rw [E.enlarged_outer_eq 0, hRight]
    exact Fin.castSucc_lt_last c
  have hRow (r : Fin N) :
      (∏ c : Fin (N + 1), Deletion.spectralWeight P (xi r.succ + zeta c)
          (E.enlarged.val.occupation r.succ c)) =
        (∏ c : Fin N, Deletion.spectralWeight P (xi r.succ + zeta c.castSucc)
          (E.baseConfiguration.val.occupation r c)) *
        P.bAt (xi r.succ + zeta (Fin.last N)) := by
    rw [Fin.prod_univ_castSucc]
    simp only [occupation_base_of_startsRight E hRight, E.occupation_enlarged_right,
      E.constant_outer_of_startsRight hRight, if_true, Deletion.spectralWeight_vertical]
  simp only [hBottom, E.corner_turn_of_startsRight hRight, Deletion.spectralWeight_horizontal,
    Deletion.spectralWeight_turn, hRow]
  rw [Finset.prod_mul_distrib]
  ring

/-- Specialization at the southeast freezing value, for arbitrary shifts on
every row and column. This is the size-reducing partition recurrence. -/
theorem partition_freezing_southeast {N : ℕ} (P : Spectral.Parameters)
    (xi zeta : Fin (N + 1) → ℝ) (h : xi 0 + zeta (Fin.last N) = P.gammaMinus) :
    partition P xi zeta =
      freezeFactor P xi zeta *
        partition P (fun r : Fin N => xi r.succ) (fun c => zeta c.castSucc) := by
  classical
  let e : (Configuration N ⊕ {E : Deletion.Extension N // ¬ E.outer 0 = Fin.last N}) ≃
      Configuration (N + 1) :=
    (Equiv.sumCongr (Deletion.rightExtensionEquiv N).symm (Equiv.refl _)).trans
      ((Equiv.sumCompl (fun E : Deletion.Extension N => E.outer 0 = Fin.last N)).trans
        (Deletion.configurationEquiv N).symm)
  have hfst (σ : Configuration N) :
      weight P xi zeta (e (.inl σ)) =
        freezeFactor P xi zeta *
          weight P (fun r : Fin N => xi r.succ) (fun c => zeta c.castSucc) σ := by
    change weight P xi zeta (Deletion.extendRight σ).val.enlarged = _
    have hBase : (Deletion.extendRight σ).val.baseConfiguration = σ :=
      (Deletion.rightExtensionEquiv N).apply_symm_apply σ
    rw [weight_startsRight P xi zeta (Deletion.extendRight σ).val (Deletion.extendRight σ).property,
      hBase]
  have hsnd (E : {E : Deletion.Extension N // ¬ E.outer 0 = Fin.last N}) :
      weight P xi zeta (e (.inr E)) = 0 := by
    have hIndex : (E.val.outer 0).val < N := by
      have hN := (E.val.outer 0).isLt
      have hNe : (E.val.outer 0).val ≠ N := fun he => E.property (Fin.ext he)
      omega
    change weight P xi zeta E.val.enlarged = 0
    exact weight_eq_zero_of_emptyCorner P xi zeta h E.val.enlarged
      (E.val.corner_empty_of_startsInside hIndex)
  unfold partition
  rw [← Fintype.sum_equiv e _ (weight P xi zeta) (by intro x; rfl), Fintype.sum_sum_type]
  simp only [hfst, hsnd, Finset.sum_const_zero, add_zero, Finset.mul_sum]

@[simp] theorem partition_empty (P : Spectral.Parameters) (xi zeta : Fin 0 → ℝ) :
    partition P xi zeta = 1 := by
  let σ₀ : Configuration 0 := ⟨Edges.staircase 0, Edges.staircase_domainWall 0⟩
  have hUnique (σ : Configuration 0) : σ = σ₀ := by
    apply Subtype.ext
    apply Prod.ext
    · funext row
      exact Fin.elim0 row
    · funext cut col
      exact Fin.elim0 col
  unfold partition
  rw [Finset.sum_eq_single_of_mem σ₀ (Finset.mem_univ _) (fun σ _ h => False.elim (h (hUnique σ)))]
  simp [weight]

@[simp] theorem partition_singleton (P : Spectral.Parameters) (xi zeta : Fin 1 → ℝ) :
    partition P xi zeta = P.c := by
  let σ₀ : Configuration 1 := ⟨Edges.staircase 1, Edges.staircase_domainWall 1⟩
  have hUnique (σ : Configuration 1) : σ = σ₀ := by
    apply Subtype.ext
    apply Edges.eq_of_vertical_eq σ.property σ₀.property
    funext cut col
    have hCut : cut = 0 ∨ cut = Fin.last 1 := by
      have h := cut.isLt
      rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      omega
    change σ.val.vertical cut col = σ₀.val.vertical cut col
    rcases hCut with rfl | rfl
    · rw [σ.property.south, σ₀.property.south]
    · rw [σ.property.north, σ₀.property.north]
  have hOcc : σ₀.val.occupation 0 0 = Vertex.westToNorth.occupation := by
    rfl
  unfold partition
  rw [Finset.sum_eq_single_of_mem σ₀ (Finset.mem_univ _) (fun σ _ h => False.elim (h (hUnique σ)))]
  simp [weight, hOcc]

end

end SixVertexJams.Inhomogeneous
