import SixVertexJams.GeometricStripDeterminant
import SixVertexJams.GeometricBurke

/-!
# Exact geometric mass on a boundary of the tropical RSK diagram
-/

namespace SixVertexJams.GeometricLPP

open scoped ENNReal

def zeroShape : Shape := fun _ => 0

theorem zeroShape_truncated (n : ℕ) : ShapeTruncated n zeroShape := fun _ _ => rfl

theorem zeroShape_interlaces : ShapeInterlaces zeroShape zeroShape :=
  fun _ => ⟨le_rfl, le_rfl⟩

/-- The boundary with every partition empty. -/
def zeroShapeBoundary : (word : List Bool) → ShapeBoundary word zeroShape zeroShape
  | [] => ⟨rfl⟩
  | b :: word => ⟨⟨zeroShape, by cases b <;> exact zeroShape_interlaces⟩, zeroShapeBoundary word⟩

private theorem interlaces_zeroShape_eq {s : Shape} (h : ShapeInterlaces zeroShape s) : s = zeroShape :=
  funext fun i => Nat.eq_zero_of_le_zero (h i).2

private theorem shapeBoundary_replicate_true_le (m : ℕ) {left right : Shape}
    (s : ShapeBoundary (List.replicate m true) left right) (i : ℕ) : left i ≤ right i := by
  induction m generalizing left with
  | zero => exact (congrFun s.down i).le
  | succ m ih =>
    change (Sigma _) at s
    exact (s.1.property i).2.trans (ih s.2)

private theorem shapeBoundary_replicate_true_zero (m : ℕ)
    (s : ShapeBoundary (List.replicate m true) zeroShape zeroShape) :
    s = zeroShapeBoundary (List.replicate m true) := by
  induction m with
  | zero =>
    change PLift (zeroShape = zeroShape) at s
    cases s
    rfl
  | succ m ih =>
    obtain ⟨⟨mid, hm⟩, t⟩ := s
    have hZ : mid = zeroShape := funext fun i =>
      Nat.eq_zero_of_le_zero (shapeBoundary_replicate_true_le m t i)
    subst mid
    have ht := ih t
    subst t
    rfl

theorem shapeBoundary_axes_eq_zero (n m : ℕ)
    (s : ShapeBoundary (List.replicate n false ++ List.replicate m true) zeroShape zeroShape) :
    s = zeroShapeBoundary (List.replicate n false ++ List.replicate m true) := by
  induction n with
  | zero => exact shapeBoundary_replicate_true_zero m s
  | succ n ih =>
    obtain ⟨⟨mid, hm⟩, t⟩ := s
    have hZ : mid = zeroShape := interlaces_zeroShape_eq hm
    subst mid
    have ht := ih t
    subst t
    rfl

theorem boundaryStripSize_zeroShapeBoundary (word : List Bool) (B : ℕ) :
    boundaryStripSize B (zeroShapeBoundary word) = 0 := by
  induction word with
  | nil => rfl
  | cons b word ih =>
    change stripSize B b zeroShape zeroShape + boundaryStripSize B (zeroShapeBoundary word) = 0
    cases b <;> simp [stripSize, ih]

/-- A finite matrix of geometric weights is represented by its shape
boundary after adding the cells prescribed by the growth plan. -/
def geometricBoundaryEquiv {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k) :
    (Fin k → ℕ) ≃ ShapeBoundary word zeroShape zeroShape where
  toFun w := boundaryGrowthEquiv plan zeroShape zeroShape
    (zeroShapeBoundary (List.replicate n false ++ List.replicate m true), w)
  invFun s := ((boundaryGrowthEquiv plan zeroShape zeroShape).symm s).2
  left_inv w := by
    let e := boundaryGrowthEquiv plan zeroShape zeroShape
    change (e.symm (e (zeroShapeBoundary _, w))).2 = w
    rw [Equiv.symm_apply_apply]
  right_inv s := by
    let e := boundaryGrowthEquiv plan zeroShape zeroShape
    change e (zeroShapeBoundary _, (e.symm s).2) = s
    rw [← shapeBoundary_axes_eq_zero n m (e.symm s).1, Prod.mk.eta, Equiv.apply_symm_apply]

theorem geometricBoundaryEquiv_stripSize {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    (w : Fin k → ℕ) :
    boundaryStripSize (n + m) (geometricBoundaryEquiv plan w) = 2 * ∑ i, w i := by
  change boundaryStripSize (n + m) (boundaryGrowthEquiv plan zeroShape zeroShape
    (zeroShapeBoundary (List.replicate n false ++ List.replicate m true), w)) = _
  rw [boundaryGrowthEquiv_stripSize plan (zeroShape_truncated 0) (by simp),
    boundaryStripSize_zeroShapeBoundary, zero_add]

/-- Product of geometric transition determinants along a space-like boundary. -/
noncomputable def boundaryKernelProduct (a : ℝ) (rank : ℕ) :
    {word : List Bool} → {left right : Shape} → ShapeBoundary word left right → ℝ
  | [], _, _, _ => 1
  | true :: _, left, _, s =>
      (Matrix.of fun i j => geometricStripKernel a (shapeParticles left rank i)
        (shapeParticles s.1.val rank j)).det * boundaryKernelProduct a rank s.2
  | false :: _, left, _, s =>
      (Matrix.of fun i j => geometricStripKernel a (shapeParticles s.1.val rank i)
        (shapeParticles left rank j)).det * boundaryKernelProduct a rank s.2

private theorem BoundaryEdge.antitone_right {b : Bool} {left right : Shape}
    (h : BoundaryEdge b left right) : Antitone right := by
  cases b
  · exact ShapeInterlaces.inner_antitone h
  · exact ShapeInterlaces.outer_antitone h

theorem boundaryKernelProduct_eq_pow {word : List Bool} {left right : Shape}
    {n B : ℕ} {a : ℝ} (ha : a ≠ 0) (hl : ShapeTruncated n left) (hl' : Antitone left)
    (hB : n + word.length ≤ B) (s : ShapeBoundary word left right) :
    boundaryKernelProduct a B s = a ^ boundaryStripSize B s := by
  induction word generalizing n left with
  | nil => simp [boundaryKernelProduct, boundaryStripSize]
  | cons b word ih =>
    obtain ⟨⟨mid, hm⟩, rest⟩ := s
    have ht := hm.truncated_right hl
    have hm' := hm.antitone_right
    have hlen : n + 1 + word.length ≤ B := by
      simp only [List.length_cons] at hB
      omega
    have h1 : n ≤ B := by omega
    have h2 : n + 1 ≤ B := by omega
    cases b
    · change (Matrix.of fun i j => geometricStripKernel a (shapeParticles mid B i)
        (shapeParticles left B j)).det * boundaryKernelProduct a B rest =
          a ^ (stripSize B false left mid + boundaryStripSize B rest)
      have he : ShapeInterlaces left mid := hm
      rw [det_geometricStripKernel_shape ha mid left hm' hl' (ht.mono h2) (hl.mono h1),
        if_pos he, ih ht hm' hlen rest, pow_add]
      rfl
    · change (Matrix.of fun i j => geometricStripKernel a (shapeParticles left B i)
        (shapeParticles mid B j)).det * boundaryKernelProduct a B rest =
          a ^ (stripSize B true left mid + boundaryStripSize B rest)
      have he : ShapeInterlaces mid left := hm
      rw [det_geometricStripKernel_shape ha left mid hl' hm' (hl.mono h1) (ht.mono h2),
        if_pos he, ih ht hm' hlen rest, pow_add]

/-- The mass of the independent geometric weights equals the product of
the one-step determinants of the observed shape chain, with the common
geometric normalizing factor. -/
theorem geometricBoundaryEquiv_mass_factorization {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) (w : Fin k → ℕ) :
    (∏ i, geometricWeight (ENNReal.ofReal (a ^ 2)) (w i)) =
      ENNReal.ofReal ((1 - a ^ 2) ^ k *
        boundaryKernelProduct a (n + m) (geometricBoundaryEquiv plan w)) := by
  have hB : 0 + word.length ≤ n + m := by simpa using plan.length_eq.le
  have hNorm : 0 ≤ 1 - a ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ha') (add_pos zero_lt_one ha)]
  rw [boundaryKernelProduct_eq_pow ha.ne' (zeroShape_truncated 0)
      (fun _ _ _ => le_rfl) hB, geometricBoundaryEquiv_stripSize,
    pow_mul, ENNReal.ofReal_mul (pow_nonneg hNorm _),
    ENNReal.ofReal_pow hNorm, ENNReal.ofReal_pow (sq_nonneg a),
    ENNReal.ofReal_sub _ (sq_nonneg a), ENNReal.ofReal_one]
  simp only [geometricWeight, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

end SixVertexJams.GeometricLPP
