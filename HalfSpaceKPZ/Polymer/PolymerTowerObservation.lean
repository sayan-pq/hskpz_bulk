module

public import HalfSpaceKPZ.Polymer.PolymerTowerTransport

/-! # The finite rectangle observables in the anchored tower shift -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- One finite window containing all exterior sites of both tower families. -/
def towerExteriorWindow (P : ℤ) (n : ℕ) : Finset Site :=
  ((Finset.Icc P (P + n)).product (Finset.Icc (P - n) (P + n + 2 * n))).filter
    (fun p ↦ p.2 ∉ Icc P (P + n))

abbrev TowerExteriorIndex (P : ℤ) (n : ℕ) := {p : Site // p ∈ towerExteriorWindow P n}

private theorem towerExteriorWindow_mem {P : ℤ} {n : ℕ} (p : TowerExteriorIndex P n) :
    p.val ∈ anchorExteriorSites P (P + n) := by
  have hp := Finset.mem_filter.mp p.property
  exact ⟨Finset.mem_Icc.mp (Finset.mem_product.mp hp.1).1, hp.2⟩

private noncomputable def towerExteriorValue {P : ℤ} {n : ℕ} (x : TowerExteriorIndex P n → ℝ)
    (p : Site) : ℝ :=
  if h : p ∈ towerExteriorWindow P n then Real.exp (x ⟨p,h⟩) else 1

private theorem measurable_towerExteriorValue {P : ℤ} {n : ℕ} (p : Site) :
    Measurable (fun x : TowerExteriorIndex P n → ℝ ↦ towerExteriorValue x p) := by
  unfold towerExteriorValue
  split_ifs
  · exact Real.measurable_exp.comp (measurable_pi_apply _)
  · exact measurable_const

private theorem towerExteriorValue_eq {P : ℤ} {n : ℕ} {w : Site → ℝ} (hw : ∀ p, 0 < w p)
    {p : Site} (hp : p ∈ towerExteriorWindow P n) :
    towerExteriorValue (fun i : TowerExteriorIndex P n ↦ Real.log (w i.val)) p = w p := by
  rw [towerExteriorValue, dite_eq_left hp, Real.exp_log (hw p)]

/-- Read a corner partition from the anchor matrix and the two exterior
strips over a common horizontal interval. -/
noncomputable def towerStripValue (P : ℤ) (n below above width offset : ℕ) (h : offset + width + 1 ≤ n+1)
    (z : (Fin (n+1) → Fin (n+1) → ℝ) × (TowerExteriorIndex P n → ℝ)) : ℝ :=
  let I := stripColumnInterval (width := width+1) offset (by omega : offset + (width+1) ≤ n+1)
  let L := stripTransfer (verticalStripRows (towerExteriorValue z.2) (P + offset) (P - below) below (width+1))
  let U := stripTransfer (verticalStripRows (towerExteriorValue z.2) (P + offset) (P + n + 1) above (width+1))
  (L * (Matrix.of z.1).submatrix I I * U) 0 (Fin.last width)

theorem measurable_towerStripValue (P : ℤ) (n below above width offset : ℕ)
    (h : offset + width + 1 ≤ n+1) : Measurable (towerStripValue P n below above width offset h) := by
  let Ω := (Fin (n+1) → Fin (n+1) → ℝ) × (TowerExteriorIndex P n → ℝ)
  let w (z : Ω) := towerExteriorValue z.2
  let I := stripColumnInterval (width := width+1) offset (by omega : offset + (width+1) ≤ n+1)
  let L (z : Ω) := stripTransfer (verticalStripRows (w z) (P + offset) (P - below) below (width+1))
  let U (z : Ω) := stripTransfer (verticalStripRows (w z) (P + offset) (P + n + 1) above (width+1))
  let A (z : Ω) := (Matrix.of z.1).submatrix I I
  have hw (p : Site) : Measurable (fun z : Ω ↦ w z p) :=
    (measurable_towerExteriorValue p).comp measurable_snd
  have hL (i j : Fin (width+1)) : Measurable (fun z : Ω ↦ L z i j) :=
    measurable_verticalStripTransfer_apply w hw _ _ _ _ _ _
  have hU (i j : Fin (width+1)) : Measurable (fun z : Ω ↦ U z i j) :=
    measurable_verticalStripTransfer_apply w hw _ _ _ _ _ _
  have hA (i j : Fin (width+1)) : Measurable (fun z : Ω ↦ A z i j) := by
    change Measurable (fun z : Ω ↦ z.1 (I i) (I j))
    have hi : Measurable (fun z : Ω ↦ z.1 (I i)) :=
      (measurable_pi_apply (I i) (X := fun _ ↦ Fin (n+1) → ℝ)).comp measurable_fst
    exact (measurable_pi_apply (I j)).comp hi
  have hLA (i j : Fin (width+1)) : Measurable (fun z : Ω ↦ (L z * A z) i j) := by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun s _ ↦ (hL i s).mul (hA s j)
  change Measurable (fun z : Ω ↦ (L z * A z * U z) 0 (Fin.last width))
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun s _ ↦ (hLA 0 s).mul (hU s (Fin.last width))

private theorem verticalStripRows_towerExteriorValue_below {P : ℤ} {n below width offset : ℕ}
    (hwidth : offset + width ≤ n+1) (hbelow : below ≤ n)
    {w : Site → ℝ} (hw : ∀ p, 0 < w p) :
    verticalStripRows (towerExteriorValue (fun i : TowerExteriorIndex P n ↦ Real.log (w i.val)))
      (P+offset) (P-below) below width =
    verticalStripRows w (P+offset) (P-below) below width := by
  unfold verticalStripRows
  apply congrArg List.ofFn
  funext r c
  apply towerExteriorValue_eq hw
  have hr := r.isLt
  have hc := c.isLt
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, ?_⟩
  · change P ≤ P + offset + c.val ∧ P + offset + c.val ≤ P + n
    omega
  · change P - n ≤ P - below + r.val ∧ P - below + r.val ≤ P + n + 2 * n
    omega
  · rintro ⟨h,_⟩
    change P ≤ P - below + r.val at h
    omega

private theorem verticalStripRows_towerExteriorValue_above {P : ℤ} {n above width offset : ℕ}
    (hwidth : offset + width ≤ n+1) (habove : above ≤ 2*n)
    {w : Site → ℝ} (hw : ∀ p, 0 < w p) :
    verticalStripRows (towerExteriorValue (fun i : TowerExteriorIndex P n ↦ Real.log (w i.val)))
      (P+offset) (P+n+1) above width =
    verticalStripRows w (P+offset) (P+n+1) above width := by
  unfold verticalStripRows
  apply congrArg List.ofFn
  funext r c
  apply towerExteriorValue_eq hw
  have hr := r.isLt
  have hc := c.isLt
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, ?_⟩
  · change P ≤ P + offset + c.val ∧ P + offset + c.val ≤ P + n
    omega
  · change P - n ≤ P + n + 1 + r.val ∧ P + n + 1 + r.val ≤ P + n + 2 * n
    omega
  · rintro ⟨_,h⟩
    change P + n + 1 + r.val ≤ P + n at h
    omega

theorem towerValueU_eq_partition (P : ℤ) (n k : ℕ) (hk : 2*k ≤ n)
    (w : Site → ℝ) (hw : ∀ p, 0 < w p) :
    towerStripValue P n k k (n-2*k) k (by omega)
      (stripTransfer (verticalStripRows w P P (n+1) (n+1)), fun i ↦ Real.log (w i.val)) =
      partition w (P+k,P-k) (P+n-k,P+n+k) := by
  unfold towerStripValue
  rw [verticalStripRows_towerExteriorValue_below (by omega) (by omega) hw,
    verticalStripRows_towerExteriorValue_above (by omega) (by omega) hw]
  exact (partition_U_eq_gluedTransfer w P n k hk).symm

theorem towerValueV_eq_partition (P : ℤ) (n k : ℕ) (hk : 2*k ≤ n)
    (w : Site → ℝ) (hw : ∀ p, 0 < w p) :
    towerStripValue P n 0 (2*k) (n-2*k) 0 (by omega)
      (stripTransfer (verticalStripRows w P P (n+1) (n+1)), fun i ↦ Real.log (w i.val)) =
      partition w (P,P) (P+n-2*k,P+n+2*k) := by
  dsimp only [towerStripValue]
  have hnil : stripTransfer (verticalStripRows
      (towerExteriorValue (fun i : TowerExteriorIndex P n ↦ Real.log (w i.val)))
        (P + (0 : ℕ)) (P - (0 : ℕ)) 0 (n-2*k+1)) = 1 := by
    rw [verticalStripRows, List.ofFn_zero]
    rfl
  rw [hnil, one_mul, verticalStripRows_towerExteriorValue_above
    (offset := 0) (by omega) (by omega) hw]
  simp only [Nat.cast_zero, add_zero]
  exact (partition_V_eq_gluedTransfer w P n k hk).symm

/-- The two families of crossing rectangles in the anchored tower shift. -/
inductive TowerFamily
  | U
  | V

/-- The corner partition in the specified rectangle. -/
@[expose] def towerFamilyPartition (family : TowerFamily) (w : Site → ℝ) (P : ℤ) (n k : ℕ) : ℝ :=
  match family with
  | .U => partition w (P+k,P-k) (P+n-k,P+n+k)
  | .V => partition w (P,P) (P+n-2*k,P+n+2*k)

theorem measurable_towerFamilyPartition {Ω : Type*} [MeasurableSpace Ω] (w : Ω → Site → ℝ)
    (hw : ∀ p, Measurable (fun ω ↦ w ω p)) (family : TowerFamily) (P : ℤ) (n k : ℕ) :
    Measurable (fun ω ↦ towerFamilyPartition family (w ω) P n k) := by
  have hpath (p : Site) (bs : List Bool) : Measurable (fun ω ↦ pathWeight (w ω) p bs) := by
    induction bs generalizing p with
    | nil => simpa only [pathWeight_nil] using hw p
    | cons b bs ih =>
      rw [show (fun ω ↦ pathWeight (w ω) p (b :: bs)) =
        (fun ω ↦ w ω p) * (fun ω ↦ pathWeight (w ω) (step p b) bs) from
          funext fun ω ↦ pathWeight_cons (w ω) p b bs]
      exact (hw p).mul (ih (step p b))
  have hpart (p q : Site) : Measurable (fun ω ↦ partition (w ω) p q) := by
    unfold partition
    apply Finset.measurable_sum
    intro word _
    split_ifs
    · exact hpath _ _
    · exact measurable_const
  cases family <;> exact hpart _ _

private noncomputable def towerFamilyValue (family : TowerFamily) (P : ℤ) (n k : ℕ) (hk : 2*k ≤ n) :
    ((Fin (n+1) → Fin (n+1) → ℝ) × (TowerExteriorIndex P n → ℝ)) → ℝ :=
  match family with
  | .U => towerStripValue P n k k (n-2*k) k (by omega)
  | .V => towerStripValue P n 0 (2*k) (n-2*k) 0 (by omega)

private theorem measurable_towerFamilyValue (family : TowerFamily) (P : ℤ) (n k : ℕ) (hk : 2*k ≤ n) :
    Measurable (towerFamilyValue family P n k hk) := by
  cases family <;> exact measurable_towerStripValue _ _ _ _ _ _ _

private theorem towerFamilyValue_eq_partition (family : TowerFamily) (P : ℤ) (n k : ℕ) (hk : 2*k ≤ n)
    (w : Site → ℝ) (hw : ∀ p, 0 < w p) :
    towerFamilyValue family P n k hk
      (stripTransfer (verticalStripRows w P P (n+1) (n+1)), fun i ↦ Real.log (w i.val)) =
      towerFamilyPartition family w P n k := by
  cases family
  · exact towerValueU_eq_partition P n k hk w hw
  · exact towerValueV_eq_partition P n k hk w hw

/-- The log diagonal of the full-space gRSK anchor. -/
@[expose] noncomputable def fullTowerAnchorDiagonal (P : ℤ) (n : ℕ) (ω : Environment) :
    GRSKAnchorDiag (n+1) :=
  (fullAnchorPatternFromLogs n (fun p ↦ Real.log (bulkWeight ω (verticalAnchorEmbedding P (n+1) p)))).1

/-- The log diagonal of the symmetric gRSK anchor. -/
@[expose] noncomputable def symmetricTowerAnchorDiagonal (P : ℤ) (n : ℕ) (θ α : ℝ) (ω : Environment) :
    GRSKAnchorDiag (n+1) :=
  (symmetricAnchorPatternFromLogs n (fun p ↦ Real.log
    (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (anchorLowerEmbedding P (n+1) p)))).1

private theorem ae_symmetricTowerWeight_pos {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ + α) :
    ∀ᵐ ω ∂environmentLaw θ, ∀ p : Site, 0 < symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) p := by
  filter_upwards [ae_bulkWeight_pos hθ] with ω hω
  intro p
  unfold symmetricWeights
  split_ifs
  · exact hω _
  · exact div_pos (boundaryWeight_pos hα _ _) two_pos
  · exact hω _

/-- The same anchored conditional kernel applies to actual corner
partitions in the full and symmetric tower rectangles. -/
theorem exists_polymerTower_partition_kernel {J : Type*} (family : TowerFamily) (P : ℤ) (n : ℕ)
    (k : J → ℕ) (hk : ∀ j, 2*k j ≤ n) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ + α) :
    ∃ η : Kernel (GRSKAnchorDiag (n+1)) (J → ℝ), IsMarkovKernel η ∧
      (environmentLaw θ).map (fun ω ↦ (fullTowerAnchorDiagonal P n ω,
          fun j ↦ towerFamilyPartition family (bulkWeight ω) P n (k j))) =
          (grskFullAnchorLaw n θ).fst.fst.compProd η ∧
      (environmentLaw θ).map (fun ω ↦ (symmetricTowerAnchorDiagonal P n θ α ω,
          fun j ↦ towerFamilyPartition family (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω)) P n (k j))) =
          (grskSymmetricAnchorLaw n θ α).fst.compProd η := by
  let e : TowerExteriorIndex P n ↪ Site := Function.Embedding.subtype _
  let F (z : (Fin (n+1) → Fin (n+1) → ℝ) × (TowerExteriorIndex P n → ℝ)) (j : J) :=
    towerFamilyValue family P n (k j) (hk j) z
  have hF : Measurable F := Measurable.of_eval fun j ↦ measurable_towerFamilyValue family P n (k j) (hk j)
  obtain ⟨η, hη, hf, hs⟩ := exists_same_polymerAnchor_boundary_kernel P n hθ hα e towerExteriorWindow_mem F hF
  refine ⟨η, hη, ?_, ?_⟩
  · rw [← hf]
    apply Measure.map_congr
    filter_upwards [ae_bulkWeight_pos hθ] with ω hω
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    exact (towerFamilyValue_eq_partition family P n (k j) (hk j) (bulkWeight ω) hω).symm
  · rw [← hs]
    apply Measure.map_congr
    filter_upwards [ae_symmetricTowerWeight_pos hθ hα] with ω hω
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    exact (towerFamilyValue_eq_partition family P n (k j) (hk j)
      (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω)) hω).symm

/-- The full-space finite tower identity with the same anchor shape in both
joint laws. -/
@[expose] def FullTowerAnchoredJoint {J : Type*} (P : ℤ) (n : ℕ) (θ : ℝ) (k : J → ℕ) : Prop :=
  (environmentLaw θ).map (fun ω ↦ (fullTowerAnchorDiagonal P n ω,
    fun j ↦ towerFamilyPartition .U (bulkWeight ω) P n (k j))) =
  (environmentLaw θ).map (fun ω ↦ (fullTowerAnchorDiagonal P n ω,
    fun j ↦ towerFamilyPartition .V (bulkWeight ω) P n (k j)))

/-- The anchored full-space identity supplies the symmetric finite joint
corner identity used in the manuscript. -/
theorem symmetricTower_of_fullTowerAnchoredJoint {J : Type*} [Fintype J]
    (P : ℤ) (n : ℕ) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ + α)
    (k : J → ℕ) (hk : ∀ j, 2*k j ≤ n) (h : FullTowerAnchoredJoint P n θ k) :
    (environmentLaw θ).map (fun ω j ↦ towerFamilyPartition .U
      (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω)) P n (k j)) =
    (environmentLaw θ).map (fun ω j ↦ towerFamilyPartition .V
      (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω)) P n (k j)) := by
  obtain ⟨κ, hκ, hfU, hsU⟩ := exists_polymerTower_partition_kernel .U P n k hk hθ hα
  obtain ⟨η, hη, hfV, hsV⟩ := exists_polymerTower_partition_kernel .V P n k hk hθ hα
  unfold FullTowerAnchoredJoint at h
  rw [hfU, hfV] at h
  have hSym := grskAnchor_compProd_eq_of_full n θ α hθ hα κ η h
  have hJoin := hsU.trans (hSym.trans hsV.symm)
  let S (ω : Environment) := symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω)
  have hS (p : Site) : Measurable (fun ω ↦ S ω p) := measurable_environment_symmetricWeight θ α p
  have hdiag : Measurable (symmetricTowerAnchorDiagonal P n θ α) :=
    ((measurable_symmetricAnchorPatternFromLogs n).comp
      (Measurable.of_eval fun p ↦ (hS (anchorLowerEmbedding P (n+1) p)).log)).fst
  have hfamily (family : TowerFamily) : Measurable (fun ω ↦ (symmetricTowerAnchorDiagonal P n θ α ω,
      fun j ↦ towerFamilyPartition family (S ω) P n (k j))) := by
    exact hdiag.prodMk (Measurable.of_eval fun j ↦ measurable_towerFamilyPartition S hS family P n (k j))
  have hh := congrArg (Measure.map Prod.snd) hJoin
  rw [Measure.map_map measurable_snd (hfamily .U), Measure.map_map measurable_snd (hfamily .V)] at hh
  exact hh

end HalfSpaceKPZ.Polymer
