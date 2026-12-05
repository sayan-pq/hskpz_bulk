module

public import HalfSpaceKPZ.Polymer.TowerColumnPlacement
public import HalfSpaceKPZ.Polymer.PolymerTowerObservation
public import HalfSpaceKPZ.Polymer.TowerSeparatorChain

/-! # Integer lattice boxes and their log gRSK shapes -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- An inclusive box with southeast coordinate `(left+width,bottom+height)`. -/
structure TowerBox where
  left : ℤ
  bottom : ℤ
  height : ℕ
  width : ℕ

namespace TowerBox

@[expose] def right (B : TowerBox) : ℤ := B.left+B.width
@[expose] def top (B : TowerBox) : ℤ := B.bottom+B.height
@[expose] def columns (B : TowerBox) : Set ℤ := Set.Icc B.left B.right
@[expose] def rows (B : TowerBox) : Set ℤ := Set.Icc B.bottom B.top
@[expose] def sites (B : TowerBox) : Set Site := B.columns ×ˢ B.rows

@[expose] def transpose (B : TowerBox) : TowerBox := ⟨B.bottom,B.left,B.width,B.height⟩

@[expose] def cell (B : TowerBox) (p : TowerRectangleIndex B.height B.width) : Site :=
  (B.left+p.2.val,B.bottom+p.1.val)

theorem cell_injective (B : TowerBox) : Function.Injective B.cell := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change B.left+(a.2.val : ℤ) = B.left+(b.2.val : ℤ) at h₁
  change B.bottom+(a.1.val : ℤ) = B.bottom+(b.1.val : ℤ) at h₂
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem cell_mem_sites (B : TowerBox) (p : TowerRectangleIndex B.height B.width) : B.cell p ∈ B.sites := by
  have hp := p.1.isLt
  have hq := p.2.isLt
  change (B.left ≤ B.left+(p.2.val : ℤ) ∧ B.left+(p.2.val : ℤ) ≤ B.left+B.width) ∧
    B.bottom ≤ B.bottom+(p.1.val : ℤ) ∧ B.bottom+(p.1.val : ℤ) ≤ B.bottom+B.height
  omega

theorem range_cell (B : TowerBox) : Set.range B.cell = B.sites := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact B.cell_mem_sites q
  · rintro ⟨⟨hcl,hcr⟩,⟨hrb,hrt⟩⟩
    change B.left ≤ p.1 at hcl
    change p.1 ≤ B.left+B.width at hcr
    change B.bottom ≤ p.2 at hrb
    change p.2 ≤ B.bottom+B.height at hrt
    refine ⟨(⟨(p.2-B.bottom).toNat,by omega⟩,⟨(p.1-B.left).toNat,by omega⟩),Prod.ext ?_ ?_⟩
    · change B.left + ((p.1-B.left).toNat : ℤ) = p.1
      omega
    · change B.bottom + ((p.2-B.bottom).toNat : ℤ) = p.2
      omega

/-- A common indexing for shapes of different sizes, starting at the
southeast corner and padding shorter diagonals by zero. -/
@[expose] noncomputable def towerPadShape {m n : ℕ} (d : TowerRectangleDiagonal m n → ℝ) (k : ℕ) : ℝ :=
  if hk : k ≤ min m n then
    d ⟨(⟨m-k,by omega⟩,⟨n-k,by omega⟩),by change n+(m-k) = m+(n-k); omega⟩
  else 0

theorem measurable_towerPadShape (m n : ℕ) :
    Measurable (towerPadShape (m := m) (n := n)) := by
  refine Measurable.of_eval fun k ↦ ?_
  unfold towerPadShape
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

/-- Recover each diagonal coordinate from a padded shape. -/
@[expose] def towerUnpadShape {m n : ℕ} (x : ℕ → ℝ) (p : TowerRectangleDiagonal m n) : ℝ :=
  x (m-p.val.1.val)

theorem measurable_towerUnpadShape (m n : ℕ) :
    Measurable (towerUnpadShape (m := m) (n := n)) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

theorem towerUnpadShape_towerPadShape {m n : ℕ} (d : TowerRectangleDiagonal m n → ℝ) :
    towerUnpadShape (towerPadShape d) = d := by
  funext p
  have h₁ := p.val.1.isLt
  have h₂ := p.val.2.isLt
  have hp := p.property
  have hk : m-p.val.1.val ≤ min m n := by omega
  simp only [towerUnpadShape,towerPadShape,dite_eq_left hk]
  congr 1
  apply Subtype.ext
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

/-- Read logarithmic weights in a box using the vertical row orientation. -/
@[expose] def logs (B : TowerBox) (z : Site → ℝ) : TowerRectangleIndex B.height B.width → ℝ := z ∘ B.cell

theorem measurable_logs (B : TowerBox) : Measurable B.logs :=
  Measurable.of_eval fun p ↦ measurable_pi_apply (B.cell p)

@[expose] noncomputable def shape (B : TowerBox) (z : Site → ℝ) : ℕ → ℝ :=
  towerPadShape (towerRectangleShape (expArray (B.logs z)))

theorem measurable_shape (B : TowerBox) : Measurable B.shape :=
  (measurable_towerPadShape B.height B.width).comp
    ((measurable_towerRectangleShape_expArray B.height B.width).comp B.measurable_logs)

theorem grskRows_expArray_logs (B : TowerBox) (z : Site → ℝ) :
    grskRows (expArray (B.logs z)) le_rfl =
      verticalStripRows (fun p ↦ Real.exp (z p)) B.left B.bottom (B.height+1) (B.width+1) := by
  rfl

theorem towerPadShape_swap {m n : ℕ} (d : TowerRectangleDiagonal m n → ℝ) :
    towerPadShape (m := n) (n := m) (fun p ↦ d ⟨p.val.swap,p.property.symm⟩) =
      towerPadShape d := by
  funext k
  simp only [towerPadShape,min_comm n m]
  split_ifs <;> rfl

theorem shape_transpose (B : TowerBox) (z : Site → ℝ) :
    B.transpose.shape (z ∘ Prod.swap) = B.shape z := by
  have hW : expArray (B.transpose.logs (z ∘ Prod.swap)) = grskTranspose (expArray (B.logs z)) := rfl
  have h (p : TowerRectangleDiagonal B.width B.height) :
      towerRectangleShape (grskTranspose (expArray (B.logs z))) p =
        towerRectangleShape (expArray (B.logs z)) ⟨p.val.swap,p.property.symm⟩ := by
    simp only [towerRectangleShape,towerRectangleCoordinates_diagonal,← geometricRSKRectangle_transpose]
    rfl
  unfold shape
  rw [hW]
  exact (congrArg towerPadShape (funext h)).trans (towerPadShape_swap _)

end TowerBox

/-- All logarithmic bulk weights of the full-space environment. -/
@[expose] noncomputable def towerBulkLogs (ω : Environment) (p : Site) : ℝ :=
  Real.log (bulkWeight ω p)

theorem measurable_towerBulkLogs : Measurable towerBulkLogs :=
  Measurable.of_eval fun p ↦ (measurable_environment_bulkWeight p).log

theorem iIndepFun_towerBulkLogs {θ : ℝ} (hθ : 0 < θ) :
    iIndepFun (Function.swap towerBulkLogs) (environmentLaw θ) := by
  have h := (iIndepFun_environment_weights hθ 0).precomp
    (Sum.inl_injective : Function.Injective (Sum.inl : Site → Site ⊕ ℤ))
  exact h.comp (fun _ ↦ Real.log) (fun _ ↦ Real.measurable_log)

theorem map_towerBulkLogs_cell {θ : ℝ} (hθ : 0 < θ) (p : Site) :
    (environmentLaw θ).map (fun ω ↦ towerBulkLogs ω p) = (inverseGammaMeasure (2*θ)).map Real.log := by
  change (environmentLaw θ).map (Real.log ∘ fun ω ↦ bulkWeight ω p) = _
  rw [← Measure.map_map Real.measurable_log (measurable_environment_bulkWeight p),map_environment_bulkWeight hθ]

theorem TowerBox.map_logs {θ : ℝ} (hθ : 0 < θ) (B : TowerBox) :
    (environmentLaw θ).map (B.logs ∘ towerBulkLogs) =
      towerIidLogLaw (TowerRectangleIndex B.height B.width) (2*θ) := by
  have := isProbabilityMeasure_environmentLaw hθ
  have hs : iIndepFun (fun p ω ↦ towerBulkLogs ω (B.cell p)) (environmentLaw θ) :=
    (iIndepFun_towerBulkLogs hθ).precomp B.cell_injective
  change (environmentLaw θ).map (fun ω p ↦ towerBulkLogs ω (B.cell p)) = _
  calc
    _ = Measure.pi (fun p ↦ (environmentLaw θ).map (fun ω ↦ towerBulkLogs ω (B.cell p))) :=
      hs.map_fun_eq_pi_map (fun p ↦ ((measurable_pi_apply (B.cell p)).comp measurable_towerBulkLogs).aemeasurable)
    _ = _ := by simp only [map_towerBulkLogs_cell hθ,towerIidLogLaw]

/-- Vertically crossing boxes contain the separator's rows and use an
interval of its columns. -/
@[expose] def TowerBox.CrossesVertically (B A : TowerBox) : Prop :=
  B.columns ⊆ A.columns ∧ A.rows ⊆ B.rows

/-- Horizontally crossing boxes contain the separator's columns and use an
interval of its rows. -/
@[expose] def TowerBox.CrossesHorizontally (B A : TowerBox) : Prop :=
  A.columns ⊆ B.columns ∧ B.rows ⊆ A.rows

theorem TowerBox.crossesVertically_transpose {B A : TowerBox} (h : B.CrossesHorizontally A) :
    B.transpose.CrossesVertically A.transpose :=
  h.symm

end HalfSpaceKPZ.Polymer
