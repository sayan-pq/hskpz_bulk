module

public import HalfSpaceKPZ.Polymer.TowerLatticeBox

/-! # Recovering the shape of a crossing box from one separator pattern -/

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer.TowerBox

/-- Sites immediately above or below a box in the vertical strip it spans. -/
@[expose] def verticalExterior (A : TowerBox) : Set Site :=
  {p | p.1 ∈ A.columns ∧ p.2 ∉ A.rows}

/-- Sites beside a box in the horizontal strip it spans. -/
@[expose] def horizontalExterior (A : TowerBox) : Set Site :=
  {p | p.1 ∉ A.columns ∧ p.2 ∈ A.rows}

theorem disjoint_sites_verticalExterior (A : TowerBox) : Disjoint A.sites A.verticalExterior := by
  rw [Set.disjoint_left]
  exact fun _ h g ↦ g.2 h.2

theorem disjoint_sites_horizontalExterior (A : TowerBox) : Disjoint A.sites A.horizontalExterior := by
  rw [Set.disjoint_left]
  exact fun _ h g ↦ g.1 h.1

theorem disjoint_verticalExterior_horizontalExterior (A : TowerBox) :
    Disjoint A.verticalExterior A.horizontalExterior := by
  rw [Set.disjoint_left]
  exact fun _ h g ↦ g.1 h.1

private def below (A B : TowerBox) : ℕ := (A.bottom-B.bottom).toNat
private def above (A B : TowerBox) : ℕ := (B.top-A.top).toNat
private def offset (A B : TowerBox) : ℕ := (B.left-A.left).toNat

private theorem crossing_arithmetic {A B : TowerBox} (h : B.CrossesVertically A) :
    A.left+offset A B = B.left ∧ B.bottom+below A B = A.bottom ∧
    below A B+(A.height+1)+above A B = B.height+1 ∧ offset A B+(B.width+1) ≤ A.width+1 := by
  have hL := (h.1 (show B.left ∈ B.columns from ⟨le_rfl,by simp [right]⟩)).1
  have hR := (h.1 (show B.right ∈ B.columns from ⟨by simp [right],le_rfl⟩)).2
  have hB := (h.2 (show A.bottom ∈ A.rows from ⟨le_rfl,by simp [top]⟩)).1
  have hT := (h.2 (show A.top ∈ A.rows from ⟨by simp [top],le_rfl⟩)).2
  dsimp only [right] at hR
  dsimp only [top] at hT
  dsimp only [offset,below,above,top]
  omega

private noncomputable def exteriorWeights {E : Set Site} (z : E → ℝ) (p : Site) : ℝ := by
  classical
  exact if h : p ∈ E then Real.exp (z ⟨p,h⟩) else 1

private theorem measurable_exteriorWeights {E : Set Site} (p : Site) :
    Measurable (fun z : E → ℝ ↦ exteriorWeights z p) := by
  unfold exteriorWeights
  split_ifs
  · exact Real.measurable_exp.comp (measurable_pi_apply _)
  · exact measurable_const

/-- With the vertical crossing matrix in the separator fixed, the two
vertical exterior pieces determine the crossing box's entire shape. -/
noncomputable def verticalCrossingShape (A B : TowerBox) (h : B.CrossesVertically A)
    (t : Fin (A.width+1) → Fin (A.width+1) → ℝ) (z : A.verticalExterior → ℝ) : ℕ → ℝ :=
  let e := stripColumnInterval (offset A B) (crossing_arithmetic h).2.2.2
  let L := stripTransfer (verticalStripRows (exteriorWeights z) B.left B.bottom (below A B) (B.width+1))
  let U := stripTransfer (verticalStripRows (exteriorWeights z) B.left (A.top+1) (above A B) (B.width+1))
  towerPadShape (towerShapeFromVertical (m := B.height) (L*(Matrix.of t).submatrix e e*U))

theorem measurable_verticalCrossingShape (A B : TowerBox) (h : B.CrossesVertically A) :
    Measurable (fun p : (Fin (A.width+1) → Fin (A.width+1) → ℝ) × (A.verticalExterior → ℝ) ↦
      verticalCrossingShape A B h p.1 p.2) := by
  let Ω := ((Fin (A.width+1) → Fin (A.width+1) → ℝ) × (A.verticalExterior → ℝ))
  let w (p : Ω) := exteriorWeights p.2
  let e := stripColumnInterval (offset A B) (crossing_arithmetic h).2.2.2
  let L (p : Ω) := stripTransfer (verticalStripRows (w p) B.left B.bottom (below A B) (B.width+1))
  let M (p : Ω) := (Matrix.of p.1).submatrix e e
  let U (p : Ω) := stripTransfer (verticalStripRows (w p) B.left (A.top+1) (above A B) (B.width+1))
  have mw (q : Site) : Measurable (fun p ↦ w p q) := (measurable_exteriorWeights q).comp measurable_snd
  have mL (i j : Fin (B.width+1)) : Measurable (fun p ↦ L p i j) :=
    measurable_verticalStripTransfer_apply w mw _ _ _ _ _ _
  have mM (i j : Fin (B.width+1)) : Measurable (fun p ↦ M p i j) := by
    change Measurable (fun p : Ω ↦ p.1 (e i) (e j))
    exact (measurable_pi_apply (e j)).comp ((measurable_pi_apply (e i)).comp measurable_fst)
  have mU (i j : Fin (B.width+1)) : Measurable (fun p ↦ U p i j) :=
    measurable_verticalStripTransfer_apply w mw _ _ _ _ _ _
  apply (measurable_towerPadShape B.height B.width).comp
  apply (measurable_towerShapeFromVertical B.height B.width).comp
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  change Measurable (fun p : Ω ↦ (L p*M p*U p) i j)
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun t _ ↦
    (Finset.measurable_sum _ fun s _ ↦ (mL i s).mul (mM s t)).mul (mU t j)

theorem verticalCrossingShape_eq (A B : TowerBox) (h : B.CrossesVertically A) (z : Site → ℝ) :
    verticalCrossingShape A B h (stripTransfer (grskRows (expArray (A.logs z)) le_rfl))
      (fun p ↦ z p.val) = B.shape z := by
  let f (p : Site) := Real.exp (z p)
  let ex := exteriorWeights (fun p : A.verticalExterior ↦ z p.val)
  obtain ⟨hL,hB,hH,hW⟩ := crossing_arithmetic h
  have hstripL : verticalStripRows ex B.left B.bottom (below A B) (B.width+1) =
      verticalStripRows f B.left B.bottom (below A B) (B.width+1) := by
    unfold verticalStripRows
    apply congrArg List.ofFn
    funext r c
    have hc := h.1 (show B.left+(c.val : ℤ) ∈ B.columns from ⟨by omega,by unfold right; omega⟩)
    have hx : (B.left+(c.val : ℤ),B.bottom+r.val) ∈ A.verticalExterior := by
      refine ⟨hc,fun hr ↦ ?_⟩
      have he := hr.1
      have hi := r.isLt
      change A.bottom ≤ B.bottom + (r.val : ℤ) at he
      omega
    simp only [ex,exteriorWeights,dite_eq_left hx,f]
  have hstripU : verticalStripRows ex B.left (A.top+1) (above A B) (B.width+1) =
      verticalStripRows f B.left (A.top+1) (above A B) (B.width+1) := by
    unfold verticalStripRows
    apply congrArg List.ofFn
    funext r c
    have hc := h.1 (show B.left+(c.val : ℤ) ∈ B.columns from ⟨by omega,by unfold right; omega⟩)
    have hx : (B.left+(c.val : ℤ),A.top+1+r.val) ∈ A.verticalExterior := by
      refine ⟨hc,fun hr ↦ ?_⟩
      have he := hr.2
      change A.top+1+(r.val : ℤ) ≤ A.top at he
      omega
    simp only [ex,exteriorWeights,dite_eq_left hx,f]
  have hT : B.bottom + (below A B + (A.height+1) : ℕ) = A.top+1 := by
    unfold top
    omega
  have hGlue := verticalStripTransfer_glue f A.left B.bottom (below A B) (A.height+1)
    (above A B) (A.width+1) (B.width+1) (offset A B) hW
  simp only [hL,hB,hH,hT] at hGlue
  unfold verticalCrossingShape shape
  rw [← towerShapeFromVertical_eq (expArray (B.logs z)),grskRows_expArray_logs,grskRows_expArray_logs,
    hstripL,hstripU]
  exact congrArg (fun t : Matrix (Fin (B.width+1)) (Fin (B.width+1)) ℝ ↦
    towerPadShape (towerShapeFromVertical (m := B.height) t)) hGlue.symm

private def swapVerticalExterior (A : TowerBox) (p : A.transpose.verticalExterior) : A.horizontalExterior :=
  ⟨p.val.swap,p.property.2,p.property.1⟩

/-- Horizontal crossings use the other separator matrix, by transposition. -/
noncomputable def horizontalCrossingShape (A B : TowerBox) (h : B.CrossesHorizontally A)
    (t : Fin (A.height+1) → Fin (A.height+1) → ℝ) (z : A.horizontalExterior → ℝ) : ℕ → ℝ :=
  verticalCrossingShape A.transpose B.transpose (crossesVertically_transpose h) t (z ∘ swapVerticalExterior A)

theorem measurable_horizontalCrossingShape (A B : TowerBox) (h : B.CrossesHorizontally A) :
    Measurable (fun p : (Fin (A.height+1) → Fin (A.height+1) → ℝ) × (A.horizontalExterior → ℝ) ↦
      horizontalCrossingShape A B h p.1 p.2) := by
  let f (p : (Fin (A.height+1) → Fin (A.height+1) → ℝ) × (A.horizontalExterior → ℝ)) :
      (Fin (A.transpose.width+1) → Fin (A.transpose.width+1) → ℝ) × (A.transpose.verticalExterior → ℝ) :=
    (p.1,p.2 ∘ swapVerticalExterior A)
  have mf : Measurable f := by
    apply measurable_fst.prodMk
    refine Measurable.of_eval fun p ↦ ?_
    exact (measurable_pi_apply (swapVerticalExterior A p)).comp measurable_snd
  unfold horizontalCrossingShape
  let g (p : (Fin (A.height+1) → Fin (A.height+1) → ℝ) × (A.horizontalExterior → ℝ)) :
      (Fin (A.transpose.width+1) → Fin (A.transpose.width+1) → ℝ) ×
        (A.transpose.verticalExterior → ℝ) := (p.1, p.2 ∘ swapVerticalExterior A)
  let f (p : (Fin (A.transpose.width+1) → Fin (A.transpose.width+1) → ℝ) ×
      (A.transpose.verticalExterior → ℝ)) :=
    verticalCrossingShape A.transpose B.transpose (crossesVertically_transpose h) p.1 p.2
  change Measurable (f ∘ g)
  have mg : Measurable g := mf
  have mF : Measurable f := measurable_verticalCrossingShape A.transpose B.transpose (crossesVertically_transpose h)
  exact mF.comp mg

theorem horizontalCrossingShape_eq (A B : TowerBox) (h : B.CrossesHorizontally A) (z : Site → ℝ) :
    horizontalCrossingShape A B h (stripTransfer (grskRows (grskTranspose (expArray (A.logs z))) le_rfl))
      (fun p ↦ z p.val) = B.shape z :=
  (verticalCrossingShape_eq A.transpose B.transpose (crossesVertically_transpose h) (z ∘ Prod.swap)).trans
    (shape_transpose B z)

end HalfSpaceKPZ.Polymer.TowerBox
