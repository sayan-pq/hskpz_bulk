module

public import HalfSpaceKPZ.Polymer.TowerLatticeBox
import Mathlib.Probability.Independence.InfinitePi

/-! # Adjacent crossing boxes with a common pair of edges -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer.TowerBox

private theorem rows_eq_bounds {A B : TowerBox} (h : A.rows = B.rows) :
    A.bottom = B.bottom ∧ A.height = B.height := by
  have ha : A.bottom ∈ A.rows := ⟨le_rfl,by simp [top]⟩
  have hb : B.bottom ∈ B.rows := ⟨le_rfl,by simp [top]⟩
  have hc : A.top ∈ A.rows := ⟨by simp [top],le_rfl⟩
  have hd : B.top ∈ B.rows := ⟨by simp [top],le_rfl⟩
  have hab := (h ▸ ha : A.bottom ∈ B.rows).1
  have hba := (h.symm ▸ hb : B.bottom ∈ A.rows).1
  have hcd := (h ▸ hc : A.top ∈ B.rows).2
  have hdc := (h.symm ▸ hd : B.top ∈ A.rows).2
  dsimp only [top] at hcd hdc
  omega

private noncomputable def paddedColumnPair (m n k : ℕ) (p :
    (TowerRectangleDiagonal m k → ℝ) × (TowerRectangleDiagonal m n → ℝ)) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (towerPadShape p.2,towerPadShape p.1)

private theorem measurable_paddedColumnPair (m n k : ℕ) : Measurable (paddedColumnPair m n k) :=
  ((measurable_towerPadShape m n).comp measurable_snd).prodMk
    ((measurable_towerPadShape m k).comp measurable_fst)

private theorem map_shapePair_columns (x y u : ℤ) (m n k : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (h : (TowerBox.mk u y m k).columns ⊆ (TowerBox.mk x y m n).columns) :
    let A : TowerBox := ⟨x,y,m,n⟩
    let B : TowerBox := ⟨u,y,m,k⟩
    (environmentLaw θ).map (fun ω ↦ (A.shape (towerBulkLogs ω),B.shape (towerBulkLogs ω))) =
      ((towerIidLogLaw (TowerRectangleIndex m n) (2*θ)).map
        (towerColumnPlacementPair (m := m) 0 (by
          have hL := (h (show u ∈ (TowerBox.mk u y m k).columns from ⟨le_rfl,by simp [right]⟩)).1
          have hR := (h (show u+k ∈ (TowerBox.mk u y m k).columns from ⟨by simp,rfl.le⟩)).2
          change x ≤ u at hL
          change u+(k : ℤ) ≤ x+n at hR
          omega))).map (paddedColumnPair m n k) := by
  dsimp only
  let A : TowerBox := ⟨x,y,m,n⟩
  let B : TowerBox := ⟨u,y,m,k⟩
  let a := (u-x).toNat
  have hL := (h (show B.left ∈ B.columns from ⟨le_rfl,by simp [right]⟩)).1
  have hR := (h (show B.right ∈ B.columns from ⟨by simp [right],le_rfl⟩)).2
  change x ≤ u at hL
  change u+(k : ℤ) ≤ x+n at hR
  have ha : a+(k+1) ≤ n+1 := by dsimp [a]; omega
  have ha' : 0+(k+1) ≤ n+1 := by omega
  let Q := towerColumnPlacementPair (m := m) a ha
  have hr (z : Site → ℝ) : expArray (B.logs z) =
      towerRestrictColumns (expArray (A.logs z)) a ha := by
    funext p
    apply Subtype.ext
    change Real.exp (z (u+(p.2.val : ℤ),y+p.1.val)) =
      Real.exp (z (x+((a+p.2.val : ℕ) : ℤ),y+p.1.val))
    congr 3
    dsimp [a]
    omega
  have hobs : (fun ω ↦ (A.shape (towerBulkLogs ω),B.shape (towerBulkLogs ω))) =
      paddedColumnPair m n k ∘ Q ∘ (A.logs ∘ towerBulkLogs) := by
    funext ω
    unfold shape
    rw [hr]
    rfl
  change (environmentLaw θ).map (fun ω ↦ (A.shape (towerBulkLogs ω),B.shape (towerBulkLogs ω))) = _
  rw [hobs,← Measure.map_map (measurable_paddedColumnPair _ _ _)
    ((measurable_towerColumnPlacementPair _ _).comp (A.measurable_logs.comp measurable_towerBulkLogs)),
    ← Measure.map_map (measurable_towerColumnPlacementPair _ _) (A.measurable_logs.comp measurable_towerBulkLogs),
    A.map_logs hθ,towerColumnPlacementPair_eq _ 0 ha ha' (mul_pos two_pos hθ)]

/-- A pair of boxes sharing both row edges has a joint shape law depending
only on their sizes, provided the inner column interval is contained. -/
theorem map_shapePair_eq_of_rows {A B A' B' : TowerBox} {θ : ℝ} (hθ : 0 < θ)
    (hA : A.height = A'.height ∧ A.width = A'.width)
    (hB : B.height = B'.height ∧ B.width = B'.width)
    (hrows : A.rows = B.rows) (hrows' : A'.rows = B'.rows)
    (hcol : B.columns ⊆ A.columns) (hcol' : B'.columns ⊆ A'.columns) :
    (environmentLaw θ).map (fun ω ↦ (A.shape (towerBulkLogs ω),B.shape (towerBulkLogs ω))) =
      (environmentLaw θ).map (fun ω ↦ (A'.shape (towerBulkLogs ω),B'.shape (towerBulkLogs ω))) := by
  obtain ⟨h,hm⟩ := rows_eq_bounds hrows
  obtain ⟨h',hm'⟩ := rows_eq_bounds hrows'
  obtain ⟨h1,h2⟩ := hA
  obtain ⟨_,h4⟩ := hB
  rcases A with ⟨x,y,m,n⟩
  rcases B with ⟨u,v,mB,k⟩
  rcases A' with ⟨x',y',m',n'⟩
  rcases B' with ⟨u',v',mB',k'⟩
  dsimp at h hm h' hm' h1 h2 h4
  subst v mB v' mB' m' n' k'
  exact (map_shapePair_columns x y u m n k hθ hcol).trans
    (map_shapePair_columns x' y' u' m n k hθ hcol').symm

private theorem map_towerBulkLogs_swap {θ : ℝ} (hθ : 0 < θ) :
    (environmentLaw θ).map (fun ω ↦ towerBulkLogs ω ∘ Prod.swap) =
      (environmentLaw θ).map towerBulkLogs := by
  have mX : Measurable (fun ω : Environment ↦ towerBulkLogs ω ∘ Prod.swap) :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.swap).comp measurable_towerBulkLogs
  have hI : iIndepFun (fun (p : Site) ω ↦ towerBulkLogs ω p.swap) (environmentLaw θ) :=
    (iIndepFun_towerBulkLogs hθ).precomp (Equiv.prodComm ℤ ℤ).injective
  calc
    _ = Measure.infinitePi (fun p : Site ↦ (environmentLaw θ).map (fun ω ↦ towerBulkLogs ω p.swap)) :=
      hI.map_fun_eq_infinitePi_map₀ mX.aemeasurable
    _ = Measure.infinitePi (fun p : Site ↦ (environmentLaw θ).map (fun ω ↦ towerBulkLogs ω p)) := by
      simp only [map_towerBulkLogs_cell hθ]
    _ = _ := ((iIndepFun_towerBulkLogs hθ).map_fun_eq_infinitePi_map₀ measurable_towerBulkLogs.aemeasurable).symm

private theorem map_shapePair_transpose (A B : TowerBox) {θ : ℝ} (hθ : 0 < θ) :
    (environmentLaw θ).map (fun ω ↦ (A.transpose.shape (towerBulkLogs ω),B.transpose.shape (towerBulkLogs ω))) =
      (environmentLaw θ).map (fun ω ↦ (A.shape (towerBulkLogs ω),B.shape (towerBulkLogs ω))) := by
  let F (z : Site → ℝ) := (A.transpose.shape z,B.transpose.shape z)
  have mF : Measurable F := A.transpose.measurable_shape.prodMk B.transpose.measurable_shape
  have mX : Measurable (fun ω : Environment ↦ towerBulkLogs ω ∘ Prod.swap) :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.swap).comp measurable_towerBulkLogs
  have he := congrArg (Measure.map F) (map_towerBulkLogs_swap hθ)
  rw [Measure.map_map mF mX,Measure.map_map mF measurable_towerBulkLogs] at he
  refine he.symm.trans (congrArg (fun g ↦ (environmentLaw θ).map g) ?_)
  funext ω
  exact Prod.ext (shape_transpose A _) (shape_transpose B _)

/-- Both possible full-edge overlaps have joint laws determined by the
ordered pair of sizes. -/
theorem map_shapePair_eq_of_crossings {A B A' B' : TowerBox} {θ : ℝ} (hθ : 0 < θ)
    (hA : A.height = A'.height ∧ A.width = A'.width)
    (hB : B.height = B'.height ∧ B.width = B'.width)
    (h : A.CrossesHorizontally B) (h' : A'.CrossesHorizontally B')
    (hEdge : A.rows = B.rows ∨ A.columns = B.columns) :
    (environmentLaw θ).map (fun ω ↦ (A.shape (towerBulkLogs ω),B.shape (towerBulkLogs ω))) =
      (environmentLaw θ).map (fun ω ↦ (A'.shape (towerBulkLogs ω),B'.shape (towerBulkLogs ω))) := by
  have collapseRows {X Y : TowerBox} (hXY : X.CrossesHorizontally Y) (hh : X.height = Y.height) :
      X.rows = Y.rows := by
    have hL := (hXY.2 (show X.bottom ∈ X.rows from ⟨le_rfl,by simp [top]⟩)).1
    have hR := (hXY.2 (show X.top ∈ X.rows from ⟨by simp [top],le_rfl⟩)).2
    change Y.bottom ≤ X.bottom at hL
    change X.bottom+(X.height : ℤ) ≤ Y.bottom+Y.height at hR
    have he : X.bottom = Y.bottom := by omega
    simp only [rows,top,hh,he]
  have collapseCols {X Y : TowerBox} (hXY : X.CrossesHorizontally Y) (hh : X.width = Y.width) :
      X.columns = Y.columns := by
    have hL := (hXY.1 (show Y.left ∈ Y.columns from ⟨le_rfl,by simp [right]⟩)).1
    have hR := (hXY.1 (show Y.right ∈ Y.columns from ⟨by simp [right],le_rfl⟩)).2
    change X.left ≤ Y.left at hL
    change Y.left+(Y.width : ℤ) ≤ X.left+X.width at hR
    have he : X.left = Y.left := by omega
    simp only [columns,right,hh,he]
  rcases hEdge with hr | hc
  · have hr' := collapseRows h' (hA.1.symm.trans ((rows_eq_bounds hr).2.trans hB.1))
    exact map_shapePair_eq_of_rows hθ hA hB hr hr' h.1 h'.1
  · have hc' := collapseCols h' (hA.2.symm.trans ((rows_eq_bounds (A := A.transpose)
      (B := B.transpose) hc).2.trans hB.2))
    have he := map_shapePair_eq_of_rows hθ (A := B.transpose) (B := A.transpose)
      (A' := B'.transpose) (B' := A'.transpose) ⟨hB.2,hB.1⟩ ⟨hA.2,hA.1⟩ hc.symm hc'.symm h.2 h'.2
    have hs := (map_shapePair_transpose B A hθ).symm.trans
      (he.trans (map_shapePair_transpose B' A' hθ))
    have hswap := congrArg (Measure.map Prod.swap) hs
    have m₁ : Measurable (fun ω ↦ (B.shape (towerBulkLogs ω),A.shape (towerBulkLogs ω))) :=
      (B.measurable_shape.comp measurable_towerBulkLogs).prodMk (A.measurable_shape.comp measurable_towerBulkLogs)
    have m₂ : Measurable (fun ω ↦ (B'.shape (towerBulkLogs ω),A'.shape (towerBulkLogs ω))) :=
      (B'.measurable_shape.comp measurable_towerBulkLogs).prodMk (A'.measurable_shape.comp measurable_towerBulkLogs)
    rw [Measure.map_map measurable_swap m₁,Measure.map_map measurable_swap m₂] at hswap
    exact hswap

end HalfSpaceKPZ.Polymer.TowerBox
