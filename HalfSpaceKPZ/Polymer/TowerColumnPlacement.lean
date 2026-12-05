module

public import HalfSpaceKPZ.Polymer.TowerColumnSlide

/-! # Sliding an inner full-height rectangle within a fixed outer rectangle -/

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

private def appendColumnIndex (m n : ℕ) :
    TowerRectangleIndex m n ⊕ Fin (m+1) ≃ TowerRectangleIndex m (n+1) where
  toFun := Sum.elim (fun p ↦ (p.1,p.2.castSucc)) (fun i ↦ (i,Fin.last (n+1)))
  invFun := fun p ↦ Fin.lastCases (.inr p.1) (fun j ↦ .inl (p.1,j)) p.2
  left_inv := by intro i; cases i <;> simp
  right_inv := by
    rintro ⟨i,j⟩
    refine Fin.lastCases ?_ (fun t ↦ ?_) j <;> simp

private def prependColumnIndex (m n : ℕ) :
    TowerRectangleIndex m n ⊕ Fin (m+1) ≃ TowerRectangleIndex m (n+1) where
  toFun := Sum.elim (fun p ↦ (p.1,p.2.succ)) (fun i ↦ (i,0))
  invFun := fun p ↦ Fin.cases (.inr p.1) (fun j ↦ .inl (p.1,j)) p.2
  left_inv := by intro i; cases i <;> simp
  right_inv := by
    rintro ⟨i,j⟩
    refine Fin.cases ?_ (fun t ↦ ?_) j <;> simp

private theorem measurePreserving_towerIidLogLaw_join {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] (e : I ⊕ J ≃ K) {θ : ℝ} (hθ : 0 < θ) :
    MeasurePreserving
      (fun z : (I → ℝ) × (J → ℝ) ↦ fun k ↦ Sum.elim z.1 z.2 (e.symm k))
      ((towerIidLogLaw I θ).prod (towerIidLogLaw J θ)) (towerIidLogLaw K θ) := by
  have := logWeight_isProbability hθ
  have hs := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : I ⊕ J ↦ (inverseGammaMeasure θ).map Real.log)
  have he := measurePreserving_piCongrLeft
    (fun _ : K ↦ (inverseGammaMeasure θ).map Real.log) e
  convert he.comp hs using 1
  · funext z k
    obtain ⟨i,rfl⟩ := e.surjective k
    cases i with
    | inl i =>
      rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
      rfl
    | inr i =>
      rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
      rfl
  · rfl
  · rfl

theorem measurePreserving_appendLogColumn (m n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    MeasurePreserving (appendLogColumn (m := m) (n := n))
      ((towerIidLogLaw (TowerRectangleIndex m n) θ).prod (towerIidLogLaw (Fin (m+1)) θ))
      (towerIidLogLaw (TowerRectangleIndex m (n+1)) θ) := by
  convert measurePreserving_towerIidLogLaw_join (appendColumnIndex m n) hθ using 1
  funext z p
  rcases p with ⟨i,j⟩
  refine Fin.lastCases ?_ (fun t ↦ ?_) j <;>
    simp [appendLogColumn,appendColumnIndex]

theorem measurePreserving_prependLogColumn (m n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    MeasurePreserving (prependLogColumn (m := m) (n := n))
      ((towerIidLogLaw (TowerRectangleIndex m n) θ).prod (towerIidLogLaw (Fin (m+1)) θ))
      (towerIidLogLaw (TowerRectangleIndex m (n+1)) θ) := by
  convert measurePreserving_towerIidLogLaw_join (prependColumnIndex m n) hθ using 1
  funext z p
  rcases p with ⟨i,j⟩
  refine Fin.cases ?_ (fun t ↦ ?_) j <;>
    simp [prependLogColumn,prependColumnIndex]

/-- Observe the small shape at a prescribed horizontal position and the
shape of its outer rectangle. -/
@[expose] noncomputable def towerColumnPlacementPair {m n k : ℕ} (offset : ℕ)
    (h : offset+(k+1) ≤ n+1)
    (z : TowerRectangleIndex m n → ℝ) :
    (TowerRectangleDiagonal m k → ℝ) × (TowerRectangleDiagonal m n → ℝ) :=
  (towerRectangleShape (towerRestrictColumns (expArray z) offset h),towerRectangleShape (expArray z))

theorem measurable_towerColumnPlacementPair {m n k : ℕ} (offset : ℕ)
    (h : offset+(k+1) ≤ n+1) :
    Measurable (towerColumnPlacementPair (m := m) offset h) := by
  unfold towerColumnPlacementPair
  apply Measurable.prodMk _ (measurable_towerRectangleShape_expArray m n)
  apply (measurable_towerRectangleShape_expArray m k).comp
  exact Measurable.of_eval fun p ↦ measurable_pi_apply (p.1,stripColumnInterval offset h p.2)

private theorem towerRestrictColumns_append {m n k : ℕ} (W : GRSKRectangle (m+1) (n+1))
    (v : Fin (m+1) → PositiveWeight) (offset : ℕ) (h : offset+(k+1) ≤ n+1) :
    towerRestrictColumns (towerAppendColumn W v) offset (by omega) = towerRestrictColumns W offset h := by
  funext p
  unfold towerRestrictColumns
  rw [show stripColumnInterval offset (by omega : offset+(k+1) ≤ n+1+1) p.2 =
      (stripColumnInterval offset h p.2).castSucc by rfl]
  simp only [towerAppendColumn,Fin.lastCases_castSucc]

private theorem towerRestrictColumns_prepend {m n k : ℕ} (W : GRSKRectangle (m+1) (n+1))
    (v : Fin (m+1) → PositiveWeight) (offset : ℕ) (h : offset+(k+1) ≤ n+1) :
    towerRestrictColumns (towerPrependColumn W v) (offset+1) (by omega) = towerRestrictColumns W offset h := by
  funext p
  unfold towerRestrictColumns
  rw [show stripColumnInterval (offset+1) (by omega : offset+1+(k+1) ≤ n+1+1) p.2 =
      (stripColumnInterval offset h p.2).succ by apply Fin.ext; simp [stripColumnInterval]; omega]
  simp only [towerPrependColumn,Fin.cases_succ]

theorem towerColumnPlacementPair_step {m n k : ℕ} (offset : ℕ)
    (h : offset+(k+1) ≤ n+1) {θ : ℝ} (hθ : 0 < θ) :
    (towerIidLogLaw (TowerRectangleIndex m (n+1)) θ).map (towerColumnPlacementPair offset (by omega : offset+(k+1) ≤ n+1+1)) =
    (towerIidLogLaw (TowerRectangleIndex m (n+1)) θ).map
      (towerColumnPlacementPair (offset+1) (by omega : offset+1+(k+1) ≤ n+1+1)) := by
  let A := towerColumnPlacementPair (m := m) offset (by omega : offset+(k+1) ≤ n+1+1)
  let B := towerColumnPlacementPair (m := m) (offset+1) (by omega : offset+1+(k+1) ≤ n+1+1)
  have hA := measurePreserving_appendLogColumn m n hθ
  have hB := measurePreserving_prependLogColumn m n hθ
  have hLeft : A ∘ appendLogColumn = Prod.snd ∘ towerColumnObservation (m := m) true offset h := by
    funext z
    simp only [A,Function.comp_apply,towerColumnPlacementPair,← appendColumn_expArray,
      towerColumnObservation,ite_true,towerRestrictColumns_append _ _ _ h]
  have hRight : B ∘ prependLogColumn = Prod.snd ∘ towerColumnObservation (m := m) false offset h := by
    funext z
    simp only [B,Function.comp_apply,towerColumnPlacementPair,← prependColumn_expArray,
      towerColumnObservation,Bool.false_eq_true,ite_false,towerRestrictColumns_prepend _ _ _ h]
  have mApp := measurable_towerColumnObservation (m := m) true offset h
  have mPre := measurable_towerColumnObservation (m := m) false offset h
  have hPair := congrArg (Measure.map Prod.snd) (towerColumnObservation_append_eq_prepend (m := m) offset h hθ)
  rw [Measure.map_map measurable_snd mApp,Measure.map_map measurable_snd mPre,← hLeft,← hRight,
    ← Measure.map_map (measurable_towerColumnPlacementPair _ _) hA.measurable,
    ← Measure.map_map (measurable_towerColumnPlacementPair _ _) hB.measurable,hA.map_eq,hB.map_eq] at hPair
  exact hPair

/-- In a fixed outer rectangle, the joint law of its shape and the
shape of a full-height subrectangle depends only on the two sizes. -/
theorem towerColumnPlacementPair_eq {m n k : ℕ} (a b : ℕ)
    (ha : a+(k+1) ≤ n+1) (hb : b+(k+1) ≤ n+1) {θ : ℝ} (hθ : 0 < θ) :
    (towerIidLogLaw (TowerRectangleIndex m n) θ).map (towerColumnPlacementPair a ha) =
      (towerIidLogLaw (TowerRectangleIndex m n) θ).map (towerColumnPlacementPair b hb) := by
  have slide (c : ℕ) (hc : c+(k+1) ≤ n+1) :
      (towerIidLogLaw (TowerRectangleIndex m n) θ).map (towerColumnPlacementPair c hc) =
      (towerIidLogLaw (TowerRectangleIndex m n) θ).map (towerColumnPlacementPair 0 (by omega : 0+(k+1) ≤ n+1)) := by
    induction c with
    | zero => rfl
    | succ c ih =>
      cases n with
      | zero => omega
      | succ n =>
        exact (towerColumnPlacementPair_step (m := m) c (by omega) hθ).symm.trans (ih (by omega))
  exact (slide a ha).trans (slide b hb).symm

end HalfSpaceKPZ.Polymer
