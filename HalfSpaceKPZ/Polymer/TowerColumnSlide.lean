module

public import HalfSpaceKPZ.Polymer.TowerColumnPairLaw

/-! # Moving an extra column across a fixed inner rectangle -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- The separator shape, the shape of its full-height subrectangle, and
the shape after adding the independent column on the indicated side. -/
@[expose] noncomputable def towerColumnObservation {m n k : ℕ} (append : Bool) (offset : ℕ)
    (h : offset+(k+1) ≤ n+1)
    (z : (TowerRectangleIndex m n → ℝ) × (Fin (m+1) → ℝ)) :
    (TowerRectangleDiagonal m n → ℝ) ×
      ((TowerRectangleDiagonal m k → ℝ) × (TowerRectangleDiagonal m (n+1) → ℝ)) :=
  let W := expArray z.1
  let v := expArray z.2
  (towerRectangleShape W,towerRectangleShape (towerRestrictColumns W offset h),
    towerRectangleShape (if append then towerAppendColumn W v else towerPrependColumn W v))

private theorem measurable_mul_transfer {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {S T : Ω → Fin d → Fin d → ℝ} (mS : Measurable S) (mT : Measurable T) :
    Measurable (fun ω (i j : Fin d) ↦ (Matrix.of (S ω)*Matrix.of (T ω)) i j) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  change Measurable (fun ω ↦ (Matrix.of (S ω)*Matrix.of (T ω)) i j)
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact Finset.measurable_sum _ fun r _ ↦
    (((measurable_pi_apply r).comp (measurable_pi_apply i)).comp mS).mul
      (((measurable_pi_apply j).comp (measurable_pi_apply r)).comp mT)

private theorem measurable_newColumnTransfer (m : ℕ) :
    Measurable (fun v : Fin (m+1) → ℝ ↦ (fun i j ↦ stripRowTransfer (fun a ↦ Real.exp (v a)) i j)) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  unfold stripRowTransfer
  split_ifs
  · exact Finset.measurable_prod _ fun _ _ ↦ Real.measurable_exp.comp (measurable_pi_apply _)
  · exact measurable_const

/-- Opposite crossings of the base rectangle produce conditionally independent
small and enlarged shapes. The fresh column belongs only to the enlargement. -/
theorem towerColumnObservation_compProd {m n k : ℕ} (append : Bool) (offset : ℕ)
    (h : offset+(k+1) ≤ n+1) {θ : ℝ} (hθ : 0 < θ) :
    let P := ((towerIidLogLaw (TowerRectangleIndex m n) θ).prod (towerIidLogLaw (Fin (m+1)) θ)).map
      (towerColumnObservation append offset h)
    ∃ κ : Kernel (TowerRectangleDiagonal m n → ℝ) (TowerRectangleDiagonal m k → ℝ),
      ∃ η : Kernel (TowerRectangleDiagonal m n → ℝ) (TowerRectangleDiagonal m (n+1) → ℝ),
        IsMarkovKernel κ ∧ IsMarkovKernel η ∧ P = P.fst.compProd (κ.prod η) := by
  intro P
  let μ := towerIidLogLaw (TowerRectangleIndex m n) θ
  let ν := towerIidLogLaw (Fin (m+1)) θ
  have : IsProbabilityMeasure μ := towerIidLogLaw_isProbability _ hθ
  have : IsProbabilityMeasure ν := towerIidLogLaw_isProbability _ hθ
  let coords (x : TowerRectangleIndex m n → ℝ) :=
    towerRectangleCoordinates m n (grskLogged (geometricRSKRectangle (m+1) (n+1)) x)
  have mCoords : Measurable coords := (towerRectangleCoordinates m n).measurable.comp
    (measurePreserving_log_geometricRSKRectangle (m+1) (n+1)).measurable
  let ρ := μ.map coords
  obtain ⟨κ,η,hκ,hη,hρ⟩ := rectanglePatternLaw_compProd (fun _ : Fin (m+1) ↦ θ)
    (fun _ : Fin (n+1) ↦ 0) (fun _ _ ↦ by simpa using hθ)
  have := logWeight_isProbability hθ
  have hπ : (Measure.pi (fun _ : TowerRectangleIndex m n ↦ inverseGammaMeasure θ)).map
      (fun x p ↦ Real.log (x p)) = μ :=
    Measure.pi_map_pi (fun _ ↦ Real.measurable_log.aemeasurable)
  simp only [add_zero,hπ] at hρ
  have mLogged : Measurable (grskLogged (geometricRSKRectangle (m+1) (n+1))) :=
    (measurePreserving_log_geometricRSKRectangle (m+1) (n+1)).measurable
  rw [Measure.map_map (towerRectangleCoordinates m n).measurable mLogged] at hρ
  have hρ : ρ = ρ.fst.compProd (κ.prod η) := hρ
  have : IsProbabilityMeasure ρ := ⟨by simp [ρ,Measure.map_apply mCoords MeasurableSet.univ]⟩
  obtain ⟨V,mV,hV⟩ := exists_measurable_towerRectangleVerticalTransfer m n
  obtain ⟨H,mH,hH⟩ := exists_measurable_towerRectangleHorizontalTransfer m n
  let e := stripColumnInterval offset h
  let left (p : (TowerRectangleDiagonal m n → ℝ) × ((TowerRectangleLower m n → ℝ) × Unit)) :=
    towerShapeFromVertical (m := m) (n := k) ((Matrix.of (V (p.1,p.2.1))).submatrix e e)
  have mLeft : Measurable left := by
    apply (measurable_towerShapeFromVertical m k).comp
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    exact ((measurable_pi_apply (e j)).comp ((measurable_pi_apply (e i)).comp mV)).comp
      (measurable_fst.prodMk measurable_snd.fst)
  let row (v : Fin (m+1) → ℝ) := stripRowTransfer (fun i ↦ Real.exp (v i))
  let fromHorizontal (M : Fin (m+1) → Fin (m+1) → ℝ) (p : TowerRectangleDiagonal m (n+1)) : ℝ :=
    towerShapeFromVertical (m := n+1) M ⟨p.val.swap,p.property.symm⟩
  have mHorizontal : Measurable fromHorizontal := Measurable.of_eval fun p ↦ by
    let q : TowerRectangleDiagonal (n+1) m := ⟨p.val.swap,p.property.symm⟩
    exact (measurable_pi_apply q).comp (measurable_towerShapeFromVertical (n+1) m)
  let right (p : (TowerRectangleDiagonal m n → ℝ) × ((TowerRectangleUpper m n → ℝ) × (Fin (m+1) → ℝ))) :=
    fromHorizontal (if append then Matrix.of (H (p.1,p.2.1))*row p.2.2 else row p.2.2*Matrix.of (H (p.1,p.2.1)))
  have mRight : Measurable right := by
    apply mHorizontal.comp
    have mOld : Measurable (fun p : (TowerRectangleDiagonal m n → ℝ) ×
        ((TowerRectangleUpper m n → ℝ) × (Fin (m+1) → ℝ)) ↦ H (p.1,p.2.1)) :=
      mH.comp (measurable_fst.prodMk measurable_snd.fst)
    have mNew : Measurable (fun p : (TowerRectangleDiagonal m n → ℝ) ×
        ((TowerRectangleUpper m n → ℝ) × (Fin (m+1) → ℝ)) ↦ fun i j ↦ row p.2.2 i j) :=
      (measurable_newColumnTransfer m).comp measurable_snd.snd
    cases append
    · exact measurable_mul_transfer mNew mOld
    · exact measurable_mul_transfer mOld mNew
  let τ : Measure Unit := Measure.dirac ()
  let pack (z : (TowerRectangleIndex m n → ℝ) × (Fin (m+1) → ℝ)) := (coords z.1, (), z.2)
  have mPack : Measurable pack := mCoords.prodMap measurable_prodMk_left
  have hPack : (μ.prod ν).map pack = ρ.prod (τ.prod ν) := by
    change (μ.prod ν).map (Prod.map coords (Prod.mk ())) = _
    rw [← Measure.map_prod_map μ ν mCoords measurable_prodMk_left, ← Measure.dirac_prod]
  let read (p : TowerRectanglePatterns m n × (Unit × (Fin (m+1) → ℝ))) :=
    (p.1.1,left (p.1.1,p.1.2.1,p.2.1),right (p.1.1,p.1.2.2,p.2.2))
  have mRead : Measurable read := (measurable_fst.fst.prodMk
    ((mLeft.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd.fst))).prodMk
      (mRight.comp (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd.snd)))))
  have hRead : read ∘ pack = towerColumnObservation append offset h := by
    funext z
    let W := expArray z.1
    let v := expArray z.2
    let Z₀ := coords z.1
    have hVert : V (Z₀.1,Z₀.2.1) = stripTransfer (grskRows W le_rfl) := hV W
    have hHoriz : H (Z₀.1,Z₀.2.2) = stripTransfer (grskRows (grskTranspose W) le_rfl) := hH W
    apply Prod.ext
    · rfl
    apply Prod.ext
    · change towerShapeFromVertical (m := m) (n := k) ((Matrix.of (V (Z₀.1,Z₀.2.1))).submatrix e e) = _
      rw [hVert]
      exact (towerRectangleShape_towerRestrictColumns W offset h).symm
    · funext p
      change fromHorizontal (if append then Matrix.of (H (Z₀.1,Z₀.2.2))*row z.2
        else row z.2*Matrix.of (H (Z₀.1,Z₀.2.2))) p = _
      rw [hHoriz]
      cases append
      · simp only [Bool.false_eq_true,ite_false,fromHorizontal,row,towerColumnObservation]
        change towerShapeFromVertical (m := n+1)
          (stripRowTransfer (fun i ↦ (v i).val)*stripTransfer (grskRows (grskTranspose W) le_rfl))
          ⟨p.val.swap,p.property.symm⟩ = _
        rw [← stripTransfer_towerPrependColumn W v]
        exact towerShapeFromVertical_transpose_eq (towerPrependColumn W v) p
      · simp only [ite_true,fromHorizontal,row,towerColumnObservation]
        change towerShapeFromVertical (m := n+1)
          (stripTransfer (grskRows (grskTranspose W) le_rfl)*stripRowTransfer (fun i ↦ (v i).val))
          ⟨p.val.swap,p.property.symm⟩ = _
        rw [← stripTransfer_towerAppendColumn W v]
        exact towerShapeFromVertical_transpose_eq (towerAppendColumn W v) p
  let ξ := (Kernel.id.prod (κ.prod (Kernel.const _ τ))).map left
  let ζ := (Kernel.id.prod (η.prod (Kernel.const _ ν))).map right
  have hP : P = ρ.fst.compProd (ξ.prod ζ) := by
    change (μ.prod ν).map _ = _
    rw [← hRead, ← Measure.map_map mRead mPack,hPack]
    nth_rewrite 1 [hρ]
    exact towerSeparator_observation_compProd κ η τ ν left right mLeft mRight
  have hξ : IsMarkovKernel ξ := Kernel.IsMarkovKernel.map _ mLeft
  have hζ : IsMarkovKernel ζ := Kernel.IsMarkovKernel.map _ mRight
  refine ⟨ξ,ζ,hξ,hζ,?_⟩
  have hStem : P.fst = ρ.fst := by rw [hP, Measure.fst_compProd]
  exact hP.trans (by rw [hStem])

theorem measurable_towerColumnObservation {m n k : ℕ} (append : Bool) (offset : ℕ)
    (h : offset+(k+1) ≤ n+1) : Measurable (towerColumnObservation (m := m) append offset h) := by
  have mInner : Measurable (fun z : (TowerRectangleIndex m n → ℝ) × (Fin (m+1) → ℝ) ↦
      towerRectangleShape (towerRestrictColumns (expArray z.1) offset h)) := by
    apply (measurable_towerRectangleShape_expArray m k).comp
    exact Measurable.of_eval fun p ↦ (measurable_pi_apply (p.1,stripColumnInterval offset h p.2)).comp
      measurable_fst
  cases append
  · unfold towerColumnObservation
    simp only [Bool.false_eq_true,ite_false,prependColumn_expArray]
    exact ((measurable_towerRectangleShape_expArray m n).comp measurable_fst).prodMk
      (mInner.prodMk ((measurable_towerRectangleShape_expArray m (n+1)).comp
        (measurable_prependLogColumn m n)))
  · unfold towerColumnObservation
    simp only [ite_true,appendColumn_expArray]
    exact ((measurable_towerRectangleShape_expArray m n).comp measurable_fst).prodMk
      (mInner.prodMk ((measurable_towerRectangleShape_expArray m (n+1)).comp
        (measurable_appendLogColumn m n)))

/-- Moving the extra column from right to left preserves the full joint
law of the original, inner and enlarged shapes. -/
theorem towerColumnObservation_append_eq_prepend {m n k : ℕ} (offset : ℕ)
    (h : offset+(k+1) ≤ n+1) {θ : ℝ} (hθ : 0 < θ) :
    ((towerIidLogLaw (TowerRectangleIndex m n) θ).prod (towerIidLogLaw (Fin (m+1)) θ)).map
      (towerColumnObservation (m := m) true offset h) =
    ((towerIidLogLaw (TowerRectangleIndex m n) θ).prod (towerIidLogLaw (Fin (m+1)) θ)).map
      (towerColumnObservation (m := m) false offset h) := by
  obtain ⟨κ,η,hκ,hη,h₁⟩ := towerColumnObservation_compProd (m := m) true offset h hθ
  obtain ⟨κ',η',hκ',hη',h₂⟩ := towerColumnObservation_compProd (m := m) false offset h hθ
  let μ := (towerIidLogLaw (TowerRectangleIndex m n) θ).prod (towerIidLogLaw (Fin (m+1)) θ)
  have : IsProbabilityMeasure (towerIidLogLaw (TowerRectangleIndex m n) θ) := towerIidLogLaw_isProbability _ hθ
  have : IsProbabilityMeasure (towerIidLogLaw (Fin (m+1)) θ) := towerIidLogLaw_isProbability _ hθ
  let obsApp := towerColumnObservation (m := m) true offset h
  let obsPre := towerColumnObservation (m := m) false offset h
  have mApp := measurable_towerColumnObservation (m := m) true offset h
  have mPre := measurable_towerColumnObservation (m := m) false offset h
  apply towerSeparatorJoin_eq_of_pairLaws (μ.map obsApp) (μ.map obsPre) κ κ' η η' h₁ h₂
  · rw [Measure.map_map (measurable_id.prodMap measurable_fst) mApp,
      Measure.map_map (measurable_id.prodMap measurable_fst) mPre]
    rfl
  · rw [Measure.map_map (measurable_id.prodMap measurable_snd) mApp,
      Measure.map_map (measurable_id.prodMap measurable_snd) mPre]
    exact towerColumnAppendPair_eq_prepend hθ

end HalfSpaceKPZ.Polymer
