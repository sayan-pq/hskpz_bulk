module

public import HalfSpaceKPZ.Polymer.TowerLatticeCrossing
public import HalfSpaceKPZ.Polymer.TowerSeparatorReindex

/-! # Conditional separation along a nested lattice sequence -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer.TowerBox

private noncomputable def verticalLogs (A : TowerBox) (ω : Environment) (p : A.verticalExterior) : ℝ :=
  towerBulkLogs ω p.val

private noncomputable def horizontalLogs (A : TowerBox) (ω : Environment) (p : A.horizontalExterior) : ℝ :=
  towerBulkLogs ω p.val

private theorem measurable_verticalLogs (A : TowerBox) : Measurable A.verticalLogs :=
  Measurable.of_eval fun p ↦ (measurable_pi_apply p.val).comp measurable_towerBulkLogs

private theorem measurable_horizontalLogs (A : TowerBox) : Measurable A.horizontalLogs :=
  Measurable.of_eval fun p ↦ (measurable_pi_apply p.val).comp measurable_towerBulkLogs

private theorem map_crossingLogs (A : TowerBox) {θ : ℝ} (hθ : 0 < θ) :
    (environmentLaw θ).map (fun ω ↦ ((A.logs ∘ towerBulkLogs) ω,A.verticalLogs ω,A.horizontalLogs ω)) =
      (towerIidLogLaw (TowerRectangleIndex A.height A.width) (2*θ)).prod
        (((environmentLaw θ).map A.verticalLogs).prod ((environmentLaw θ).map A.horizontalLogs)) := by
  have := isProbabilityMeasure_environmentLaw hθ
  have hm (p : Site) : Measurable (fun ω ↦ towerBulkLogs ω p) :=
    (measurable_pi_apply p).comp measurable_towerBulkLogs
  have hi := iIndepFun_towerBulkLogs hθ
  have hI := hi.indepFun_set A.verticalExterior A.horizontalExterior
    A.disjoint_verticalExterior_horizontalExterior hm
  have hVH : (environmentLaw θ).map (fun ω ↦ (A.verticalLogs ω,A.horizontalLogs ω)) =
      ((environmentLaw θ).map A.verticalLogs).prod ((environmentLaw θ).map A.horizontalLogs) :=
    hI.map_prod_eq_prod_map_map A.measurable_verticalLogs.aemeasurable A.measurable_horizontalLogs.aemeasurable
  let E := A.verticalExterior ∪ A.horizontalExterior
  have hE : Disjoint A.sites E := Set.disjoint_union_right.mpr
    ⟨A.disjoint_sites_verticalExterior,A.disjoint_sites_horizontalExterior⟩
  have hJ := hi.indepFun_set A.sites E hE hm
  let inside (z : A.sites → ℝ) (p : TowerRectangleIndex A.height A.width) : ℝ :=
    z ⟨A.cell p,A.range_cell ▸ Set.mem_range_self p⟩
  let outside (z : E → ℝ) :=
    ((fun p : A.verticalExterior ↦ z ⟨p.val,Or.inl p.property⟩),
     (fun p : A.horizontalExterior ↦ z ⟨p.val,Or.inr p.property⟩))
  have mi : Measurable inside := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have mo : Measurable outside := (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hInd : IndepFun (A.logs ∘ towerBulkLogs) (fun ω ↦ (A.verticalLogs ω,A.horizontalLogs ω))
      (environmentLaw θ) := hJ.comp mi mo
  rw [hInd.map_prod_eq_prod_map_map (A.measurable_logs.comp measurable_towerBulkLogs).aemeasurable
    (A.measurable_verticalLogs.prodMk A.measurable_horizontalLogs).aemeasurable,A.map_logs hθ,hVH]

/-- At a common separator, any family of horizontally crossing shapes and
one vertically crossing shape are independent conditionally on its shape. -/
theorem crossingShape_compProd {I : Type*} (A : TowerBox) (B : I → TowerBox) (C : TowerBox)
    (hB : ∀ i, (B i).CrossesHorizontally A) (hC : C.CrossesVertically A) {θ : ℝ} (hθ : 0 < θ) :
    let P := (environmentLaw θ).map (fun ω ↦
      (A.shape (towerBulkLogs ω),(fun i ↦ (B i).shape (towerBulkLogs ω)),C.shape (towerBulkLogs ω)))
    ∃ κ : Kernel (ℕ → ℝ) (I → ℕ → ℝ), ∃ η : Kernel (ℕ → ℝ) (ℕ → ℝ),
      IsMarkovKernel κ ∧ IsMarkovKernel η ∧ P = P.fst.compProd (κ.prod η) := by
  intro P
  let m := A.height
  let n := A.width
  let D := TowerRectangleDiagonal m n → ℝ
  let V := A.verticalExterior → ℝ
  let H := A.horizontalExterior → ℝ
  let ν := environmentLaw θ
  let μ := towerIidLogLaw (TowerRectangleIndex m n) (2*θ)
  let τ := ν.map A.verticalLogs
  let υ := ν.map A.horizontalLogs
  have : IsProbabilityMeasure ν := isProbabilityMeasure_environmentLaw hθ
  have hθ' : 0 < 2*θ := mul_pos two_pos hθ
  have : IsProbabilityMeasure μ := towerIidLogLaw_isProbability _ hθ'
  have : IsProbabilityMeasure τ := (Measure.isProbabilityMeasure_map_iff A.measurable_verticalLogs.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure υ := (Measure.isProbabilityMeasure_map_iff A.measurable_horizontalLogs.aemeasurable).2 inferInstance
  let coords (x : TowerRectangleIndex m n → ℝ) :=
    towerRectangleCoordinates m n (grskLogged (geometricRSKRectangle (m+1) (n+1)) x)
  have mLogged : Measurable (grskLogged (geometricRSKRectangle (m+1) (n+1))) :=
    (measurePreserving_log_geometricRSKRectangle (m+1) (n+1)).measurable
  have mCoords : Measurable coords := (towerRectangleCoordinates m n).measurable.comp mLogged
  let ρ := μ.map coords
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff mCoords.aemeasurable).2 inferInstance
  obtain ⟨κ,η,hκ,hη,hρ⟩ := rectanglePatternLaw_compProd (fun _ : Fin (m+1) ↦ 2*θ)
    (fun _ : Fin (n+1) ↦ 0) (fun _ _ ↦ by simpa using hθ')
  have := logWeight_isProbability hθ'
  have hπ : (Measure.pi (fun _ : TowerRectangleIndex m n ↦ inverseGammaMeasure (2*θ))).map
      (fun x p ↦ Real.log (x p)) = μ :=
    Measure.pi_map_pi (fun _ ↦ Real.measurable_log.aemeasurable)
  simp only [add_zero,hπ] at hρ
  rw [Measure.map_map (towerRectangleCoordinates m n).measurable mLogged] at hρ
  have hrho : ρ = ρ.fst.compProd (κ.prod η) := hρ
  let pack (ω : Environment) := (coords (A.logs (towerBulkLogs ω)),A.verticalLogs ω,A.horizontalLogs ω)
  have mPack : Measurable pack := (mCoords.comp (A.measurable_logs.comp measurable_towerBulkLogs)).prodMk
    (A.measurable_verticalLogs.prodMk A.measurable_horizontalLogs)
  have hPack : ν.map pack = ρ.prod (τ.prod υ) := by
    let raw (ω : Environment) := (A.logs (towerBulkLogs ω),A.verticalLogs ω,A.horizontalLogs ω)
    have mraw : Measurable raw := (A.measurable_logs.comp measurable_towerBulkLogs).prodMk
      (A.measurable_verticalLogs.prodMk A.measurable_horizontalLogs)
    change ν.map (Prod.map coords id ∘ raw) = _
    have hraw : ν.map raw = μ.prod (τ.prod υ) := A.map_crossingLogs hθ
    rw [← Measure.map_map (mCoords.prodMap measurable_id) mraw,hraw,
      ← Measure.map_prod_map _ _ mCoords measurable_id,Measure.map_id]
  obtain ⟨v,mv,hv⟩ := exists_measurable_towerRectangleVerticalTransfer m n
  obtain ⟨u,mu,hu⟩ := exists_measurable_towerRectangleHorizontalTransfer m n
  let left (p : D × ((TowerRectangleLower m n → ℝ) × V)) :=
    A.verticalCrossingShape C hC (v (p.1,p.2.1)) p.2.2
  let right (p : D × ((TowerRectangleUpper m n → ℝ) × H)) (i : I) :=
    A.horizontalCrossingShape (B i) (hB i) (u (p.1,p.2.1)) p.2.2
  have mLeft : Measurable left := (A.measurable_verticalCrossingShape C hC).comp
    ((mv.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have mRight : Measurable right := Measurable.of_eval fun i ↦
    (A.measurable_horizontalCrossingShape (B i) (hB i)).comp
      ((mu.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  let read (p : TowerRectanglePatterns m n × (V × H)) :=
    (p.1.1,left (p.1.1,p.1.2.1,p.2.1),right (p.1.1,p.1.2.2,p.2.2))
  have mRead : Measurable read := (measurable_fst.fst.prodMk
    ((mLeft.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd.fst))).prodMk
      (mRight.comp (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd.snd)))))
  let ξ := (Kernel.id.prod (κ.prod (Kernel.const _ τ))).map left
  let ζ := (Kernel.id.prod (η.prod (Kernel.const _ υ))).map right
  have hξ : IsMarkovKernel ξ := Kernel.IsMarkovKernel.map _ mLeft
  have hζ : IsMarkovKernel ζ := Kernel.IsMarkovKernel.map _ mRight
  have hRead : ν.map (read ∘ pack) = ρ.fst.compProd (ξ.prod ζ) := by
    rw [← Measure.map_map mRead mPack,hPack]
    nth_rewrite 1 [hrho]
    exact towerSeparator_observation_compProd κ η τ υ left right mLeft mRight
  let finish : D × ((ℕ → ℝ) × (I → ℕ → ℝ)) → (ℕ → ℝ) × ((I → ℕ → ℝ) × (ℕ → ℝ)) :=
    Prod.map towerPadShape Prod.swap
  have mFinish : Measurable finish :=
    (measurable_towerPadShape m n).prodMap measurable_swap
  have hFinish : P = (ν.map (read ∘ pack)).map finish := by
    rw [Measure.map_map mFinish (mRead.comp mPack)]
    change ν.map (fun ω ↦ (A.shape (towerBulkLogs ω),(fun i ↦ (B i).shape (towerBulkLogs ω)),
      C.shape (towerBulkLogs ω))) = ν.map (finish ∘ read ∘ pack)
    apply congrArg (fun f ↦ ν.map f)
    funext ω
    let w := towerBulkLogs ω
    let z := coords (A.logs w)
    have hV : v (z.1,z.2.1) = stripTransfer (grskRows (expArray (A.logs w)) le_rfl) := hv _
    have hH : u (z.1,z.2.2) = stripTransfer (grskRows (grskTranspose (expArray (A.logs w))) le_rfl) := hu _
    refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) ?_)
    · change (B i).shape w = A.horizontalCrossingShape (B i) (hB i) (u (z.1,z.2.2)) (fun p ↦ w p.val)
      rw [hH,A.horizontalCrossingShape_eq]
    · change C.shape w = A.verticalCrossingShape C hC (v (z.1,z.2.1)) (fun p ↦ w p.val)
      rw [hV,A.verticalCrossingShape_eq]
  let mPad := measurable_towerPadShape m n
  let mUnpad := measurable_towerUnpadShape m n
  let κ' := ζ.comap towerUnpadShape mUnpad
  let η' := ξ.comap towerUnpadShape mUnpad
  have hκ' : IsMarkovKernel κ' := inferInstanceAs (IsMarkovKernel (ζ.comap towerUnpadShape mUnpad))
  have hη' : IsMarkovKernel η' := inferInstanceAs (IsMarkovKernel (ξ.comap towerUnpadShape mUnpad))
  have hf : finish = Prod.map towerPadShape id ∘ Prod.map id Prod.swap := rfl
  have hStem : P = (ρ.fst.map towerPadShape).compProd (κ'.prod η') := by
    rw [hFinish,hRead,hf,← Measure.map_map (mPad.prodMap measurable_id) (measurable_id.prodMap measurable_swap),
      ← Measure.compProd_map measurable_swap,Kernel.map_prod_swap,
      towerCompProd_map_separator ρ.fst (ζ.prod ξ) towerPadShape towerUnpadShape mPad mUnpad
        (fun d ↦ towerUnpadShape_towerPadShape d),Kernel.comap_prod]
  refine ⟨κ',η',hκ',hη',?_⟩
  have hh : P.fst = ρ.fst.map towerPadShape := by rw [hStem,Measure.fst_compProd]
  exact hStem.trans (by rw [hh])

end HalfSpaceKPZ.Polymer.TowerBox
