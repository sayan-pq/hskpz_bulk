module

public import HalfSpaceKPZ.Polymer.BrownianBridgeDeterminantGrid
public import HalfSpaceKPZ.Polymer.BrownianBridgeChamberPositivity
public import HalfSpaceKPZ.Polymer.OUKilledBridgeClockJacobian

/-! # Conditioned ordinary OU bridges have the ordered OU grid law -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

variable {n k : ℕ}

private theorem map_withDensity_coordinateEquiv {X : Type*} [MeasurableSpace X]
    (E : X ≃ᵐ X) (μ : Measure X) {f : X → ℝ≥0∞} (mf : Measurable f) :
    (μ.withDensity f).map E = (μ.map E).withDensity (f ∘ E.symm) := by
  apply Measure.ext_of_lintegral
  intro g mg
  have mGE : Measurable (fun z ↦ g (E z)) := mg.comp E.measurable
  rw [lintegral_map mg E.measurable,lintegral_withDensity_eq_lintegral_mul _ mf mGE,
    lintegral_withDensity_eq_lintegral_mul _ (mf.comp E.symm.measurable) mg,
    lintegral_map ((mf.comp E.symm.measurable).mul mg) E.measurable]
  simp only [Pi.mul_apply,Function.comp_apply,MeasurableEquiv.symm_apply_apply]

private def ouScaleRow (τ : Fin k → ℝ≥0) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun z j := exp (-(τ j:ℝ))*z j
  invFun z j := exp (τ j:ℝ)*z j
  left_inv z := by
    funext j
    change exp (τ j:ℝ)*(exp (-(τ j:ℝ))*z j) = z j
    rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  right_inv z := by
    funext j
    change exp (-(τ j:ℝ))*(exp (τ j:ℝ)*z j) = z j
    rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  measurable_toFun := Measurable.of_eval fun j ↦ (measurable_pi_apply j).const_mul _
  measurable_invFun := Measurable.of_eval fun j ↦ (measurable_pi_apply j).const_mul _

private def ouScaleGrid (τ : Fin k → ℝ≥0) : (Fin n → Fin k → ℝ) ≃ᵐ (Fin n → Fin k → ℝ) where
  toFun z i := ouScaleRow τ (z i)
  invFun z i := (ouScaleRow τ).symm (z i)
  left_inv z := funext fun i ↦ (ouScaleRow τ).symm_apply_apply (z i)
  right_inv z := funext fun i ↦ (ouScaleRow τ).apply_symm_apply (z i)
  measurable_toFun := Measurable.of_eval fun i ↦ (ouScaleRow τ).measurable.comp (measurable_pi_apply i)
  measurable_invFun := Measurable.of_eval fun i ↦ (ouScaleRow τ).symm.measurable.comp (measurable_pi_apply i)

private theorem map_ouScaleRow_volume (τ : Fin k → ℝ≥0) :
    (volume.map (ouScaleRow τ)) = ENNReal.ofReal (∏ j, exp (τ j:ℝ)) • volume := by
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun j ↦ exp (-(τ j:ℝ)))
  have hA : (⇑A.mulVecLin : (Fin k → ℝ) → Fin k → ℝ) = ouScaleRow τ := by
    funext z j
    change (A.mulVec z) j = exp (-(τ j:ℝ))*z j
    simp [A,Matrix.mulVec_diagonal]
  have hDet : A.det = ∏ j,exp (-(τ j:ℝ)) := Matrix.det_diagonal
  have hP : 0 < A.det := by rw [hDet]; exact Finset.prod_pos fun _ _ ↦ exp_pos _
  rw [← hA,Real.map_matrix_volume_pi_eq_smul_volume_pi hP.ne',abs_of_pos (inv_pos.mpr hP),hDet]
  simp_rw [exp_neg,Finset.prod_inv_distrib,inv_inv]

private theorem map_ouScaleGrid_volume (τ : Fin k → ℝ≥0) :
    (volume : Measure (Fin n → Fin k → ℝ)).map (ouScaleGrid τ) =
      ENNReal.ofReal (∏ j, (exp (τ j:ℝ))^n) • volume := by
  let E := ouScaleRow τ
  let c := ENNReal.ofReal (∏ j,exp (τ j:ℝ))
  have hn : ∀ _ : Fin n, SigmaFinite ((volume : Measure (Fin k → ℝ)).map E) := fun _ ↦ E.sigmaFinite_map
  have hc : ∀ _ : Fin n, SigmaFinite (c • (volume : Measure (Fin k → ℝ))) := fun _ ↦
    (map_ouScaleRow_volume τ) ▸ E.sigmaFinite_map
  rw [volume_pi]
  change (Measure.pi fun _ : Fin n ↦ volume).map (fun z i ↦ E (z i)) = _
  rw [Measure.pi_map_pi (hμ := hn) (fun (_ : Fin n) ↦ E.measurable.aemeasurable)]
  simp_rw [show (volume : Measure (Fin k → ℝ)).map E = c • volume from map_ouScaleRow_volume τ]
  refine @Measure.pi_eq (Fin n) (fun _ ↦ Fin k → ℝ) _ _ (fun _ ↦ c • volume) hc _ ?_
  intro S mS
  rw [smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold c
  rw [← ENNReal.ofReal_pow (Finset.prod_nonneg fun _ _ ↦ (exp_pos _).le),Finset.prod_pow]

/-- Independent OU bridges that are strictly ordered throughout their time interval. -/
@[expose] def ouBridgeChamberSurvival (T : ℝ≥0) (x y : Fin n → ℝ) : Set (Fin n → C(ℝ≥0,ℝ)) :=
  {p | ∀ t ≤ T, StrictMono (fun i ↦ ornsteinUhlenbeckBridgePath T (x i) (y i) (p i) t)}

/-- The OU clock and common positive vertical scaling preserve strict chamber survival. -/
theorem ouBridgeChamberSurvival_eq_brownian (T : ℝ≥0) (x y : Fin n → ℝ) :
    ouBridgeChamberSurvival T x y = brownianBridgeChamberSurvival (ouBrownianClock T) x (fun i ↦ exp (T:ℝ)*y i) := by
  have hi : ouBrownianClock '' Icc 0 T = Icc 0 (ouBrownianClock T) := by
    simpa only [ouBrownianClock_zero] using continuous_ouBrownianClock.continuousOn.image_Icc_of_monotoneOn
      (a := (0:ℝ≥0)) (b := T) zero_le (ouBrownianClock_strictMono.monotone.monotoneOn _)
  ext p
  constructor
  · intro h u hu i j hij
    obtain ⟨t,ht,rfl⟩ := hi.symm ▸ (show u ∈ Icc 0 (ouBrownianClock T) from ⟨zero_le,hu⟩)
    exact lt_of_mul_lt_mul_left (h t ht.2 hij) (exp_pos _).le
  · intro h t ht i j hij
    exact mul_lt_mul_of_pos_left (h (ouBrownianClock t) (ouBrownianClock_strictMono.monotone ht) hij) (exp_pos _)

/-- OU transition chain across the strict chamber, with both window endpoints inserted. -/
@[expose] def ouBridgeChamberGridDensity (T : ℝ≥0) (τ : Fin k → ℝ≥0) (x y : Fin n → ℝ)
    (z : Fin n → Fin k → ℝ) : ℝ :=
  let t := augmentBridgeGrid 0 T τ
  let q (j : Fin (k+2)) (i : Fin n) := augmentBridgeGrid (x i) (y i) (z i) j
  (∏ j : Fin (k+1), ouOrderedTransitionDensity ((t j.succ:ℝ)-(t j.castSucc:ℝ)) (q j.castSucc) (q j.succ)) /
    ouOrderedTransitionDensity T x y


private theorem strictMono_ouAugmentTimes {T : ℝ≥0} (hT : 0 < T) (τ : Fin k → ℝ≥0)
    (hτ : StrictMono τ) (hBetween : ∀ i, τ i ∈ Ioo 0 T) : StrictMono (augmentBridgeGrid 0 T τ) := by
  rw [augmentBridgeGrid,Fin.strictMono_cons]
  constructor
  · intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa only [Fin.snoc_last] using hT
    · simpa only [Fin.snoc_castSucc] using (hBetween i).1
  · intro i j hij
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j hij
    · intro hi
      refine Fin.lastCases ?_ (fun i' _ ↦ ?_) i hi
      · exact fun hn ↦ (lt_irrefl _ hn).elim
      · simpa only [Fin.snoc_castSucc,Fin.snoc_last] using (hBetween i').2
    · intro hi
      refine Fin.lastCases ?_ (fun i' hi' ↦ ?_) i hi
      · exact fun hn ↦ (not_lt_of_ge (Fin.le_last _) hn).elim
      · simpa only [Fin.snoc_castSucc] using hτ ((Fin.castSucc_lt_castSucc_iff).mp hi')

private theorem measurableSet_orderedPinGrid (n k : ℕ) : MeasurableSet (orderedPinGrid n k) := by
  have hSet : orderedPinGrid n k = ⋂ j : Fin k, ⋂ a : {ij : Fin n × Fin n // ij.1 < ij.2},
      {z | z a.val.1 j < z a.val.2 j} := by
    ext z
    simp only [orderedPinGrid,mem_ofPred_eq,mem_iInter,Subtype.forall]
    exact forall_congr' fun j ↦ ⟨fun h a ha ↦ h ha,fun h i l hil ↦ h (i,l) hil⟩
  rw [hSet]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun a ↦ measurableSet_lt
    ((measurable_pi_apply j).comp (measurable_pi_apply a.val.1))
    ((measurable_pi_apply j).comp (measurable_pi_apply a.val.2))

set_option maxHeartbeats 1200000 in
/-- The normalized independent OU bridge family, conditioned to avoid
collisions, has the same finite ordered transitions as the OU h-transform bridge. -/
theorem map_ouBridgeFamily_interiorGrid_cond_survival_eq_ordered
    {T : ℝ≥0} (hT : 0 < T) (τ : Fin k → ℝ≥0) (hτ : StrictMono τ)
    (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin n ↦ brownianPathLaw)
      (ouBridgeChamberSurvival T x y)).map
      (fun p : Fin n → C(ℝ≥0,ℝ) ↦ fun i j ↦ ornsteinUhlenbeckBridgePath T (x i) (y i) (p i) (τ j)) =
      volume.withDensity ((orderedPinGrid n k).indicator
        (fun z ↦ ENNReal.ofReal (ouBridgeChamberGridDensity T τ x y z))) := by
  let U := ouBrownianClock T
  let v := ouBrownianClock ∘ τ
  let Y (i : Fin n) := exp (T:ℝ)*y i
  let E : (Fin n → Fin k → ℝ) ≃ᵐ (Fin n → Fin k → ℝ) := ouScaleGrid τ
  let B (p : Fin n → C(ℝ≥0,ℝ)) (i : Fin n) (j : Fin k) := brownianBridgePath U (x i) (Y i) (p i) (v j)
  let J := ∏ j : Fin k, exp (τ j:ℝ)^n
  let S := orderedPinGrid n k
  let D (z : Fin n → Fin k → ℝ) := ENNReal.ofReal
    (brownianBridgeDeterminantGridProduct U v x Y z/brownianDeterminantTransition U x Y)
  let O (z : Fin n → Fin k → ℝ) := ENNReal.ofReal (ouBridgeChamberGridDensity T τ x y z)
  have hU : 0 < U := by simpa only [ouBrownianClock_zero] using ouBrownianClock_strictMono hT
  have hv := ouBrownianClock_strictMono.comp hτ
  have hV (j : Fin k) : v j ∈ Ioo 0 U :=
    ⟨by simpa only [ouBrownianClock_zero,v,Function.comp_apply] using ouBrownianClock_strictMono (hBetween j).1,
      ouBrownianClock_strictMono (hBetween j).2⟩
  have hY : StrictMono Y := fun _ _ h ↦ mul_lt_mul_of_pos_left (hy h) (exp_pos _)
  have hJ : 0 < J := Finset.prod_pos fun _ _ ↦ by positivity
  have mB : Measurable B := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval _).comp ((measurable_brownianBridgePath _ _ _).comp (measurable_pi_apply _))
  have mD : Measurable D := by
    unfold D brownianBridgeDeterminantGridProduct brownianDeterminantTransition augmentBridgeGrid
    simp_rw [heatKernel_apply]
    fun_prop
  have hScale (z : Fin n → Fin k → ℝ) (i : Fin n) (j : Fin k) : E.symm z i j = exp (τ j:ℝ)*z i j := rfl
  have hGood (z : Fin n → Fin k → ℝ) : E.symm z ∈ S ↔ z ∈ S := by
    change (∀ j, StrictMono (fun i ↦ E.symm z i j)) ↔ ∀ j, StrictMono (fun i ↦ z i j)
    simp only [hScale,StrictMono,mul_lt_mul_iff_of_pos_left (exp_pos _)]
  have hD : S.indicator D ∘ E.symm = ENNReal.ofReal J⁻¹ • S.indicator O := by
    funext z
    by_cases hz : z ∈ S
    · let t := augmentBridgeGrid 0 T τ
      let q (j : Fin (k+2)) (i : Fin n) := augmentBridgeGrid (x i) (y i) (z i) j
      have ht : StrictMono t := strictMono_ouAugmentTimes hT τ hτ hBetween
      have hq (j : Fin (k+2)) : StrictMono (q j) := by
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · exact hx
        · refine Fin.lastCases ?_ (fun j ↦ ?_) j
          · simpa only [q,augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last] using hy
          · simpa only [q,augmentBridgeGrid,Fin.cons_succ,Fin.snoc_castSucc] using hz j
      have hClock (j : Fin (k+2)) : augmentBridgeGrid 0 U v j = ouBrownianClock (t j) := by
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · exact ouBrownianClock_zero.symm
        · refine Fin.lastCases ?_ (fun j ↦ ?_) j
          · simp [t,U,augmentBridgeGrid]
          · simp [t,v,augmentBridgeGrid]
      have hX (j : Fin (k+2)) (i : Fin n) : augmentBridgeGrid (x i) (Y i) (E.symm z i) j =
          exp (t j:ℝ)*q j i := by
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · simp [q,t,augmentBridgeGrid]
        · refine Fin.lastCases ?_ (fun j ↦ ?_) j
          · simp [q,t,Y,augmentBridgeGrid]
          · simp [q,t,hScale,augmentBridgeGrid]
      have hJac := brownianDeterminantBridgeGrid_ouClockJacobian t ht q (fun j ↦ (hq j).injective)
      have heJ (j : Fin k) : t j.succ.castSucc = τ j := by
        rw [Fin.castSucc_succ]
        simp [t,augmentBridgeGrid]
      have hB : (brownianBridgeDeterminantGridProduct U v x Y (E.symm z)/brownianDeterminantTransition U x Y)*J =
          ouBridgeChamberGridDensity T τ x y z := by
        unfold brownianBridgeDeterminantGridProduct ouBridgeChamberGridDensity
        simp only [hClock,hX]
        change ((∏ j : Fin (k+1), brownianDeterminantTransition
          (ouBrownianClock (t j.succ)-ouBrownianClock (t j.castSucc))
          (fun i ↦ exp (t j.castSucc:ℝ)*q j.castSucc i)
          (fun i ↦ exp (t j.succ:ℝ)*q j.succ i))/brownianDeterminantTransition U x Y)*J = _
        have hFirst : t 0 = 0 := rfl
        have hLast : t (Fin.last (k+1)) = T := by simp [t,augmentBridgeGrid,← Fin.succ_last]
        have h0 (i : Fin n) : q 0 i = x i := rfl
        have hL (i : Fin n) : q (Fin.last (k+1)) i = y i := by simp [q,augmentBridgeGrid,← Fin.succ_last]
        have hp₀ : q 0 = x := funext h0
        have hpL : q (Fin.last (k+1)) = y := funext hL
        simpa only [heJ,hFirst,hLast,h0,hL,hp₀,hpL,U,Y,ouBrownianClock_zero,tsub_zero,NNReal.coe_zero,sub_zero,
          exp_zero,one_mul,J] using hJac
      rw [Function.comp_apply,indicator_of_mem ((hGood z).mpr hz),Pi.smul_apply,indicator_of_mem hz,smul_eq_mul]
      unfold D O
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hJ.le)]
      apply congrArg ENNReal.ofReal
      rw [← hB]
      field_simp
    · rw [Function.comp_apply,indicator_of_notMem (fun h ↦ hz ((hGood z).mp h)),Pi.smul_apply,
        indicator_of_notMem hz,smul_zero]
  rw [ouBridgeChamberSurvival_eq_brownian]
  change (ProbabilityTheory.cond (Measure.pi fun _ : Fin n ↦ brownianPathLaw)
    (brownianBridgeChamberSurvival U x Y)).map (E ∘ B) = _
  rw [← Measure.map_map E.measurable mB,
    show (ProbabilityTheory.cond (Measure.pi fun _ : Fin n ↦ brownianPathLaw)
      (brownianBridgeChamberSurvival U x Y)).map B = volume.withDensity (S.indicator D) from
      map_brownianBridgeFamily_interiorGrid_cond_survival_eq_determinant hU v hv hV x Y hx hY
        (brownianBridgeChamberSurvivalProbability_pos hU x Y hx hY),
    map_withDensity_coordinateEquiv E volume (mD.indicator (measurableSet_orderedPinGrid n k)),
    show volume.map E = ENNReal.ofReal J • volume from map_ouScaleGrid_volume τ,hD,withDensity_smul_measure,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top,smul_smul,← ENNReal.ofReal_mul hJ.le,mul_inv_cancel₀ hJ.ne',
    ENNReal.ofReal_one,one_smul]

end HalfSpaceKPZ.Polymer
