module

public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckBridge
public import HalfSpaceKPZ.Probability.BrownianBridgeBlockResampling

/-! # Transporting ordered bridge resampling through the OU clock -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The inverse Brownian time as a function of the OU bridge clock. -/
@[expose] def ouBrownianClockInverse (s : ℝ≥0) : ℝ≥0 := (log (1+(s:ℝ))/2).toNNReal

private theorem coe_ouBrownianClockInverse (s : ℝ≥0) :
    (ouBrownianClockInverse s : ℝ) = log (1+(s:ℝ))/2 :=
  Real.coe_toNNReal _ (div_nonneg (Real.log_nonneg (by linarith [NNReal.coe_nonneg s])) (by norm_num))

theorem continuous_ouBrownianClockInverse : Continuous ouBrownianClockInverse := by
  unfold ouBrownianClockInverse
  have hArg : Continuous (fun s : ℝ≥0 ↦ 1+(s:ℝ)) := continuous_const.add NNReal.continuous_coe
  exact continuous_real_toNNReal.comp ((hArg.log (fun x ↦ by positivity)).div_const _)

theorem ouBrownianClockInverse_apply_clock (t : ℝ≥0) : ouBrownianClockInverse (ouBrownianClock t) = t := by
  apply NNReal.eq
  rw [coe_ouBrownianClockInverse,coe_ouBrownianClock,ouBrownianClockReal]
  rw [show 1+(exp (2*(t:ℝ))-1) = exp (2*(t:ℝ)) by ring,Real.log_exp]
  ring

theorem ouBrownianClock_apply_inverse (s : ℝ≥0) : ouBrownianClock (ouBrownianClockInverse s) = s := by
  apply NNReal.eq
  rw [coe_ouBrownianClock,ouBrownianClockReal,coe_ouBrownianClockInverse]
  rw [show 2*(log (1+(s:ℝ))/2) = log (1+(s:ℝ)) by ring,Real.exp_log (by positivity)]
  ring

/-- A pathwise measurable isomorphism implementing the common OU clock
and positive spatial multiplier on entire continuous paths. -/
@[expose] def brownianToOUPathEquiv : C(ℝ≥0,ℝ) ≃ᵐ C(ℝ≥0,ℝ) where
  toFun p := ⟨fun t ↦ exp (-(t:ℝ))*p (ouBrownianClock t),
    (continuous_exp.comp NNReal.continuous_coe.neg).mul (p.continuous.comp continuous_ouBrownianClock)⟩
  invFun p := ⟨fun s ↦ exp (ouBrownianClockInverse s:ℝ)*p (ouBrownianClockInverse s),
    (continuous_exp.comp (NNReal.continuous_coe.comp continuous_ouBrownianClockInverse)).mul
      (p.continuous.comp continuous_ouBrownianClockInverse)⟩
  left_inv p := by
    ext s
    change exp (ouBrownianClockInverse s:ℝ)*
      (exp (-(ouBrownianClockInverse s:ℝ))*p (ouBrownianClock (ouBrownianClockInverse s))) = p s
    rw [ouBrownianClock_apply_inverse,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  right_inv p := by
    ext t
    change exp (-(t:ℝ))*
      (exp (ouBrownianClockInverse (ouBrownianClock t):ℝ)*p (ouBrownianClockInverse (ouBrownianClock t))) = p t
    rw [ouBrownianClockInverse_apply_clock,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  measurable_toFun := ContinuousMap.measurable_iff_eval.mpr (fun t ↦
    (ContinuousMap.measurable_eval _).const_mul _)
  measurable_invFun := ContinuousMap.measurable_iff_eval.mpr (fun t ↦
    (ContinuousMap.measurable_eval _).const_mul _)

/-- At each fixed endpoint pair, OU pinning is exactly Brownian pinning
at the clock duration followed by the common path isomorphism. -/
theorem brownianToOUPathEquiv_apply_bridge (T : ℝ≥0) (x y : ℝ) (p : C(ℝ≥0,ℝ)) :
    brownianToOUPathEquiv (brownianBridgePath (ouBrownianClock T) x (exp (T:ℝ)*y) p) =
      ornsteinUhlenbeckBridgePath T x y p := rfl

/-- The resampling conditional law transports from Brownian clock to
physical OU time by applying the same path map to both families. -/
theorem ou_clock_transport_block_disintegration {u l m : ℕ}
    (ρ : Measure (((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) × BrownianBridgeFamily m)) [SFinite ρ]
    (K : Kernel ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) (BrownianBridgeFamily m)) [IsMarkovKernel K]
    (hρ : ρ = ρ.fst ⊗ₘ K) :
    let e := MeasurableEquiv.piCongrRight (fun _ : Fin u ⊕ Fin l ↦ brownianToOUPathEquiv)
    let g := MeasurableEquiv.piCongrRight (fun _ : Fin m ↦ brownianToOUPathEquiv)
    let ρ' := ρ.map (Prod.map e g)
    ρ' = ρ'.fst ⊗ₘ ((K.map g).comap e.symm e.symm.measurable) :=
  map_prodMap_eq_fst_compProd_of_transport ρ K hρ _ _ (MeasurableEquiv.measurable _)

/-- Nonintersection through physical OU time is exactly nonintersection
through the corresponding Brownian clock interval. -/
theorem brownianToOUPathEquiv_order_iff {n : ℕ} (T : ℝ≥0) (p : BrownianBridgeFamily n) :
    (∀ t ≤ T, StrictAnti (fun i ↦ brownianToOUPathEquiv (p i) t)) ↔
      ∀ s ≤ ouBrownianClock T, StrictAnti (fun i ↦ p i s) := by
  constructor
  · intro h s hs i j hij
    let t := ouBrownianClockInverse s
    have ht : t ≤ T := ouBrownianClock_strictMono.le_iff_le.mp (by
      rw [show ouBrownianClock t = s from ouBrownianClock_apply_inverse s]
      exact hs)
    have h' := h t ht hij
    change exp (-(t:ℝ))*p j (ouBrownianClock t) < exp (-(t:ℝ))*p i (ouBrownianClock t) at h'
    rw [show ouBrownianClock t = s from ouBrownianClock_apply_inverse s] at h'
    exact lt_of_mul_lt_mul_left h' (exp_nonneg _)
  · intro h t ht i j hij
    change exp (-(t:ℝ))*p j (ouBrownianClock t) < exp (-(t:ℝ))*p i (ouBrownianClock t)
    exact mul_lt_mul_of_pos_left (h _ (ouBrownianClock_strictMono.monotone ht) hij) (exp_pos _)

/-- The independent pinned OU bridge reference on an entire window. -/
@[expose] def ouOrderedBridgeReference {n : ℕ} (T : ℝ≥0) (a b : Fin n → ℝ) : Measure (BrownianBridgeFamily n) :=
  Measure.pi (fun i ↦ brownianPathLaw.map (ornsteinUhlenbeckBridgePath T (a i) (b i)))

/-- The ordered OU bridge window measure has the same exact acceptance
normalization as the clock-transformed ordered Brownian bridge window. -/
theorem ouOrderedBridgeWindow_eq_brownian_clock_map {n : ℕ} (T : ℝ≥0) (a b : Fin n → ℝ) :
    let μ := Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure 1 (ouBrownianClock T) (a i)
      (exp (T:ℝ)*b i))
    let ν := ouOrderedBridgeReference T a b
    let A : Set (BrownianBridgeFamily n) := {p | ∀ s ≤ ouBrownianClock T, StrictAnti (fun i ↦ p i s)}
    let S : Set (BrownianBridgeFamily n) := {p | ∀ t ≤ T, StrictAnti (fun i ↦ p i t)}
    ((μ A)⁻¹ • μ.restrict A).map
        (MeasurableEquiv.piCongrRight (fun _ : Fin n ↦ brownianToOUPathEquiv)) =
      (ν S)⁻¹ • ν.restrict S := by
  intro μ ν A S
  let e := MeasurableEquiv.piCongrRight (fun _ : Fin n ↦ brownianToOUPathEquiv)
  have hS : MeasurableSet S := by
    have hEq : S = brownianBridgeBandEvent T (Fin.elim0 : BrownianBridgeFamily 0) (Fin.elim0 : BrownianBridgeFamily 0) := by
      ext p
      refine ⟨fun h ↦ ⟨fun i j hij t ht ↦ h t ht hij,fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩,
        fun h t ht i j hij ↦ h.1 i j hij t ht⟩
    rw [hEq]
    exact measurableSet_brownianBridgeBandEvent T _ _
  have hA : e ⁻¹' S = A := by
    ext p
    exact brownianToOUPathEquiv_order_iff T p
  have hRef : μ.map e = ν := by
    have hM (i : Fin n) : (scaledBrownianBridgeReferenceMeasure 1 (ouBrownianClock T) (a i)
        (exp (T:ℝ)*b i)).map brownianToOUPathEquiv =
      brownianPathLaw.map (ornsteinUhlenbeckBridgePath T (a i) (b i)) := by
      unfold scaledBrownianBridgeReferenceMeasure
      have mf : Measurable (scaledBrownianBridgePath 1 (ouBrownianClock T) (a i) (exp (T:ℝ)*b i)) :=
        (measurable_brownianBridgePath _ _ _).const_smul (1:ℝ)
      rw [Measure.map_map brownianToOUPathEquiv.measurable mf]
      congr 1
      funext p
      simpa only [scaledBrownianBridgePath,div_one,one_smul,Function.comp_apply] using
        brownianToOUPathEquiv_apply_bridge T (a i) (b i) p
    change (Measure.pi fun i ↦ scaledBrownianBridgeReferenceMeasure 1 (ouBrownianClock T) (a i)
      (exp (T:ℝ)*b i)).map (fun p i ↦ brownianToOUPathEquiv (p i)) = _
    rw [Measure.pi_map_pi (fun _ ↦ brownianToOUPathEquiv.measurable.aemeasurable)]
    simp only [hM,ν,ouOrderedBridgeReference]
  have hMass : ν S = μ A := by rw [← hRef,Measure.map_apply e.measurable hS,hA]
  change (((μ A)⁻¹ • μ.restrict A).map e) = _
  rw [Measure.map_smul _ e.measurable.aemeasurable,← hA,← Measure.restrict_map e.measurable hS,hRef,hA,hMass]

/-- The ordered full-window OU bridge measure has an exact conditional
block resampling law in physical OU time. Its kernel decodes the exterior
walls into Brownian clock time, samples the ordered Brownian bridge block,
and maps the resampled block back to physical time. -/
theorem ouOrderedBridgeWindow_block_resampling {n u l m : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n)
    (he : StrictMono (fun i : Fin m ↦ e (.inr i)))
    (hu : ∀ (i : Fin u) (j : Fin m), e (.inl (.inl i)) < e (.inr j))
    (hl : ∀ (i : Fin l) (j : Fin m), e (.inr j) < e (.inl (.inr i)))
    (a b : Fin n → ℝ) {T : ℝ≥0} (hClock : 0 < ouBrownianClock T) :
    let ν := ouOrderedBridgeReference T a b
    let S : Set (BrownianBridgeFamily n) := {p | ∀ t ≤ T, StrictAnti (fun i ↦ p i t)}
    let ρ := ((ν S)⁻¹ • ν.restrict S).map (brownianBridgeBlockCoordinates e)
    let K := brownianBridgeBlockKernel e a (fun i ↦ exp (T:ℝ)*b i) 1 hClock
    let f := MeasurableEquiv.piCongrRight (fun _ : Fin u ⊕ Fin l ↦ brownianToOUPathEquiv)
    let g := MeasurableEquiv.piCongrRight (fun _ : Fin m ↦ brownianToOUPathEquiv)
    ρ = ρ.fst ⊗ₘ ((K.map g).comap f.symm f.symm.measurable) := by
  intro ν S ρ K f g
  let F := MeasurableEquiv.piCongrRight (fun _ : Fin n ↦ brownianToOUPathEquiv)
  let μ := Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure 1 (ouBrownianClock T) (a i)
    (exp (T:ℝ)*b i))
  let A : Set (BrownianBridgeFamily n) := {p | ∀ s ≤ ouBrownianClock T, StrictAnti (fun i ↦ p i s)}
  let ρ₀ := ((μ A)⁻¹ • μ.restrict A).map (brownianBridgeBlockCoordinates e)
  have h₀ : ρ₀ = ρ₀.fst ⊗ₘ K := orderedBrownianBridgeWindow_block_resampling e he hu hl a
    (fun i ↦ exp (T:ℝ)*b i) 1 hClock
  have hM : ρ = ρ₀.map (Prod.map f g) := by
    have hν : ((ν S)⁻¹ • ν.restrict S) = ((μ A)⁻¹ • μ.restrict A).map F :=
      (ouOrderedBridgeWindow_eq_brownian_clock_map T a b).symm
    unfold ρ ρ₀
    rw [hν,Measure.map_map (brownianBridgeBlockCoordinates e).measurable F.measurable,
      Measure.map_map (f.measurable.prodMap g.measurable) (brownianBridgeBlockCoordinates e).measurable]
    congr 1
  rw [hM]
  exact ou_clock_transport_block_disintegration ρ₀ K h₀

end HalfSpaceKPZ.Polymer
