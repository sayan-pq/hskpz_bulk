module

public import HalfSpaceKPZ.Polymer.HermiteEdgeAvoidingBridgeKernel
public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckPathClockEquiv
public import HalfSpaceKPZ.Probability.BrownianOneSidedBridgePositivity

/-! # Exact transport of finite OU bridge resampling to the Hermite edge -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

/-- A Hermite window of edge duration (T) in the unscaled OU time units. -/
@[expose] def hermiteEdgePhysicalDuration (n : ℕ) (T : ℝ≥0) : ℝ≥0 :=
  (hermiteSoftEdgeTimeMesh (n+1)*(T:ℝ)).toNNReal

theorem hermiteEdgePhysicalDuration_pos {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    0 < hermiteEdgePhysicalDuration n T := by
  have hb : 0 < hermiteSoftEdgeTimeMesh (n+1) := Real.rpow_pos_of_pos (by positivity) _
  exact Real.toNNReal_pos.mpr (mul_pos hb (NNReal.coe_pos.mpr hT))

theorem ouBrownianClock_hermiteEdgePhysicalDuration_pos {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    0 < ouBrownianClock (hermiteEdgePhysicalDuration n T) := by
  simpa only [ouBrownianClock_zero] using
    ouBrownianClock_strictMono (hermiteEdgePhysicalDuration_pos hT n)

/-- Express a physical OU value at relative edge time (t) in parabolic
Hermite coordinates. -/
@[expose] def hermiteEdgeParabolicValue (a : ℝ) (n : ℕ) (t v : ℝ) : ℝ :=
  (v-2*√(((n+1:ℕ):ℝ)))/hermiteSoftEdgeSpatialMesh (n+1)-(a+t)^2

theorem hermiteEdgeParabolicValue_lt_iff (a : ℝ) (n : ℕ) (t x y : ℝ) :
    hermiteEdgeParabolicValue a n t x < hermiteEdgeParabolicValue a n t y ↔ x < y := by
  have hc : 0 < hermiteSoftEdgeSpatialMesh (n+1) := Real.rpow_pos_of_pos (by positivity) _
  unfold hermiteEdgeParabolicValue
  exact (sub_lt_sub_iff_right _).trans ((div_lt_div_iff_of_pos_right hc).trans (sub_lt_sub_iff_right _))

/-- The physical OU path in relative edge time and parabolic coordinates. -/
@[expose] def hermiteEdgeParabolicPath (a : ℝ) (n : ℕ) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t ↦ hermiteEdgeParabolicValue a n t (p (hermiteEdgePhysicalDuration n t)), by
    have hC : Continuous (hermiteEdgePhysicalDuration n) :=
      continuous_real_toNNReal.comp (NNReal.continuous_coe.const_mul _)
    unfold hermiteEdgeParabolicValue
    exact (((p.continuous.comp hC).sub continuous_const).div_const _).sub
      ((continuous_const.add NNReal.continuous_coe).pow 2)⟩

theorem hermiteEdgeParabolicPath_apply (a : ℝ) (n : ℕ) (p : C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    hermiteEdgeParabolicPath a n p t =
      hermiteEdgeParabolicValue a n t (p (hermiteEdgePhysicalDuration n t)) := rfl

theorem measurable_hermiteEdgeParabolicPath (a : ℝ) (n : ℕ) :
    Measurable (hermiteEdgeParabolicPath a n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  simp only [hermiteEdgeParabolicPath_apply,hermiteEdgeParabolicValue]
  exact (((ContinuousMap.measurable_eval _).sub_const _).div_const _).sub_const _

private theorem hermiteEdgePhysicalDuration_le_iff (n : ℕ) (s t : ℝ≥0) :
    hermiteEdgePhysicalDuration n s ≤ hermiteEdgePhysicalDuration n t ↔ s ≤ t := by
  have hb : 0 < hermiteSoftEdgeTimeMesh (n+1) := Real.rpow_pos_of_pos (by positivity) _
  rw [← NNReal.coe_le_coe]
  unfold hermiteEdgePhysicalDuration
  rw [Real.coe_toNNReal _ (mul_nonneg hb.le s.coe_nonneg),
    Real.coe_toNNReal _ (mul_nonneg hb.le t.coe_nonneg),mul_le_mul_iff_right₀ hb,NNReal.coe_le_coe]

private theorem hermiteEdgePhysicalDuration_surjective (n : ℕ) :
    Function.Surjective (hermiteEdgePhysicalDuration n) := by
  intro s
  have hb : 0 < hermiteSoftEdgeTimeMesh (n+1) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨((s:ℝ)/hermiteSoftEdgeTimeMesh (n+1)).toNNReal,?_⟩
  unfold hermiteEdgePhysicalDuration
  rw [Real.coe_toNNReal _ (div_nonneg s.coe_nonneg hb.le),← mul_div_assoc,mul_div_cancel_left₀ _ hb.ne',
    Real.toNNReal_coe]

/-- Every strict band comparison is preserved and reflected on the scaled
window. -/
theorem hermiteEdgeParabolicPath_mem_band_iff {n k l u : ℕ} (a : ℝ) (T : ℝ≥0)
    (p : BrownianBridgeFamily k) (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) :
    (fun i ↦ hermiteEdgeParabolicPath a n (p i)) ∈ brownianBridgeBandEvent T
        (fun i ↦ hermiteEdgeParabolicPath a n (lower i)) (fun i ↦ hermiteEdgeParabolicPath a n (upper i)) ↔
      p ∈ brownianBridgeBandEvent (hermiteEdgePhysicalDuration n T) lower upper := by
  have h (f g : C(ℝ≥0,ℝ)) :
      (∀ t ≤ T, hermiteEdgeParabolicPath a n f t < hermiteEdgeParabolicPath a n g t) ↔
      ∀ t ≤ hermiteEdgePhysicalDuration n T, f t < g t := by
    simp only [hermiteEdgeParabolicPath_apply,hermiteEdgeParabolicValue_lt_iff]
    constructor
    · intro h t ht
      obtain ⟨s,rfl⟩ := hermiteEdgePhysicalDuration_surjective n t
      exact h s ((hermiteEdgePhysicalDuration_le_iff n s T).mp ht)
    · intro h t ht
      exact h _ ((hermiteEdgePhysicalDuration_le_iff n t T).mpr ht)
  simp only [brownianBridgeBandEvent,mem_ofPred_eq]
  exact and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦ h (p j) (p i))
    (and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ h (lower j) (p i))
      (forall_congr' fun i ↦ forall_congr' fun j ↦ h (p i) (upper j)))

/-- The pinned OU path is the exact bridge reference used for the edge law
after translating both endpoints into its edge coordinates. -/
theorem restrict_hermiteEdgeParabolicPath_ou_bridge (a : ℝ) (T : ℝ≥0) (n : ℕ)
    {k : ℕ} (x y : Fin k → ℝ) (p : BrownianBridgeFamily k) (i : Fin k) :
    restrictBridgeFamily T (fun j ↦ hermiteEdgeParabolicPath a n
      (ornsteinUhlenbeckBridgePath (hermiteEdgePhysicalDuration n T) (x j) (y j) (p j))) i =
    hermiteEdgeFreeParabolicBridgePath a T n (hermiteEdgeParabolicValue a n 0 (x i))
      (hermiteEdgeParabolicValue a n T (y i)) (p i) := by
  ext t
  have hc : hermiteSoftEdgeSpatialMesh (n+1) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity : 0 < (((n+1:ℕ):ℝ))) _).ne'
  have hEnd (z : ℝ) : 2*√(((n+1:ℕ):ℝ))+hermiteSoftEdgeSpatialMesh (n+1)*
      ((z-2*√(((n+1:ℕ):ℝ)))/hermiteSoftEdgeSpatialMesh (n+1)) = z := by
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hc]
    ring
  simp only [restrictBridgeFamily_apply,hermiteEdgeParabolicPath_apply,hermiteEdgeParabolicValue,
    hermiteEdgeFreeParabolicBridgePath,ouEdgePhysicalParabolicBridgePath,ContinuousMap.coe_mk,
    Real.coe_toNNReal _ t.property.1,hermiteSoftEdgeCenter_eq_shortOU,add_zero,sub_add_cancel,hEnd,
    hermiteEdgePhysicalDuration]

/-- The final path readout on the closed edge window. -/
@[expose] def hermiteEdgeParabolicWindow {k : ℕ} (a : ℝ) (T : ℝ≥0) (n : ℕ) (f : BrownianBridgeFamily k) :
    Fin k → C(Iic T,ℝ) := fun i ↦ (hermiteEdgeParabolicPath a n (f i)).restrict (Iic T)

theorem measurable_hermiteEdgeParabolicWindow {k : ℕ} (a : ℝ) (T : ℝ≥0) (n : ℕ)
    [LocallyCompactSpace (Iic T : Set ℝ≥0)] :
    Measurable (hermiteEdgeParabolicWindow (k := k) a T n) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval t.val).comp
    ((measurable_hermiteEdgeParabolicPath a n).comp (measurable_pi_apply i))

/-- Parameter transport for a block with its physical OU endpoint vectors
and exterior barriers. -/
@[expose] def hermiteEdgeParabolicBandParameters {k l u : ℕ} (a : ℝ) (T : ℝ≥0) (n : ℕ)
    (x y : Fin k → ℝ) (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) :
    BrownianBridgeBandParameters k l u :=
  (hermiteEdgeParabolicValue a n 0 ∘ x,hermiteEdgeParabolicValue a n T ∘ y,
    hermiteEdgeParabolicPath a n ∘ lower,hermiteEdgeParabolicPath a n ∘ upper)

theorem brownianToOUPathEquiv_mem_band_iff {k l u : ℕ} (S : ℝ≥0)
    (p : BrownianBridgeFamily k) (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) :
    (fun i ↦ brownianToOUPathEquiv (p i)) ∈ brownianBridgeBandEvent S
      (fun i ↦ brownianToOUPathEquiv (lower i)) (fun i ↦ brownianToOUPathEquiv (upper i)) ↔
      p ∈ brownianBridgeBandEvent (ouBrownianClock S) lower upper := by
  have h (f g : C(ℝ≥0,ℝ)) :
      (∀ t ≤ S, brownianToOUPathEquiv f t < brownianToOUPathEquiv g t) ↔
        ∀ t ≤ ouBrownianClock S, f t < g t := by
    constructor
    · intro h t ht
      let s := ouBrownianClockInverse t
      have hs : s ≤ S := ouBrownianClock_strictMono.le_iff_le.mp (by
        rw [show ouBrownianClock s = t from ouBrownianClock_apply_inverse t]
        exact ht)
      have h' := h s hs
      change exp (-(s:ℝ))*f (ouBrownianClock s) < exp (-(s:ℝ))*g (ouBrownianClock s) at h'
      rw [show ouBrownianClock s = t from ouBrownianClock_apply_inverse t] at h'
      exact lt_of_mul_lt_mul_left h' (exp_nonneg _)
    · intro h t ht
      change exp (-(t:ℝ))*f (ouBrownianClock t) < exp (-(t:ℝ))*g (ouBrownianClock t)
      exact mul_lt_mul_of_pos_left (h _ (ouBrownianClock_strictMono.monotone ht)) (exp_pos _)
  simp only [brownianBridgeBandEvent,mem_ofPred_eq]
  exact and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦ h (p j) (p i))
    (and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ h (lower j) (p i))
      (forall_congr' fun i ↦ forall_congr' fun j ↦ h (p i) (upper j)))

/-- Transport the exact Brownian-clock hard bridge reference to the
parabolic Hermite kernel, preserving the normalizing band probability. -/
theorem map_brownianAvoidingBridgeFamilyKernel_eq_hermiteEdgeAvoidingBridgeIicKernel
    {k l u : ℕ} (a : ℝ) {T : ℝ≥0} (hT : 0 < T) [LocallyCompactSpace (Iic T : Set ℝ≥0)]
    (n : ℕ) (x y : Fin k → ℝ) (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u)
    (hAccept : let S := hermiteEdgePhysicalDuration n T
      let p : BrownianBridgeBandParameters k l u :=
        (x,fun i ↦ exp (S:ℝ)*y i,fun i ↦ brownianToOUPathEquiv.symm (lower i),
          fun i ↦ brownianToOUPathEquiv.symm (upper i))
      0 < brownianBridgeFamilyReferenceKernel 1 (ouBrownianClock_hermiteEdgePhysicalDuration_pos hT n) p
        (brownianBridgeBandEvent (ouBrownianClock S) p.2.2.1 p.2.2.2)) :
    let S := hermiteEdgePhysicalDuration n T
    let hClock := ouBrownianClock_hermiteEdgePhysicalDuration_pos hT n
    let p : BrownianBridgeBandParameters k l u :=
      (x,fun i ↦ exp (S:ℝ)*y i,fun i ↦ brownianToOUPathEquiv.symm (lower i),
        fun i ↦ brownianToOUPathEquiv.symm (upper i))
    (brownianAvoidingBridgeFamilyKernel 1 hClock p).map
      (fun f ↦ hermiteEdgeParabolicWindow a T n (fun i ↦ brownianToOUPathEquiv (f i))) =
      hermiteEdgeAvoidingBridgeIicKernel a hT n (hermiteEdgeParabolicBandParameters a T n x y lower upper) := by
  intro S hClock p
  let q := hermiteEdgeParabolicBandParameters a T n x y lower upper
  let K := brownianBridgeFamilyReferenceKernel 1 hClock p
  let A : Set (BrownianBridgeFamily k) := brownianBridgeBandEvent (ouBrownianClock S) p.2.2.1 p.2.2.2
  let B : Set (CompactBridgeFamily k T) := compactBridgeBandEvent T q.2.2.1 q.2.2.2
  let W (f : BrownianBridgeFamily k) (i : Fin k) := hermiteEdgeParabolicPath a n (brownianToOUPathEquiv (f i))
  let F (f : BrownianBridgeFamily k) := restrictBridgeFamily T (W f)
  let H := compactBridgeFamilyToIic (k := k) T
  let Q := (hermiteEdgeFreeParabolicBridgeBundleLaw a T n q.1 q.2.1).toFiniteMeasure.restrict B
  have mW : Measurable W := Measurable.of_eval fun i ↦ (measurable_hermiteEdgeParabolicPath a n).comp
    (brownianToOUPathEquiv.measurable.comp (measurable_pi_apply i))
  have mF : Measurable F := (continuous_restrictBridgeFamily T).measurable.comp mW
  have mH : Measurable H := (continuous_compactBridgeFamilyToIic T).measurable
  have mB : MeasurableSet B := (isOpen_jointCompactBridgeBand (k := k) (l := l) (u := u) T).measurableSet.preimage
    (measurable_prodMk_left (x := q))
  have hPre : F ⁻¹' B = A := by
    ext f
    change F f ∈ B ↔ f ∈ A
    unfold F B A W
    rw [restrictBridgeFamily_mem_compactBand_iff]
    change (fun i ↦ hermiteEdgeParabolicPath a n (brownianToOUPathEquiv (f i))) ∈
      brownianBridgeBandEvent T (fun i ↦ hermiteEdgeParabolicPath a n (lower i))
        (fun i ↦ hermiteEdgeParabolicPath a n (upper i)) ↔ _
    rw [hermiteEdgeParabolicPath_mem_band_iff]
    have hh := brownianToOUPathEquiv_mem_band_iff S f p.2.2.1 p.2.2.2
    simpa only [p,MeasurableEquiv.apply_symm_apply] using hh
  have hRef : K.map F = (hermiteEdgeFreeParabolicBridgeBundleLaw a T n q.1 q.2.1 : Measure _) := by
    let f (w : BrownianBridgeFamily k) (i : Fin k) :=
      (1:ℝ) • brownianBridgePath (ouBrownianClock S) (p.1 i/1) (p.2.1 i/1) (w i)
    have mf : Measurable f := Measurable.of_eval fun i ↦
      ((measurable_brownianBridgePath _ _ _).const_smul (1:ℝ)).comp (measurable_pi_apply i)
    change (brownianBridgeFamilyReferenceKernel 1 hClock p).map F = _
    rw [brownianBridgeFamilyReferenceKernel_apply,Measure.map_map mF mf]
    let R (i : Fin k) := hermiteEdgeFreeParabolicBridgePath a T n (q.1 i) (q.2.1 i)
    have mR (i : Fin k) : Measurable (R i) := measurable_ouEdgePhysicalParabolicBridgePath _ _ _ _ _ _
    let (i : Fin k) : IsProbabilityMeasure (brownianPathLaw.map (R i)) :=
      (Measure.isProbabilityMeasure_map_iff (mR i).aemeasurable).mpr inferInstance
    rw [hermiteEdgeFreeParabolicBridgeBundleLaw_eq_map_common a hT,
      map_ouEdgeParabolicBridgeBundle_hermite a hT]
    change _ = Measure.pi (fun i ↦ brownianPathLaw.map (R i))
    rw [← Measure.pi_map_pi (fun i ↦ (mR i).aemeasurable)]
    congr 1
    funext z i
    change restrictBridgeFamily T (W (f z)) i = _
    have hW : W (f z) = (fun j ↦ hermiteEdgeParabolicPath a n
        (ornsteinUhlenbeckBridgePath S (x j) (y j) (z j))) := by
      funext j
      simp only [W,f,p,div_one,one_smul,brownianToOUPathEquiv_apply_bridge]
    rw [hW]
    exact restrict_hermiteEdgeParabolicPath_ou_bridge a T n x y z i
  have hMass : (Q.mass : ℝ≥0∞) = K A := by
    rw [FiniteMeasure.ennreal_mass]
    change (hermiteEdgeFreeParabolicBridgeBundleLaw a T n q.1 q.2.1 : Measure _).restrict B univ = K A
    rw [← hRef,Measure.restrict_apply_univ,Measure.map_apply mF mB,hPre]
  have hNZ : Q.mass ≠ 0 := by
    intro h
    have hA : 0 < K A := hAccept
    rw [← hMass,h,ENNReal.coe_zero] at hA
    exact (lt_irrefl _ hA)
  have hMap : H ∘ F = (fun f ↦ hermiteEdgeParabolicWindow a T n (fun i ↦ brownianToOUPathEquiv (f i))) := by
    funext r
    exact compactBridgeFamilyToIic_restrictBridgeFamily T (W r)
  rw [hermiteEdgeAvoidingBridgeIicKernel_apply,← hMap]
  change (brownianAvoidingBridgeFamilyLaw 1 hClock p).map (H ∘ F) = (Q.normalize.map H : Measure _)
  rw [← Measure.map_map mH mF,ProbabilityMeasure.toMeasure_map,FiniteMeasure.toMeasure_normalize_eq_of_ne_zero Q
    (fun h ↦ hNZ (by simp [h]))]
  congr 1
  have hAccept' : K A ≠ 0 := ne_of_gt hAccept
  change (if K A = 0 then K else (K A)⁻¹ • K.restrict A).map F = _
  rw [ite_eq_right hAccept',Measure.map_smul _ mF.aemeasurable,← hPre,← Measure.restrict_map mF mB]
  change (K (F ⁻¹' B))⁻¹ • (K.map F).restrict B = ((Q.mass⁻¹ : ℝ≥0) : ℝ≥0∞) • (Q : Measure _)
  rw [ENNReal.coe_inv hNZ,hMass,hPre,hRef]
  rfl

end HalfSpaceKPZ.Polymer
