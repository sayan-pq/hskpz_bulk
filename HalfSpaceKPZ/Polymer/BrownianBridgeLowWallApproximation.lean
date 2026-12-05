module

public import HalfSpaceKPZ.Polymer.BrownianOrderOnlyMidpointScaling
public import HalfSpaceKPZ.Probability.BrownianHardLowerWallMonotonicity

/-! # Approximating the wall-free law from constant lower walls -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem bandEvent_const_wall_subset {m : ℕ} (T : ℝ≥0) {a b : ℝ} (hab : a ≤ b) :
    brownianBridgeBandEvent (n := m+1) T (fun _ : Fin 1 ↦ ContinuousMap.const _ b)
      (Fin.elim0 : BrownianBridgeFamily 0) ⊆
    brownianBridgeBandEvent T (fun _ : Fin 1 ↦ ContinuousMap.const _ a)
      (Fin.elim0 : BrownianBridgeFamily 0) := by
  intro f hf
  exact ⟨hf.1,fun i j u hu ↦ hab.trans_lt (hf.2.1 i j u hu),hf.2.2⟩

private theorem orderOnly_bandEvent_eq_iUnion_floor {m : ℕ} (T : ℝ≥0) (C : ℝ) :
    brownianBridgeBandEvent (n := m+1) T (Fin.elim0 : BrownianBridgeFamily 0)
      (Fin.elim0 : BrownianBridgeFamily 0) =
    ⋃ j : ℕ, brownianBridgeBandEvent T (fun _ : Fin 1 ↦ ContinuousMap.const _ (C-j))
      (Fin.elim0 : BrownianBridgeFamily 0) := by
  ext f
  rw [mem_iUnion]
  constructor
  · intro hf
    have hK : IsCompact (Iic T : Set ℝ≥0) := by
      simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T))
    have hBound (i : Fin (m+1)) : BddBelow (f i '' Iic T) :=
      (hK.image (f i).continuous).bddBelow
    choose b hb using hBound
    obtain ⟨j,hj⟩ := exists_nat_gt (∑ i : Fin (m+1), |C-b i|)
    refine ⟨j,hf.1,?_ ,fun _ i ↦ i.elim0⟩
    intro i _ u hu
    have hSum : |C-b i| ≤ ∑ l : Fin (m+1), |C-b l| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (C-b j)) (Finset.mem_univ i)
    exact (show C-(j:ℝ) < b i by linarith [le_abs_self (C-b i),hSum]).trans_le
      (hb i ⟨u,hu,rfl⟩)
  · rintro ⟨j,hj⟩
    exact ⟨hj.1,fun _ i ↦ i.elim0,fun _ i ↦ i.elim0⟩

/-- Moving a constant wall to minus infinity gives the wall-free law
on every measurable event of the compact bridge paths. -/
theorem tendsto_brownianHardNearestLowerCompactKernel_const_floor_apply (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeEndpointPair (m+1)) (hx : StrictAnti p.1) (hy : StrictAnti p.2)
    (C : ℝ) {S : Set (Fin (m+1) → C(Iic T,ℝ))} (mS : MeasurableSet S) :
    Tendsto (fun j : ℕ ↦ brownianHardNearestLowerCompactKernel m σ hT
      (p,ContinuousMap.const _ (C-(j:ℝ))) S) atTop
      (𝓝 (brownianMutualOrderCompactKernel m σ hT p S)) := by
  let Ω := BrownianBridgeFamily (m+1)
  let a : BrownianBridgeBandParameters (m+1) 0 0 := (p.1,p.2,Fin.elim0,Fin.elim0)
  let μ := brownianBridgeFamilyReferenceKernel σ hT a
  let A : Set Ω := brownianBridgeBandEvent T a.2.2.1 a.2.2.2
  let B (j : ℕ) : Set Ω := brownianBridgeBandEvent T (fun _ : Fin 1 ↦ ContinuousMap.const _ (C-(j:ℝ)))
    (Fin.elim0 : BrownianBridgeFamily 0)
  let R : Ω → Fin (m+1) → C(Iic T,ℝ) := brownianBridgeWindowRestrict T
  let V := R ⁻¹' S
  have mR : Measurable R := measurable_brownianBridgeWindowRestrict T
  have hPos : 0 < μ A := brownianReferenceKernel_mutualOrder_pos m hσ hT p hx hy
  have hA : A = ⋃ j, B j := orderOnly_bandEvent_eq_iUnion_floor T C
  have hMono : Monotone B := by
    intro i j hij
    exact bandEvent_const_wall_subset T (sub_le_sub_left (by exact_mod_cast hij) C)
  have hMass : Tendsto (fun j ↦ μ (B j)) atTop (𝓝 (μ A)) := by
    rw [hA]
    exact tendsto_measure_iUnion_atTop hMono
  have hNum : Tendsto (fun j ↦ μ (V ∩ B j)) atTop (𝓝 (μ (V ∩ A))) := by
    rw [hA,inter_iUnion]
    exact tendsto_measure_iUnion_atTop fun _ _ hij ↦ inter_subset_inter_right _ (hMono hij)
  have he :
      brownianMutualOrderCompactKernel m σ hT p S = (μ A)⁻¹*μ (V ∩ A) := by
    rw [brownianMutualOrderCompactKernel_apply,
      brownianAvoidingBridgeFamilyKernel_eq_cond_reference σ hT a hPos,Measure.map_apply mR mS,
      cond_apply (measurableSet_brownianBridgeBandEvent T _ _),inter_comm]
  rw [he]
  refine (ENNReal.Tendsto.mul (tendsto_inv_iff.2 hMass)
    (Or.inr (measure_ne_top μ _)) hNum (Or.inr (ENNReal.inv_ne_top.mpr hPos.ne'))).congr' ?_
  filter_upwards [hMass.eventually_const_lt hPos] with j hj
  let Q : BrownianBridgeBandParameters (m+1) 1 0 :=
    (p.1,p.2,fun _ ↦ ContinuousMap.const _ (C-(j:ℝ)),Fin.elim0)
  let P : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ) :=
    (p,ContinuousMap.const _ (C-(j:ℝ)))
  have hQ : brownianCompactOneLowerBandParameters m T P = Q := by
    unfold P Q brownianCompactOneLowerBandParameters brownianBridgeWindowExtend
    rfl
  have hRef : brownianBridgeFamilyReferenceKernel σ hT Q = μ := by
    unfold μ
    rw [brownianBridgeFamilyReferenceKernel_apply_pi,brownianBridgeFamilyReferenceKernel_apply_pi]
  have hK : brownianHardNearestLowerCompactKernel m σ hT P =
      (brownianAvoidingBridgeFamilyKernel σ hT Q).map R := by
    have h := congrArg ProbabilityMeasure.toMeasure
      (brownianHardNearestLowerCompactProbability_eq_map m σ hT P)
    rw [hQ] at h
    exact h
  change (μ (B j))⁻¹*μ (V ∩ B j) = brownianHardNearestLowerCompactKernel m σ hT P S
  rw [hK,brownianAvoidingBridgeFamilyKernel_eq_cond_reference σ hT Q (hRef.symm ▸ hj),
    hRef,Measure.map_apply mR mS,cond_apply (measurableSet_brownianBridgeBandEvent T _ _),inter_comm]

/-- A strict lower bound on a wall-free midpoint event is attained by a
compatible sufficiently low constant-wall compact kernel. -/
theorem exists_brownianHardNearestLowerCompactKernel_const_floor_midpoint_gt {m : ℕ} {σ : ℝ}
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1))
    (s : Iic T) (H C : ℝ) (q : ℝ≥0∞)
    (h : q < brownianOrderOnlyBridgeFamilyLaw σ hT p {f | H ≤ f 0 s.val})
    (hPos : 0 < brownianBridgeFamilyReferenceKernel σ hT
      (p.1,p.2,(Fin.elim0 : BrownianBridgeFamily 0),(Fin.elim0 : BrownianBridgeFamily 0))
        (brownianBridgeBandEvent T (Fin.elim0 : BrownianBridgeFamily 0) (Fin.elim0 : BrownianBridgeFamily 0))) :
    ∃ D : ℝ, D ≤ C ∧ q < brownianHardNearestLowerCompactKernel m σ hT
      (p,ContinuousMap.const _ D) {f | H ≤ f 0 s} := by
  let Ω := BrownianBridgeFamily (m+1)
  let μ : Measure Ω := brownianBridgeFamilyReferenceKernel σ hT
    (p.1,p.2,(Fin.elim0 : BrownianBridgeFamily 0),(Fin.elim0 : BrownianBridgeFamily 0))
  let A : Set Ω := brownianBridgeBandEvent T (Fin.elim0 : BrownianBridgeFamily 0) (Fin.elim0 : BrownianBridgeFamily 0)
  let B (j : ℕ) : Set Ω := brownianBridgeBandEvent T (fun _ : Fin 1 ↦ ContinuousMap.const _ (C-j))
    (Fin.elim0 : BrownianBridgeFamily 0)
  let V : Set Ω := {f | H ≤ f 0 s.val}
  have mV : MeasurableSet V := measurableSet_le measurable_const ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply _))
  have hA : A = ⋃ j, B j := orderOnly_bandEvent_eq_iUnion_floor T C
  have monoB : Monotone B := by
    intro i j hij
    exact bandEvent_const_wall_subset T (sub_le_sub_left (by exact_mod_cast hij) C)
  have hAE : V ∩ A = ⋃ j, V ∩ B j := by rw [hA,inter_iUnion]
  have hMass : μ (V ∩ A) = ⨆ j, μ (V ∩ B j) := by
    rw [hAE]
    exact Monotone.measure_iUnion (fun i j hij ↦ inter_subset_inter_right _ (monoB hij))
  change 0 < μ A at hPos
  change q < (if μ A = 0 then μ else (μ A)⁻¹ • μ.restrict A) V at h
  rw [ite_eq_right hPos.ne',smul_apply,Measure.restrict_apply mV,hMass,smul_eq_mul,ENNReal.mul_iSup] at h
  obtain ⟨j,hj⟩ := lt_iSup_iff.mp h
  have hB : B j ⊆ A := hA.symm ▸ Set.subset_iUnion B j
  have hPB : μ (B j) ≠ 0 := by
    intro hz
    have hZ : μ (V ∩ B j) = 0 := measure_mono_null inter_subset_right hz
    rw [hZ,mul_zero] at hj
    exact (not_lt_of_ge bot_le) hj
  refine ⟨C-(j:ℝ),sub_le_self _ (Nat.cast_nonneg _),hj.trans_le ?_⟩
  let P : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ) := (p,ContinuousMap.const _ (C-j))
  let K := brownianCompactOneLowerBandParameters m T P
  let R : Ω → Fin (m+1) → C(Iic T,ℝ) := brownianBridgeWindowRestrict T
  have hK : K = (p.1,p.2,fun _ : Fin 1 ↦ ContinuousMap.const _ (C-j),Fin.elim0) := by
    unfold K P brownianCompactOneLowerBandParameters brownianBridgeWindowExtend
    rfl
  have hμ : brownianBridgeFamilyReferenceKernel σ hT K = μ := by
    rw [hK,brownianBridgeFamilyReferenceKernel_apply]
    unfold μ
    rw [brownianBridgeFamilyReferenceKernel_apply]
  let S : Set (Fin (m+1) → C(Iic T,ℝ)) := {f | H ≤ f 0 s}
  have mS : MeasurableSet S := measurableSet_le measurable_const ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply _))
  change (μ A)⁻¹ * μ (V ∩ B j) ≤ brownianHardNearestLowerCompactKernel m σ hT P S
  have hMap : brownianHardNearestLowerCompactKernel m σ hT P =
      (brownianAvoidingBridgeFamilyKernel σ hT K).map R :=
    congrArg ProbabilityMeasure.toMeasure (brownianHardNearestLowerCompactProbability_eq_map m σ hT P)
  rw [hMap]
  change _ ≤ ((if brownianBridgeFamilyReferenceKernel σ hT K (brownianBridgeBandEvent T K.2.2.1 K.2.2.2) = 0
    then brownianBridgeFamilyReferenceKernel σ hT K else _).map R) S
  have hBK : brownianBridgeBandEvent T K.2.2.1 K.2.2.2 = B j := by rw [hK]
  rw [hBK,hμ,ite_eq_right hPB,Measure.map_apply (measurable_brownianBridgeWindowRestrict T) mS,smul_apply]
  change _ ≤ (μ (B j))⁻¹ * μ.restrict (B j) V
  rw [Measure.restrict_apply mV]
  exact mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.mpr (measure_mono hB)) bot_le

end HalfSpaceKPZ.Polymer
