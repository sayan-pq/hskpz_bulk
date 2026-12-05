module

public import HalfSpaceKPZ.Probability.BrownianHardTentComparison
public import HalfSpaceKPZ.Probability.BrownianHardBridgeAffineScaling

/-! # Affine endpoint tolerances for a tapered hard-wall comparison -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

@[expose] def hardCompactAffineOffset (T : ℝ≥0) (d e : ℝ) : C(Iic T,ℝ) :=
  ⟨fun t ↦ d+e*(t.val:ℝ),by fun_prop⟩

/-- The height correction is common to every rank and affine in physical time. -/
@[expose] def affineBrownianCompactOneLowerParameters {m : ℕ} {T : ℝ≥0} (d e : ℝ)
    (p : BrownianCompactOneLowerParameters m T) : BrownianCompactOneLowerParameters m T :=
  ((fun i ↦ p.1.1 i+d,fun i ↦ p.1.2 i+(d+e*T)),p.2+hardCompactAffineOffset T d e)

theorem map_brownianHardNearestLowerCompactKernel_add_affine (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (d e : ℝ)
    (p : BrownianCompactOneLowerParameters m T) :
    (brownianHardNearestLowerCompactKernel m σ hT p).map
      (fun z i ↦ z i+hardCompactAffineOffset T d e) =
      brownianHardNearestLowerCompactKernel m σ hT (affineBrownianCompactOneLowerParameters d e p) := by
  let A := scaledAffineBrownianBridgeFamily (m+1) 1 d e
  let B (z : Fin (m+1) → C(Iic T,ℝ)) := fun i ↦ z i+hardCompactAffineOffset T d e
  let q := brownianCompactOneLowerBandParameters m T p
  let q' := brownianCompactOneLowerBandParameters m T (affineBrownianCompactOneLowerParameters d e p)
  let Q := scaledAffineBrownianBridgeBandParameters T 1 d e q
  have hParam : brownianAvoidingBridgeFamilyKernel σ hT Q =
      brownianAvoidingBridgeFamilyKernel σ hT q' := by
    have hLeft : Q.1 = q'.1 := by funext i; simp [Q,q,q',scaledAffineBrownianBridgeBandParameters,
      brownianCompactOneLowerBandParameters,affineBrownianCompactOneLowerParameters]
    have hRight : Q.2.1 = q'.2.1 := by funext i; simp [Q,q,q',scaledAffineBrownianBridgeBandParameters,
      brownianCompactOneLowerBandParameters,affineBrownianCompactOneLowerParameters,add_assoc]
    rw [show Q = (q'.1,q'.2.1,Q.2.2.1,Q.2.2.2) from Prod.ext hLeft (Prod.ext hRight rfl)]
    apply brownianAvoidingBridgeFamilyKernel_eq_of_walls_eqOn
    · intro i t ht
      simp [Q,q,scaledAffineBrownianBridgeBandParameters,brownianCompactOneLowerBandParameters,
        affineBrownianCompactOneLowerParameters,scaledAffineBrownianBridgeFamily,scaledAffineBridgePath,
        brownianBridgeWindowExtend,hardCompactAffineOffset,min_eq_left (show t ≤ T from ht),add_assoc]
    · exact fun j ↦ Fin.elim0 j
  have hMap : (brownianAvoidingBridgeFamilyKernel σ hT q).map A =
      brownianAvoidingBridgeFamilyKernel σ hT q' := by
    have h := map_scaledAffineBrownianBridgeFamily_avoiding (by norm_num : (0:ℝ≥0)<1) hT hσ d e q
    exact (by simpa only [one_pow,one_mul] using h : _ = brownianAvoidingBridgeFamilyKernel σ hT Q).trans hParam
  have hSquare : B ∘ brownianBridgeWindowRestrict T = brownianBridgeWindowRestrict T ∘ A := by
    funext z i
    ext u
    simp [A,B,brownianBridgeWindowRestrict,scaledAffineBrownianBridgeFamily,scaledAffineBridgePath,
      hardCompactAffineOffset,add_assoc]
  have mA : Measurable A := measurable_scaledAffineBrownianBridgeFamily _ _ _ _
  have mB : Measurable B := Measurable.of_eval fun i ↦ (measurable_pi_apply i).add measurable_const
  have mR := measurable_brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  have hLaw (r : BrownianCompactOneLowerParameters m T) :=
    congrArg ProbabilityMeasure.toMeasure (brownianHardNearestLowerCompactProbability_eq_map m σ hT r)
  simp only [brownianHardNearestLowerCompactProbability_toMeasure,ProbabilityMeasure.toMeasure_map] at hLaw
  rw [hLaw p,hLaw (affineBrownianCompactOneLowerParameters d e p)]
  change ((brownianAvoidingBridgeFamilyKernel σ hT q).map (brownianBridgeWindowRestrict T)).map B =
    (brownianAvoidingBridgeFamilyKernel σ hT q').map (brownianBridgeWindowRestrict T)
  rw [Measure.map_map mB mR,hSquare,← Measure.map_map mR mA,hMap]

/-- A far endpoint error can be absorbed by a common affine correction.
At each queried time only the affine interpolation and the local tent height
contribute to the required height tolerance. -/
theorem integral_brownianHardNearestLowerCompactKernel_le_of_affine_exterior_taper (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p q : BrownianCompactOneLowerParameters m T)
    (hp₀ : StrictAnti p.1.1) (hp₁ : StrictAnti p.1.2)
    (hq₀ : StrictAnti q.1.1) (hq₁ : StrictAnti q.1.2)
    (hl₀ : p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m))
    (hl₁ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m))
    (hu₀ : q.2 ⟨0,mem_Iic.mpr zero_le⟩ < q.1.1 (Fin.last m))
    (hu₁ : q.2 ⟨T,le_rfl⟩ < q.1.2 (Fin.last m))
    (d e h ε : ℝ) (hh : 0 ≤ h)
    (h₀ : ∀ i, p.1.1 i ≤ q.1.1 i+d) (h₁ : ∀ i, p.1.2 i ≤ q.1.2 i+(d+e*T))
    (hWall : ∀ u : Iic T, p.2 u ≤ q.2 u+(d+e*u.val)+h*brownianBridgeMidpointTent T u.val)
    {J : Type*} [Fintype J] (rank : J → Fin (m+1)) (time : J → Iic T)
    (hQuery : ∀ i, d+e*(time i).val+h*brownianBridgeMidpointTent T (time i).val ≤ ε)
    (φ : (J → ℝ) → ℝ) (cφ : Continuous φ) (hφ : Monotone φ) (bφ : ∀ x, φ x ∈ Icc 0 1) :
    (∫ z, φ (fun i ↦ z (rank i) (time i)) ∂brownianHardNearestLowerCompactKernel m σ hT p) ≤
      ∫ z, φ (fun i ↦ z (rank i) (time i)+ε) ∂brownianHardNearestLowerCompactKernel m σ hT q := by
  let q' := affineBrownianCompactOneLowerParameters d e q
  let tent := (brownianBridgeMidpointTent T).restrict (Iic T)
  let F (z : Fin (m+1) → C(Iic T,ℝ)) := φ (fun i ↦ z (rank i) (time i))
  let F' (z : Fin (m+1) → C(Iic T,ℝ)) := F (brownianCompactTentShift m T h z)
  let G (z : Fin (m+1) → C(Iic T,ℝ)) := φ (fun i ↦ z (rank i) (time i)+ε)
  let B (z : Fin (m+1) → C(Iic T,ℝ)) := fun i ↦ z i+hardCompactAffineOffset T d e
  have hq'₀ : StrictAnti q'.1.1 := fun _ _ hij ↦ add_lt_add_left (hq₀ hij) _
  have hq'₁ : StrictAnti q'.1.2 := fun _ _ hij ↦ add_lt_add_left (hq₁ hij) _
  have hb₀ : q'.2 ⟨0,mem_Iic.mpr zero_le⟩ < q'.1.1 (Fin.last m) := by
    change q.2 ⟨0,mem_Iic.mpr zero_le⟩+(d+e*((0:ℝ≥0):ℝ)) < q.1.1 (Fin.last m)+d
    simpa only [NNReal.coe_zero,mul_zero,add_zero] using add_lt_add_left hu₀ d
  have hb₁ : q'.2 ⟨T,le_rfl⟩ < q'.1.2 (Fin.last m) := add_lt_add_left hu₁ _
  have hTent₀ : brownianBridgeMidpointTent T 0 = 0 := by simp [brownianBridgeMidpointTent]
  have hTent₁ : brownianBridgeMidpointTent T T = 0 := by
    have hTR : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    simp [brownianBridgeMidpointTent,hTR]
  have ht₀ : (q'.2+h • tent) ⟨0,mem_Iic.mpr zero_le⟩ < q'.1.1 (Fin.last m) := by
    change q'.2 ⟨0,mem_Iic.mpr zero_le⟩+h*brownianBridgeMidpointTent T 0 < _
    simpa only [hTent₀,mul_zero,add_zero] using hb₀
  have ht₁ : (q'.2+h • tent) ⟨T,le_rfl⟩ < q'.1.2 (Fin.last m) := by
    change q'.2 ⟨T,le_rfl⟩+h*brownianBridgeMidpointTent T T < _
    simpa only [hTent₁,mul_zero,add_zero] using hb₁
  have hDom := integral_brownianHardNearestLowerCompactKernel_le_of_wall_endpoint_le m hσ hT
    p.1 q'.1 hp₀ hp₁ hq'₀ hq'₁ h₀ h₁ p.2 (q'.2+h • tent) hWall hl₀ hl₁ ht₀ ht₁
    rank time φ cφ hφ bφ
  have hTilt := integral_brownianHardNearestLowerCompactKernel_tentWall_le_shift m hσ h hh hT
    q'.1 hq'₀ hq'₁ q'.2 hb₀ hb₁ rank time φ cφ hφ bφ
  refine hDom.trans (hTilt.trans ?_)
  change (∫ z,F' z ∂brownianHardNearestLowerCompactKernel m σ hT q') ≤
    ∫ z,G z ∂brownianHardNearestLowerCompactKernel m σ hT q
  rw [← map_brownianHardNearestLowerCompactKernel_add_affine m hσ hT d e q]
  have mEval : Measurable (fun (z : Fin (m+1) → C(Iic T,ℝ)) i ↦ z (rank i) (time i)) :=
    Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval (time i)).comp (measurable_pi_apply _)
  have mB : Measurable B := Measurable.of_eval fun i ↦ (measurable_pi_apply i).add measurable_const
  have mF : Measurable F := cφ.measurable.comp mEval
  have mF' : Measurable F' := mF.comp (measurable_brownianCompactTentShift _ _ _)
  have mG : Measurable G := cφ.measurable.comp (mEval.add measurable_const)
  rw [integral_map mB.aemeasurable mF'.aestronglyMeasurable]
  refine integral_mono
    (Integrable.of_bound (mF'.comp mB).aestronglyMeasurable 1 (ae_of_all _ fun z ↦
      (Real.norm_of_nonneg (bφ _).1).trans_le (bφ _).2))
    (Integrable.of_bound mG.aestronglyMeasurable 1 (ae_of_all _ fun z ↦
      (Real.norm_of_nonneg (bφ _).1).trans_le (bφ _).2)) ?_
  intro z
  apply hφ
  intro i
  change z (rank i) (time i)+(d+e*(time i).val)+h*brownianBridgeMidpointTent T (time i).val ≤
    z (rank i) (time i)+ε
  linarith only [hQuery i]

end HalfSpaceKPZ
