module

public import HalfSpaceKPZ.Polymer.BrownianBridgeOrderedBarrierAssociation
public import HalfSpaceKPZ.Probability.BrownianHardRankedProbeKernel
import HalfSpaceKPZ.Probability.BrownianOneSidedBridgePositivity
import HalfSpaceKPZ.Probability.BrownianSoftBridgeAcceptance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Monotonicity of hard ranked bridge redraws in the lower wall -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

open Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private theorem compactOneLower_extension_eval (m : ℕ) (T : ℝ≥0)
    (p : BrownianCompactOneLowerParameters m T) (u : Iic T) :
    (brownianCompactOneLowerBandParameters m T p).2.2.1 0 u.val = p.2 u := by
  change p.2 ⟨min u.val T,min_le_right _ _⟩ = p.2 u
  congr 1
  exact Subtype.ext (min_eq_left u.property)

private theorem compactHard_cond_order_weak_wall (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianCompactOneLowerParameters m T)
    (hx : StrictAnti p.1.1) (hy : StrictAnti p.1.2)
    (h₀ : p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m))
    (h₁ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m)) :
    let a : BrownianBridgeBandParameters (m+1) 0 0 := (p.1.1,p.1.2,Fin.elim0,Fin.elim0)
    let ν := brownianBridgeFamilyReferenceKernel σ hT a
    let O := brownianBridgeBandEvent T a.2.2.1 a.2.2.2
    let E := O ∩ brownianBridgeFamilyAbove T (Fin.last m) ((brownianCompactOneLowerBandParameters m T p).2.2.1 0)
    0 < ν E ∧ brownianHardNearestLowerCompactKernel m σ hT p =
      (ν[|E]).map (brownianBridgeWindowRestrict T) := by
  intro a ν O E
  let q := brownianCompactOneLowerBandParameters m T p
  let A := brownianBridgeBandEvent (n := m+1) T q.2.2.1 q.2.2.2
  let R := brownianBridgeFamilyReferenceKernel σ hT q
  have hR : R = ν := by
    unfold R ν
    rw [brownianBridgeFamilyReferenceKernel_apply_pi,brownianBridgeFamilyReferenceKernel_apply_pi]
    rfl
  have hq₀ : q.2.2.1 0 0 < q.1 (Fin.last m) :=
    (compactOneLower_extension_eval m T p ⟨0,mem_Iic.mpr zero_le⟩).trans_lt h₀
  have hq₁ : q.2.2.1 0 T < q.2.1 (Fin.last m) :=
    (compactOneLower_extension_eval m T p ⟨T,le_rfl⟩).trans_lt h₁
  have hPos : 0 < R A := by
    apply brownianBridgeFamilyReferenceKernel_band_pos_above hσ hT q hx hy
    · intro i j
      rw [Subsingleton.elim j 0]
      exact hq₀.trans_le (hx.antitone (Fin.le_last i))
    · intro i j
      rw [Subsingleton.elim j 0]
      exact hq₁.trans_le (hy.antitone (Fin.le_last i))
  have hAe : A =ᵐ[R] E :=
    ae_brownianBridgeBandEvent_eq_mutualOrder_inter_bottomAbove m hσ hT q hx hy hq₀ hq₁
  have hMeasure := measure_congr hAe
  have hCond : R[|A] = ν[|E] := by
    rw [ProbabilityTheory.cond,Measure.restrict_congr_set hAe,hMeasure,hR,ProbabilityTheory.cond]
  refine ⟨by rwa [hMeasure,hR] at hPos,?_⟩
  have hLaw := congrArg ProbabilityMeasure.toMeasure
    (brownianHardNearestLowerCompactProbability_eq_map m σ hT p)
  rw [brownianHardNearestLowerCompactProbability_toMeasure,ProbabilityMeasure.toMeasure_map] at hLaw
  change brownianHardNearestLowerCompactKernel m σ hT p =
    (brownianAvoidingBridgeFamilyKernel σ hT q).map (brownianBridgeWindowRestrict T) at hLaw
  rwa [brownianAvoidingBridgeFamilyKernel_eq_cond_reference σ hT q hPos,hCond] at hLaw

/-- Raising the lower wall at fixed compatible pins stochastically
increases the joint queried heights at any finite collection of ranks
and times in a hard bridge redraw. -/
theorem integral_brownianHardNearestLowerCompactKernel_le_of_lower_wall_le (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1))
    (hx : StrictAnti p.1) (hy : StrictAnti p.2)
    (lower upper : C(Iic T,ℝ)) (hWall : ∀ u : Iic T, lower u ≤ upper u)
    (h₀ : upper ⟨0,mem_Iic.mpr zero_le⟩ < p.1 (Fin.last m))
    (h₁ : upper ⟨T,le_rfl⟩ < p.2 (Fin.last m))
    {J : Type*} [Fintype J] (rank : J → Fin (m+1)) (time : J → Iic T)
    (φ : (J → ℝ) → ℝ) (cφ : Continuous φ) (hφ : Monotone φ) (bφ : ∀ x, φ x ∈ Icc 0 1) :
    (∫ q, φ (fun i ↦ q (rank i) (time i)) ∂brownianHardNearestLowerCompactKernel m σ hT (p,lower)) ≤
      ∫ q, φ (fun i ↦ q (rank i) (time i)) ∂brownianHardNearestLowerCompactKernel m σ hT (p,upper) := by
  let a : BrownianBridgeBandParameters (m+1) 0 0 := (p.1,p.2,Fin.elim0,Fin.elim0)
  let lower' := (brownianCompactOneLowerBandParameters m T (p,lower)).2.2.1 0
  let upper' := (brownianCompactOneLowerBandParameters m T (p,upper)).2.2.1 0
  let ν := brownianBridgeFamilyReferenceKernel σ hT a
  let O := brownianBridgeBandEvent (n := m+1) T a.2.2.1 a.2.2.2
  let A := O ∩ brownianBridgeFamilyAbove T (Fin.last m) lower'
  let B := brownianBridgeFamilyAbove T (Fin.last m) upper'
  let H (q : Fin (m+1) → C(Iic T,ℝ)) := φ (fun i ↦ q (rank i) (time i))
  let H' (q : BrownianBridgeFamily (m+1)) := φ (fun i ↦ q (rank i) (time i).val)
  have mH : Measurable H := cφ.measurable.comp (Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (time i)).comp (measurable_pi_apply (rank i)))
  have hAB : A ∩ B = O ∩ B := by
    ext q
    constructor
    · exact fun h ↦ ⟨h.1.1,h.2⟩
    · intro h
      refine ⟨⟨h.1,fun t ht ↦ ?_⟩,h.2⟩
      have hLow : lower' t = lower ⟨t,ht⟩ := compactOneLower_extension_eval m T (p,lower) ⟨t,ht⟩
      have hUp : upper' t = upper ⟨t,ht⟩ := compactOneLower_extension_eval m T (p,upper) ⟨t,ht⟩
      rw [hLow]
      exact (hWall ⟨t,ht⟩).trans (hUp ▸ h.2 t ht)
  obtain ⟨hA,hK₀⟩ := compactHard_cond_order_weak_wall m hσ hT (p,lower) hx hy
    ((hWall _).trans_lt h₀) ((hWall _).trans_lt h₁)
  obtain ⟨hB,hK₁⟩ := compactHard_cond_order_weak_wall m hσ hT (p,upper) hx hy h₀ h₁
  change 0 < ν A at hA
  change 0 < ν (O∩B) at hB
  change brownianHardNearestLowerCompactKernel m σ hT (p,lower) =
    (ν[|A]).map (brownianBridgeWindowRestrict T) at hK₀
  change brownianHardNearestLowerCompactKernel m σ hT (p,upper) =
    (ν[|O∩B]).map (brownianBridgeWindowRestrict T) at hK₁
  have h := integral_fkg_brownianBridgeFamily_with_lower_wall hσ hT a hx hy
    (Fin.last m) (Fin.last m) lower' upper' rank (fun i ↦ (time i).val)
    (fun i ↦ (time i).property) φ cφ hφ bφ
  change (∫ q in A,H' q ∂ν)*ν.real (A∩B) ≤ ν.real A*(∫ q in A∩B,H' q ∂ν) at h
  rw [hAB] at h
  change (∫ q,H q ∂brownianHardNearestLowerCompactKernel m σ hT (p,lower)) ≤
    ∫ q,H q ∂brownianHardNearestLowerCompactKernel m σ hT (p,upper)
  rw [hK₀,hK₁,integral_map (measurable_brownianBridgeWindowRestrict T).aemeasurable
    mH.aestronglyMeasurable,integral_map (measurable_brownianBridgeWindowRestrict T).aemeasurable
    mH.aestronglyMeasurable,ProbabilityTheory.cond,ProbabilityTheory.cond,
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_inv]
  change (ν.real A)⁻¹*(∫ q in A,H' q ∂ν) ≤ (ν.real (O∩B))⁻¹*(∫ q in O∩B,H' q ∂ν)
  have hA' : 0 < ν.real A := ENNReal.toReal_pos hA.ne' (measure_ne_top _ _)
  have hB' : 0 < ν.real (O∩B) := ENNReal.toReal_pos hB.ne' (measure_ne_top _ _)
  rw [inv_mul_eq_div,inv_mul_eq_div,div_le_div_iff₀ hA' hB']
  simpa only [mul_comm (∫ q in O∩B,H' q ∂ν) (ν.real A)] using h

/-- At a fixed lower wall, coordinatewise higher compatible pins increase
all bounded continuous increasing tests of finitely many hard bridge heights. -/
theorem integral_brownianHardNearestLowerCompactKernel_le_of_endpoint_le (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p q : BrownianBridgeEndpointPair (m+1))
    (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2)
    (hq₀ : StrictAnti q.1) (hq₁ : StrictAnti q.2)
    (h₀ : p.1 ≤ q.1) (h₁ : p.2 ≤ q.2)
    (wall : C(Iic T,ℝ))
    (hW₀ : wall ⟨0,mem_Iic.mpr zero_le⟩ < p.1 (Fin.last m))
    (hW₁ : wall ⟨T,le_rfl⟩ < p.2 (Fin.last m))
    {J : Type*} [Fintype J] (rank : J → Fin (m+1)) (time : J → Iic T)
    (φ : (J → ℝ) → ℝ) (cφ : Continuous φ) (hφ : Monotone φ) (bφ : ∀ x, φ x ∈ Icc 0 1) :
    (∫ z, φ (fun i ↦ z (rank i) (time i)) ∂brownianHardNearestLowerCompactKernel m σ hT (p,wall)) ≤
      ∫ z, φ (fun i ↦ z (rank i) (time i)) ∂brownianHardNearestLowerCompactKernel m σ hT (q,wall) := by
  let a : BrownianBridgeBandParameters (m+1) 0 0 := (p.1,p.2,Fin.elim0,Fin.elim0)
  let b : BrownianBridgeBandParameters (m+1) 0 0 := (q.1,q.2,Fin.elim0,Fin.elim0)
  let lower := (brownianCompactOneLowerBandParameters m T (p,wall)).2.2.1 0
  let ν := brownianBridgeFamilyReferenceKernel σ hT a
  let ν' := brownianBridgeFamilyReferenceKernel σ hT b
  let O := brownianBridgeBandEvent (n := m+1) T a.2.2.1 a.2.2.2
  let A := O ∩ brownianBridgeFamilyAbove T (Fin.last m) lower
  let H (zs : Fin (m+1) → C(Iic T,ℝ)) := φ (fun i ↦ zs (rank i) (time i))
  let H' (zs : BrownianBridgeFamily (m+1)) := φ (fun i ↦ zs (rank i) (time i).val)
  have mH : Measurable H := cφ.measurable.comp (Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (time i)).comp (measurable_pi_apply (rank i)))
  obtain ⟨hA,hK₀⟩ := compactHard_cond_order_weak_wall m hσ hT (p,wall) hp₀ hp₁ hW₀ hW₁
  obtain ⟨hA',hK₁⟩ := compactHard_cond_order_weak_wall m hσ hT (q,wall) hq₀ hq₁
    (hW₀.trans_le (h₀ _)) (hW₁.trans_le (h₁ _))
  change 0 < ν A at hA
  change 0 < ν' A at hA'
  change brownianHardNearestLowerCompactKernel m σ hT (p,wall) =
    (ν[|A]).map (brownianBridgeWindowRestrict T) at hK₀
  change brownianHardNearestLowerCompactKernel m σ hT (q,wall) =
    (ν'[|A]).map (brownianBridgeWindowRestrict T) at hK₁
  have h := integral_brownianBridgeFamily_with_lower_wall_le_of_endpoint_le hσ hT a b
    hp₀ hp₁ hq₀ hq₁ h₀ h₁ (Fin.last m) lower rank (fun i ↦ (time i).val)
    (fun i ↦ (time i).property) φ cφ hφ bφ
  change (∫ zs in A,H' zs ∂ν)*ν'.real A ≤ ν.real A*(∫ zs in A,H' zs ∂ν') at h
  change (∫ zs,H zs ∂brownianHardNearestLowerCompactKernel m σ hT (p,wall)) ≤
    ∫ zs,H zs ∂brownianHardNearestLowerCompactKernel m σ hT (q,wall)
  rw [hK₀,hK₁,integral_map (measurable_brownianBridgeWindowRestrict T).aemeasurable
    mH.aestronglyMeasurable,integral_map (measurable_brownianBridgeWindowRestrict T).aemeasurable
    mH.aestronglyMeasurable,ProbabilityTheory.cond,ProbabilityTheory.cond,
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_inv]
  change (ν.real A)⁻¹*(∫ zs in A,H' zs ∂ν) ≤ (ν'.real A)⁻¹*(∫ zs in A,H' zs ∂ν')
  have hN : 0 < ν.real A := ENNReal.toReal_pos hA.ne' (measure_ne_top _ _)
  have hN' : 0 < ν'.real A := ENNReal.toReal_pos hA'.ne' (measure_ne_top _ _)
  rw [inv_mul_eq_div,inv_mul_eq_div,div_le_div_iff₀ hN hN']
  simpa only [mul_comm (∫ zs in A,H' zs ∂ν') (ν.real A)] using h

/-- Raising both wall and pin data increases the same finite-query tests,
provided the initial and final hard windows have strictly compatible pins. -/
theorem integral_brownianHardNearestLowerCompactKernel_le_of_wall_endpoint_le (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p q : BrownianBridgeEndpointPair (m+1))
    (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2)
    (hq₀ : StrictAnti q.1) (hq₁ : StrictAnti q.2)
    (h₀ : p.1 ≤ q.1) (h₁ : p.2 ≤ q.2)
    (lower upper : C(Iic T,ℝ)) (hWall : ∀ u : Iic T, lower u ≤ upper u)
    (hl₀ : lower ⟨0,mem_Iic.mpr zero_le⟩ < p.1 (Fin.last m))
    (hl₁ : lower ⟨T,le_rfl⟩ < p.2 (Fin.last m))
    (hu₀ : upper ⟨0,mem_Iic.mpr zero_le⟩ < q.1 (Fin.last m))
    (hu₁ : upper ⟨T,le_rfl⟩ < q.2 (Fin.last m))
    {J : Type*} [Fintype J] (rank : J → Fin (m+1)) (time : J → Iic T)
    (φ : (J → ℝ) → ℝ) (cφ : Continuous φ) (hφ : Monotone φ) (bφ : ∀ x, φ x ∈ Icc 0 1) :
    (∫ z, φ (fun i ↦ z (rank i) (time i)) ∂brownianHardNearestLowerCompactKernel m σ hT (p,lower)) ≤
      ∫ z, φ (fun i ↦ z (rank i) (time i)) ∂brownianHardNearestLowerCompactKernel m σ hT (q,upper) :=
  (integral_brownianHardNearestLowerCompactKernel_le_of_endpoint_le m hσ hT p q hp₀ hp₁ hq₀ hq₁
    h₀ h₁ lower hl₀ hl₁ rank time φ cφ hφ bφ).trans
    (integral_brownianHardNearestLowerCompactKernel_le_of_lower_wall_le m hσ hT q hq₀ hq₁
      lower upper hWall hu₀ hu₁ rank time φ cφ hφ bφ)

/-- Positive association for bounded continuous increasing finite-query
functions under the normalized hard compact redraw. -/
theorem integral_fkg_brownianHardNearestLowerCompactKernel_finiteTests (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1))
    (hx : StrictAnti p.1) (hy : StrictAnti p.2) (wall : C(Iic T,ℝ))
    (h₀ : wall ⟨0,mem_Iic.mpr zero_le⟩ < p.1 (Fin.last m))
    (h₁ : wall ⟨T,le_rfl⟩ < p.2 (Fin.last m))
    {J : Type*} [Fintype J] (rank : J → Fin (m+1)) (time : J → Iic T)
    (φ ψ : (J → ℝ) → ℝ) (cφ : Continuous φ) (cψ : Continuous ψ)
    (hφ : Monotone φ) (hψ : Monotone ψ) (bφ : ∀ x, φ x ∈ Icc 0 1) (bψ : ∀ x, ψ x ∈ Icc 0 1) :
    let K := brownianHardNearestLowerCompactKernel m σ hT (p,wall)
    let E (z : Fin (m+1) → C(Iic T,ℝ)) := fun i ↦ z (rank i) (time i)
    (∫ z,φ (E z) ∂K)*(∫ z,ψ (E z) ∂K) ≤ ∫ z,φ (E z)*ψ (E z) ∂K := by
  intro K E
  let a : BrownianBridgeBandParameters (m+1) 0 0 := (p.1,p.2,Fin.elim0,Fin.elim0)
  let lower := (brownianCompactOneLowerBandParameters m T (p,wall)).2.2.1 0
  let ν := brownianBridgeFamilyReferenceKernel σ hT a
  let O := brownianBridgeBandEvent (n := m+1) T a.2.2.1 a.2.2.2
  let A := O ∩ brownianBridgeFamilyAbove T (Fin.last m) lower
  let E' (q : BrownianBridgeFamily (m+1)) := fun i ↦ q (rank i) (time i).val
  have mE : Measurable E := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (time i)).comp (measurable_pi_apply (rank i))
  have mφ : Measurable (fun z ↦ φ (E z)) := cφ.measurable.comp mE
  have mψ : Measurable (fun z ↦ ψ (E z)) := cψ.measurable.comp mE
  have mProd : Measurable (fun z ↦ φ (E z)*ψ (E z)) := mφ.mul mψ
  obtain ⟨hA,hK⟩ := compactHard_cond_order_weak_wall m hσ hT (p,wall) hx hy h₀ h₁
  change 0 < ν A at hA
  change K = (ν[|A]).map (brownianBridgeWindowRestrict T) at hK
  have hF := integral_fkg_brownianBridgeFamily_finiteTests_with_lower_wall hσ hT a hx hy
    (Fin.last m) lower rank (fun i ↦ (time i).val) (fun i ↦ (time i).property)
    φ ψ cφ cψ hφ hψ bφ bψ
  change (∫ z in A,φ (E' z) ∂ν)*(∫ z in A,ψ (E' z) ∂ν) ≤
    ν.real A*(∫ z in A,φ (E' z)*ψ (E' z) ∂ν) at hF
  have hD := (measurable_brownianBridgeWindowRestrict (ι := Fin (m+1)) T).aemeasurable (μ := ν[|A])
  rw [hK,integral_map hD mφ.aestronglyMeasurable,integral_map hD mψ.aestronglyMeasurable,
    integral_map hD mProd.aestronglyMeasurable,ProbabilityTheory.cond,
    integral_smul_measure,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_inv]
  change ((ν.real A)⁻¹*(∫ z in A,φ (E' z) ∂ν))*((ν.real A)⁻¹*(∫ z in A,ψ (E' z) ∂ν)) ≤
    (ν.real A)⁻¹*(∫ z in A,φ (E' z)*ψ (E' z) ∂ν)
  have hPos : 0 < ν.real A := ENNReal.toReal_pos hA.ne' (measure_ne_top _ _)
  rw [inv_mul_eq_div,inv_mul_eq_div,inv_mul_eq_div,div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hPos hPos) hPos]
  exact (mul_le_mul_of_nonneg_right hF hPos.le).trans_eq (by ring)

end HalfSpaceKPZ
