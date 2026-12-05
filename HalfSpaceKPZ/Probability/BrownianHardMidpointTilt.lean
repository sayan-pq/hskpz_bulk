module

public import HalfSpaceKPZ.Probability.BrownianHardMutualOrderMidpoint
import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation
import HalfSpaceKPZ.Probability.BrownianOneSidedBridgePositivity
import Mathlib.Tactic.FieldSimp

/-! # Exact midpoint tilts for compact Brownian bridge redraws -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

theorem gaussianReal_zero_withDensity_shift {v : ℝ≥0} (hv : 0 < v) (d : ℝ) :
    (gaussianReal 0 v).withDensity
      (fun x ↦ ENNReal.ofReal (exp (-(d*x)/(v:ℝ)-d^2/(2*(v:ℝ))))) = gaussianReal (-d) v := by
  let w (x : ℝ) := ENNReal.ofReal (exp (-(d*x)/(v:ℝ)-d^2/(2*(v:ℝ))))
  have mw : Measurable w := by fun_prop
  rw [show (fun x ↦ ENNReal.ofReal (exp (-(d*x)/(v:ℝ)-d^2/(2*(v:ℝ))))) = w from rfl,
    gaussianReal_of_var_ne_zero 0 hv.ne',gaussianReal_of_var_ne_zero (-d) hv.ne',
    ← withDensity_mul volume (measurable_gaussianPDF 0 v) mw]
  congr 1
  funext x
  simp only [Pi.mul_apply,gaussianPDF_def,gaussianPDFReal_def,sub_zero,sub_neg_eq_add,w]
  rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,← exp_add]
  congr 3
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp
  ring

/-- The common additive tent deformation of an entire compact bridge block. -/
@[expose] def brownianCompactTentShift (m : ℕ) (T : ℝ≥0) (h : ℝ)
    (f : Fin (m+1) → C(Iic T,ℝ)) (i : Fin (m+1)) : C(Iic T,ℝ) :=
  f i + h • (brownianBridgeMidpointTent T).restrict (Iic T)

theorem measurable_brownianCompactTentShift (m : ℕ) (T : ℝ≥0) (h : ℝ) :
    Measurable (brownianCompactTentShift m T h) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i).add measurable_const

/-- The normalized density ratio for subtracting a deterministic amount in
the common Gaussian midpoint coordinate of a compact bridge block. -/
@[expose] def brownianCompactMidpointShiftDensity (m : ℕ) (σ δ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeEndpointPair (m+1)) (q : Fin (m+1) → C(Iic T,ℝ)) : ℝ≥0∞ :=
  let v : ℝ≥0 := (T/4)/((m:ℝ≥0)+1)
  let c := (gaussianVectorMean m p.1+gaussianVectorMean m p.2)/2
  ENNReal.ofReal (exp (-(δ*((brownianBlockMidpointMean m hT q-c)/σ))/(v:ℝ)-δ^2/(2*(v:ℝ))))

theorem measurable_brownianCompactMidpointShiftDensity (m : ℕ) (σ δ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeEndpointPair (m+1)) :
    Measurable (brownianCompactMidpointShiftDensity m σ δ hT p) := by
  unfold brownianCompactMidpointShiftDensity
  exact (((((measurable_brownianBlockMidpointMean m hT).sub_const _).div_const _).const_mul _).neg.div_const _).sub_const _ |>.exp.ennreal_ofReal

/-- Weighting the common free midpoint by its Gaussian shift density and
then adding the opposite tent leaves the original free compact bridge
reference exactly invariant. -/
theorem map_withDensity_brownianCompactOneLowerReference_tentShift
    (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (δ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianCompactOneLowerParameters m T) :
    let R := (brownianCompactOneLowerReference m σ hT p).map (brownianBridgeWindowRestrict T)
    let w := brownianCompactMidpointShiftDensity m σ δ hT p.1
    (R.withDensity w).map (brownianCompactTentShift m T (σ*δ)) = R := by
  intro R w
  let ρ := brownianBlockMidpointResidualMeasure m σ T p
  let v : ℝ≥0 := (T/4)/((m:ℝ≥0)+1)
  let γ := gaussianReal 0 v
  let S := brownianCompactTentShift m T (σ*δ)
  let F := brownianBridgeWindowRestrict T ∘ brownianBlockMidpointPaths m σ T
  let V (z : BrownianBlockMidpointResidual m × ℝ) := (z.1,z.2+δ)
  let w₀ (x : ℝ) := ENNReal.ofReal (exp (-(δ*x)/(v:ℝ)-δ^2/(2*(v:ℝ))))
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_brownianBlockMidpointResidualMeasure m σ T p
  have hv : 0 < v := div_pos (div_pos hT (by norm_num)) (by positivity)
  have mw₀ : Measurable w₀ := by fun_prop
  have mw : Measurable w := measurable_brownianCompactMidpointShiftDensity m σ δ hT p.1
  have mF : Measurable F := (measurable_brownianBridgeWindowRestrict T).comp
    (measurable_brownianBlockMidpointPaths m σ T)
  have mS : Measurable S := measurable_brownianCompactTentShift m T (σ*δ)
  have mV : Measurable V := measurable_fst.prodMk (measurable_snd.add_const _)
  have hRef : R = (ρ.prod γ).map F := map_brownianCompactOneLowerReference_commonMidpoint m σ hT p
  have hw : w ∘ F =ᵐ[ρ.prod γ] (fun z ↦ w₀ z.2) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
      (ae_brownianBlockMidpointPaths_midpointMean m σ hσ.ne' hT p)] with z hz
    have hmid : brownianBlockMidpointMean m hT (F z) =
        (gaussianVectorMean m p.1.1+gaussianVectorMean m p.1.2)/2+σ*z.2 := hz z.2
    simp only [Function.comp_apply,w,brownianCompactMidpointShiftDensity,hmid,add_sub_cancel_left,
      mul_comm σ z.2,mul_div_cancel_right₀ _ hσ.ne',w₀,v]
  have hChart := map_withDensity_comp_eq mF hRef.symm mw (W₀ := w ∘ F) (fun _ ↦ rfl)
  rw [withDensity_congr_ae hw,← prod_withDensity_right mw₀,
    gaussianReal_zero_withDensity_shift hv δ] at hChart
  have hV : (ρ.prod (gaussianReal (-δ) v)).map V = ρ.prod γ := by
    change (ρ.prod (gaussianReal (-δ) v)).map (Prod.map id (fun x : ℝ ↦ x+δ)) = _
    calc
      _ = (ρ.map id).prod ((gaussianReal (-δ) v).map (fun x : ℝ ↦ x+δ)) :=
        (Measure.map_prod_map _ _ measurable_id (measurable_id.add_const δ)).symm
      _ = _ := by rw [Measure.map_id,gaussianReal_map_add_const,neg_add_cancel]
  have hS : S ∘ F = F ∘ V := by
    funext z i
    ext t
    exact congrArg (fun f : C(ℝ≥0,ℝ) ↦ f t.val)
      (blockMidpointPaths_shift_tent m σ T z.1 z.2 δ i).symm
  rw [← hChart,Measure.map_map mS mF,hS,← Measure.map_map mF mV,hV,hRef]


private def compactBridgeBand (m : ℕ) (T : ℝ≥0) (b : C(Iic T,ℝ)) :
    Set (Fin (m+1) → C(Iic T,ℝ)) :=
  {f | (∀ i j : Fin (m+1), i < j → ∀ u : Iic T, f j u < f i u)
    ∧ ∀ (i : Fin (m+1)) (u : Iic T), b u < f i u}

private theorem bandEvent_eq_preimage_compactBridgeBand (m : ℕ) (T : ℝ≥0)
    (p : BrownianCompactOneLowerParameters m T) :
    let q := brownianCompactOneLowerBandParameters m T p
    brownianBridgeBandEvent (n := m+1) T q.2.2.1 q.2.2.2 =
      brownianBridgeWindowRestrict T ⁻¹' compactBridgeBand m T p.2 := by
  intro q
  have hb (j : Fin 1) (u : Iic T) : q.2.2.1 j u.val = p.2 u := by
    change p.2 ⟨min u.val T,min_le_right _ _⟩ = p.2 u
    congr 1
    exact Subtype.ext (min_eq_left u.property)
  ext f
  change ((∀ i j : Fin (m+1), i < j → ∀ u ≤ T, f j u < f i u) ∧
      (∀ (i : Fin (m+1)) (j : Fin 1), ∀ u ≤ T, q.2.2.1 j u < f i u) ∧ _) ↔
    ((∀ i j : Fin (m+1), i < j → ∀ u : Iic T, f j u.val < f i u.val) ∧
      ∀ (i : Fin (m+1)) (u : Iic T), p.2 u < f i u.val)
  constructor
  · intro h
    refine ⟨fun i j hij u ↦ h.1 i j hij u.val u.property,fun i u ↦ ?_⟩
    rw [← hb 0 u]
    exact h.2.1 i 0 u.val u.property
  · intro h
    refine ⟨fun i j hij u hu ↦ h.1 i j hij ⟨u,hu⟩,fun i j u hu ↦ ?_,fun _ j ↦ Fin.elim0 j⟩
    rw [hb j ⟨u,hu⟩]
    exact h.2 i ⟨u,hu⟩

private theorem measurableSet_compactBridgeBand (m : ℕ) (T : ℝ≥0) (b : C(Iic T,ℝ)) :
    MeasurableSet (compactBridgeBand m T b) := by
  let p : BrownianCompactOneLowerParameters m T := (0,b)
  let q := brownianCompactOneLowerBandParameters m T p
  have hB := bandEvent_eq_preimage_compactBridgeBand m T p
  have h : compactBridgeBand m T b = brownianBridgeWindowExtend T ⁻¹'
      brownianBridgeBandEvent (n := m+1) T q.2.2.1 q.2.2.2 := by
    rw [show _ = _ from hB]
    ext f
    change f ∈ compactBridgeBand m T b ↔
      brownianBridgeWindowRestrict T (brownianBridgeWindowExtend T f) ∈ compactBridgeBand m T b
    have he : brownianBridgeWindowRestrict T (brownianBridgeWindowExtend T f) = f := by
      funext i
      ext u
      change f i ⟨min u.val T,min_le_right _ _⟩ = f i u
      congr 1
      exact Subtype.ext (min_eq_left u.property)
    rw [he]
  rw [h]
  exact measurable_brownianBridgeWindowExtend T (measurableSet_brownianBridgeBandEvent T _ _)

private theorem compactHard_eq_cond_compactBridgeBand
    (m : ℕ) {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianCompactOneLowerParameters m T) (hx : StrictAnti p.1.1) (hy : StrictAnti p.1.2)
    (h₀ : p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m))
    (h₁ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m)) :
    let R := (brownianCompactOneLowerReference m σ hT p).map (brownianBridgeWindowRestrict T)
    0 < R (compactBridgeBand m T p.2) ∧
      brownianHardNearestLowerCompactKernel m σ hT p = R[|compactBridgeBand m T p.2] := by
  intro R
  let q := brownianCompactOneLowerBandParameters m T p
  let R₀ := brownianBridgeFamilyReferenceKernel σ hT q
  let B := brownianBridgeBandEvent (n := m+1) T q.2.2.1 q.2.2.2
  let A := compactBridgeBand m T p.2
  let D := brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  have mD : Measurable D := measurable_brownianBridgeWindowRestrict T
  have mA : MeasurableSet A := measurableSet_compactBridgeBand m T p.2
  have hB : B = D ⁻¹' A := bandEvent_eq_preimage_compactBridgeBand m T p
  have hR : R = R₀.map D :=
    congrArg (fun μ ↦ μ.map D) (brownianCompactOneLowerReference_apply m σ hT p)
  have hMass : R A = R₀ B := by rw [hR,Measure.map_apply mD mA,hB]
  have hL (u : ℝ≥0) (hu : u ≤ T) : q.2.2.1 0 u = p.2 ⟨u,hu⟩ := by
    change p.2 ⟨min u T,min_le_right _ _⟩ = p.2 ⟨u,hu⟩
    congr 1
    exact Subtype.ext (min_eq_left hu)
  have hPos : 0 < R₀ B := by
    apply brownianBridgeFamilyReferenceKernel_band_pos_above hσ hT q hx hy
    · intro i j
      rw [Subsingleton.elim j 0,hL 0 zero_le]
      exact h₀.trans_le (hx.antitone (Fin.le_last i))
    · intro i j
      rw [Subsingleton.elim j 0,hL T le_rfl]
      exact h₁.trans_le (hy.antitone (Fin.le_last i))
  refine ⟨hMass ▸ hPos,?_⟩
  have hK := congrArg ProbabilityMeasure.toMeasure
    (brownianHardNearestLowerCompactProbability_eq_map m σ hT p)
  rw [brownianHardNearestLowerCompactProbability_toMeasure,ProbabilityMeasure.toMeasure_map] at hK
  change brownianHardNearestLowerCompactKernel m σ hT p =
    (brownianAvoidingBridgeFamilyKernel σ hT q).map D at hK
  rw [hK,brownianAvoidingBridgeFamilyKernel_eq_cond_reference σ hT q hPos]
  change (R₀[|B]).map D = R[|A]
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,Measure.map_smul _ mD.aemeasurable,hMass,
    hB,← Measure.restrict_map mD mA,hR]

/-- The true hard compact redraw with the tent-shifted wall is exactly
an exponentially reweighted redraw with the original wall followed by
the same common tent shift of the sampled paths. The pins stay fixed. -/
theorem brownianHardNearestLowerCompactKernel_eq_tentShift_withDensity
    (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (δ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianCompactOneLowerParameters m T)
    (hx : StrictAnti p.1.1) (hy : StrictAnti p.1.2)
    (h₀ : p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m))
    (h₁ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m)) :
    let p' : BrownianCompactOneLowerParameters m T :=
      (p.1,p.2+(σ*δ) • (brownianBridgeMidpointTent T).restrict (Iic T))
    let K := brownianHardNearestLowerCompactKernel m σ hT p
    let W := K.withDensity (brownianCompactMidpointShiftDensity m σ δ hT p.1)
    brownianHardNearestLowerCompactKernel m σ hT p' =
      (W univ)⁻¹ • W.map (brownianCompactTentShift m T (σ*δ)) := by
  intro p' K W
  let D := brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  let R := (brownianCompactOneLowerReference m σ hT p).map D
  let R' := (brownianCompactOneLowerReference m σ hT p').map D
  let A := compactBridgeBand m T p.2
  let A' := compactBridgeBand m T p'.2
  let S := brownianCompactTentShift m T (σ*δ)
  let w := brownianCompactMidpointShiftDensity m σ δ hT p.1
  have mS : Measurable S := measurable_brownianCompactTentShift m T (σ*δ)
  have mA' : MeasurableSet A' := measurableSet_compactBridgeBand m T p'.2
  have hR : R' = R := by
    unfold R R'
    rw [brownianCompactOneLowerReference_apply,brownianCompactOneLowerReference_apply,
      brownianBridgeFamilyReferenceKernel_apply_pi,brownianBridgeFamilyReferenceKernel_apply_pi]
    rfl
  have hShift : (R.withDensity w).map S = R :=
    map_withDensity_brownianCompactOneLowerReference_tentShift m hσ δ hT p
  have hPre : S ⁻¹' A' = A := by
    ext f
    simp only [S,A,A',compactBridgeBand,p',mem_preimage,mem_ofPred_eq,brownianCompactTentShift,
      add_apply,add_lt_add_iff_right]
  have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hB₀ : brownianBridgeMidpointTent T 0 = 0 := by
    simp [brownianBridgeMidpointTent]
  have hB₁ : brownianBridgeMidpointTent T T = 0 := by
    simp [brownianBridgeMidpointTent,hT']
  have h₀' : p'.2 ⟨0,mem_Iic.mpr zero_le⟩ < p'.1.1 (Fin.last m) := by
    change p.2 ⟨0,mem_Iic.mpr zero_le⟩+(σ*δ)*brownianBridgeMidpointTent T 0 < _
    rw [hB₀,mul_zero,add_zero]
    exact h₀
  have h₁' : p'.2 ⟨T,le_rfl⟩ < p'.1.2 (Fin.last m) := by
    change p.2 ⟨T,le_rfl⟩+(σ*δ)*brownianBridgeMidpointTent T T < _
    rw [hB₁,mul_zero,add_zero]
    exact h₁
  obtain ⟨hA,hK⟩ := compactHard_eq_cond_compactBridgeBand m hσ hT p hx hy h₀ h₁
  obtain ⟨hA',hK'⟩ := compactHard_eq_cond_compactBridgeBand m hσ hT p' hx hy h₀' h₁'
  change 0 < R A at hA
  change K = R[|A] at hK
  change 0 < R' A' at hA'
  change brownianHardNearestLowerCompactKernel m σ hT p' = R'[|A'] at hK'
  rw [hR] at hA' hK'
  have hMapped : (W.map S) = (R A)⁻¹ • R.restrict A' := by
    change (K.withDensity w).map S = _
    rw [hK,ProbabilityTheory.cond,withDensity_smul_measure _ w,
      Measure.map_smul _ mS.aemeasurable,← restrict_withDensity',
      ← hPre,← Measure.restrict_map mS mA',hShift]
  have hMass : W univ = (R A)⁻¹ * R A' := by
    have h := congrArg (fun ν : Measure (Fin (m+1) → C(Iic T,ℝ)) ↦ ν univ) hMapped
    simpa only [Measure.map_apply mS MeasurableSet.univ,preimage_univ,smul_apply,smul_eq_mul,
      Measure.restrict_apply_univ] using h
  rw [hK',ProbabilityTheory.cond,hMass,hMapped,smul_smul,
    ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inr hA'.ne'),
    inv_inv,mul_right_comm,ENNReal.mul_inv_cancel hA.ne' (measure_ne_top _ _),one_mul]

end HalfSpaceKPZ
