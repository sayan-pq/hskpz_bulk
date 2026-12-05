module

public import HalfSpaceKPZ.Probability.BrownianHardRankedProbeKernel
public import HalfSpaceKPZ.Probability.BrownianSoftBlockMidpointReference
import HalfSpaceKPZ.Probability.GaussianMoment
import HalfSpaceKPZ.Probability.BrownianOneSidedBridgePositivity

/-! # The common midpoint under hard mutual order alone -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private abbrev Window (m : ℕ) (T : ℝ≥0) := Fin (m+1) → C(Iic T,ℝ)

/-- Empirical midpoint height of a compact bridge block. -/
@[expose] def brownianBlockMidpointMean (m : ℕ) {T : ℝ≥0} (hT : 0 < T) (f : Fin (m+1) → C(Iic T,ℝ)) : ℝ :=
  gaussianVectorMean m (fun i ↦ f i ⟨T/2,(div_lt_self hT (by norm_num)).le⟩)

theorem measurable_brownianBlockMidpointMean (m : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    Measurable (brownianBlockMidpointMean m hT) :=
  (continuous_gaussianVectorMean m).measurable.comp (Measurable.of_eval fun _ ↦
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _))

private def orderedWindow (m : ℕ) (T : ℝ≥0) : Set (Window m T) :=
  {q | ∀ i j : Fin (m+1), i < j → ∀ s : Iic T, q j s < q i s}

private theorem measurableSet_orderedWindow (m : ℕ) (T : ℝ≥0) :
    MeasurableSet (orderedWindow m T) := by
  let A := brownianBridgeBandEvent (n := m+1) T (Fin.elim0 : BrownianBridgeFamily 0)
    (Fin.elim0 : BrownianBridgeFamily 0)
  have mA : MeasurableSet A := measurableSet_brownianBridgeBandEvent T _ _
  have hA : orderedWindow m T = brownianBridgeWindowExtend T ⁻¹' A := by
    ext q
    constructor
    · intro hq
      refine ⟨fun i j hij s hs ↦ ?_,fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩
      have hs' := hq i j hij ⟨s,hs⟩
      change q j ⟨min s T,min_le_right _ _⟩ < q i ⟨min s T,min_le_right _ _⟩
      simpa only [min_eq_left hs] using hs'
    · intro hq i j hij s
      have hs := hq.1 i j hij s s.property
      change q j ⟨min s.val T,min_le_right _ _⟩ < q i ⟨min s.val T,min_le_right _ _⟩ at hs
      have he : (⟨min s.val T,min_le_right _ _⟩ : Iic T) = s :=
        Subtype.ext (min_eq_left s.property)
      rwa [he] at hs
  rw [hA]
  exact measurable_brownianBridgeWindowExtend T mA

private theorem preimage_orderedWindow_commonMidpoint (m : ℕ) (σ : ℝ) (T : ℝ≥0) :
    (brownianBridgeWindowRestrict T ∘ brownianBlockMidpointPaths m σ T) ⁻¹' orderedWindow m T =
      ((fun r : BrownianBlockMidpointResidual m ↦
        brownianBridgeWindowRestrict T (brownianBlockMidpointPaths m σ T (r,0))) ⁻¹'
          orderedWindow m T) ×ˢ univ := by
  ext z
  rcases z with ⟨r,x⟩
  suffices (∀ i j : Fin (m+1), i < j → ∀ s : Iic T,
      brownianBlockMidpointPaths m σ T (r,x) j s < brownianBlockMidpointPaths m σ T (r,x) i s) ↔
      ∀ i j : Fin (m+1), i < j → ∀ s : Iic T,
        brownianBlockMidpointPaths m σ T (r,0) j s < brownianBlockMidpointPaths m σ T (r,0) i s by
    exact this.trans (by simp only [mem_prod,mem_univ,and_true]; rfl)
  have hShift (i : Fin (m+1)) := blockMidpointPaths_shift_tent m σ T r 0 x i
  simp only [zero_add] at hShift
  constructor <;> intro h i j hij s
  · have hs := h i j hij s
    rw [hShift j,hShift i] at hs
    exact (add_lt_add_iff_right _).mp hs
  · rw [hShift j,hShift i]
    exact (add_lt_add_iff_right _).mpr (h i j hij s)

/-- Conditioning on mutual hard order leaves the common empirical
midpoint Gaussian with the original variance and the pinned mean chord. -/
private theorem map_brownianMutualOrderReference_midpointMean (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1))
    (hx : StrictAnti p.1) (hy : StrictAnti p.2) :
    let a : BrownianBridgeBandParameters (m+1) 0 0 := (p.1,p.2,Fin.elim0,Fin.elim0)
    let A := brownianBridgeBandEvent T (Fin.elim0 : BrownianBridgeFamily 0)
      (Fin.elim0 : BrownianBridgeFamily 0)
    let R := brownianBridgeFamilyReferenceKernel σ hT a
    ((R[|A]).map (brownianBridgeWindowRestrict T)).map (brownianBlockMidpointMean m hT) =
      (gaussianReal 0 ((T/4)/((m:ℝ≥0)+1))).map
        (fun x : ℝ ↦ (gaussianVectorMean m p.1+gaussianVectorMean m p.2)/2+σ*x) := by
  let p₀ : BrownianCompactOneLowerParameters m T := (p,0)
  intro a A R
  let O := orderedWindow m T
  let D : BrownianBridgeFamily (m+1) → Window m T := brownianBridgeWindowRestrict T
  let ρ := brownianBlockMidpointResidualMeasure m σ T p₀
  let γ := gaussianReal 0 ((T/4)/((m:ℝ≥0)+1))
  let F := D ∘ brownianBlockMidpointPaths m σ T
  let O₀ := (fun r : BrownianBlockMidpointResidual m ↦ F (r,0)) ⁻¹' O
  let M := brownianBlockMidpointMean m hT
  let L (x : ℝ) := (gaussianVectorMean m p.1+gaussianVectorMean m p.2)/2+σ*x
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_brownianBlockMidpointResidualMeasure m σ T p₀
  have hAR : 0 < R A := brownianReferenceKernel_mutualOrder_pos m hσ hT p hx hy
  have hR : R = brownianCompactOneLowerReference m σ hT p₀ := by
    unfold R
    rw [brownianCompactOneLowerReference_apply,brownianBridgeFamilyReferenceKernel_apply_pi,
      brownianBridgeFamilyReferenceKernel_apply_pi]
    rfl
  have hChart : R.map D = (ρ.prod γ).map F := by
    rw [hR]
    exact map_brownianCompactOneLowerReference_commonMidpoint m σ hT p₀
  have hA : A = D ⁻¹' O := by
    ext f
    constructor
    · exact fun h i j hij s ↦ h.1 i j hij s s.property
    · exact fun h ↦ ⟨fun i j hij s hs ↦ h i j hij ⟨s,hs⟩,fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩
  have mD : Measurable D := measurable_brownianBridgeWindowRestrict T
  have mF : Measurable F := mD.comp (measurable_brownianBlockMidpointPaths m σ T)
  have mM : Measurable M := measurable_brownianBlockMidpointMean m hT
  have mL : Measurable L := by fun_prop
  have mO := measurableSet_orderedWindow m T
  have mO₀ : MeasurableSet O₀ := mO.preimage (mF.comp (measurable_id.prodMk measurable_const))
  have hProd : F ⁻¹' O = O₀ ×ˢ univ := preimage_orderedWindow_commonMidpoint m σ T
  have hMass : R A = ρ O₀ := by
    rw [hA,← Measure.map_apply mD mO,hChart,Measure.map_apply mF mO,hProd,Measure.prod_prod,measure_univ,mul_one]
  have hM : (fun z : BrownianBlockMidpointResidual m × ℝ ↦ M (F z)) =ᵐ[ρ.prod γ] fun z ↦ L z.2 := by
    have hAE := ae_brownianBlockMidpointPaths_midpointMean m σ hσ.ne' hT p₀
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hAE] with z hz
    exact hz z.2
  ext V mV
  change ((R[|A]).map D).map M V = γ.map L V
  have mA : MeasurableSet A := hA.symm ▸ mO.preimage mD
  rw [Measure.map_map mM mD,Measure.map_apply (mM.comp mD) mV,cond_apply mA,Measure.map_apply mL mV]
  rw [hA,preimage_comp,← preimage_inter,← Measure.map_apply mD (mO.inter (mV.preimage mM)),hChart,
    Measure.map_apply mF (mO.inter (mV.preimage mM)),preimage_inter,hProd]
  have hEvent : F ⁻¹' (M ⁻¹' V) =ᵐ[ρ.prod γ] univ ×ˢ (L ⁻¹' V) := by
    filter_upwards [hM] with z hz
    simp only [mem_preimage,mem_prod,mem_univ,true_and]
    rw [← hz]
  have hEvent' : (O₀ ×ˢ (univ : Set ℝ)) ∩ F ⁻¹' (M ⁻¹' V) =ᵐ[ρ.prod γ] O₀ ×ˢ (L ⁻¹' V) := by
    filter_upwards [hEvent] with z hz
    simp only [mem_inter_iff,mem_prod,mem_univ,and_true,true_and] at hz ⊢
    exact and_congr Iff.rfl hz
  rw [measure_congr hEvent']
  have hPos : ρ O₀ ≠ 0 := by rw [← hMass]; exact hAR.ne'
  rw [show R (D ⁻¹' O) = ρ O₀ from hA ▸ hMass, Measure.prod_prod,← mul_assoc,
    ENNReal.inv_mul_cancel hPos (measure_ne_top _ _),one_mul]


private theorem gaussianVectorMean_ge_of_forall_ge (m : ℕ) (x : Fin (m+1) → ℝ) {b : ℝ}
    (hb : ∀ i, b ≤ x i) : b ≤ gaussianVectorMean m x := by
  have hN : 0 < (m:ℝ)+1 := by positivity
  unfold gaussianVectorMean
  apply (le_div_iff₀ hN).2
  calc
    b*((m:ℝ)+1) = ∑ _ : Fin (m+1), b := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hb i

private theorem measure_all_midpointAbove_le_of_map_mean (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (ν : Measure (Window m T)) (a b : ℝ)
    (h : ν.map (brownianBlockMidpointMean m hT) =
      (gaussianReal 0 ((T/4)/((m:ℝ≥0)+1))).map (fun x : ℝ ↦ a+σ*x)) (hGap : a < b) :
    ν {q | ∀ i : Fin (m+1), b ≤ q i ⟨T/2,(div_lt_self hT (by norm_num)).le⟩} ≤
      ENNReal.ofReal (((((T/4)/((m:ℝ≥0)+1):ℝ≥0):ℝ)^2*gaussianFourthMoment) / ((b-a)/σ)^4) := by
  let v : ℝ≥0 := (T/4)/((m:ℝ≥0)+1)
  let γ := gaussianReal 0 v
  let M := brownianBlockMidpointMean m hT
  let L (x : ℝ) := a+σ*x
  have mL : Measurable L := by fun_prop
  have mM : Measurable M := measurable_brownianBlockMidpointMean m hT
  have hSub : {q : Window m T | ∀ i : Fin (m+1), b ≤ q i ⟨T/2,(div_lt_self hT (by norm_num)).le⟩} ⊆
      M ⁻¹' Ici b := fun q hq ↦ gaussianVectorMean_ge_of_forall_ge m _ hq
  have hLow : L ⁻¹' Ici b ⊆ {x : ℝ | (b-a)/σ ≤ |(id : ℝ → ℝ) x|} := by
    intro x hx
    change b ≤ a+σ*x at hx
    exact ((div_le_iff₀ hσ).2 (by linarith only [hx] : b-a ≤ x*σ)).trans (le_abs_self x)
  have hGauss : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) γ :=
    ⟨aemeasurable_id,Measure.map_id⟩
  refine (measure_mono hSub).trans ?_
  rw [← Measure.map_apply mM measurableSet_Ici,h,Measure.map_apply mL measurableSet_Ici]
  exact (measure_mono hLow).trans (measure_abs_ge_of_hasLaw_gaussianReal hGauss
    (div_pos (sub_pos.mpr hGap) hσ))


private theorem measure_all_midpointAbove_le_parabolic_gap_of_map_mean (m : ℕ)
    {R : ℝ≥0} (hR : 0 < R) (hT : 0 < 2*R) (ν : Measure (Window m (2*R))) (a b : ℝ)
    (h : ν.map (brownianBlockMidpointMean m hT) =
      (gaussianReal 0 (((2*R)/4)/((m:ℝ≥0)+1))).map (fun x : ℝ ↦ a+Real.sqrt 2*x))
    (hGap : (R:ℝ)^2/4 ≤ b-a) :
    ν {q | ∀ i : Fin (m+1), b ≤ q i ⟨(2*R)/2,(div_lt_self hT (by norm_num)).le⟩} ≤
      ENNReal.ofReal (256*gaussianFourthMoment / (((m:ℝ)+1)^2*(R:ℝ)^6)) := by
  have hr : 0 < (R:ℝ) := hR
  have hσ : 0 < Real.sqrt (2:ℝ) := by positivity
  have hGap₀ : a < b := sub_pos.mp ((show 0 < (R:ℝ)^2/4 by positivity).trans_le hGap)
  refine (measure_all_midpointAbove_le_of_map_mean m hσ hT ν a b h hGap₀).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (((R:ℝ)/2/((m:ℝ)+1))^2*gaussianFourthMoment)/(((R:ℝ)^2/4)/Real.sqrt 2)^4 := by
      have hV : ((((2*R)/4)/((m:ℝ≥0)+1):ℝ≥0):ℝ) = (R:ℝ)/2/((m:ℝ)+1) := by
        push_cast
        ring
      rw [hV]
      have hDen := div_le_div_of_nonneg_right hGap hσ.le
      gcongr
      exact mul_nonneg (sq_nonneg _) gaussianFourthMoment_nonneg
    _ = _ := by
      have hDen : (Real.sqrt (2:ℝ))^4 = 4 := by
        rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
        norm_num
      simp only [div_pow,hDen]
      have hm : (m:ℝ)+1 ≠ 0 := by positivity
      field_simp [hr.ne',hm]
      ring


/-- Conditioning on mutual hard order leaves the empirical midpoint
Gaussian with the same mean and variance as under independent bridges. -/
theorem map_brownianMutualOrderCompactKernel_midpointMean (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1))
    (hx : StrictAnti p.1) (hy : StrictAnti p.2) :
    (brownianMutualOrderCompactKernel m σ hT p).map (brownianBlockMidpointMean m hT) =
      (gaussianReal 0 ((T/4)/((m:ℝ≥0)+1))).map
        (fun x : ℝ ↦ (gaussianVectorMean m p.1+gaussianVectorMean m p.2)/2+σ*x) := by
  rw [brownianMutualOrderCompactKernel_apply,
    brownianAvoidingBridgeFamilyKernel_eq_cond_reference σ hT _
      (brownianReferenceKernel_mutualOrder_pos m hσ hT p hx hy)]
  exact map_brownianMutualOrderReference_midpointMean m hσ hT p hx hy

/-- Midpoint inequality necessary for avoidance of a lower wall. -/
@[expose] def brownianBlockAllMidpointAbove (m : ℕ) {T : ℝ≥0} (hT : 0 < T) (b : ℝ) :
    Set (Fin (m+1) → C(Iic T,ℝ)) :=
  {q | ∀ i : Fin (m+1), b ≤ q i ⟨T/2,(div_lt_self hT (by norm_num)).le⟩}

/-- A quadratic gap above the pinned mean chord makes simultaneous
midpoint clearance rare under the order-only reference. -/
theorem brownianMutualOrderCompactKernel_midpointAbove_le_parabolic_gap (m : ℕ)
    {R : ℝ≥0} (hR : 0 < R) (hT : 0 < 2*R) (p : BrownianBridgeEndpointPair (m+1))
    (hx : StrictAnti p.1) (hy : StrictAnti p.2) (b : ℝ)
    (hGap : (R:ℝ)^2/4 ≤ b-(gaussianVectorMean m p.1+gaussianVectorMean m p.2)/2) :
    brownianMutualOrderCompactKernel m (Real.sqrt 2) hT p (brownianBlockAllMidpointAbove m hT b) ≤
      ENNReal.ofReal (256*gaussianFourthMoment / (((m:ℝ)+1)^2*(R:ℝ)^6)) :=
  measure_all_midpointAbove_le_parabolic_gap_of_map_mean m hR hT _ _ b
    (map_brownianMutualOrderCompactKernel_midpointMean m (by positivity) hT p hx hy) hGap

/-- With compatible pins the true hard redraw clears the actual midpoint
wall almost surely, even when the mutual-order-only probability is tiny. -/
theorem brownianHardNearestLowerCompactKernel_midpointAbove_wall_eq_one (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (p : BrownianCompactOneLowerParameters m T)
    (hx : StrictAnti p.1.1) (hy : StrictAnti p.1.2)
    (h₀ : p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m))
    (h₁ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m)) :
    brownianHardNearestLowerCompactKernel m σ hT p
      (brownianBlockAllMidpointAbove m hT (p.2 ⟨T/2,(div_lt_self hT (by norm_num)).le⟩)) = 1 := by
  let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  let S := brownianBlockAllMidpointAbove m hT (p.2 s)
  let q := brownianCompactOneLowerBandParameters m T p
  let A := brownianBridgeBandEvent (n := m+1) T q.2.2.1 q.2.2.2
  let R := brownianBridgeFamilyReferenceKernel σ hT q
  let D : BrownianBridgeFamily (m+1) → Window m T := brownianBridgeWindowRestrict T
  have mD : Measurable D := measurable_brownianBridgeWindowRestrict T
  have mS : MeasurableSet S := by
    rw [show S = ⋂ i : Fin (m+1), {g : Window m T | p.2 s ≤ g i s} by ext g; simp [S,brownianBlockAllMidpointAbove,s]]
    exact (isClosed_iInter fun i : Fin (m+1) ↦ isClosed_le continuous_const
      ((continuous_eval_const s).comp (continuous_apply i))).measurableSet
  have hExt (u : Iic T) : q.2.2.1 0 u.val = p.2 u := by
    change p.2 ⟨min u.val T,min_le_right _ _⟩ = p.2 u
    congr 1
    exact Subtype.ext (min_eq_left u.property)
  have hA : 0 < R A := by
    apply brownianBridgeFamilyReferenceKernel_band_pos_above hσ hT q hx hy
    · intro i j
      rw [Subsingleton.elim j 0,hExt ⟨0,mem_Iic.mpr zero_le⟩]
      exact h₀.trans_le (hx.antitone (Fin.le_last i))
    · intro i j
      rw [Subsingleton.elim j 0,hExt ⟨T,le_rfl⟩]
      exact h₁.trans_le (hy.antitone (Fin.le_last i))
  have hLaw := congrArg ProbabilityMeasure.toMeasure
    (brownianHardNearestLowerCompactProbability_eq_map m σ hT p)
  rw [brownianHardNearestLowerCompactProbability_toMeasure,ProbabilityMeasure.toMeasure_map] at hLaw
  change brownianHardNearestLowerCompactKernel m σ hT p = (brownianAvoidingBridgeFamilyKernel σ hT q).map D at hLaw
  change brownianHardNearestLowerCompactKernel m σ hT p S = 1
  rw [hLaw,brownianAvoidingBridgeFamilyKernel_eq_cond_reference σ hT q hA,Measure.map_apply mD mS]
  let _ : IsProbabilityMeasure (R[|A]) := cond_isProbabilityMeasure hA.ne'
  refine le_antisymm prob_le_one ?_
  have hSub : A ⊆ D ⁻¹' S := by
    intro g hg i
    have h := hg.2.1 i 0 s.val s.property
    rw [hExt s] at h
    exact h.le
  exact (cond_apply_self hA.ne' (measure_ne_top _ _)).symm.le.trans (measure_mono hSub)

end HalfSpaceKPZ
