module

public import HalfSpaceKPZ.Probability.BrownianHardScalarKernel
public import HalfSpaceKPZ.Probability.BrownianOrderedShrinkingProbe
import HalfSpaceKPZ.Probability.BrownianOneSidedBridgePositivity

/-! # The normalized bottom probe for general hard bridge blocks -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- The lowest curve of the compact block dips below the threshold. -/
@[expose] def brownianCompactBottomDip (m : ℕ) (T : ℝ≥0) (r : ℝ) :
    Set (Fin (m+1) → C(Iic T,ℝ)) :=
  {f | ∃ u : Iic T, f (Fin.last m) u < r}

theorem measurableSet_brownianCompactBottomDip (m : ℕ) (T : ℝ≥0) (r : ℝ) :
    MeasurableSet (brownianCompactBottomDip m T r) := by
  classical
  rw [show brownianCompactBottomDip m T r = ⋃ u : Iic T, {f | f (Fin.last m) u < r} by
    ext f; simp [brownianCompactBottomDip]]
  exact (isOpen_iUnion fun u ↦ isOpen_lt
    ((continuous_eval_const u).comp (continuous_apply (Fin.last m))) continuous_const).measurableSet

theorem brownianAvoidingBridgeFamilyKernel_eq_cond_reference {n l u : ℕ} (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters n l u)
    (hA : 0 < brownianBridgeFamilyReferenceKernel σ hT p
      (brownianBridgeBandEvent T p.2.2.1 p.2.2.2)) :
    brownianAvoidingBridgeFamilyKernel σ hT p =
      (brownianBridgeFamilyReferenceKernel σ hT p)[|brownianBridgeBandEvent T p.2.2.1 p.2.2.2] := by
  unfold brownianAvoidingBridgeFamilyKernel brownianAvoidingBridgeFamilyLaw ProbabilityTheory.cond
  change (if _ = 0 then _ else _) = _
  rw [ite_eq_right hA.ne']

private theorem map_brownianAvoidingBridgeFamilyKernel_eq_cond_driver {m l u : ℕ} (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters (m+1) l u)
    (hA : 0 < brownianBridgeFamilyReferenceKernel σ hT p
      (brownianBridgeBandEvent T p.2.2.1 p.2.2.2)) :
    let F (q : BrownianBridgeFamily (m+1)) (i : Fin (m+1)) :=
      scaledBrownianBridgePath σ T (p.1 i) (p.2.1 i) (q i)
    let P := Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)
    let A := brownianBridgeBandEvent T p.2.2.1 p.2.2.2
    brownianAvoidingBridgeFamilyKernel σ hT p = (P[|F ⁻¹' A]).map F := by
  let F (q : BrownianBridgeFamily (m+1)) (i : Fin (m+1)) :=
    scaledBrownianBridgePath σ T (p.1 i) (p.2.1 i) (q i)
  let P := Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)
  let A := brownianBridgeBandEvent (n := m+1) T p.2.2.1 p.2.2.2
  let R := brownianBridgeFamilyReferenceKernel σ hT p
  have mF : Measurable F := Measurable.of_eval fun i ↦
    ((measurable_brownianBridgePath _ _ _).const_smul σ).comp (measurable_pi_apply i)
  have mA : MeasurableSet A := measurableSet_brownianBridgeBandEvent T _ _
  have hR : R = P.map F := brownianBridgeFamilyReferenceKernel_apply σ hT p
  change brownianAvoidingBridgeFamilyKernel σ hT p = (P[|F ⁻¹' A]).map F
  ext V mV
  rw [Measure.map_apply mF mV, cond_apply (mA.preimage mF)]
  change (if R A = 0 then R else (R A)⁻¹ • R.restrict A) V = _
  rw [ite_eq_right hA.ne', smul_apply,smul_eq_mul, Measure.restrict_apply mV, hR,
    Measure.map_apply mF mA,Measure.map_apply mF (mV.inter mA), preimage_inter,
    inter_comm (F ⁻¹' V)]

/-- The compact hard Gibbs bottom dip is the corresponding event on the
independent drivers conditioned on mutual order and on lower-wall avoidance. -/
theorem brownianHardNearestLowerCompactKernel_ranked_dip (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ))
    (hx : StrictAnti p.1.1) (hy : StrictAnti p.1.2)
    (h₀ : p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m))
    (h₁ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m)) (r : ℝ) :
    let P := Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)
    let k := Fin.last m
    let O := brownianReferenceDriversOrdered m σ T p.1.1 p.1.2
    let lower := brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0
    let L := (fun w : BrownianBridgeFamily (m+1) ↦ w k) ⁻¹'
      (brownianBridgeCrossesLower σ T (p.1.1 k) (p.1.2 k) lower)ᶜ
    let D := (fun w : BrownianBridgeFamily (m+1) ↦ w k) ⁻¹'
      brownianBridgeDip σ T (p.1.1 k) (p.1.2 k) r
    brownianHardNearestLowerCompactKernel m σ hT p (brownianCompactBottomDip m T r) = P[D | O ∩ L] := by
  let q := brownianCompactOneLowerBandParameters m T p
  let k := Fin.last m
  let F (w : BrownianBridgeFamily (m+1)) (i : Fin (m+1)) :=
    scaledBrownianBridgePath σ T (p.1.1 i) (p.1.2 i) (w i)
  let P := Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)
  let A := brownianBridgeBandEvent (n := m+1) T q.2.2.1 q.2.2.2
  let lower := q.2.2.1 0
  let L := (fun w : BrownianBridgeFamily (m+1) ↦ w k) ⁻¹'
    (brownianBridgeCrossesLower σ T (p.1.1 k) (p.1.2 k) lower)ᶜ
  let O := brownianReferenceDriversOrdered m σ T p.1.1 p.1.2
  let D := (fun w : BrownianBridgeFamily (m+1) ↦ w k) ⁻¹'
    brownianBridgeDip σ T (p.1.1 k) (p.1.2 k) r
  let V := brownianCompactBottomDip m T r
  let ρ := brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  have hL (v : ℝ≥0) (hv : v ≤ T) : lower v = p.2 ⟨v,hv⟩ := by
    change p.2 ⟨min v T,_⟩ = p.2 ⟨v,hv⟩
    congr 1
    exact Subtype.ext (min_eq_left hv)
  have hL₀ : lower 0 < p.1.1 k := (hL 0 zero_le).trans_lt h₀
  have hL₁ : lower T < p.1.2 k := (hL T le_rfl).trans_lt h₁
  have hA : 0 < brownianBridgeFamilyReferenceKernel σ hT q A := by
    apply brownianBridgeFamilyReferenceKernel_band_pos_above hσ hT q hx hy
    · intro i j
      rw [Subsingleton.elim j 0]
      exact hL₀.trans_le (hx.antitone (Fin.le_last i))
    · intro i j
      rw [Subsingleton.elim j 0]
      exact hL₁.trans_le (hy.antitone (Fin.le_last i))
  have hStrict : ∀ᵐ w ∂P, w ∈ L ↔ ∀ u ≤ T, lower u < F w k u := by
    have hLaw : HasLaw (fun w : BrownianBridgeFamily (m+1) ↦ w k) brownianPathLaw P := by
      refine ⟨(measurable_pi_apply k).aemeasurable,?_⟩
      unfold P
      rw [Measure.pi_map_eval]
      simp
    have h := ae_scaledBridge_avoidsLower_iff_strict hσ hT lower hL₀ hL₁
    rw [← hLaw.map_eq] at h
    exact ae_of_ae_map hLaw.aemeasurable h
  have hAccept : F ⁻¹' A =ᵐ[P] O ∩ L := by
    filter_upwards [hStrict] with w hw
    have hOne : F w ∈ A ↔ w ∈ O ∧ ∀ u ≤ T, lower u < F w k u := by
      constructor
      · intro h
        exact ⟨h.1,h.2.1 k 0⟩
      · intro h
        refine ⟨h.1, ?_, fun _ j ↦ Fin.elim0 j⟩
        intro i j u hu
        rw [Subsingleton.elim j 0]
        by_cases hi : i = k
        · rw [hi]
          exact h.2 u hu
        · exact (h.2 u hu).trans (h.1 i k (lt_of_le_of_ne (Fin.le_last i) hi) u hu)
    exact hOne.trans (and_congr Iff.rfl hw.symm)
  have mF : Measurable F := Measurable.of_eval fun i ↦
    ((measurable_brownianBridgePath _ _ _).const_smul σ).comp (measurable_pi_apply i)
  have mA : MeasurableSet A := measurableSet_brownianBridgeBandEvent T _ _
  have mV := measurableSet_brownianCompactBottomDip m T r
  have mρ := measurable_brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  have hK := congrArg ProbabilityMeasure.toMeasure (brownianHardNearestLowerCompactProbability_eq_map m σ hT p)
  rw [brownianHardNearestLowerCompactProbability_toMeasure, ProbabilityMeasure.toMeasure_map] at hK
  have hRef := map_brownianAvoidingBridgeFamilyKernel_eq_cond_driver σ hT q hA
  change brownianAvoidingBridgeFamilyKernel σ hT q = (P[|F ⁻¹' A]).map F at hRef
  change brownianHardNearestLowerCompactKernel m σ hT p = (brownianAvoidingBridgeFamilyKernel σ hT q).map ρ at hK
  change brownianHardNearestLowerCompactKernel m σ hT p V = P[D | O ∩ L]
  rw [hK,hRef,Measure.map_map mρ mF,Measure.map_apply (mρ.comp mF) mV]
  have hD : (ρ ∘ F) ⁻¹' V = D := by
    ext w
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u,u.property,hu⟩
    · rintro ⟨u,hu,hr⟩
      exact ⟨⟨u,hu⟩,hr⟩
  have mOL : MeasurableSet (O ∩ L) :=
    (measurableSet_brownianReferenceDriversOrdered m σ T p.1.1 p.1.2).inter
      ((measurableSet_brownianBridgeCrossesLower σ T (p.1.1 k) (p.1.2 k) lower).compl.preimage
        (measurable_pi_apply k))
  rw [hD,cond_apply (mA.preimage mF),cond_apply mOL,measure_congr hAccept]
  have hAD : P (F ⁻¹' A ∩ D) = P ((O ∩ L) ∩ D) := by
    apply measure_congr
    filter_upwards [hAccept] with w hw
    exact and_congr hw Iff.rfl
  rw [hAD]

/-- The compact reference resampling is conditioned only on mutual order. -/
def brownianMutualOrderCompactKernel (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (BrownianBridgeEndpointPair (m+1)) (Fin (m+1) → C(Iic T,ℝ)) :=
  ((brownianAvoidingBridgeFamilyKernel (n := m+1) (l := 0) (u := 0) σ hT).comap
    (fun p ↦ (p.1,p.2,Fin.elim0,Fin.elim0))
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).map
      (brownianBridgeWindowRestrict T)

theorem brownianMutualOrderCompactKernel_apply (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeEndpointPair (m+1)) :
    brownianMutualOrderCompactKernel m σ hT p =
      (brownianAvoidingBridgeFamilyKernel σ hT (p.1,p.2,Fin.elim0,Fin.elim0)).map
        (brownianBridgeWindowRestrict T) := by
  rw [brownianMutualOrderCompactKernel,Kernel.map_apply _
    (measurable_brownianBridgeWindowRestrict T),Kernel.comap_apply]

/-- Strictly ordered endpoint vectors give positive mass to mutual order. -/
theorem brownianReferenceKernel_mutualOrder_pos (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1))
    (hx : StrictAnti p.1) (hy : StrictAnti p.2) :
    0 < brownianBridgeFamilyReferenceKernel σ hT
      ((p.1,p.2,Fin.elim0,Fin.elim0) : BrownianBridgeBandParameters (m+1) 0 0)
      (brownianBridgeBandEvent T (Fin.elim0 : BrownianBridgeFamily 0)
        (Fin.elim0 : BrownianBridgeFamily 0)) := by
  let g (i : Fin (m+1)) : C(ℝ≥0,ℝ) :=
    ⟨fun v ↦ (1-(v:ℝ)/(T:ℝ))*p.1 i+((v:ℝ)/(T:ℝ))*p.2 i,by fun_prop⟩
  have hTR : 0 < (T:ℝ) := hT
  apply brownianBridgeFamilyReferenceKernel_band_pos_of_template hσ hT _ g
  · intro i
    simp [g]
  · intro i
    simp [g,hTR.ne']
  · refine ⟨?_,fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩
    intro i j hij v hv
    let θ := (v:ℝ)/(T:ℝ)
    have hθ₀ : 0 ≤ θ := div_nonneg v.property hTR.le
    have hθ₁ : θ ≤ 1 := (div_le_one hTR).mpr hv
    change (1-θ)*p.1 j+θ*p.2 j < (1-θ)*p.1 i+θ*p.2 i
    by_cases hp : 0 < θ
    · nlinarith [mul_nonneg (sub_nonneg.mpr hθ₁) (sub_nonneg.mpr (hx hij).le),
        mul_pos hp (sub_pos.mpr (hy hij))]
    · have hθ : θ = 0 := le_antisymm (le_of_not_gt hp) hθ₀
      simpa [hθ] using hx hij

theorem brownianMutualOrderCompactKernel_ranked_dip (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1))
    (hx : StrictAnti p.1) (hy : StrictAnti p.2) (r : ℝ) :
    let P := Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)
    let k := Fin.last m
    let O := brownianReferenceDriversOrdered m σ T p.1 p.2
    let D := (fun w : BrownianBridgeFamily (m+1) ↦ w k) ⁻¹' brownianBridgeDip σ T (p.1 k) (p.2 k) r
    brownianMutualOrderCompactKernel m σ hT p (brownianCompactBottomDip m T r) = P[D | O] := by
  let q : BrownianBridgeBandParameters (m+1) 0 0 := (p.1,p.2,Fin.elim0,Fin.elim0)
  let F (w : BrownianBridgeFamily (m+1)) (i : Fin (m+1)) :=
    scaledBrownianBridgePath σ T (p.1 i) (p.2 i) (w i)
  let P := Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)
  let A := brownianBridgeBandEvent (n := m+1) T q.2.2.1 q.2.2.2
  let O := brownianReferenceDriversOrdered m σ T p.1 p.2
  let D := (fun w : BrownianBridgeFamily (m+1) ↦ w (Fin.last m)) ⁻¹'
    brownianBridgeDip σ T (p.1 (Fin.last m)) (p.2 (Fin.last m)) r
  let V := brownianCompactBottomDip m T r
  let ρ := brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  have hA : 0 < brownianBridgeFamilyReferenceKernel σ hT q A :=
    brownianReferenceKernel_mutualOrder_pos m hσ hT p hx hy
  have mF : Measurable F := Measurable.of_eval fun i ↦
    ((measurable_brownianBridgePath _ _ _).const_smul σ).comp (measurable_pi_apply i)
  have mρ := measurable_brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  have hRef := map_brownianAvoidingBridgeFamilyKernel_eq_cond_driver σ hT q hA
  change brownianAvoidingBridgeFamilyKernel σ hT q = (P[|F ⁻¹' A]).map F at hRef
  have hO : F ⁻¹' A = O := by
    ext w
    simp [A,q,F,O,brownianBridgeBandEvent,brownianReferenceDriversOrdered]
  have hD : (ρ ∘ F) ⁻¹' V = D := by
    ext w
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u,u.property,hu⟩
    · rintro ⟨u,hu,hr⟩
      exact ⟨⟨u,hu⟩,hr⟩
  change brownianMutualOrderCompactKernel m σ hT p V = P[D | O]
  rw [brownianMutualOrderCompactKernel_apply,show
      (p.1,p.2,Fin.elim0,Fin.elim0) = q from rfl,
    hRef,Measure.map_map mρ mF,Measure.map_apply (mρ.comp mF)
      (measurableSet_brownianCompactBottomDip m T r),hD,hO]

/-- The mutual-order reference exactly gives the conditional bottom dip of the
unrestricted family. Its value depends on the endpoint vectors alone. -/
theorem brownianMutualOrderCompactKernel_ranked_dip_reference (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1))
    (hx : StrictAnti p.1) (hy : StrictAnti p.2) (r : ℝ) :
    let ν := brownianBridgeFamilyReferenceKernel σ hT
      ((p.1,p.2,Fin.elim0,Fin.elim0) : BrownianBridgeBandParameters (m+1) 0 0)
    let O := brownianBridgeBandEvent T (Fin.elim0 : BrownianBridgeFamily 0)
      (Fin.elim0 : BrownianBridgeFamily 0)
    let D : Set (BrownianBridgeFamily (m+1)) := {f | ∃ t ≤ T, f (Fin.last m) t < r}
    brownianMutualOrderCompactKernel m σ hT p (brownianCompactBottomDip m T r) = ν[D | O] := by
  dsimp only
  rw [brownianMutualOrderCompactKernel_apply,brownianAvoidingBridgeFamilyKernel_eq_cond_reference σ hT _
    (brownianReferenceKernel_mutualOrder_pos m hσ hT p hx hy),
    Measure.map_apply (measurable_brownianBridgeWindowRestrict T)
      (measurableSet_brownianCompactBottomDip m T r)]
  congr 1
  ext w
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,u.property,hu⟩
  · rintro ⟨u,hu,hr⟩
    exact ⟨⟨u,hu⟩,hr⟩

/-- Under strictly compatible endpoint data, the hard Gibbs dip is the
conditional dip of the unrestricted family above the given wall. -/
theorem brownianHardNearestLowerCompactKernel_ranked_dip_reference (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ))
    (hx : StrictAnti p.1.1) (hy : StrictAnti p.1.2)
    (h₀ : p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m))
    (h₁ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m)) (r : ℝ) :
    let q := brownianCompactOneLowerBandParameters m T p
    let ν := brownianBridgeFamilyReferenceKernel σ hT q
    let A := brownianBridgeBandEvent T q.2.2.1 q.2.2.2
    let D : Set (BrownianBridgeFamily (m+1)) := {f | ∃ t ≤ T, f (Fin.last m) t < r}
    brownianHardNearestLowerCompactKernel m σ hT p (brownianCompactBottomDip m T r) = ν[D | A] := by
  let q := brownianCompactOneLowerBandParameters m T p
  let ν := brownianBridgeFamilyReferenceKernel σ hT q
  let A := brownianBridgeBandEvent (n := m+1) T q.2.2.1 q.2.2.2
  let D : Set (BrownianBridgeFamily (m+1)) := {f | ∃ t ≤ T, f (Fin.last m) t < r}
  let ρ := brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  let V := brownianCompactBottomDip m T r
  have hA : 0 < ν A := by
    apply brownianBridgeFamilyReferenceKernel_band_pos_above hσ hT q hx hy
    · intro i j
      have he : q.2.2.1 j 0 = p.2 ⟨0,mem_Iic.mpr zero_le⟩ := by
        simp only [q,brownianCompactOneLowerBandParameters,brownianBridgeWindowExtend,
          ContinuousMap.comp_apply,ContinuousMap.coe_mk,min_eq_left (show (0:ℝ≥0) ≤ T from zero_le)]
      rw [he]
      exact h₀.trans_le (hx.antitone (Fin.le_last i))
    · intro i j
      have he : q.2.2.1 j T = p.2 ⟨T,le_rfl⟩ := by
        simp only [q,brownianCompactOneLowerBandParameters,brownianBridgeWindowExtend,
          ContinuousMap.comp_apply,ContinuousMap.coe_mk,min_self]
      rw [he]
      exact h₁.trans_le (hy.antitone (Fin.le_last i))
  have hK := congrArg ProbabilityMeasure.toMeasure (brownianHardNearestLowerCompactProbability_eq_map m σ hT p)
  rw [brownianHardNearestLowerCompactProbability_toMeasure,ProbabilityMeasure.toMeasure_map] at hK
  change brownianHardNearestLowerCompactKernel m σ hT p =
    (brownianAvoidingBridgeFamilyKernel σ hT q).map ρ at hK
  change brownianHardNearestLowerCompactKernel m σ hT p V = ν[D | A]
  rw [hK,brownianAvoidingBridgeFamilyKernel_eq_cond_reference σ hT q hA,
    Measure.map_apply (measurable_brownianBridgeWindowRestrict T) (measurableSet_brownianCompactBottomDip m T r)]
  congr 1
  ext w
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,u.property,hu⟩
  · rintro ⟨u,hu,hr⟩
    exact ⟨⟨u,hu⟩,hr⟩

end HalfSpaceKPZ
