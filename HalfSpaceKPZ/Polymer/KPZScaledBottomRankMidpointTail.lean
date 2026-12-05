module

public import HalfSpaceKPZ.Polymer.KPZScaledBottomRankResampling
public import HalfSpaceKPZ.Probability.BrownianSoftTwoWallMidpointTail
public import HalfSpaceKPZ.Polymer.KPZScaledTentForceMoment

/-! # Midpoint deviation under an exterior-localized scaled KPZ redraw -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Absolute midpoint departure from the straight chord on the window. -/
@[expose] def kpzScaledRankMidpointDeviation (m : ℕ) (a : ℝ) (T : ℝ≥0) (p : ℕ → C(ℝ,ℝ)) : ℝ :=
  |p m (a+((T/2:ℝ≥0):ℝ))-(p m a+p m (a+(T:ℝ)))/2|

/-- The signed force read on an actual compact window of a non-top rank. -/
@[expose] def kpzScaledBottomRankMidpointTentForce (m k : ℕ) (a : ℝ) (T c : ℝ≥0)
    (p : ℕ → C(ℝ,ℝ)) : ℝ :=
  brownianTwoWallCompactTentForce (√2) 2 T c
    (kpzScaledBottomTwoWallParameters m k a T (kpzScaledBottomRankExteriorReadout m k a T p))
    (oySpatialTopBlockWindow (m+1) a T p (Fin.last (m+1)))

/-- Joint measurability when both compact walls and the bridge are observed. -/
theorem measurable_kpzScaledBottomRankMidpointTentForce (m k : ℕ) (a : ℝ) (T c : ℝ≥0) :
    Measurable (kpzScaledBottomRankMidpointTentForce m k a T c) := by
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  have mE := measurable_kpzScaledBottomRankExteriorReadout m k a T
  have mP := (measurable_kpzScaledBottomTwoWallParameters m k a T).comp mE
  have mWall := measurable_scalarBridgeWindowExtend T
  have mUp := mWall.comp mP.snd.fst
  have mLo := mWall.comp mP.snd.snd
  have mQ := mWall.comp ((measurable_pi_apply (Fin.last (m+1))).comp
    (continuous_oySpatialTopBlockWindow (m+1) a T).measurable)
  have mT := measurable_bridgeTentEnergy T H
  exact ((mT.comp (mUp.prodMk mQ)).sub (mT.comp (mQ.prodMk mLo))).const_mul _

set_option maxHeartbeats 1000000 in
/-- A one-cell midpoint tail valid on any measurable event determined by
its exterior. The force expectation uses exactly that same event. -/
theorem measure_kpzScaledBottomRank_midpointDeviation_with_exterior_le
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    {S : Set (KPZScaledBottomRankExterior m k a T)} (mS : MeasurableSet S)
    {d δ : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior (m+1) k a T
      let I := oySpatialTopBlockWindow (m+1) a T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel (m+1) k a hT c)) :
    let C := kpzScaledBottomRankExteriorReadout m k a T ⁻¹' S
    let v : ℝ≥0 := T/4
    μ.toMeasure {p | p ∈ C ∧ √2*(d+2*exp (1/2)*√(v:ℝ)+δ) ≤ kpzScaledRankMidpointDeviation (m+1) a T p} ≤
      (2*ENNReal.ofReal (exp (-d^2/(2*(v:ℝ)))))*μ.toMeasure C +
      ENNReal.ofReal ((v:ℝ)/δ)*∫⁻ p in C,
        ENNReal.ofReal (|kpzScaledBottomRankMidpointTentForce m k a T c p|) ∂μ.toMeasure := by
  intro C v
  let X := KPZScaledBottomRankExterior m k a T
  let Y := C(Iic T,ℝ)
  let E := kpzScaledBottomRankExteriorReadout m k a T
  let I (p : ℕ → C(ℝ,ℝ)) := oySpatialTopBlockWindow (m+1) a T p (Fin.last (m+1))
  let P := kpzScaledBottomTwoWallParameters m k a T
  let K := kpzScaledBottomRankSoftKernel m k a hT c
  let L := μ.toMeasure.map E
  let T₀ : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  let A := 2*ENNReal.ofReal (exp (-d^2/(2*(v:ℝ))))
  let B := ENNReal.ofReal ((v:ℝ)/δ)
  let M := √2*(d+2*exp (1/2)*√(v:ℝ)+δ)
  let U (x : X) : Set Y := {q | M ≤ |q T₀-((P x).1.1+(P x).1.2)/2|}
  let F (z : X × Y) := ENNReal.ofReal (|brownianTwoWallCompactTentForce (√2) 2 T c (P z.1) z.2|)
  let J (p : ℕ → C(ℝ,ℝ)) := (E p,I p)
  let D : Set (X × Y) := {z | z.1 ∈ S ∧ z.2 ∈ U z.1}
  have mE := measurable_kpzScaledBottomRankExteriorReadout m k a T
  have mI : Measurable I := (measurable_pi_apply _).comp (continuous_oySpatialTopBlockWindow (m+1) a T).measurable
  have mP := measurable_kpzScaledBottomTwoWallParameters m k a T
  have mJ : Measurable J := mE.prodMk mI
  have mD : MeasurableSet D := by
    have mMid : Measurable (fun z : X × Y ↦ z.2 T₀) := (ContinuousMap.measurable_eval T₀).comp measurable_snd
    have mPin : Measurable (fun z : X × Y ↦ ((P z.1).1.1+(P z.1).1.2)/2) :=
      (((mP.comp measurable_fst).fst.fst.add (mP.comp measurable_fst).fst.snd).div_const _)
    exact (measurable_fst mS).inter (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (mMid.sub mPin)))
  have mF : Measurable F := by
    have h : Measurable (fun z : X × Y ↦ brownianTwoWallCompactTentForce (√2) 2 T c (P z.1) z.2) := by
      let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
      have mWall := measurable_scalarBridgeWindowExtend T
      have mExt := mP.comp (measurable_fst : Measurable (Prod.fst : X × Y → X))
      have mUp := mWall.comp mExt.snd.fst
      have mLo := mWall.comp mExt.snd.snd
      have mQ := mWall.comp (measurable_snd : Measurable (Prod.snd : X × Y → Y))
      have mT := measurable_bridgeTentEnergy T H
      exact ((mT.comp (mUp.prodMk mQ)).sub (mT.comp (mQ.prodMk mLo))).const_mul _
    exact (continuous_abs.measurable.comp h).ennreal_ofReal
  have hRead (p : ℕ → C(ℝ,ℝ)) : J p ∈ D ↔
      p ∈ C ∧ M ≤ kpzScaledRankMidpointDeviation (m+1) a T p := by
    change (E p ∈ S ∧ M ≤ |I p T₀-((P (E p)).1.1+(P (E p)).1.2)/2|) ↔ _
    rfl
  have hLaw : μ.toMeasure.map J = L ⊗ₘ K := kpzScaledBottomRank_resampling_of_prefix m k a hT c hGibbs
  have hProb : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).2 inferInstance
  have hEvent : μ.toMeasure {p | p ∈ C ∧ M ≤ kpzScaledRankMidpointDeviation (m+1) a T p} =
      ∫⁻ x in S, K x (U x) ∂L := by
    have he : {p | p ∈ C ∧ M ≤ kpzScaledRankMidpointDeviation (m+1) a T p} = J ⁻¹' D :=
      Set.ext fun p ↦ (hRead p).symm
    rw [he,← Measure.map_apply mJ mD,hLaw,Measure.compProd_apply mD]
    have hSect (x : X) : K x (Prod.mk x ⁻¹' D) = S.indicator (fun x ↦ K x (U x)) x := by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx,show Prod.mk x ⁻¹' D = U x by ext q; simp [D,hx]]
      · rw [indicator_of_notMem hx,show Prod.mk x ⁻¹' D = ∅ by ext q; simp [D,hx],measure_empty]
    simp_rw [hSect]
    exact lintegral_indicator mS _
  have hForce : (∫⁻ p in C, ENNReal.ofReal (|kpzScaledBottomRankMidpointTentForce m k a T c p|) ∂μ.toMeasure) =
      ∫⁻ x in S, ∫⁻ q, F (x,q) ∂K x ∂L := by
    have mBox : MeasurableSet (S ×ˢ (univ : Set Y)) := mS.prod MeasurableSet.univ
    have hC : C = J ⁻¹' (S ×ˢ (univ : Set Y)) := by ext p; simp [C,J,E]
    change (∫⁻ p in C, F (J p) ∂μ.toMeasure) = _
    rw [hC,← lintegral_map mF mJ,← Measure.restrict_map mJ mBox,hLaw,
      Measure.setLIntegral_compProd mF mS MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    rfl
  change μ.toMeasure {p | p ∈ C ∧ M ≤ kpzScaledRankMidpointDeviation (m+1) a T p} ≤
    A*μ.toMeasure C + B*∫⁻ p in C, ENNReal.ofReal (|kpzScaledBottomRankMidpointTentForce m k a T c p|) ∂μ.toMeasure
  rw [hEvent,hForce,show μ.toMeasure C = L S from (Measure.map_apply mE mS).symm]
  have mF' : Measurable (fun x : X ↦ ∫⁻ q, F (x,q) ∂K x) := mF.lintegral_kernel_prod_right'
  have hA : (∫⁻ x in S, A+B*∫⁻ q, F (x,q) ∂K x ∂L) =
      A*L S+B*(∫⁻ x in S, ∫⁻ q, F (x,q) ∂K x ∂L) := by
    rw [lintegral_add_left measurable_const,setLIntegral_const,lintegral_const_mul _ mF']
  rw [← hA]
  apply lintegral_mono
  intro x
  have hK : K x = brownianSoftCompactTwoWallKernel (√2) hT
      (scaledPrefactorExponentialBridgeHamiltonian 2 c) (P x) := kpzScaledBottomRankSoftKernel_apply m k a hT c x
  change K x (U x) ≤ A+B*∫⁻ q, F (x,q) ∂K x
  rw [hK]
  exact brownianSoftCompactTwoWallKernel_midpointDeviation_le_tail_force (sqrt_pos.mpr two_pos)
    (by norm_num) hT c (P x) hd hδ

/-- The compact signed force is the difference of the two actual
adjacent-pair tent integrals, with the exact force normalization. -/
theorem kpzScaledBottomRankMidpointTentForce_eq_adjacent (m k : ℕ) (a : ℝ) (T c : ℝ≥0)
    (p : ℕ → C(ℝ,ℝ)) :
    kpzScaledBottomRankMidpointTentForce m k a T c p =
      (√2/(1-exp (-√2)))*(kpzScaledAdjacentTentForce m a T c p-kpzScaledAdjacentTentForce (m+1) a T c p) := by
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  let u := (kpzScaledBottomTwoWallParameters m k a T (kpzScaledBottomRankExteriorReadout m k a T p)).2.1
  let l := (kpzScaledBottomTwoWallParameters m k a T (kpzScaledBottomRankExteriorReadout m k a T p)).2.2
  let q := oySpatialTopBlockWindow (m+1) a T p (Fin.last (m+1))
  let E := scalarBridgeWindowExtend T
  let F (i : ℕ) := ∫ s in Icc (0:ℝ) (T:ℝ), brownianBridgeMidpointTent T s.toNNReal*
    H (p (i+1) (a+s)-p i (a+s))
  have hEval (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      E u s.toNNReal = p m (a+s) ∧ E q s.toNNReal = p (m+1) (a+s) ∧
        E l s.toNNReal = p (m+2) (a+s) := by
    have hT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 hs.2
    change p m (a+((min s.toNNReal T:ℝ≥0):ℝ)) = _ ∧
      p (m+1) (a+((min s.toNNReal T:ℝ≥0):ℝ)) = _ ∧
      p (m+2) (a+((min s.toNNReal T:ℝ≥0):ℝ)) = _
    rw [min_eq_left hT,Real.coe_toNNReal _ hs.1]
    exact ⟨rfl,rfl,rfl⟩
  have hU : bridgeTentEnergy T H (E u) (E q) = F m := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    dsimp only []
    obtain ⟨hu,hq,_⟩ := hEval s hs
    rw [hu,hq]
  have hL : bridgeTentEnergy T H (E q) (E l) = F (m+1) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    dsimp only []
    obtain ⟨_,hq,hl⟩ := hEval s hs
    rw [hq,hl]
  change (c:ℝ)*√2*(bridgeTentEnergy T H (E u) (E q)-bridgeTentEnergy T H (E q) (E l)) =
    (√2/(1-exp (-√2)))*((1-exp (-√2))*((c:ℝ)*F m)-(1-exp (-√2))*((c:ℝ)*F (m+1)))
  rw [hU,hL]
  have hC : 0 < 1-exp (-√2) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (sqrt_pos.mpr two_pos)))
  field_simp [hC.ne']

/-- The unsigned cell force is bounded by the sum of the adjacent
contributions used in the macroscopic first-moment estimates. -/
theorem abs_kpzScaledBottomRankMidpointTentForce_le_adjacent (m k : ℕ) (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (c : ℝ≥0) (p : ℕ → C(ℝ,ℝ)) :
    |kpzScaledBottomRankMidpointTentForce m k a T c p| ≤
      (√2/(1-exp (-√2)))*(kpzScaledAdjacentTentForce m a T c p+kpzScaledAdjacentTentForce (m+1) a T c p) := by
  have hC : 0 ≤ 1-exp (-√2) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (sqrt_nonneg _)))
  have h₀ (i : ℕ) : 0 ≤ kpzScaledAdjacentTentForce i a T c p := by
    unfold kpzScaledAdjacentTentForce
    refine mul_nonneg hC (mul_nonneg c.coe_nonneg (integral_nonneg fun _ ↦ mul_nonneg
      (brownianBridgeMidpointTent_nonneg hT _) (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) c _)))
  rw [kpzScaledBottomRankMidpointTentForce_eq_adjacent,abs_mul,
    abs_of_nonneg (div_nonneg (sqrt_nonneg _) hC)]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [abs_of_nonneg (h₀ m),abs_of_nonneg (h₀ (m+1))] using
      abs_sub (kpzScaledAdjacentTentForce m a T c p) (kpzScaledAdjacentTentForce (m+1) a T c p))
    (div_nonneg (sqrt_nonneg _) hC)

end HalfSpaceKPZ.Polymer
