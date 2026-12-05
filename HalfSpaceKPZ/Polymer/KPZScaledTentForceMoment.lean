module

public import HalfSpaceKPZ.Polymer.KPZScaledTopPairForce
public import HalfSpaceKPZ.Polymer.KPZScaledSecondPairForce
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeTentForceMoment
public import HalfSpaceKPZ.Probability.BrownianSoftTopTwoTentForceMoment

/-! # Capped force first moments on the scaled KPZ ranked paths -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private abbrev Params (m : ℕ) (T : ℝ≥0) := BrownianCompactOneLowerParameters m T
private abbrev Window (m : ℕ) (T : ℝ≥0) := Fin (m+1) → C(Iic T,ℝ)

@[expose] def kpzScaledTentForceReadout (m : ℕ) (T c : ℝ≥0)
    (z : BrownianCompactOneLowerParameters m T × (Fin (m+1) → C(Iic T,ℝ))) : ℝ :=
  (1-exp (-√2))*((c:ℝ)*bridgeTentEnergy T (scaledPrefactorExponentialBridgeHamiltonian 2 c)
    (brownianBridgeWindowExtend T z.2 (Fin.last m))
    (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ z.1.2) 0))

private theorem measurable_kpzScaledTentForceReadout (m : ℕ) (T c : ℝ≥0) :
    Measurable (kpzScaledTentForceReadout m T c) := by
  let g (p : Params m T) := brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0
  let f (v : Window m T) := brownianBridgeWindowExtend T v (Fin.last m)
  have mg : Measurable g := ((measurable_pi_apply 0).comp (measurable_brownianBridgeWindowExtend T)).comp
    (Measurable.of_eval fun _ : Fin 1 ↦ measurable_snd)
  have mf : Measurable f := (measurable_pi_apply (Fin.last m)).comp (measurable_brownianBridgeWindowExtend T)
  exact (((measurable_bridgeTentEnergy _ _).comp ((mf.comp measurable_snd).prodMk
    (mg.comp measurable_fst))).const_mul _).const_mul _

/-- Tent-weighted interaction force from curve `m+1` on curve `m`
in the window rooted at `a`. -/
@[expose] def kpzScaledAdjacentTentForce (m : ℕ) (a : ℝ) (T c : ℝ≥0) (p : (ℕ → C(ℝ,ℝ))) : ℝ :=
  (1-exp (-√2))*((c:ℝ)*∫ s in Icc (0:ℝ) (T:ℝ), brownianBridgeMidpointTent T s.toNNReal *
    scaledPrefactorExponentialBridgeHamiltonian 2 c (p (m+1) (a+s)-p m (a+s)))

private theorem kpzScaledTentForceReadout_eq (m : ℕ) (a : ℝ) (T c : ℝ≥0) (p : (ℕ → C(ℝ,ℝ))) :
    kpzScaledTentForceReadout m T c
      (kpzScaledGibbsAcceptanceParameters m a T p,oySpatialTopBlockWindow m a T p) =
      kpzScaledAdjacentTentForce m a T c p := by
  unfold kpzScaledTentForceReadout bridgeTentEnergy kpzScaledAdjacentTentForce
  congr 2
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 hs.2
  change brownianBridgeMidpointTent T s.toNNReal * scaledPrefactorExponentialBridgeHamiltonian 2 c
    (p (m+1) (a+((min s.toNNReal T:ℝ≥0):ℝ))-p m (a+((min s.toNNReal T:ℝ≥0):ℝ))) = _
  rw [min_eq_left hT,Real.coe_toNNReal _ hs.1]

theorem measurable_kpzScaledAdjacentTentForce (m : ℕ) (a : ℝ) (T c : ℝ≥0) :
    Measurable (kpzScaledAdjacentTentForce m a T c) := by
  have e : kpzScaledAdjacentTentForce m a T c = fun p ↦ kpzScaledTentForceReadout m T c
      (kpzScaledGibbsAcceptanceParameters m a T p,oySpatialTopBlockWindow m a T p) :=
    funext fun p ↦ (kpzScaledTentForceReadout_eq m a T c p).symm
  rw [e]
  exact (measurable_kpzScaledTentForceReadout m T c).comp
    ((continuous_kpzScaledGibbsAcceptanceParameters m a T).measurable.prodMk
      (continuous_oySpatialTopBlockWindow m a T).measurable)

/-- The deterministic cap on (m+1) evaluations at each endpoint and midpoint. -/
@[expose] def kpzScaledTentForceCap (m : ℕ) (a : ℝ) (T : ℝ≥0) (M : ℝ)
    (v : (Fin (m+1) → ℝ) → ℝ) : Set (ℕ → C(ℝ,ℝ)) :=
  {p | |v (fun i ↦ p i.val a)| ≤ M ∧
       |v (fun i ↦ p i.val (a+((T/2:ℝ≥0):ℝ)))| ≤ M ∧
       |v (fun i ↦ p i.val (a+(T:ℝ)))| ≤ M}

theorem measurableSet_kpzScaledTentForceCap (m : ℕ) (a : ℝ) (T : ℝ≥0) (M : ℝ)
    (v : (Fin (m+1) → ℝ) → ℝ) (cv : Continuous v) :
    MeasurableSet (kpzScaledTentForceCap m a T M v) := by
  have H (t : ℝ) : Continuous (fun p : ℕ → C(ℝ,ℝ) ↦ |v (fun i ↦ p i.val t)|) :=
    (cv.comp (continuous_pi fun i ↦ (continuous_eval_const t).comp (continuous_apply i.val))).abs
  exact (measurableSet_le (H a).measurable measurable_const).inter
    ((measurableSet_le (H (a+((T/2:ℝ≥0):ℝ))).measurable measurable_const).inter
      (measurableSet_le (H (a+(T:ℝ))).measurable measurable_const))

/-- A conditional capped force moment bound for the exact compact Gibbs kernel
lifts to the rank-`m` force under the full scaled ranked law. -/
theorem lintegral_kpzScaledAdjacentTentForce_cap_le
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    {M : ℝ} {D : ℝ≥0∞} {v : (Fin (m+1) → ℝ) → ℝ} (cv : Continuous v)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior m 0 a T
      let I := oySpatialTopBlockWindow m a T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT c))
    (hK : ∀ p : BrownianCompactOneLowerParameters m T, |v p.1.1| ≤ M → |v p.1.2| ≤ M →
      let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
      let K := brownianSoftNearestLowerCompactKernel m (√2) hT
        (scaledPrefactorExponentialBridgeHamiltonian 2 c)
      (∫⁻ f in {f | |v (fun i ↦ f i s)| ≤ M}, ENNReal.ofReal (kpzScaledTentForceReadout m T c (p,f))
        ∂K p) ≤ D) :
    (∫⁻ p in kpzScaledTentForceCap m a T M v,
      ENNReal.ofReal (kpzScaledAdjacentTentForce m a T c p) ∂μ.toMeasure) ≤ D := by
  let P := kpzScaledGibbsAcceptanceParameters m a T
  let I := oySpatialTopBlockWindow m a T
  let K := brownianSoftNearestLowerCompactKernel m (√2) hT
    (scaledPrefactorExponentialBridgeHamiltonian 2 c)
  let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  let S : Set (Window m T) := {f | |v (fun i ↦ f i s)| ≤ M}
  let B : Set (Params m T × Window m T) := {z | |v z.1.1.1| ≤ M ∧ z.2 ∈ S ∧ |v z.1.1.2| ≤ M}
  let F (z : Params m T × Window m T) := ENNReal.ofReal (kpzScaledTentForceReadout m T c z)
  let _ : IsMarkovKernel K := isMarkovKernel_brownianSoftNearestLowerCompactKernel m (√2) hT _
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) _)
  have mS : MeasurableSet S := by
    have c : Continuous (fun f : Window m T ↦ fun i ↦ f i s) :=
      continuous_pi fun i ↦ (continuous_eval_const s).comp (continuous_apply i)
    exact measurableSet_le (cv.comp c).abs.measurable measurable_const
  have mB : MeasurableSet B :=
    (measurableSet_le (cv.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).abs.measurable
      measurable_const).inter ((measurable_snd mS).inter
      (measurableSet_le (cv.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).abs.measurable
        measurable_const))
  have mP : Measurable P := (continuous_kpzScaledGibbsAcceptanceParameters _ _ _).measurable
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow _ _ _).measurable
  have mF : Measurable F := (measurable_kpzScaledTentForceReadout _ _ _).ennreal_ofReal
  have hLaw : μ.toMeasure.map (fun p ↦ (P p,I p)) = (μ.toMeasure.map P).compProd K :=
    map_kpzScaledGibbsAcceptanceParameters_window_eq_softNearestLower_of_prefix m a hT c hGibbs
  have hCap : kpzScaledTentForceCap m a T M v = (fun p ↦ (P p,I p)) ⁻¹' B := rfl
  rw [hCap,← lintegral_indicator ((mP.prodMk mI) mB)]
  have e (p : (ℕ → C(ℝ,ℝ))) : ((fun p ↦ (P p,I p)) ⁻¹' B).indicator
      (fun p ↦ ENNReal.ofReal (kpzScaledAdjacentTentForce m a T c p)) p =
        B.indicator F (P p,I p) := by
    by_cases hp : (P p,I p) ∈ B
    · rw [indicator_of_mem (show p ∈ (fun p ↦ (P p,I p)) ⁻¹' B from hp),indicator_of_mem hp]
      exact congrArg ENNReal.ofReal (kpzScaledTentForceReadout_eq m a T c p).symm
    · rw [indicator_of_notMem (show p ∉ (fun p ↦ (P p,I p)) ⁻¹' B from hp),indicator_of_notMem hp]
  simp_rw [e]
  rw [← lintegral_map (mF.indicator mB) (mP.prodMk mI),hLaw,Measure.lintegral_compProd (mF.indicator mB)]
  have hProb : IsProbabilityMeasure (μ.toMeasure.map P) :=
    (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 inferInstance
  refine (lintegral_mono (g := fun _ ↦ D) ?_).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  intro p
  by_cases h : |v p.1.1| ≤ M ∧ |v p.1.2| ≤ M
  · have e' (f : Window m T) : B.indicator F (p,f) = S.indicator (fun f ↦ F (p,f)) f := by
      by_cases hf : f ∈ S
      · rw [indicator_of_mem hf,indicator_of_mem (show (p,f) ∈ B from ⟨h.1,hf,h.2⟩)]
      · rw [indicator_of_notMem hf,indicator_of_notMem (show (p,f) ∉ B from fun hz ↦ hf hz.2.1)]
    simp_rw [e']
    rw [lintegral_indicator mS]
    exact hK p h.1 h.2
  · have e' (f : Window m T) : B.indicator F (p,f) = 0 :=
      indicator_of_notMem (show (p,f) ∉ B from fun hz ↦ h ⟨hz.1,hz.2.2⟩) _
    simp_rw [e',lintegral_zero]
    exact zero_le

/-- A scalar top redraw gives a uniform first moment for the force of the
second curve, after capping the top at endpoints and midpoint. -/
theorem lintegral_kpzScaledTopPairTentForce_cap_le
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (hc : 1 ≤ c)
    {M : ℝ} (hM : 0 ≤ M)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior 0 0 a T
      let I := oySpatialTopBlockWindow 0 a T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 0 0 a hT c)) :
    let v := T/4
    let A := 2*M/(√2)
    let K := (A+1)/(v:ℝ)
    let C := (√(2*π*(v:ℝ)))⁻¹ / (gaussianReal 0 v).real (Icc (A+1) (A+2))
    (∫⁻ p in kpzScaledTentForceCap 0 a T M (fun z ↦ z 0),
      ENNReal.ofReal (kpzScaledAdjacentTentForce 0 a T c p) ∂μ.toMeasure) ≤ ENNReal.ofReal (exp K-1+exp K*C) := by
  intro v A K C
  apply lintegral_kpzScaledAdjacentTentForce_cap_le μ 0 a hT c (continuous_apply 0) hGibbs
  intro p h₀ h₁
  exact brownianSoftNearestLowerCompactKernel_tentForce_moment_le
    (sqrt_pos.mpr two_pos) (by norm_num) hM hT c hc p h₀ h₁

/-- A top-two redraw gives a uniform first moment for the force of the third
curve, after capping the average of the first two at endpoints and midpoint. -/
theorem lintegral_kpzScaledSecondPairTentForce_cap_le
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (hc : 1 ≤ c)
    {M : ℝ} (hM : 0 ≤ M)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior 1 0 a T
      let I := oySpatialTopBlockWindow 1 a T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 1 0 a hT c)) :
    let v := (T/4)/2
    let A := 2*M/(√2)
    let K := (A+1)/(v:ℝ)
    let C := (√(2*π*(v:ℝ)))⁻¹ / (gaussianReal 0 v).real (Icc (A+1) (A+2))
    (∫⁻ p in kpzScaledTentForceCap 1 a T M (fun z ↦ (z 0+z 1)/2),
      ENNReal.ofReal (kpzScaledAdjacentTentForce 1 a T c p) ∂μ.toMeasure) ≤ ENNReal.ofReal (exp K-1+exp K*C) := by
  intro v A K C
  apply lintegral_kpzScaledAdjacentTentForce_cap_le μ 1 a hT c
    (((continuous_apply 0).add (continuous_apply 1)).div_const (2:ℝ)) hGibbs
  intro p h₀ h₁
  exact brownianSoftNearestLowerCompactKernel_topTwo_tentForce_moment_le
    (sqrt_pos.mpr two_pos) (by norm_num) hM hT c hc p h₀ h₁

end HalfSpaceKPZ.Polymer
