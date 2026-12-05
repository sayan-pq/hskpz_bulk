module

public import HalfSpaceKPZ.Polymer.BrownianTodaFeynmanKacGrid
public import HalfSpaceKPZ.Probability.BrownianEndpointDisintegration
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Feynman–Kac endpoint density for independent Brownian coordinates -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private theorem measurable_bridgeCenteredWindow (T : ℝ≥0) : Measurable (bridgeCenteredWindow T) :=
  (measurable_brownianClosedWindow T).comp (measurable_brownianBridgePath T 0 0)

private theorem map_family_endpoint_centeredWindow {n : ℕ} {T : ℝ≥0} (hT : 0 < T) (x : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n ↦ brownianPathLaw).map (fun p : BrownianBridgeFamily n ↦
      (fun i ↦ x i+p i T,fun i ↦ bridgeCenteredWindow T (p i))) =
      (Measure.pi fun i ↦ gaussianReal (x i) T).prod
        (Measure.pi fun _ : Fin n ↦ brownianPathLaw.map (bridgeCenteredWindow T)) := by
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let ν := brownianPathLaw.map (bridgeCenteredWindow T)
  let F (p : BrownianBridgeFamily n) (i : Fin n) := (x i+p i T,bridgeCenteredWindow T (p i))
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ C(Iic T,ℝ) (Fin n)
  have mB := measurable_bridgeCenteredWindow T
  have mEval : Measurable (fun p : C(ℝ≥0,ℝ) ↦ p T) := ContinuousMap.measurable_eval T
  have mF (i : Fin n) : Measurable (fun p : C(ℝ≥0,ℝ) ↦ (x i+p T,bridgeCenteredWindow T p)) :=
    (mEval.const_add _).prodMk mB
  have hF (i : Fin n) : brownianPathLaw.map (fun p ↦ (x i+p T,bridgeCenteredWindow T p)) =
      (gaussianReal (x i) T).prod ν := by
    let S (a : ℝ) := x i+a
    have mS : Measurable S := measurable_id.const_add _
    have hS : (gaussianReal 0 T).map S = gaussianReal (x i) T := by
      have h₀ : HasLaw id (gaussianReal 0 T) (gaussianReal 0 T) := HasLaw.id
      have h := gaussianReal_add_const h₀ (x i)
      simpa only [S,add_comm,zero_add,add_zero,id_eq] using h.map_eq
    change brownianPathLaw.map (Prod.map S id ∘ fun p ↦ (p T,bridgeCenteredWindow T p)) = _
    rw [← Measure.map_map (mS.prodMap measurable_id) (mEval.prodMk mB),map_brownianEndpoint_centeredWindow hT,
      ← Measure.map_prod_map _ _ mS measurable_id,Measure.map_id,hS]
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mB.aemeasurable).mpr inferInstance
  have mFamily : Measurable F := Measurable.of_eval fun i ↦ (mF i).comp (measurable_pi_apply i)
  change μ.map (E ∘ F) = _
  rw [← Measure.map_map E.measurable mFamily,Measure.pi_map_pi (fun i ↦ (mF i).aemeasurable)]
  simp_rw [hF]
  exact (measurePreserving_arrowProdEquivProdArrow ℝ C(Iic T,ℝ) (Fin n)
    (fun i ↦ gaussianReal (x i) T) (fun _ ↦ ν)).map_eq

private def joinTodaWindow (T : ℝ≥0) (x y : ℝ) (b : C(Iic T,ℝ)) : C(ℝ≥0,ℝ) where
  toFun u := let s := min T u
    b ⟨s,min_le_left _ _⟩+(x+((s:ℝ)/(T:ℝ))*(y-x))
  continuous_toFun := by
    have c : Continuous (fun u : ℝ≥0 ↦ (⟨min T u,min_le_left _ _⟩ : Iic T)) :=
      (continuous_const.min continuous_id).subtype_mk _
    exact (b.continuous.comp c).add (continuous_const.add
      (((NNReal.continuous_coe.comp (continuous_const.min continuous_id)).div_const _).mul continuous_const))

private theorem measurable_joinTodaWindow (T : ℝ≥0) (x : ℝ) :
    Measurable (fun p : ℝ × C(Iic T,ℝ) ↦ joinTodaWindow T x p.1 p.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  let s : Iic T := ⟨min T u,min_le_left _ _⟩
  change Measurable (fun p : ℝ × C(Iic T,ℝ) ↦ p.2 s+(x+((s.val:ℝ)/(T:ℝ))*(p.1-x)))
  exact ((ContinuousMap.measurable_eval s).comp measurable_snd).add
    (((measurable_fst.sub_const x).const_mul _).const_add x)

private theorem joinTodaWindow_eq_pinned (T : ℝ≥0) (x y : ℝ) (p : C(ℝ≥0,ℝ)) :
    EqOn (joinTodaWindow T x y (bridgeCenteredWindow T p)) (brownianBridgePath T x y p) (Iic T) := by
  intro u hu
  let s : Iic T := ⟨min T u,min_le_left _ _⟩
  change brownianBridgePath T 0 0 p (min T u)+(x+((min T u:ℝ≥0):ℝ)/(T:ℝ)*(y-x)) = _
  rw [min_eq_right (show u ≤ T from hu)]
  unfold brownianBridgePath bridge
  simp only [sub_self,mul_zero,add_zero,ContinuousMap.coe_mk]
  rfl

private theorem joinTodaWindow_eq_scaled (T : ℝ≥0) (x : ℝ) (p : C(ℝ≥0,ℝ)) :
    EqOn (joinTodaWindow T x (x+p T) (bridgeCenteredWindow T p)) (brownianScaledTranslated x 1 p) (Iic T) := by
  intro u hu
  rw [joinTodaWindow_eq_pinned T x (x+p T) p hu]
  change (p u-(u:ℝ)/(T:ℝ)*p T)+(x+(u:ℝ)/(T:ℝ)*(x+p T-x)) = x+1*p u
  ring

private theorem endpointTodaWeight_congr {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (w v : BrownianBridgeFamily (n+1)) (h : ∀ i, EqOn (w i) (v i) (Iic T)) :
    brownianTodaRealWeight T H w = brownianTodaRealWeight T H v := by
  apply Finset.prod_congr rfl
  intro j _
  unfold bridgeSoftWeight
  congr 2
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  have hu' : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hu.2
  change H (w j.succ u.toNNReal-w j.castSucc u.toNNReal) = H (v j.succ u.toNNReal-v j.castSucc u.toNNReal)
  rw [h j.succ hu',h j.castSucc hu']

set_option maxHeartbeats 750000 in
/-- The endpoint of independent unit Brownian paths weighted by the
Toda interaction has the positive-time Toda Feynman–Kac density. -/
theorem map_brownianTodaWeighted_endpoint {n : ℕ} {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ q, 0 ≤ H q)
    (x : Fin (n+1) → ℝ) :
    let μ := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw
    let w (p : BrownianBridgeFamily (n+1)) (i : Fin (n+1)) := brownianScaledTranslated (x i) 1 (p i)
    (μ.withDensity (fun p ↦ ENNReal.ofReal (brownianTodaRealWeight T H (w p)))).map (fun p i ↦ w p i T) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (brownianTodaTransitionDensity T H x y)) := by
  let X := Fin (n+1) → ℝ
  let Y := Fin (n+1) → C(Iic T,ℝ)
  let D := BrownianBridgeFamily (n+1)
  let μ : Measure D := Measure.pi fun _ ↦ brownianPathLaw
  let C (p : D) (i : Fin (n+1)) := bridgeCenteredWindow T (p i)
  let ν := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw.map (bridgeCenteredWindow T)
  let γ := Measure.pi fun i : Fin (n+1) ↦ gaussianReal (x i) T
  let w (p : D) (i : Fin (n+1)) := brownianScaledTranslated (x i) 1 (p i)
  let E (p : D) (i : Fin (n+1)) := x i+p i T
  let J (p : D) : X × Y := (E p,C p)
  let U (p : X × Y) (i : Fin (n+1)) := joinTodaWindow T (x i) (p.1 i) (p.2 i)
  let W (p : X × Y) := brownianTodaRealWeight T H (U p)
  have mE : Measurable E := Measurable.of_eval fun i ↦
    ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)).const_add _
  have mC : Measurable C := Measurable.of_eval fun i ↦ (measurable_bridgeCenteredWindow T).comp (measurable_pi_apply i)
  have mJ : Measurable J := mE.prodMk mC
  have mU : Measurable U := by
    apply Measurable.of_eval
    intro i
    have mEval : Measurable (fun p : X × Y ↦ (p.1 i,p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_joinTodaWindow T (x i)).comp mEval
  have mW : Measurable W := (measurable_brownianTodaRealWeight T H).comp mU
  have hJ : μ.map J = γ.prod ν := map_family_endpoint_centeredWindow hT x
  have hν : μ.map C = ν := Measure.pi_map_pi (fun _ ↦ (measurable_bridgeCenteredWindow T).aemeasurable)
  have hW (p : D) : brownianTodaRealWeight T H (w p) = W (J p) :=
    endpointTodaWeight_congr T H _ _ (fun i ↦ (joinTodaWindow_eq_scaled T (x i) (p i)).symm)
  have hPin (y : X) (p : D) : W (y,C p) = brownianTodaRealWeight T H (brownianTodaPinnedPaths T x y p) :=
    endpointTodaWeight_congr T H _ _ (fun i ↦ joinTodaWindow_eq_pinned T (x i) (y i) (p i))
  have hWpos (p : X × Y) : 0 < W p := brownianTodaRealWeight_pos T H _
  have hWle (p : X × Y) : W p ≤ 1 := by
    unfold W brownianTodaRealWeight
    apply Finset.prod_le_one₀ (fun _ _ ↦ (exp_pos _).le)
    exact fun _ _ ↦ exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ ↦ hH _))
  let f (y : X) := ENNReal.ofReal (independentHeatDensity T x y)
  have mf : Measurable f := by
    apply Measurable.ennreal_ofReal
    unfold independentHeatDensity
    apply Finset.measurable_prod
    intro i _
    simp_rw [heatKernel_apply]
    fun_prop
  have hγ : γ = volume.withDensity f := by
    have hMarg (i : Fin (n+1)) : gaussianReal (x i) T = volume.withDensity
        (fun y ↦ ENNReal.ofReal (heatKernel T (y-x i))) := by
      rw [gaussianReal_of_var_ne_zero _ hT.ne']
      congr 1
      funext y
      rw [gaussianPDF,gaussianPDFReal,heatKernel_apply]
    simp_rw [γ,hMarg]
    exact volume_withDensity_pi_real (fun i y ↦ heatKernel T (y-x i))
      (fun i ↦ (integrable_heatKernel T).comp_sub_right (x i)) (fun i y ↦ heatKernel_nonneg _ _)
  have hMass (y : X) : (∫⁻ b, ENNReal.ofReal (W (y,b)) ∂ν) = ENNReal.ofReal (brownianTodaBridgeMass T H x y) := by
    have mWy : Measurable (fun b : Y ↦ ENNReal.ofReal (W (y,b))) :=
      (mW.comp measurable_prodMk_left).ennreal_ofReal
    rw [← hν,lintegral_map mWy mC]
    have hInt : Integrable (fun p : D ↦ W (y,C p)) μ := Integrable.of_bound
      ((mW.comp (measurable_const.prodMk mC)).aestronglyMeasurable) 1
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs,abs_of_pos (hWpos _)]; exact hWle _)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun p ↦ (hWpos _).le)]
    simp only [hPin,brownianTodaBridgeMass]
    rfl
  have hRead : (fun p : D ↦ fun i ↦ w p i T) = E := by
    funext p i
    change x i+1*p i T = x i+p i T
    rw [one_mul]
  change (μ.withDensity (fun p : D ↦ ENNReal.ofReal (brownianTodaRealWeight T H (w p)))).map
    (fun p : D ↦ fun i ↦ w p i T) = _
  have hW' : (fun p : D ↦ ENNReal.ofReal (brownianTodaRealWeight T H (w p))) =
      (fun p : D ↦ ENNReal.ofReal (W (J p))) := funext fun p ↦ congrArg ENNReal.ofReal (hW p)
  rw [hRead,hW']
  ext A mA
  rw [Measure.map_apply mE mA,withDensity_apply _ (mE mA),withDensity_apply _ mA]
  have hRestrict : (μ.restrict (E ⁻¹' A)).map J = (γ.restrict A).prod ν := by
    change (μ.restrict (J ⁻¹' (Prod.fst ⁻¹' A))).map J = _
    rw [← Measure.restrict_map mJ (measurable_fst mA),hJ,
      show (Prod.fst : X × Y → X) ⁻¹' A = A ×ˢ (univ : Set Y) from Set.ext fun p ↦ by simp,
      ← Measure.restrict_prod_eq_prod_univ]
  rw [← lintegral_map mW.ennreal_ofReal mJ,hRestrict,lintegral_prod _ mW.ennreal_ofReal.aemeasurable]
  change (∫⁻ y, (∫⁻ b, ENNReal.ofReal (W (y,b)) ∂ν) ∂γ.restrict A) = _
  simp_rw [hMass]
  have mMass : Measurable (fun y : X ↦ brownianTodaBridgeMass T H x y) := by
    let M (p : X × X) := brownianTodaBridgeMass T H p.1 p.2
    have mM : Measurable M := measurable_brownianTodaBridgeMass (n := n) hT H
    change Measurable (M ∘ Prod.mk x)
    exact mM.comp measurable_prodMk_left
  rw [hγ,restrict_withDensity mA,lintegral_withDensity_eq_lintegral_mul _ mf mMass.ennreal_ofReal]
  apply lintegral_congr
  intro y
  change ENNReal.ofReal (independentHeatDensity T x y)*ENNReal.ofReal (brownianTodaBridgeMass T H x y) = _
  have hHeat : 0 ≤ independentHeatDensity T x y := Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _
  exact (ENNReal.ofReal_mul hHeat).symm

/-- A measurable endpoint test may be integrated directly against the
independent Brownian Feynman–Kac weight or against its endpoint density. -/
theorem lintegral_brownianTodaWeighted_endpoint {n : ℕ} {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ q, 0 ≤ H q)
    (x : Fin (n+1) → ℝ) (f : (Fin (n+1) → ℝ) → ℝ≥0∞) (mf : Measurable f) :
    let μ := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw
    let w (p : BrownianBridgeFamily (n+1)) (i : Fin (n+1)) := brownianScaledTranslated (x i) 1 (p i)
    (∫⁻ p, ENNReal.ofReal (brownianTodaRealWeight T H (w p))*f (fun i ↦ w p i T) ∂μ) =
      ∫⁻ y, ENNReal.ofReal (brownianTodaTransitionDensity T H x y)*f y := by
  let μ := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw
  let w (p : BrownianBridgeFamily (n+1)) (i : Fin (n+1)) := brownianScaledTranslated (x i) 1 (p i)
  let E (p : BrownianBridgeFamily (n+1)) (i : Fin (n+1)) := w p i T
  let D (p : BrownianBridgeFamily (n+1)) := ENNReal.ofReal (brownianTodaRealWeight T H (w p))
  let g (y : Fin (n+1) → ℝ) := ENNReal.ofReal (brownianTodaTransitionDensity T H x y)
  have mw : Measurable w := Measurable.of_eval fun i ↦ (ContinuousMap.measurable_iff_eval.mpr fun s ↦
    (show Measurable (fun p : C(ℝ≥0,ℝ) ↦ (brownianScaledTranslated (x i) 1 p) s) from
      ((ContinuousMap.measurable_eval s).const_mul 1).const_add (x i))).comp (measurable_pi_apply i)
  have mE : Measurable E := Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval T).comp
    ((measurable_pi_apply i).comp mw)
  have mD : Measurable D := ((measurable_brownianTodaRealWeight T H).comp mw).ennreal_ofReal
  have mg : Measurable g := by
    let G (p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) := brownianTodaTransitionDensity T H p.1 p.2
    have mG : Measurable G := measurable_brownianTodaTransitionDensity (n := n) hT H
    change Measurable (fun y ↦ ENNReal.ofReal ((G ∘ Prod.mk x) y))
    exact (mG.comp measurable_prodMk_left).ennreal_ofReal
  change (∫⁻ p, D p*f (E p) ∂μ) = ∫⁻ y, g y*f y
  calc
    _ = ∫⁻ p, (f ∘ E) p ∂μ.withDensity D := (lintegral_withDensity_eq_lintegral_mul μ mD (mf.comp mE)).symm
    _ = ∫⁻ y, f y ∂(μ.withDensity D).map E := (lintegral_map mf mE).symm
    _ = ∫⁻ y, f y ∂volume.withDensity g := congrArg (fun m ↦ ∫⁻ y, f y ∂m)
      (map_brownianTodaWeighted_endpoint hT H hH x)
    _ = _ := lintegral_withDensity_eq_lintegral_mul _ mg mf

/-- A nonnegative test of the endpoint and closed Brownian window can
be disintegrated using independent pinned bridges at fixed endpoints. -/
theorem lintegral_brownianTodaWeighted_window {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (x : Fin (n+1) → ℝ)
    (F : (Fin (n+1) → ℝ) × BrownianBridgeFamily (n+1) → ℝ≥0∞) (mF : Measurable F)
    (hF : ∀ y (w v : BrownianBridgeFamily (n+1)),
      (∀ i, EqOn (w i) (v i) (Iic T)) → F (y,w) = F (y,v)) :
    let μ := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw
    let w (p : BrownianBridgeFamily (n+1)) (i : Fin (n+1)) := brownianScaledTranslated (x i) 1 (p i)
    (∫⁻ p, ENNReal.ofReal (brownianTodaRealWeight T H (w p))*F ((fun i ↦ x i+p i T),w p) ∂μ) =
      ∫⁻ y, ENNReal.ofReal (independentHeatDensity T x y) * (∫⁻ p,
        ENNReal.ofReal (brownianTodaRealWeight T H (brownianTodaPinnedPaths T x y p))*
        F (y,brownianTodaPinnedPaths T x y p) ∂μ) := by
  let X := Fin (n+1) → ℝ
  let Y := Fin (n+1) → C(Iic T,ℝ)
  let D := BrownianBridgeFamily (n+1)
  let μ : Measure D := Measure.pi fun _ ↦ brownianPathLaw
  let C (p : D) (i : Fin (n+1)) := bridgeCenteredWindow T (p i)
  let ν := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw.map (bridgeCenteredWindow T)
  let γ := Measure.pi fun i : Fin (n+1) ↦ gaussianReal (x i) T
  let w (p : D) (i : Fin (n+1)) := brownianScaledTranslated (x i) 1 (p i)
  let E (p : D) (i : Fin (n+1)) := x i+p i T
  let J (p : D) : X × Y := (E p,C p)
  let U (p : X × Y) (i : Fin (n+1)) := joinTodaWindow T (x i) (p.1 i) (p.2 i)
  let G (p : X × Y) := ENNReal.ofReal (brownianTodaRealWeight T H (U p))*F (p.1,U p)
  have mE : Measurable E := Measurable.of_eval fun i ↦
    ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)).const_add _
  have mC : Measurable C := Measurable.of_eval fun i ↦ (measurable_bridgeCenteredWindow T).comp (measurable_pi_apply i)
  have mJ : Measurable J := mE.prodMk mC
  have mU : Measurable U := by
    apply Measurable.of_eval
    intro i
    have mEval : Measurable (fun p : X × Y ↦ (p.1 i,p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_joinTodaWindow T (x i)).comp mEval
  have mG : Measurable G := ((measurable_brownianTodaRealWeight T H).comp mU).ennreal_ofReal.mul
    (mF.comp (measurable_fst.prodMk mU))
  have hJ : μ.map J = γ.prod ν := map_family_endpoint_centeredWindow hT x
  have hν : μ.map C = ν := Measure.pi_map_pi (fun _ ↦ (measurable_bridgeCenteredWindow T).aemeasurable)
  have hRaw (p : D) : G (J p) = ENNReal.ofReal (brownianTodaRealWeight T H (w p))*F (E p,w p) := by
    have he (i : Fin (n+1)) : EqOn (U (J p) i) (w p i) (Iic T) := joinTodaWindow_eq_scaled T (x i) (p i)
    change _ * F (E p,U (J p)) = _
    rw [hF (E p) _ _ he]
    rw [endpointTodaWeight_congr T H _ _ he]
  have hPin (y : X) (p : D) : G (y,C p) =
      ENNReal.ofReal (brownianTodaRealWeight T H (brownianTodaPinnedPaths T x y p))*
        F (y,brownianTodaPinnedPaths T x y p) := by
    have he (i : Fin (n+1)) : EqOn (U (y,C p) i) (brownianTodaPinnedPaths T x y p i) (Iic T) :=
      joinTodaWindow_eq_pinned T (x i) (y i) (p i)
    unfold G
    rw [endpointTodaWeight_congr T H _ _ he,hF y _ _ he]
  let f (y : X) := ENNReal.ofReal (independentHeatDensity T x y)
  have mf : Measurable f := by
    apply Measurable.ennreal_ofReal
    unfold independentHeatDensity
    apply Finset.measurable_prod
    intro i _
    simp_rw [heatKernel_apply]
    fun_prop
  have hγ : γ = volume.withDensity f := by
    have hMarg (i : Fin (n+1)) : gaussianReal (x i) T = volume.withDensity
        (fun y ↦ ENNReal.ofReal (heatKernel T (y-x i))) := by
      rw [gaussianReal_of_var_ne_zero _ hT.ne']
      congr 1
      funext y
      rw [gaussianPDF,gaussianPDFReal,heatKernel_apply]
    simp_rw [γ,hMarg]
    exact volume_withDensity_pi_real (fun i y ↦ heatKernel T (y-x i))
      (fun i ↦ (integrable_heatKernel T).comp_sub_right (x i)) (fun i y ↦ heatKernel_nonneg _ _)
  change (∫⁻ p, ENNReal.ofReal (brownianTodaRealWeight T H (w p))*F (E p,w p) ∂μ) = _
  simp_rw [← hRaw]
  rw [← lintegral_map mG mJ,hJ,lintegral_prod _ mG.aemeasurable,hγ,
    lintegral_withDensity_eq_lintegral_mul _ mf mG.lintegral_prod_right']
  apply lintegral_congr fun y ↦ congrArg (fun r ↦ f y*r) ?_
  have my : Measurable (fun b : Y ↦ G (y,b)) := mG.comp measurable_prodMk_left
  rw [← hν,lintegral_map my mC]
  exact lintegral_congr (hPin y)

end HalfSpaceKPZ.Polymer
