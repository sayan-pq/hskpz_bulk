module

public import HalfSpaceKPZ.Probability.BridgeBarrier
public import HalfSpaceKPZ.Probability.BrownianPathVersion
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Independence.Kernel.IndepFun

/-! # Endpoint disintegration of a complete continuous Brownian window -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Restrict a continuous path to the closed window from zero to `T`. -/
@[expose] def brownianClosedWindow (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) : C(Iic T,ℝ) :=
  p.comp ⟨Subtype.val,continuous_subtypeVal⟩

theorem measurable_brownianClosedWindow (T : ℝ≥0) : Measurable (brownianClosedWindow T) :=
  ContinuousMap.measurable_iff_eval.mpr fun s ↦ ContinuousMap.measurable_eval s.val

@[expose] def bridgeCenteredWindow (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) : C(Iic T,ℝ) :=
  brownianClosedWindow T (brownianBridgePath T 0 0 p)

theorem bridgeCenteredWindow_apply (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) (s : Iic T) :
    bridgeCenteredWindow T p s = brownianCenteredBridge T p s := by
  change centeredBridge T (fun s (p : C(ℝ≥0,ℝ)) ↦ p s) s p + (0 + (s.val:ℝ)/(T:ℝ)*(0-0)) = _
  rw [sub_self,mul_zero,add_zero,add_zero]
  rfl

theorem measurable_bridgeCenteredWindow (T : ℝ≥0) : Measurable (bridgeCenteredWindow T) :=
  (measurable_brownianClosedWindow T).comp (measurable_brownianBridgePath T 0 0)

/-- The scalar endpoint is independent of the centered continuous
Brownian bridge on its complete compact domain. -/
theorem map_brownianEndpoint_centeredWindow {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦ (p T,bridgeCenteredWindow T p)) =
      (gaussianReal 0 T).prod (brownianPathLaw.map (bridgeCenteredWindow T)) := by
  let E (p : C(Iic T,ℝ)) (s : Iic T) := p s
  let B := bridgeCenteredWindow T
  let Y (p : C(ℝ≥0,ℝ)) := p T
  have hE : E ∘ B = brownianCenteredBridge T := funext fun p ↦ funext (bridgeCenteredWindow_apply T p)
  have hSigma : (ContinuousMap.measurableSpace : MeasurableSpace C(Iic T,ℝ)) =
      (inferInstance : MeasurableSpace (Iic T → ℝ)).comap E := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.pi,MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp,Function.comp_def,E]
  have hI : IndepFun Y B brownianPathLaw := by
    have h := (indepFun_centeredBridge_endpoint isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
      hT.ne').symm
    change IndepFun Y (brownianCenteredBridge T) brownianPathLaw at h
    rw [←hE] at h
    unfold IndepFun Kernel.IndepFun at h ⊢
    rw [hSigma,MeasurableSpace.comap_comp]
    exact h
  have mY : Measurable Y := ContinuousMap.measurable_eval T
  have mB : Measurable B := measurable_bridgeCenteredWindow T
  rw [indepFun_iff_map_prod_eq_prod_map_map mY.aemeasurable mB.aemeasurable] at hI
  rw [(isBrownianReal_eval_brownianPathLaw.hasLaw_eval T).map_eq] at hI
  exact hI

@[expose] def brownianScaledTranslated (a σ : ℝ) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t ↦ a+σ*p t,continuous_const.add (p.continuous.const_mul _)⟩

/-- Integrating an arbitrary nonnegative measurable function of the
endpoint and the full continuous window disintegrates into Gaussian
endpoints and scaled pinned bridge paths. -/
theorem lintegral_scaledBrownianWindow_endpoint {T : ℝ≥0} (hT : 0 < T) (a σ : ℝ) (hσ : σ ≠ 0)
    (f : ℝ × C(Iic T,ℝ) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ p, f (a+σ*p T,brownianClosedWindow T (brownianScaledTranslated a σ p)) ∂brownianPathLaw) =
      ∫⁻ y, ENNReal.ofReal (heatKernel ((σ^2).toNNReal*T) (y-a)) *
        (∫⁻ b, f (y,brownianClosedWindow T (scaledBrownianBridgePath σ T a y b)) ∂brownianPathLaw) := by
  let W (z : ℝ × C(Iic T,ℝ)) : C(Iic T,ℝ) :=
    ⟨fun s ↦ σ*z.2 s+(a+(s.val:ℝ)/(T:ℝ)*(z.1-a)), by
      fun_prop⟩
  let Q (p : C(ℝ≥0,ℝ)) := (p T,bridgeCenteredWindow T p)
  let F (z : ℝ × C(Iic T,ℝ)) := (z.1,W z)
  let v : ℝ≥0 := (σ^2).toNNReal*T
  let J (y : ℝ) := a+σ*y
  have mJ : Measurable J := by unfold J; fun_prop
  have mW : Measurable W := ContinuousMap.measurable_iff_eval.mpr fun s ↦ by
    have mS : Measurable (fun z : ℝ × C(Iic T,ℝ) ↦ z.2) := measurable_snd
    have mA : Measurable (fun z : ℝ × C(Iic T,ℝ) ↦ z.1) := measurable_fst
    have mB := (ContinuousMap.measurable_eval (Y := ℝ) s).comp mS
    exact (mB.const_mul σ).add (((mA.sub_const a).const_mul _).const_add a)
  have mF : Measurable F := measurable_fst.prodMk mW
  have mQ : Measurable Q := (ContinuousMap.measurable_eval T).prodMk (measurable_bridgeCenteredWindow T)
  have hF (p : C(ℝ≥0,ℝ)) : (a+σ*p T,brownianClosedWindow T (brownianScaledTranslated a σ p)) =
      F (J (p T),bridgeCenteredWindow T p) := by
    refine Prod.ext ?_ ?_
    · rfl
    ext s
    change a+σ*p s.val = σ*bridgeCenteredWindow T p s+(a+(s.val:ℝ)/(T:ℝ)*(J (p T)-a))
    rw [bridgeCenteredWindow_apply]
    change a+σ*p s.val = σ*(p s.val-(s.val:ℝ)/(T:ℝ)*p T)+(a+(s.val:ℝ)/(T:ℝ)*(J (p T)-a))
    unfold J
    ring
  have hBridge (y : ℝ) (p : C(ℝ≥0,ℝ)) : W (y,bridgeCenteredWindow T p) =
      brownianClosedWindow T (scaledBrownianBridgePath σ T a y p) := by
    ext s
    change σ*bridgeCenteredWindow T p s+(a+(s.val:ℝ)/(T:ℝ)*(y-a)) =
      σ*(centeredBridge T (fun s (p : C(ℝ≥0,ℝ)) ↦ p s) s p+(a/σ+(s.val:ℝ)/(T:ℝ)*(y/σ-a/σ)))
    rw [bridgeCenteredWindow_apply]
    change σ*(p s.val-(s.val:ℝ)/(T:ℝ)*p T)+(a+(s.val:ℝ)/(T:ℝ)*(y-a)) =
      σ*((p s.val-(s.val:ℝ)/(T:ℝ)*p T)+(a/σ+(s.val:ℝ)/(T:ℝ)*(y/σ-a/σ)))
    field_simp
  have hJ : (gaussianReal 0 T).map J = gaussianReal a v := by
    have h₀ : HasLaw id (gaussianReal 0 T) (gaussianReal 0 T) := HasLaw.id
    have h := gaussianReal_const_mul h₀ σ
    have h' := gaussianReal_add_const h a
    have he : NNReal.mk (σ^2) (sq_nonneg σ) = (σ^2).toNNReal := by
      apply NNReal.eq
      exact (Real.coe_toNNReal _ (sq_nonneg _)).symm
    simpa only [J,v,Function.comp_def,id_eq,mul_zero,zero_add,add_zero,add_comm,he] using h'.map_eq
  have hV : v ≠ 0 := by
    have hP : 0 < v := mul_pos (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hσ)) hT
    exact hP.ne'
  simp_rw [hF]
  let J' := Prod.map J (id : C(Iic T,ℝ) → C(Iic T,ℝ))
  have mJ' : Measurable J' := mJ.prodMap measurable_id
  change (∫⁻ p, ((f ∘ F) ∘ J') (Q p) ∂brownianPathLaw) = _
  rw [←lintegral_map ((mf.comp mF).comp mJ') mQ,map_brownianEndpoint_centeredWindow hT]
  change (∫⁻ z, (f ∘ F) (J' z) ∂(gaussianReal 0 T).prod (brownianPathLaw.map (bridgeCenteredWindow T))) = _
  rw [←lintegral_map (mf.comp mF) mJ']
  rw [show J' = Prod.map J id from rfl,←Measure.map_prod_map _ _ mJ measurable_id,Measure.map_id,hJ,
    lintegral_prod _ (mf.comp mF).aemeasurable]
  have mG : Measurable (fun y ↦ ∫⁻ w, (f ∘ F) (y,w) ∂brownianPathLaw.map (bridgeCenteredWindow T)) :=
    (mf.comp mF).lintegral_prod_right'
  rw [gaussianReal_of_var_ne_zero a hV,lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF a v) mG]
  apply lintegral_congr
  intro y
  change gaussianPDF a v y * (∫⁻ w, ((f ∘ F) ∘ Prod.mk y) w ∂brownianPathLaw.map (bridgeCenteredWindow T)) = _
  rw [lintegral_map ((mf.comp mF).comp measurable_prodMk_left) (measurable_bridgeCenteredWindow T)]
  change ENNReal.ofReal (gaussianPDFReal a v y) * (∫⁻ p, f (y,W (y,bridgeCenteredWindow T p))
    ∂brownianPathLaw) = _
  have hPDF : gaussianPDFReal a v y = heatKernel v (y-a) := by
    rw [gaussianPDFReal,heatKernel_apply]
  simp_rw [hPDF,hBridge]
  rfl

end HalfSpaceKPZ
