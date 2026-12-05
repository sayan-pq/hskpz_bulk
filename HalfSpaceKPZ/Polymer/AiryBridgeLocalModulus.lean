module

public import HalfSpaceKPZ.Polymer.AiryBridgeTheorem72
public import HalfSpaceKPZ.Polymer.AiryBridgeModulusJoining
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-! # Local critical moduli for the Airy bridge representation -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The physical point in a slab corresponding to a unit-interval point.
Outside the unit interval the time is clamped to an endpoint. -/
def airyBridgeUnitTime (T : ℝ≥0) (x : ℝ) : Iic T :=
  ⟨min (x.toNNReal*T) T,min_le_right _ _⟩

theorem continuous_airyBridgeUnitTime (T : ℝ≥0) : Continuous (airyBridgeUnitTime T) :=
  ((continuous_real_toNNReal.mul continuous_const).min continuous_const).subtype_mk _

theorem coe_airyBridgeUnitTime {T : ℝ≥0} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ((airyBridgeUnitTime T x).val:ℝ) = x*(T:ℝ) := by
  have h : x.toNNReal ≤ 1 := by
    exact_mod_cast (show (x.toNNReal:ℝ) ≤ 1 by rw [Real.coe_toNNReal _ hx.1]; exact hx.2)
  have hT : x.toNNReal*T ≤ T := mul_le_of_le_one_left zero_le h
  simp only [airyBridgeUnitTime,min_eq_left hT,NNReal.coe_mul,Real.coe_toNNReal _ hx.1]

/-- The path after subtracting its endpoint chord, on the unit interval. -/
@[expose] def airyBridgeCenteredUnit (T : ℝ≥0) (f : C(Iic T,ℝ)) (x : ℝ) : ℝ :=
  f (airyBridgeUnitTime T x)-((1-x)*f (⟨0,by change (0:ℝ≥0) ≤ T; exact bot_le⟩ : Iic T)+x*f ⟨T,le_rfl⟩)

/-- Failure of the critical modulus for the centered path. -/
@[expose] def airyBridgeLocalModulusBad (T : ℝ≥0) (B : ℝ) : Set C(Iic T,ℝ) :=
  {f | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
    B*sqrt (dist s t*(1-log (dist s t))) <
      dist (airyBridgeCenteredUnit T f s) (airyBridgeCenteredUnit T f t)}

theorem continuous_airyBridgeCenteredUnit (T : ℝ≥0) (f : C(Iic T,ℝ)) :
    Continuous (airyBridgeCenteredUnit T f) :=
  (f.continuous.comp (continuous_airyBridgeUnitTime T)).sub (by fun_prop)

theorem airyBridgeCenteredUnit_endpoints (T : ℝ≥0) (f : C(Iic T,ℝ)) :
    airyBridgeCenteredUnit T f 0 = airyBridgeCenteredUnit T f 1 := by
  have h₀ : airyBridgeUnitTime T 0 = (⟨0,by change (0:ℝ≥0) ≤ T; exact bot_le⟩ : Iic T) :=
    Subtype.ext (by simp [airyBridgeUnitTime])
  have h₁ : airyBridgeUnitTime T 1 = ⟨T,le_rfl⟩ := Subtype.ext (by simp [airyBridgeUnitTime])
  simp [airyBridgeCenteredUnit,h₀,h₁]

theorem isOpen_airyBridgeLocalModulusBad (T : ℝ≥0) (B : ℝ) :
    IsOpen (airyBridgeLocalModulusBad T B) := by
  have m (x : ℝ) : Continuous (fun f : C(Iic T,ℝ) ↦ airyBridgeCenteredUnit T f x) := by
    unfold airyBridgeCenteredUnit
    exact (continuous_id.eval_const _).sub
      ((continuous_const.mul (continuous_id.eval_const _)).add
        (continuous_const.mul (continuous_id.eval_const _)))
  rw [show airyBridgeLocalModulusBad T B =
    ⋃ (s : Icc (0:ℝ) 1) (t : Icc (0:ℝ) 1), {f |
      B*sqrt (dist s.val t.val*(1-log (dist s.val t.val))) <
        dist (airyBridgeCenteredUnit T f s) (airyBridgeCenteredUnit T f t)} by
      ext f
      simp only [airyBridgeLocalModulusBad,mem_ofPred_eq,mem_iUnion]
      exact ⟨fun ⟨x,hx,y,hy,h⟩ ↦ ⟨⟨x,hx⟩,⟨y,hy⟩,h⟩,
        fun ⟨x,y,h⟩ ↦ ⟨x,x.property,y,y.property,h⟩⟩]
  exact isOpen_iUnion fun s ↦ isOpen_iUnion fun t ↦ isOpen_lt continuous_const ((m s).dist (m t))

theorem measurable_airyBridgeLocalRestrict {T : ℝ≥0} :
    Measurable (fun f : C(ℝ≥0,ℝ) ↦ f.restrict (Iic T)) :=
  (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable

theorem measure_apply_le_add_etvDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S : Set X}
    (mS : MeasurableSet S) : μ S ≤ ν S+etvDist μ ν := by
  have h := (VectorMeasure.eNorm_measure_le_variation (μ.toSignedMeasure-ν.toSignedMeasure) S).trans
    (measure_mono (subset_univ S))
  change _ ≤ VectorMeasure.etvDist μ.toSignedMeasure ν.toSignedMeasure at h
  rw [← etvDist_eq_etvDist_toSignedMeasure, sub_apply,
    Measure.toSignedMeasure_apply_measurable mS,Measure.toSignedMeasure_apply_measurable mS] at h
  have hm := ENNReal.toReal_mono (etvDist_ne_top _ _) h
  rw [toReal_eNorm,Real.norm_eq_abs] at hm
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,etvDist_ne_top _ _⟩)).mp
  rw [ENNReal.toReal_add (measure_ne_top _ _) (etvDist_ne_top _ _)]
  change μ.real S ≤ ν.real S+(etvDist μ ν).toReal
  linarith only [(le_abs_self _).trans hm]

/-- A uniform one-component modulus bound transfers to the Airy slabs,
with the large component probability and the total-variation error added. -/
theorem measure_airyBridgeAiry_local_modulus_bad_le {n m k pairs : ℕ}
    (hk : k ≤ n+1) {T : ℝ≥0} (hT : 0 < T) {δ : ℝ} (hδ : 0 ≤ δ)
    (a B : ℝ) (q ε : ℝ≥0∞) (i : Fin k)
    (hSingle : ∀ d : ℕ, d+1 ≤ 4*pairs →
      ∀ (p : BrownianBridgeBandParameters (d+1) 0 0), StrictAnti p.1 → StrictAnti p.2.1 →
      ∀ j : Fin (d+1), brownianAvoidingBridgeFamilyKernel (sqrt 2) hT p
        ((fun f ↦ (f j).restrict (Iic T)) ⁻¹' airyBridgeLocalModulusBad T B) ≤ q)
    (hTV : etvDist
      ((airyBridgeAiryExteriorLaw n (m+1) a T ⊗ₘ airyCloseBridgeKernel n (m+1) hT δ).map
        (airyBridgeTopReadout hk T ∘ Prod.snd))
      (parabolicAiryRankedPathLaw.map (airyBridgeTopReadout hk T ∘ airyBridgeSlabPaths n (m+1) a T)) ≤ ε) :
    parabolicAiryRankedPathLaw
      {f | ∃ r : Fin (m+1), airyBridgeTopReadout hk T (airyBridgeSlabPaths n (m+1) a T f) r i ∈
        airyBridgeLocalModulusBad T B} ≤
      airyBridgeAiryExteriorLaw n (m+1) a T (airyBridgeLargeComponentEvent (5*δ) pairs)+
        ((m+1:ℕ):ℝ≥0∞)*q+ε := by
  let ν := airyBridgeAiryExteriorLaw n (m+1) a T
  let K := airyCloseBridgeKernel n (m+1) hT δ
  let bad := airyBridgeLargeComponentEvent (n := n) (m := m+1) (5*δ) pairs
  let SF := airyBridgeTopReadout (m := m+1) hk T
  let E : Set (Fin (m+1) → Fin k → C(Iic T,ℝ)) :=
    {g | ∃ r, g r i ∈ airyBridgeLocalModulusBad T B}
  have mE : MeasurableSet E := by
    rw [show E = ⋃ r : Fin (m+1), (fun g : Fin (m+1) → Fin k → C(Iic T,ℝ) ↦ g r i) ⁻¹'
      airyBridgeLocalModulusBad T B by ext g; simp [E]]
    exact MeasurableSet.iUnion fun r ↦ (isOpen_airyBridgeLocalModulusBad T B).measurableSet.preimage
      ((measurable_pi_apply i).comp (measurable_pi_apply r))
  have mSF := measurable_airyBridgeTopReadout (m := m+1) hk T
  have mGS := mSF.comp (continuous_airyBridgeSlabPaths n (m+1) a T).measurable
  have mBad := measurableSet_airyBridgeLargeComponentEvent (n := n) (m := m+1) (5*δ) pairs
  have hPoint : ∀ᵐ z ∂ν, K z (SF ⁻¹' E) ≤
      bad.indicator (fun _ ↦ (1:ℝ≥0∞)) z+((m+1:ℕ):ℝ≥0∞)*q := by
    filter_upwards [ae_airyBridgeAiryExteriorLaw_strictAnti n (m+1) a T,
      ae_airyBridgeAiryExteriorLaw_full_ne_zero n (m+1) a hT] with z hPins hFull
    by_cases hb : z ∈ bad
    · rw [indicator_of_mem hb]
      exact (measure_mono (subset_univ _)).trans (by simp [K])
    have hClose : airyBridgeReferenceKernel n (m+1) (sqrt 2) hT z
        (Prod.mk z ⁻¹' airyBridgeCloseEvent n (m+1) T δ) ≠ 0 := by
      exact (pos_mono (preimage_mono
        (airyBridgeFullEvent_subset_close n (m+1) T δ)) hFull.bot_lt).ne'
    let A (r : Fin (m+1)) : Set (AiryBridgeSlabs n (m+1)) :=
      (fun f ↦ (f r (Fin.castLE hk i)).restrict (Iic T)) ⁻¹' airyBridgeLocalModulusBad T B
    have hEach (r : Fin (m+1)) : K z (A r) ≤ q := by
      obtain ⟨d,e,⟨j,hj⟩,⟨l,u,hlu,hC⟩,hAdj,hSep⟩ :=
        exists_airyBridgeComponent_enumeration δ z.1 r (Fin.castLE hk i)
      have hd : d+1 ≤ 4*pairs := by
        by_contra! hn
        exact hb ⟨r,l,u,by omega,fun s hs ht ↦ by
          obtain h|h := hC s hs ht
          · exact Or.inl (h.trans (by linarith only [hδ]))
          · exact Or.inr (h.trans (by linarith only [hδ]))⟩
      let η (f : AiryBridgeSlabs n (m+1)) : BrownianBridgeFamily (d+1) := fun a ↦ f r (e a)
      let Q := (fun f : BrownianBridgeFamily (d+1) ↦ (f j).restrict (Iic T)) ⁻¹'
        airyBridgeLocalModulusBad T B
      have mη : Measurable η := Measurable.of_eval fun j ↦
        (measurable_pi_apply (e j)).comp (measurable_pi_apply r)
      have mQ : MeasurableSet Q := (isOpen_airyBridgeLocalModulusBad T B).measurableSet.preimage
        (measurable_airyBridgeLocalRestrict.comp (measurable_pi_apply j))
      have hA : A r = η ⁻¹' Q := by ext f; simp only [A,η,Q,mem_preimage,hj]
      rw [hA,← Measure.map_apply mη mQ, map_airyCloseBridgeKernel_component_eq_ordered hT δ z r e hAdj hSep hClose]
      exact hSingle d hd _ ((hPins r.castSucc).comp_strictMono e.strictMono)
        ((hPins r.succ).comp_strictMono e.strictMono) j
    rw [indicator_of_notMem hb,zero_add, show SF ⁻¹' E = ⋃ r, A r by ext f; simp [E,SF,A,airyBridgeTopReadout]]
    exact (measure_iUnion_fintype_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ q) (fun r _ ↦ hEach r)).trans_eq (by simp))
  have hMass : ((ν ⊗ₘ K).map (SF ∘ Prod.snd)) E ≤ ν bad+((m+1:ℕ):ℝ≥0∞)*q := by
    rw [Measure.map_apply (mSF.comp measurable_snd) mE,
      Measure.compProd_apply ((mSF.comp measurable_snd) mE)]
    refine (lintegral_mono_ae hPoint).trans_eq ?_
    rw [lintegral_add_right _ measurable_const]
    simp only [lintegral_const,measure_univ,mul_one]
    change (∫⁻ z, bad.indicator (1 : AiryBridgeExterior n (m+1) → ℝ≥0∞) z ∂ν)+_ = _
    rw [lintegral_indicator_one (show MeasurableSet bad from mBad)]
  have h := measure_apply_le_add_etvDist (parabolicAiryRankedPathLaw.map
    (SF ∘ airyBridgeSlabPaths n (m+1) a T)) ((ν ⊗ₘ K).map (SF ∘ Prod.snd)) mE
  rw [etvDist_comm] at h
  change parabolicAiryRankedPathLaw ((SF ∘ airyBridgeSlabPaths n (m+1) a T) ⁻¹' E) ≤ _
  rw [← Measure.map_apply mGS mE]
  exact h.trans (add_le_add hMass hTV)

end HalfSpaceKPZ.Polymer
