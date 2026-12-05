module

public import HalfSpaceKPZ.Polymer.AiryLastPassageDrivenComparison

/-! # Joint law of the bridge exterior, bridges, and Brownian drivers -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

abbrev AiryBridgeDrivenSample (n ℓ : ℕ) :=
  AiryBridgeExterior n ℓ × (AiryBridgeSlabs n ℓ × (ℕ → C(ℝ≥0,ℝ)))

/-- Draw the exterior, the relaxed bridge family, and independent Brownian drivers. -/
@[expose] def airyBridgeDrivenLaw (n ℓ : ℕ) {T : ℝ≥0} (hT : 0 < T) (a δ : ℝ) :
    Measure (AiryBridgeDrivenSample n ℓ) :=
  airyBridgeAiryExteriorLaw n ℓ a T ⊗ₘ
    (airyCloseBridgeKernel n ℓ hT δ).prod (Kernel.const _ brownianMelonDriverLaw)

instance (n ℓ : ℕ) {T : ℝ≥0} (hT : 0 < T) (a δ : ℝ) :
    IsProbabilityMeasure (airyBridgeDrivenLaw n ℓ hT a δ) := by
  unfold airyBridgeDrivenLaw
  infer_instance

/-- The compact window obtained after replacing the isolated bridge samples. -/
@[expose] def airyBridgeDrivenWindow {n m k : ℕ} (hk : k ≤ n+1) (T : ℝ≥0) (δ : ℝ)
    (q : AiryBridgeDrivenSample n (m+1)) : Fin k → C(Iic ((m+1:ℕ)*T),ℝ) :=
  airyBridgeStitchWindow m k T (airyBridgeTopReadout hk T
    (airyBridgeDrivenSlabs T δ q.1 q.2.1 q.2.2))

theorem measurable_airyBridgeDrivenWindow {n m k : ℕ} (hk : k ≤ n+1)
    {T : ℝ≥0} (hT : 0 < T) (δ : ℝ) :
    Measurable (airyBridgeDrivenWindow (m := m) hk T δ) :=
  (measurable_airyBridgeStitchWindow m k hT).comp
    ((measurable_airyBridgeTopReadout hk T).comp (measurable_airyBridgeDrivenSlabs T δ))

theorem map_airyBridgeDrivenLaw_exterior {n ℓ : ℕ} {T : ℝ≥0} (hT : 0 < T) (a δ : ℝ) :
    (airyBridgeDrivenLaw n ℓ hT a δ).map Prod.fst = airyBridgeAiryExteriorLaw n ℓ a T := by
  exact Measure.fst_compProd _ _

theorem map_airyBridgeDrivenLaw_drivers {n ℓ : ℕ} {T : ℝ≥0} (hT : 0 < T) (a δ : ℝ) :
    (airyBridgeDrivenLaw n ℓ hT a δ).map (fun q ↦ q.2.2) = brownianMelonDriverLaw := by
  ext s ms
  let ν := airyBridgeAiryExteriorLaw n ℓ a T
  let K := airyCloseBridgeKernel n ℓ hT δ
  let F : AiryBridgeDrivenSample n ℓ → (ℕ → C(ℝ≥0,ℝ)) := fun q ↦ q.2.2
  have mF : Measurable F := measurable_snd.comp measurable_snd
  rw [Measure.map_apply mF ms,airyBridgeDrivenLaw,Measure.compProd_apply (mF ms)]
  have h (z : AiryBridgeExterior n ℓ) :
      ((K.prod (Kernel.const _ brownianMelonDriverLaw)) z) (Prod.mk z ⁻¹' (F ⁻¹' s)) =
        brownianMelonDriverLaw s := by
    rw [Kernel.prod_apply,Kernel.const_apply]
    change ((K z).prod brownianMelonDriverLaw) (Prod.snd ⁻¹' s) = _
    rw [← Measure.map_apply measurable_snd ms]
    exact congrArg (fun μ : Measure (ℕ → C(ℝ≥0,ℝ)) ↦ μ s) Measure.snd_prod
  change (∫⁻ z, ((K.prod (Kernel.const _ brownianMelonDriverLaw)) z) (Prod.mk z ⁻¹' (F ⁻¹' s)) ∂ν) = _
  simp only [h,lintegral_const,measure_univ,mul_one]

theorem map_airyBridgeDrivenLaw_window {n m k : ℕ} (hk : k ≤ n+1)
    {T : ℝ≥0} (hT : 0 < T) (a δ : ℝ) :
    (airyBridgeDrivenLaw n (m+1) hT a δ).map (airyBridgeDrivenWindow hk T δ) =
      (airyBridgeAiryExteriorLaw n (m+1) a T ⊗ₘ airyCloseBridgeKernel n (m+1) hT δ).map
        (airyBridgeStitchWindow m k T ∘ airyBridgeTopReadout hk T ∘ Prod.snd) := by
  let ν := airyBridgeAiryExteriorLaw n (m+1) a T
  let K := airyCloseBridgeKernel n (m+1) hT δ
  let F := airyBridgeStitchWindow m k T ∘ airyBridgeTopReadout hk T
  let G := airyBridgeDrivenWindow (m := m) hk T δ
  have mF : Measurable F := (measurable_airyBridgeStitchWindow m k hT).comp
    (measurable_airyBridgeTopReadout hk T)
  have mG : Measurable G := measurable_airyBridgeDrivenWindow hk hT δ
  have hClamp : F ∘ clampAiryBridgeSlabs T = F := by
    funext f
    apply congrArg (airyBridgeStitchWindow m k T)
    funext r i
    ext s
    exact clampAiryBridge_apply_of_le s.property _
  ext s ms
  change (airyBridgeDrivenLaw n (m+1) hT a δ).map G s = (ν ⊗ₘ K).map (F ∘ Prod.snd) s
  rw [Measure.map_apply mG ms,Measure.map_apply (mF.comp measurable_snd) ms,
    airyBridgeDrivenLaw,Measure.compProd_apply (mG ms),Measure.compProd_apply ((mF.comp measurable_snd) ms)]
  apply lintegral_congr_ae
  filter_upwards [ae_airyBridgeAiryExteriorLaw_full_ne_zero n (m+1) a hT] with z hz
  have hClose : airyBridgeReferenceKernel n (m+1) (sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeCloseEvent n (m+1) T δ) ≠ 0 :=
    (pos_mono (preimage_mono (airyBridgeFullEvent_subset_close n (m+1) T δ)) hz.bot_lt).ne'
  let D (q : AiryBridgeSlabs n (m+1) × (ℕ → C(ℝ≥0,ℝ))) :=
    airyBridgeDrivenSlabs T δ z q.1 q.2
  have mD : Measurable D := (measurable_airyBridgeDrivenSlabs T δ).comp measurable_prodMk_left
  rw [Kernel.prod_apply,Kernel.const_apply]
  change ((K z).prod brownianMelonDriverLaw) (D ⁻¹' (F ⁻¹' s)) = K z (F ⁻¹' s)
  rw [← Measure.map_apply mD (mF ms),map_airyBridgeDrivenSlabs_eq_close hT δ z hClose,
    Measure.map_apply (measurable_clampAiryBridgeSlabs T) (mF ms),preimage_preimage]
  change K z ((F ∘ clampAiryBridgeSlabs T) ⁻¹' s) = _
  rw [hClamp]

theorem ae_airyBridgeDrivenLaw_pins {n ℓ : ℕ} {T : ℝ≥0} (hT : 0 < T) (a δ : ℝ) :
    ∀ᵐ q ∂airyBridgeDrivenLaw n ℓ hT a δ,
      ∀ r i, airyBridgeDrivenSlabs T δ q.1 q.2.1 q.2.2 r i 0 = q.1.1 r.castSucc i ∧
        airyBridgeDrivenSlabs T δ q.1 q.2.1 q.2.2 r i T = q.1.1 r.succ i := by
  classical
  let D (q : AiryBridgeDrivenSample n ℓ) := airyBridgeDrivenSlabs T δ q.1 q.2.1 q.2.2
  have mD : Measurable D := measurable_airyBridgeDrivenSlabs T δ
  have mZ : Measurable (fun q : AiryBridgeDrivenSample n ℓ ↦ q.1.1) :=
    measurable_fst.comp measurable_fst
  have hM : MeasurableSet {q : AiryBridgeDrivenSample n ℓ | ∀ r i, D q r i 0 = q.1.1 r.castSucc i ∧
      D q r i T = q.1.1 r.succ i} := by
    rw [show {q : AiryBridgeDrivenSample n ℓ | ∀ r i, D q r i 0 = q.1.1 r.castSucc i ∧
        D q r i T = q.1.1 r.succ i} = ⋂ r : Fin ℓ, ⋂ i : Fin (n+1),
          {q | D q r i 0 = q.1.1 r.castSucc i ∧ D q r i T = q.1.1 r.succ i} by
        ext q; simp only [mem_ofPred_eq,mem_iInter]]
    refine MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun i ↦ ?_
    have mP := (measurable_pi_apply i).comp ((measurable_pi_apply r).comp mD)
    exact (measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp mP)
      ((measurable_pi_apply i).comp ((measurable_pi_apply r.castSucc).comp mZ))).inter
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval T).comp mP)
        ((measurable_pi_apply i).comp ((measurable_pi_apply r.succ).comp mZ)))
  apply Measure.ae_compProd_of_ae_ae hM
  filter_upwards with z
  rw [Kernel.prod_apply,Kernel.const_apply]
  have hRef : ∀ᵐ q ∂(airyCloseBridgeKernel n ℓ hT δ z).prod brownianMelonDriverLaw,
      ∀ r i, q.1 r i 0 = z.1 r.castSucc i ∧ q.1 r i T = z.1 r.succ i := by
    exact Measure.quasiMeasurePreserving_fst.ae (ae_airyCloseBridgeKernel_pins hT δ z)
  filter_upwards [hRef] with q hq
  intro r i
  by_cases hi : airyBridgeRankActive δ z.1 r i
  · simpa only [D,airyBridgeDrivenSlabs,ite_eq_left hi,clampAiryBridge_apply_of_le zero_le,
      clampAiryBridge_apply_of_le le_rfl] using hq r i
  · simp only [D,airyBridgeDrivenSlabs,ite_eq_right hi]
    rw [airyBridgeFromDriver_apply zero_le,airyBridgeFromDriver_apply le_rfl]
    have hGrid : airyBridgeGridTime ℓ T r.castSucc+T = airyBridgeGridTime ℓ T r.succ := by
      simp only [airyBridgeGridTime,Fin.val_succ,Fin.val_castSucc,Nat.cast_succ,add_mul,one_mul]
    simp [bridgePinLine,NNReal.coe_pos.mpr hT |>.ne',hGrid]

end HalfSpaceKPZ.Polymer
