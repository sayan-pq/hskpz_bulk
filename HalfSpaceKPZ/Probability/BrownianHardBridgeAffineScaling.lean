module

public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgeKernel
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation

/-! # Affine scaling of avoiding Brownian bridge families -/

noncomputable section
public section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

/-- The pins and both barrier families transformed by the common scaling. -/
@[expose] def scaledAffineBrownianBridgeBandParameters {n l u : ℕ} (T c : ℝ≥0) (d e : ℝ)
    (p : BrownianBridgeBandParameters n l u) : BrownianBridgeBandParameters n l u :=
  (fun i ↦ p.1 i/(c:ℝ)+d,fun i ↦ p.2.1 i/(c:ℝ)+d+e*(T:ℝ),
    scaledAffineBrownianBridgeFamily l c d e p.2.2.1,
    scaledAffineBrownianBridgeFamily u c d e p.2.2.2)

/-- Common affine scaling preserves all strict comparisons on the
appropriately scaled interval. -/
theorem preimage_scaledAffineBrownianBridgeFamily_bandEvent
    {n l u : ℕ} {T c : ℝ≥0} (hc : 0 < c) (d e : ℝ)
    (L : BrownianBridgeFamily l) (U : BrownianBridgeFamily u) :
    scaledAffineBrownianBridgeFamily n c d e ⁻¹'
        brownianBridgeBandEvent T (scaledAffineBrownianBridgeFamily l c d e L)
          (scaledAffineBrownianBridgeFamily u c d e U) =
      brownianBridgeBandEvent (c^2*T) L U := by
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  have h (f g : C(ℝ≥0,ℝ)) :
      (∀ t ≤ T, scaledAffineBridgePath c d e f t < scaledAffineBridgePath c d e g t) ↔
        ∀ t ≤ c^2*T, f t < g t := by
    have hAt (t : ℝ≥0) :
        scaledAffineBridgePath c d e f t < scaledAffineBridgePath c d e g t ↔ f (c^2*t) < g (c^2*t) := by
      change (c:ℝ)⁻¹*f (c^2*t)+d+e*(t:ℝ) < (c:ℝ)⁻¹*g (c^2*t)+d+e*(t:ℝ) ↔ _
      rw [add_lt_add_iff_right,add_lt_add_iff_right]
      exact mul_lt_mul_iff_of_pos_left (inv_pos.mpr hc')
    constructor
    · intro h s hs
      let t := s/c^2
      have ht : t ≤ T := (div_le_iff₀ (pow_pos hc 2)).mpr (by rwa [mul_comm])
      have he : c^2*t = s := by
        unfold t
        rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ hc.ne')]
      simpa only [he] using (hAt t).mp (h t ht)
    · intro h t ht
      exact (hAt t).mpr (h (c^2*t) (mul_le_mul_of_nonneg_left ht (pow_nonneg hc.le 2)))
  ext f
  change ((∀ i j : Fin n, i < j → _) ∧ _) ↔ _
  simp only [mem_ofPred_eq,brownianBridgeBandEvent,scaledAffineBrownianBridgeFamily,h]

private theorem map_scaledAffineBrownianBridgeFamily_reference
    {n l u : ℕ} {T c : ℝ≥0} (hc : 0 < c) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) (d e : ℝ)
    (p : BrownianBridgeBandParameters n l u) :
    (brownianBridgeFamilyReferenceKernel σ (mul_pos (pow_pos hc 2) hT) p).map
        (scaledAffineBrownianBridgeFamily n c d e) =
      brownianBridgeFamilyReferenceKernel σ hT (scaledAffineBrownianBridgeBandParameters T c d e p) := by
  let F (x : BrownianBridgeFamily n) (i : Fin n) :=
    σ • brownianBridgePath (c^2*T) (p.1 i/σ) (p.2.1 i/σ) (x i)
  let q := scaledAffineBrownianBridgeBandParameters T c d e p
  let G (x : BrownianBridgeFamily n) (i : Fin n) :=
    σ • brownianBridgePath T (q.1 i/σ) (q.2.1 i/σ) (x i)
  let S (x : BrownianBridgeFamily n) (i : Fin n) := scaledBrownianPath c (x i)
  let N := Measure.pi (fun _ : Fin n ↦ brownianPathLaw)
  have mF : Measurable F := Measurable.of_eval fun i ↦
    (((measurable_brownianBridgePath _ _ _).const_smul σ).comp (measurable_pi_apply i))
  have mG : Measurable G := Measurable.of_eval fun i ↦
    (((measurable_brownianBridgePath _ _ _).const_smul σ).comp (measurable_pi_apply i))
  have mS : Measurable S :=
    Measurable.of_eval fun i ↦ (measurable_scaledBrownianPath c).comp (measurable_pi_apply i)
  have hS : N.map S = N := by
    unfold N S
    rw [Measure.pi_map_pi (fun _ ↦ (measurable_scaledBrownianPath c).aemeasurable),
      (hasLaw_scaledBrownianPath hc).map_eq]
  have hMap : scaledAffineBrownianBridgeFamily n c d e ∘ F = G ∘ S := by
    funext x i
    have hAffine (f : C(ℝ≥0,ℝ)) :
        scaledAffineBridgePath c d e (σ • f) = σ • scaledAffineBridgePath c (d/σ) (e/σ) f := by
      ext t
      simp only [scaledAffineBridgePath,ContinuousMap.coe_mk,FunLike.coe_smul,
        Pi.smul_apply,smul_eq_mul]
      field_simp [hσ.ne']
    change scaledAffineBridgePath c d e (σ • brownianBridgePath (c^2*T)
      (p.1 i/σ) (p.2.1 i/σ) (x i)) = G (S x) i
    rw [hAffine,scaledAffineBridgePath_brownianBridgePath hc hT]
    unfold G S
    congr 2
    · change p.1 i/σ/(c:ℝ)+d/σ = (p.1 i/(c:ℝ)+d)/σ
      ring
    · change p.2.1 i/σ/(c:ℝ)+d/σ+e/σ*(T:ℝ) = (p.2.1 i/(c:ℝ)+d+e*(T:ℝ))/σ
      ring
  rw [brownianBridgeFamilyReferenceKernel_apply,brownianBridgeFamilyReferenceKernel_apply]
  change (N.map F).map (scaledAffineBrownianBridgeFamily n c d e) = N.map G
  rw [Measure.map_map (measurable_scaledAffineBrownianBridgeFamily _ _ _ _) mF,hMap,
    ← Measure.map_map mG mS,hS]

/-- The exact conditioned avoiding law commutes with Brownian scaling
and any common affine height correction, at every finite width. -/
theorem map_scaledAffineBrownianBridgeFamily_avoiding
    {n l u : ℕ} {T c : ℝ≥0} (hc : 0 < c) (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) (d e : ℝ)
    (p : BrownianBridgeBandParameters n l u) :
    (brownianAvoidingBridgeFamilyKernel σ (mul_pos (pow_pos hc 2) hT) p).map
        (scaledAffineBrownianBridgeFamily n c d e) =
      brownianAvoidingBridgeFamilyKernel σ hT (scaledAffineBrownianBridgeBandParameters T c d e p) := by
  let A := scaledAffineBrownianBridgeFamily n c d e
  let q := scaledAffineBrownianBridgeBandParameters T c d e p
  let μ := brownianBridgeFamilyReferenceKernel σ (mul_pos (pow_pos hc 2) hT) p
  let ν := brownianBridgeFamilyReferenceKernel σ hT q
  let U := brownianBridgeBandEvent (n := n) (c^2*T) p.2.2.1 p.2.2.2
  let V := brownianBridgeBandEvent (n := n) T q.2.2.1 q.2.2.2
  have hA : Measurable A := measurable_scaledAffineBrownianBridgeFamily _ _ _ _
  have hMap : μ.map A = ν := map_scaledAffineBrownianBridgeFamily_reference hc hT hσ d e p
  have hPre : A ⁻¹' V = U := preimage_scaledAffineBrownianBridgeFamily_bandEvent hc d e _ _
  have mV : MeasurableSet V := measurableSet_brownianBridgeBandEvent T _ _
  have hMass : μ U = ν V := by rw [← hMap,Measure.map_apply hA mV,hPre]
  change (if μ U = 0 then μ else (μ U)⁻¹ • μ.restrict U).map A =
    if ν V = 0 then ν else (ν V)⁻¹ • ν.restrict V
  rw [hMass]
  split_ifs
  · exact hMap
  · rw [Measure.map_smul _ hA.aemeasurable,← hPre,← Measure.restrict_map hA mV,hMap]

end HalfSpaceKPZ
