module

public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgeContinuity
public import HalfSpaceKPZ.Polymer.BrownianBridgePairGap

/-! # Combining the pair and external-wall boundary exclusions -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Pair no-tangency and the individual external-wall exclusions give
almost-sure agreement of the weak and strict band constraints. -/
theorem ae_brownianBridgeFamilyReference_weak_imp_strict_of_wall {n l u : ℕ} {σ : ℝ}
    (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters n l u)
    (h₀ : StrictAnti p.1) (hT₀ : StrictAnti p.2.1)
    (hBelow : ∀ (i : Fin n) (j : Fin l), ∀ᵐ x ∂brownianPathLaw,
      (∀ t ≤ T, p.2.2.1 j t ≤ (σ • brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) x) t) →
      ∀ t ≤ T, p.2.2.1 j t < (σ • brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) x) t)
    (hAbove : ∀ (i : Fin n) (j : Fin u), ∀ᵐ x ∂brownianPathLaw,
      (∀ t ≤ T, (σ • brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) x) t ≤ p.2.2.2 j t) →
      ∀ t ≤ T, (σ • brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) x) t < p.2.2.2 j t) :
    ∀ᵐ x ∂brownianBridgeFamilyReferenceKernel σ hT p,
      x ∈ brownianBridgeWeakBandEvent T p.2.2.1 p.2.2.2 →
        x ∈ brownianBridgeBandEvent T p.2.2.1 p.2.2.2 := by
  let μ := Measure.pi (fun _ : Fin n ↦ brownianPathLaw)
  let G (x : BrownianBridgeFamily n) (i : Fin n) :=
    σ • brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) (x i)
  have cG : Continuous G := (continuous_continuousBridgeFamilyReferenceMap σ hT).comp
    (continuous_const.prodMk continuous_id)
  rw [brownianBridgeFamilyReferenceKernel_apply]
  change ∀ᵐ f ∂μ.map G, _
  have hm : MeasurableSet {f : BrownianBridgeFamily n |
      f ∈ brownianBridgeWeakBandEvent T p.2.2.1 p.2.2.2 →
      f ∈ brownianBridgeBandEvent T p.2.2.1 p.2.2.2} := by
    rw [show {f : BrownianBridgeFamily n | f ∈ brownianBridgeWeakBandEvent T p.2.2.1 p.2.2.2 →
        f ∈ brownianBridgeBandEvent T p.2.2.1 p.2.2.2} =
        (brownianBridgeWeakBandEvent T p.2.2.1 p.2.2.2)ᶜ ∪
          brownianBridgeBandEvent T p.2.2.1 p.2.2.2 by
      ext f
      simp only [mem_ofPred_eq,mem_union,mem_compl_iff]
      tauto]
    exact (measurableSet_brownianBridgeWeakBandEvent T _ _).compl.union
      (measurableSet_brownianBridgeBandEvent T _ _)
  rw [ae_map_iff cG.measurable.aemeasurable hm]
  have hPair (i j : Fin n) : ∀ᵐ x ∂μ,
      i < j → (∀ t ≤ T, G x j t ≤ G x i t) → ∀ t ≤ T, G x j t < G x i t := by
    by_cases hij : i < j
    · have h := ae_brownianBridgeFamily_strict_iff_weak hT (fun i ↦ p.1 i/σ) (fun i ↦ p.2.1 i/σ)
        (fun _ : Fin 1 ↦ j) (fun _ : Fin 1 ↦ i)
        (fun _ ↦ (div_lt_div_iff_of_pos_right hσ).mpr (h₀ hij))
        (fun _ ↦ (div_lt_div_iff_of_pos_right hσ).mpr (hT₀ hij))
      filter_upwards [h] with x hx
      intro _ hLe t ht
      have hh := (hx 0).2 (fun v hv ↦ (mul_le_mul_iff_of_pos_left hσ).mp (hLe v hv)) t ht
      exact mul_lt_mul_of_pos_left hh hσ
    · exact Eventually.of_forall (fun _ h ↦ (hij h).elim)
  have hEval (i : Fin n) : μ.map (fun x ↦ x i) = brownianPathLaw := by
    unfold μ
    rw [Measure.pi_map_eval]
    simp
  have hL (i : Fin n) (j : Fin l) : ∀ᵐ x ∂μ,
      (∀ t ≤ T, p.2.2.1 j t ≤ G x i t) → ∀ t ≤ T, p.2.2.1 j t < G x i t := by
    have h := hBelow i j
    rw [← hEval i] at h
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h
  have hU (i : Fin n) (j : Fin u) : ∀ᵐ x ∂μ,
      (∀ t ≤ T, G x i t ≤ p.2.2.2 j t) → ∀ t ≤ T, G x i t < p.2.2.2 j t := by
    have h := hAbove i j
    rw [← hEval i] at h
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hPair i)),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hL i)),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hU i))] with x hx hxL hxU
  rintro ⟨hO,hL,hU⟩
  exact ⟨fun i j hij ↦ hx i j hij (hO i j hij),fun i j ↦ hxL i j (hL i j),fun i j ↦ hxU i j (hU i j)⟩

end HalfSpaceKPZ.Polymer
