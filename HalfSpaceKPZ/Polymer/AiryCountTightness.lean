module

public import HalfSpaceKPZ.Polymer.AiryCountFredholm
public import HalfSpaceKPZ.Polymer.FiniteCountGeneratingTightness

/-! # Tightness of upper-ray count vectors from the weighted Airy limit -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem fredholmTerm_const_weight {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (K : X → X → ℝ) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    fredholmTerm (μ.withDensity (fun _ ↦ ENNReal.ofReal d)) K n = d^n*fredholmTerm μ K n := by
  let ν := μ.withDensity (fun _ ↦ ENNReal.ofReal d)
  have hPi : Measure.pi (fun _ : Fin n ↦ ν) =
      (ENNReal.ofReal d)^n • Measure.pi (fun _ : Fin n ↦ μ) := by
    apply Measure.pi_eq
    intro s hs
    rw [smul_apply,Measure.pi_pi]
    simp only [ν,withDensity_const,smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  unfold fredholmTerm
  change ((-1:ℝ)^n/(n.factorial:ℝ))*_ = _
  rw [hPi,integral_smul_measure,ENNReal.toReal_pow,ENNReal.toReal_ofReal hd,smul_eq_mul]
  ring

/-- The no-deletion end of the diagonal Airy PGF is normalized to one. -/
theorem tendsto_extendedAiryCountFredholm_const_zero {k : ℕ} (t b : Fin k → ℝ) :
    Tendsto (fun d : ℝ ↦ extendedAiryCountFredholm t b (fun _ ↦ d)) (𝓝[>] 0) (𝓝 1) := by
  let μ := extendedAiryGapRegion b
  let K (p q : Fin k × ℝ) := extendedAiryKernel (t p.1) p.2 (t q.1) q.2
  let f (n : ℕ) := fredholmTerm μ K n
  let _ : SigmaFinite μ := by unfold μ extendedAiryGapRegion; infer_instance
  have hs : Summable (fun n ↦ ‖f n‖) := summable_norm_extendedAiryFredholmTerm t b
  have h0 : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have h1 : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have h : Tendsto (fun d : ℝ ↦ ∑' n, d^n*f n) (𝓝[>] 0) (𝓝 (∑' n, (0:ℝ)^n*f n)) := by
    apply tendsto_tsum_of_dominated_convergence hs
    · intro n
      exact (((continuous_pow n).continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul_const _
    · filter_upwards [h0,h1] with d hd hd' n
      rw [norm_mul,norm_pow,Real.norm_of_nonneg hd.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hd.le hd'.le)
  have hZ : (∑' n, (0:ℝ)^n*f n) = 1 := by
    rw [tsum_eq_single 0]
    · simp only [pow_zero,one_mul,f,fredholmTerm_zero]
    · intro n hn
      rw [zero_pow hn,zero_mul]
  rw [hZ] at h
  refine h.congr' ?_
  filter_upwards [h0] with d hd
  unfold extendedAiryCountFredholm gramFredholmDet
  apply tsum_congr
  intro n
  exact (fredholmTerm_const_weight μ K hd.le n).symm

/-- The constant retention weights tend to the no-deletion value as
the mark approaches one from below. -/
theorem tendsto_extendedAiryCountFredholm_retention_one {k : ℕ} (t b : Fin k → ℝ) :
    Tendsto (fun z : ℝ ↦ extendedAiryCountFredholm t b (fun _ ↦ 1-z)) (𝓝[<] 1) (𝓝 1) := by
  have hC : Tendsto (fun z : ℝ ↦ 1-z) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have hCont : Continuous (fun z : ℝ ↦ 1-z) := continuous_const.sub continuous_id
      simpa only [sub_self] using (hCont.continuousAt (x := (1:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    · have hWithin : ∀ᶠ z : ℝ in 𝓝[<] 1, z < 1 := self_mem_nhdsWithin
      exact hWithin.mono fun z hz ↦ sub_pos.mpr hz
  exact (tendsto_extendedAiryCountFredholm_const_zero t b).comp hC

/-- The vector of labelled upper-ray counts in the finite Hermite law. -/
@[expose] def hermiteSoftEdgeUpperCountLaw {k : ℕ} (n : ℕ) (t b : Fin (k+1) → ℝ) (ht : StrictMono t) :
    Measure (Fin (k+1) → ℕ) :=
  (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).map (fun ω j ↦
    configurationAboveCount (hermiteSoftEdgeConfiguration n ω j) (b j))

end HalfSpaceKPZ.Polymer
