module

public import HalfSpaceKPZ.Probability.BrownianHardScalarKernel
public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgeContinuity
import HalfSpaceKPZ.Probability.BrownianBridgeContinuousBarrier
import HalfSpaceKPZ.Probability.BrownianOneSidedBridgePositivity
import HalfSpaceKPZ.Polymer.BrownianAvoidingBridgeNoBoundary

/-! # Weak continuity of compact hard redraws at strict compatible pins -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Hard bridges depend weakly continuously on both pin vectors and the
entire lower wall at strictly ordered compatible data. -/
theorem continuousAt_brownianHardNearestLowerCompactProbability (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (P : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ))
    (h₀ : StrictAnti P.1.1) (h₁ : StrictAnti P.1.2)
    (hL₀ : P.2 ⟨0, mem_Iic.mpr zero_le⟩ < P.1.1 (Fin.last m))
    (hL₁ : P.2 ⟨T, le_rfl⟩ < P.1.2 (Fin.last m)) :
    ContinuousAt (brownianHardNearestLowerCompactProbability m σ hT) P := by
  let B := brownianCompactOneLowerBandParameters m T
  let Q := B P
  have h₀' : StrictAnti Q.1 := h₀
  have h₁' : StrictAnti Q.2.1 := h₁
  have hLow (i : Fin (m+1)) (j : Fin 1) : Q.2.2.1 j 0 < Q.1 i ∧ Q.2.2.1 j T < Q.2.1 i := by
    constructor
    · change P.2 ⟨min 0 T, _⟩ < P.1.1 i
      simp only [min_eq_left (show (0:ℝ≥0) ≤ T from bot_le)]
      exact hL₀.trans_le (h₀.antitone (Fin.le_last i))
    · change P.2 ⟨min T T, _⟩ < P.1.2 i
      simp only [min_self]
      exact hL₁.trans_le (h₁.antitone (Fin.le_last i))
  have hReg : ∀ᵐ f ∂brownianBridgeFamilyReferenceKernel σ hT Q,
      f ∈ brownianBridgeWeakBandEvent T Q.2.2.1 Q.2.2.2 →
        f ∈ brownianBridgeBandEvent T Q.2.2.1 Q.2.2.2 := by
    apply Polymer.ae_brownianBridgeFamilyReference_weak_imp_strict_of_wall hσ hT Q h₀' h₁'
    · intro i j
      let L := σ⁻¹ • Q.2.2.1 j
      have hL (u : ℝ≥0) : L u = Q.2.2.1 j u/σ := inv_mul_eq_div ..
      have hs : L 0 < Q.1 i/σ := by rw [hL]; exact div_lt_div_of_pos_right (hLow i j).1 hσ
      have ht : L T < Q.2.1 i/σ := by rw [hL]; exact div_lt_div_of_pos_right (hLow i j).2 hσ
      filter_upwards [ae_brownianBridge_strictBarrier_iff_weak hT L hs ht] with w hw
      intro hWeak t hTt
      have h := hw.mp (fun u hu ↦ by
        rw [hL]
        exact (div_le_iff₀ hσ).2 (by simpa only [smul_apply,smul_eq_mul,mul_comm] using hWeak u hu)) t hTt
      rw [hL] at h
      simpa only [smul_apply,smul_eq_mul,mul_comm] using (div_lt_iff₀ hσ).1 h
    · intro _ j
      exact Fin.elim0 j
  have hMass : 0 < brownianBridgeFamilyReferenceKernel σ hT Q
      (brownianBridgeBandEvent T Q.2.2.1 Q.2.2.2) :=
    brownianBridgeFamilyReferenceKernel_band_pos_above hσ hT Q h₀' h₁'
      (fun i j ↦ (hLow i j).1) (fun i j ↦ (hLow i j).2)
  have hC := continuousAt_brownianAvoidingBridgeFamilyKernel_of_no_boundary σ hT Q hMass hReg
  have hP : Tendsto B (𝓝 P) (𝓝 Q) := (continuous_brownianCompactOneLowerBandParameters m T).continuousAt
  have hBR : Tendsto (fun p ↦ (brownianAvoidingBridgeFamilyKernel σ hT (B p)).toProbabilityMeasure)
      (𝓝 P) (𝓝 (brownianAvoidingBridgeFamilyKernel σ hT Q).toProbabilityMeasure) := hC.tendsto.comp hP
  have hK := (ProbabilityMeasure.continuous_map
    (continuous_brownianBridgeWindowRestrict_finite (n := m+1) T)).continuousAt.tendsto.comp hBR
  change Tendsto (brownianHardNearestLowerCompactProbability m σ hT) (𝓝 P)
    (𝓝 (brownianHardNearestLowerCompactProbability m σ hT P))
  rw [brownianHardNearestLowerCompactProbability_eq_map m σ hT P]
  exact hK.congr' (Filter.Eventually.of_forall fun p ↦
    (brownianHardNearestLowerCompactProbability_eq_map m σ hT p).symm)

end HalfSpaceKPZ
