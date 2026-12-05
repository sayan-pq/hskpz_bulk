module

public import HalfSpaceKPZ.Polymer.BrownianAvoidingBridgeNoBoundary
public import HalfSpaceKPZ.Probability.BrownianBridgeContinuousBarrier

/-! # Weak continuity of the avoiding bridge law at strictly compatible endpoints -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem ae_scaledBrownianBridge_strictLower_iff_weak {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) {x y : ℝ} (b : C(ℝ≥0,ℝ)) (hx : b 0 < x) (hy : b T < y) :
    ∀ᵐ p ∂brownianPathLaw,
      (∀ t ≤ T, b t ≤ (scaledBrownianBridgePath σ T x y p) t) ↔
      ∀ t ≤ T, b t < (scaledBrownianBridgePath σ T x y p) t := by
  let c : C(ℝ≥0,ℝ) := σ⁻¹ • b
  have hc (t : ℝ≥0) : c t = b t/σ := by
    change σ⁻¹*b t = _
    rw [div_eq_mul_inv,mul_comm]
  have h := ae_brownianBridge_strictBarrier_iff_weak hT c
    (show c 0 < x/σ by rw [hc]; exact (div_lt_div_iff_of_pos_right hσ).mpr hx)
    (show c T < y/σ by rw [hc]; exact (div_lt_div_iff_of_pos_right hσ).mpr hy)
  filter_upwards [h] with p hp
  simp_rw [hc] at hp
  unfold scaledBrownianBridgePath
  simp only [smul_apply,smul_eq_mul]
  constructor
  · intro h t ht
    have hWeak (s : ℝ≥0) (hs : s ≤ T) : b s/σ ≤ brownianBridgePath T (x/σ) (y/σ) p s :=
      (div_le_iff₀ hσ).mpr (by simpa only [mul_comm] using h s hs)
    simpa only [mul_comm] using (div_lt_iff₀ hσ).mp (hp.mp hWeak t ht)
  · exact fun h t ht ↦ (h t ht).le

end HalfSpaceKPZ.Polymer
