import AHMeasureCompat
import AggarwalHuang.BridgeCountMoments

/-!
# A high-probability count bound controls the bridge compression trace
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

theorem bridgeCount_trace_le_of_upper_tail
    {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s : ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    (heatPairCountCompression t u x y s).trace ≤ B+(n:ℝ)*
      (dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩).real
        {z | B < (gueCountAbove s z:ℝ)} := by
  let μ := dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
  haveI : IsProbabilityMeasure μ := dysonBridgeMarginalMeasure_isProbabilityMeasure ht hu _ _
  let N := fun z : Fin n → ℝ => (gueCountAbove s z:ℝ)
  let S := {z : Fin n → ℝ | B < N z}
  have hN : Measurable N :=
    (Measurable.of_discrete (f := fun a : ℕ => (a:ℝ))).comp (measurable_gueCountAbove s)
  have hS : MeasurableSet S := measurableSet_lt measurable_const hN
  have hBound (z : Fin n → ℝ) : N z ≤ (n:ℝ) := by
    change (gueCountAbove s z:ℝ) ≤ (n:ℝ)
    exact_mod_cast (show gueCountAbove s z ≤ n by simpa using gueCountAbove_le_card s z)
  have hNI : Integrable N μ :=
    (integrable_const (n:ℝ)).mono' hN.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg (gueCountAbove s z))]
      exact hBound z)
  have hPoint (z : Fin n → ℝ) : N z ≤ B+S.indicator (fun _ => (n:ℝ)) z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact (hBound z).trans (le_add_of_nonneg_left hB)
    · rw [indicator_of_notMem hz,add_zero]
      exact le_of_not_gt hz
  have hInt := integral_mono_ae hNI ((integrable_const B).add ((integrable_const (n:ℝ)).indicator hS))
    (ae_of_all _ hPoint)
  change (∫ z,N z ∂μ) ≤ ∫ z,B+S.indicator (fun _ => (n:ℝ)) z ∂μ at hInt
  rw [integral_add (integrable_const B) ((integrable_const (n:ℝ)).indicator hS),
    integral_const,integral_indicator hS,setIntegral_const,smul_eq_mul,smul_eq_mul] at hInt
  simp only [measureReal_univ_eq_one,one_mul] at hInt
  rw [integral_gueCountAbove_bridge_eq_trace ht hu hx hy s] at hInt
  simpa only [μ,S,mul_comm (n:ℝ)] using hInt

end
end AggarwalHuang
