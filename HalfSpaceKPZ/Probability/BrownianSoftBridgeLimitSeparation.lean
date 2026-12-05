module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeAcceptance
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Compact

/-! # Separation in soft Gibbs limits from conditional acceptance control -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Any weak limit of soft Gibbs redraws with tight inverse acceptances has
no equal resampled ranks at each deterministic interior point. The proof
does not require separation of prelimit endpoint values. -/
theorem measure_gap_eq_zero_of_tendsto_softNearestLower_of_acceptance {m : ℕ} {σ : ℝ}
    (hσ : 0 < σ) {T s : ℝ≥0} (hs : 0 < s) (hsT : s < T)
    (H : ℕ → C(ℝ,ℝ)) (hH : ∀ n x, 0 ≤ H n x)
    (ν : ℕ → ProbabilityMeasure (BrownianCompactOneLowerParameters m T))
    {lim : ProbabilityMeasure (Fin (m+1) → C(Iic T,ℝ))}
    {ls : ℕ → ProbabilityMeasure (Fin (m+1) → C(Iic T,ℝ))} (hlim : Tendsto ls atTop (𝓝 lim))
    (hLaw : ∀ᶠ n in atTop, (ls n).toMeasure =
      ((ν n).toMeasure.compProd (brownianSoftNearestLowerCompactKernel m σ (hs.trans hsT) (H n))).map Prod.snd)
    (hAcceptance : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ᶠ n in atTop,
      (ν n).toMeasure {p | brownianSoftNearestLowerAcceptance m σ (hs.trans hsT) (H n) p < δ} ≤ η)
    {i j : Fin (m+1)} (hij : i ≠ j) : lim.toMeasure {f | f i ⟨s,hsT.le⟩ = f j ⟨s,hsT.le⟩} = 0 := by
  let U := Fin (m+1) → C(Iic T,ℝ)
  let q : Iic T := ⟨s,hsT.le⟩
  let G (f : U) := f i q-f j q
  let C := (√(2*π*((2*(⟨σ^2,sq_nonneg σ⟩*brownianBridgeInteriorVariance T s):ℝ≥0):ℝ)))⁻¹
  have hG : Continuous G := ((continuous_eval_const q).comp (continuous_apply i)).sub
    ((continuous_eval_const q).comp (continuous_apply j))
  refine le_antisymm ?_ zero_le
  apply le_of_forall_pos_le_add
  intro η hη
  have hHalf : 0 < η/2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ,hδ,hZ⟩ := hAcceptance (η/2) hHalf
  have hC : Tendsto (fun e : ℝ ↦ δ⁻¹*ENNReal.ofReal (C*(2*e))) (𝓝[>] 0) (𝓝 0) := by
    have hF : Continuous (fun e : ℝ ↦ C*(2*e)) := by fun_prop
    have hF' : Tendsto (fun e : ℝ ↦ C*(2*e)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hF.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    have hC := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hF'
    have hC' := ENNReal.Tendsto.const_mul (a := δ⁻¹) hC (Or.inr (ENNReal.inv_ne_top.mpr hδ))
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero] using hC'
  have hPos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,heSmall⟩ := (hPos.and (hC.eventually_le_const hHalf)).exists
  let V : Set U := {f | |G f| < e}
  have hV : IsOpen V := isOpen_lt hG.abs continuous_const
  have hSub : {f | f i q = f j q} ⊆ V := fun f hf ↦ by
    change |f i q-f j q| < e
    rw [show f i q = f j q from hf,sub_self,abs_zero]
    exact he
  apply (measure_mono hSub).trans
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hV).trans
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [hLaw,hZ] with n hEq hSmall
  rw [hEq]
  refine (measure_mono (show V ⊆ {f : U | |G f| ≤ e} from fun f hf ↦ (show |G f| < e from hf).le)).trans ?_
  have h := measure_compProd_brownianSoftNearestLowerCompactKernel_gap_smallBall_le hσ hs hsT
    (H n) (hH n) (ν n).toMeasure hδ hij e
  exact h.trans ((add_le_add hSmall heSmall).trans_eq (by rw [ENNReal.add_halves,zero_add]))

end HalfSpaceKPZ
