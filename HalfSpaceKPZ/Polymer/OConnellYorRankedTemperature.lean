module

public import HalfSpaceKPZ.Polymer.OConnellYorRankedPaths
public import HalfSpaceKPZ.Polymer.OConnellYorHistoryClockDilation
public import HalfSpaceKPZ.Probability.BrownianScaling
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Exact time and temperature scaling of the finite ranked partition -/

noncomputable section
public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

/-- Scale time and the noise lines simultaneously. -/
@[expose] def oyScaledLines (β α : ℝ) (f : ℕ → C(ℝ,ℝ)) (j : ℕ) : C(ℝ,ℝ) :=
  ⟨fun t ↦ β * f j (α*t), by fun_prop⟩

private theorem oyJumpHistoryPartition_dilation {w : ℕ} {a b : OYParticleConfiguration w}
    (p : OYJumpHistory a b) {α : ℝ} (hα : 0 < α) (β : ℝ) (f : ℕ → C(ℝ,ℝ))
    (L : ℕ) (t : ℝ) :
    oyJumpHistoryPartition β f L p 0 (α*t) =
      α^p.length * oyJumpHistoryPartition 1 (oyScaledLines β α f) L p 0 t := by
  let g (u : Fin p.length → ℝ) (i : Fin p.length) := α*u i
  have hg : Measurable g := Measurable.of_eval (fun i ↦ measurable_const.mul (measurable_pi_apply i))
  have hWeight (u : Fin p.length → ℝ) :
      oyJumpHistoryWeight β f L p 0 (α*t) (g u) =
        oyJumpHistoryWeight 1 (oyScaledLines β α f) L p 0 t u := by
    simp only [oyJumpHistoryWeight,oyJumpHistoryEnergy,g,oyPathTimes_dilation,oyScaledLines,
      ContinuousMap.coe_mk,one_mul,mul_sum,mul_sub]
  have hInt := integral_map (μ := volume.restrict (oyJumpSimplex p.length 0 t)) hg.aemeasurable
    (continuous_oyJumpHistoryWeight β f L p 0 (α*t)).aestronglyMeasurable
  rw [map_restrict_oyJumpSimplex_dilation p.length hα t,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hα.le _))] at hInt
  simp only [hWeight,smul_eq_mul] at hInt
  change (α^p.length)⁻¹ * oyJumpHistoryPartition β f L p 0 (α*t) =
    oyJumpHistoryPartition 1 (oyScaledLines β α f) L p 0 t at hInt
  rw [← hInt,mul_inv_cancel_left₀ (pow_pos hα _).ne']

/-- The Jacobian of the time dilation only depends on the two configurations. -/
theorem oyNonintersectingLinePartition_dilation {w : ℕ} (a b : OYParticleConfiguration w)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    oyNonintersectingLinePartition β f L a b 0 (α*t) =
      α^((∑ i, b.level i)-(∑ i, a.level i)) *
        oyNonintersectingLinePartition 1 (oyScaledLines β α f) L a b 0 t := by
  rw [oyNonintersectingLinePartition_eq_sum_history _ _ _ _ _ (mul_nonneg hα.le ht),
    oyNonintersectingLinePartition_eq_sum_history _ _ _ _ _ ht,mul_sum]
  exact sum_congr rfl (fun p _ ↦ p.length_eq_displacement ▸
    oyJumpHistoryPartition_dilation p hα β f L t)

/-- Consecutive `k`-particle entrances and exits have displacement `k*(n+1-k)`. -/
theorem oyRankedPartition_dilation (n k : ℕ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    (f : ℕ → C(ℝ,ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    oyRankedPartition n k β f (α*t) =
      α^(k*(n+1-k)) * oyRankedPartition n k 1 (oyScaledLines β α f) t := by
  unfold oyRankedPartition
  rw [oyNonintersectingLinePartition_dilation _ _ hα β f n ht]
  simp only [oyConsecutiveParticleConfiguration,sum_add_distrib, sum_const,Finset.card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul,zero_add,Nat.add_sub_cancel]

/-- Each scaled log ratio receives the exact difference of its clock degrees. -/
theorem oyRankedLogPartition_dilation (n : ℕ) (i : Fin (n+1)) {α : ℝ} (hα : 0 < α)
    (β : ℝ) (f : ℕ → C(ℝ,ℝ)) {t : ℝ} (ht : 0 < t) :
    oyRankedLogPartition n β f i (α*t) =
      oyRankedLogPartition n 1 (oyScaledLines β α f) i t + ((n:ℝ)-2*i.val)*log α := by
  unfold oyRankedLogPartition
  rw [oyRankedPartition_dilation n (i.val+1) hα β f ht.le,
    oyRankedPartition_dilation n i.val hα β f ht.le,
    log_mul (pow_pos hα _).ne' (oyRankedPartition_pos _ _ _ _ ht).ne',
    log_mul (pow_pos hα _).ne' (oyRankedPartition_pos _ _ _ _ ht).ne',
    log_pow,log_pow]
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  rw [Nat.cast_mul,Nat.cast_mul,Nat.add_sub_add_right,Nat.cast_sub hi,
    Nat.cast_sub (show i.val ≤ n+1 by omega)]
  push_cast
  ring

private theorem scaled_twoSidedBrownianPath (c : ℝ≥0) (p : BrownianPathPair) (t : ℝ) :
    twoSidedBrownianPath (scaledBrownianPath c p.1,scaledBrownianPath c p.2) t =
      (c:ℝ)⁻¹ * twoSidedBrownianPath p ((c:ℝ)^2*t) := by
  by_cases ht : 0 ≤ t
  · rw [← Real.coe_toNNReal t ht,← NNReal.coe_pow,← NNReal.coe_mul,
      twoSidedBrownianPath_nonneg,twoSidedBrownianPath_nonneg]
    simp only [scaledBrownianPath,ContinuousMap.coe_mk,mul_zero]
    ring
  · nth_rw 1 2 [show t = -(((-t).toNNReal:ℝ≥0):ℝ) by
      rw [Real.coe_toNNReal _ (neg_nonneg.mpr (le_of_not_ge ht)),neg_neg]]
    rw [mul_neg,← NNReal.coe_pow,← NNReal.coe_mul,
      twoSidedBrownianPath_nonpos,twoSidedBrownianPath_nonpos]
    simp only [scaledBrownianPath,ContinuousMap.coe_mk,mul_zero]
    ring

/-- The simultaneous time and space scaling of all Brownian lines preserves
their entire law on the product of the two-sided continuous path spaces. -/
theorem hasLaw_oyScaledBrownianLines {c : ℝ≥0} (hc : 0 < c) :
    HasLaw (fun ω ↦ oyScaledLines (c:ℝ)⁻¹ ((c:ℝ)^2) (oyBrownianLines ω))
      (oyBrownianLaw.map oyBrownianLines) oyBrownianLaw := by
  let g : BrownianPathPair → BrownianPathPair := Prod.map (scaledBrownianPath c) (scaledBrownianPath c)
  let G (ω : OYBrownianSample) (j : ℕ) := g (ω j)
  have hsc := measurable_scaledBrownianPath c
  have hg : Measurable g := hsc.prodMap hsc
  have hgLaw : brownianPathPairLaw.map g = brownianPathPairLaw := by
    unfold brownianPathPairLaw
    rw [← Measure.map_prod_map _ _ hsc hsc,(hasLaw_scaledBrownianPath hc).map_eq]
  have hG : MeasurePreserving G oyBrownianLaw oyBrownianLaw := by
    refine ⟨Measurable.of_eval (fun j ↦ hg.comp (measurable_pi_apply j)),?_⟩
    unfold oyBrownianLaw
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ hg)]
    simp only [hgLaw]
  have hB : Measurable oyBrownianLines :=
    Measurable.of_eval (fun j ↦ measurable_twoSidedBrownianPath.comp (measurable_pi_apply j))
  have hLaw : HasLaw oyBrownianLines (oyBrownianLaw.map oyBrownianLines) oyBrownianLaw :=
    ⟨hB.aemeasurable,rfl⟩
  apply (hLaw.fun_comp hG.hasLaw).congr
  exact ae_of_all _ fun ω ↦ funext fun j ↦ ContinuousMap.ext fun t ↦
    (scaled_twoSidedBrownianPath c (ω j) t).symm

/-- Change a path of all the unit-temperature ranks to the raw time scale
corresponding to the clock dilation factor `α`. -/
@[expose] def oyRankedPathDilation (n : ℕ) {α : ℝ} (hα : 0 < α)
    (p : Fin (n+1) → C(Ioi (0:ℝ),ℝ)) (i : Fin (n+1)) : C(Ioi (0:ℝ),ℝ) :=
  ⟨fun t ↦ p i ⟨t.val/α,div_pos t.property hα⟩ + ((n:ℝ)-2*i.val)*log α,
    (p i).continuous.comp ((continuous_subtypeVal.div_const α).subtype_mk _) |>.add continuous_const⟩

theorem measurable_oyRankedPathDilation (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Measurable (oyRankedPathDilation n hα) := by
  let : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  refine Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
  exact ((ContinuousMap.measurable_eval (⟨t.val/α,div_pos t.property hα⟩ : Ioi (0:ℝ))).comp
    (measurable_pi_apply i)).add_const _

/-- The original Brownian OY path laws are related by the clock dilation on
every rank and every positive time, with temperature equal to `1/c`. -/
theorem oyRankedPathLaw_eq_map_dilation (n : ℕ) {c : ℝ≥0} (hc : 0 < c) :
    oyRankedPathLaw n (c:ℝ)⁻¹ =
      (oyRankedPathLaw n 1).map
        (oyRankedPathDilation n (α := (c:ℝ)^2) (pow_pos (by exact_mod_cast hc) 2)) := by
  have hcR : 0 < (c:ℝ) := by exact_mod_cast hc
  let α : ℝ := (c:ℝ)^2
  have hα : 0 < α := pow_pos hcR _
  let D := oyRankedPathDilation n hα
  let B := oyScaledLines (c:ℝ)⁻¹ α
  have hB := hasLaw_oyScaledBrownianLines hc
  have hBrownian : Measurable oyBrownianLines :=
    Measurable.of_eval (fun j ↦ measurable_twoSidedBrownianPath.comp (measurable_pi_apply j))
  have hd : Measurable D := measurable_oyRankedPathDilation n hα
  have hu : Measurable (oyRankedPath n 1) := measurable_oyRankedPath n 1
  have hPath := (HasLaw.mk (hd.comp hu).aemeasurable rfl).fun_comp hB
  have hEq (ω : OYBrownianSample) :
      D (oyRankedPath n 1 (B (oyBrownianLines ω))) =
        oyRankedPath n (c:ℝ)⁻¹ (oyBrownianLines ω) := by
    funext i
    apply ContinuousMap.ext
    intro t
    change _ + _ = oyRankedLogPartition n (c:ℝ)⁻¹ (oyBrownianLines ω) i t.val
    have h := oyRankedLogPartition_dilation n i hα (c:ℝ)⁻¹ (oyBrownianLines ω)
      (div_pos t.property hα)
    rw [show α*(t.val/α) = t.val by field_simp [hα.ne']] at h
    exact h.symm
  have hMapped := (hPath.congr (ae_of_all _ fun ω ↦ (hEq ω).symm)).map_eq
  change oyRankedPathLaw n (c:ℝ)⁻¹ = ((oyBrownianLaw.map oyBrownianLines).map
    (D ∘ oyRankedPath n 1)) at hMapped
  rw [Measure.map_map (hd.comp hu) hBrownian] at hMapped
  exact hMapped.trans (Measure.map_map hd (hu.comp hBrownian)).symm

end HalfSpaceKPZ.Polymer
