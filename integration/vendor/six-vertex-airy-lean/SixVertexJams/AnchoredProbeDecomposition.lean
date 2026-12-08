import SixVertexJams.AnchoredProbeBlocks

/-!
# Exact drift and noise decomposition of the probe interpolation
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology BigOperators ENNReal

noncomputable section

/-- Glue two standardized paths with possibly distinct multipliers,
and add the deterministic left drift. -/
def scaledGlueUnitProbePath (S cL cR offset drift : ℝ) (p : UnitPath × UnitPath) : ContinuousPath :=
  ⟨fun t => cR * p.2 (clippedTime ((t + offset) / S)) -
    cL * p.1 (clippedTime (-(t + offset) / S)) + drift * max (-(t + offset)) 0, by
    have h : Continuous (fun t : ℝ => t + offset) := continuous_id.add continuous_const
    exact ((continuous_const.mul (p.2.continuous.comp (continuous_clippedTime.comp
      (h.div_const _)))).sub (continuous_const.mul (p.1.continuous.comp
      (continuous_clippedTime.comp (h.neg.div_const _))))).add
      (continuous_const.mul (h.neg.max continuous_const))⟩

/-- The deterministic gluing operation is continuous in the paths and all parameters,
when the time scale is positive. -/
theorem continuous_scaledGlueUnitProbePath :
    Continuous (fun z : (Ioi (0 : ℝ) × ℝ × ℝ × ℝ × ℝ) × (UnitPath × UnitPath) =>
      scaledGlueUnitProbePath z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let X := ((Ioi (0 : ℝ) × ℝ × ℝ × ℝ × ℝ) × (UnitPath × UnitPath)) × ℝ
  let S (z : X) : ℝ := z.1.1.1
  let cL (z : X) := z.1.1.2.1
  let cR (z : X) := z.1.1.2.2.1
  let de (z : X) := z.1.1.2.2.2.1
  let d (z : X) := z.1.1.2.2.2.2
  let pL (z : X) := z.1.2.1
  let pR (z : X) := z.1.2.2
  let t (z : X) := z.2 + de z
  have hS : Continuous S := continuous_subtype_val.comp
    (continuous_fst.comp (continuous_fst.comp continuous_fst))
  have h0 (z : X) : S z ≠ 0 := z.1.1.1.property.ne'
  have ht : Continuous t := by fun_prop
  have hpL : Continuous pL := by fun_prop
  have hpR : Continuous pR := by fun_prop
  have hcL : Continuous cL := by fun_prop
  have hcR : Continuous cR := by fun_prop
  have hd : Continuous d := by fun_prop
  change Continuous fun z : X => cR z * pR z (clippedTime (t z / S z)) -
    cL z * pL z (clippedTime (-(t z) / S z)) + d z * max (-(t z)) 0
  have hL := Continuous.comp continuous_eval (hpL.prodMk (continuous_clippedTime.comp (ht.neg.div hS h0)))
  have hR := Continuous.comp continuous_eval (hpR.prodMk (continuous_clippedTime.comp (ht.div hS h0)))
  exact ((hcR.mul hR).sub (hcL.mul hL)).add (hd.mul (ht.neg.max continuous_const))

theorem scaledGlueUnitProbePath_eq (S c d : ℝ) (p : UnitPath × UnitPath) :
    scaledGlueUnitProbePath S c c 0 d p = c • glueUnitProbePath S p +
      (⟨fun t : ℝ => d * max (-t) 0, continuous_const.mul (continuous_id.neg.max continuous_const)⟩ : ContinuousPath) := by
  ext t
  change c * p.2 (clippedTime ((t + 0) / S)) - c * p.1 (clippedTime (-(t + 0) / S)) +
    d * max (-(t + 0)) 0 =
    c * (p.2 (clippedTime (t / S)) - p.1 (clippedTime (-t / S))) + d * max (-t) 0
  simp only [add_zero]
  ring

private theorem rawWalkInterpolation_eq_clipped {N : ℕ} (hN : 0 < N)
    (z : Fin N → ℝ) {q : ℝ} (hq : q ≤ (N : ℝ)) :
    rawWalkInterpolation z q = walkInterpolation z (clippedTime (q / (N : ℝ))) := by
  rw [← rawWalkInterpolation_eq_walkInterpolation]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  rcases le_or_gt q 0 with h | h
  · have hr {s : ℝ} (hs : s ≤ 0) : rawWalkInterpolation z s = 0 := by
      unfold rawWalkInterpolation
      apply Finset.sum_eq_zero
      intro i _
      rw [clipUnit_of_nonpos (sub_nonpos.mpr (hs.trans (Nat.cast_nonneg _))), mul_zero]
    change rawWalkInterpolation z q = rawWalkInterpolation z ((N : ℝ) * clipUnit (q / (N : ℝ)))
    rw [clipUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hNr.le), mul_zero, hr h, hr le_rfl]
  change rawWalkInterpolation z q = rawWalkInterpolation z ((N : ℝ) * clipUnit (q / (N : ℝ)))
  rw [clipUnit_of_unit (div_nonneg h.le hNr.le) ((div_le_one hNr).mpr hq)]
  congr 1
  field_simp [hNr.ne']

private theorem rawWalkInterpolation_const {N : ℕ} (c q : ℝ) (h : q ≤ (N : ℝ)) :
    rawWalkInterpolation (fun _ : Fin N => c) q = c * max q 0 := by
  unfold rawWalkInterpolation
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => clipUnit (q - (j : ℝ))),
    clipUnit_sum_range]
  rw [max_eq_left (sub_nonpos.mpr h), sub_zero, max_comm]

private theorem rawWalkInterpolation_add {N : ℕ} (z w : Fin N → ℝ) (s : ℝ) :
    rawWalkInterpolation (fun i => z i + w i) s = rawWalkInterpolation z s + rawWalkInterpolation w s := by
  unfold rawWalkInterpolation
  simp only [add_mul, Finset.sum_add_distrib]

private theorem probeBlockScale_pos (W : Weights) {u : ℝ} (hu : 0 < u) {M : ℕ} (hM : 0 < M) :
    0 < probeBlockScale W u M :=
  mul_pos (Real.sqrt_pos.mpr (rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hu))
    (Real.sqrt_pos.mpr (by exact_mod_cast hM))

/-- On a window covered by the two blocks, this is exact equality of the actual
anchored process with independent standardized noise and a deterministic mean. -/
theorem anchoredProbePath_eq_scaledGlue (W : Weights) {N M : ℕ} (a : Fin N)
    (hL : M ≤ a.val) (hR : a.val + M ≤ N) (hM : 0 < M)
    {u k Q H center : ℝ} (hu : 0 < u) (huk : 0 < u + k) (hH : 0 < H) (hQ : 0 < Q)
    (x : Fin N → ℕ) (t : ℝ) (ht : |center + H * t - a.val| ≤ (M : ℝ)) :
    anchoredProbePath W u Q H center a x t =
    scaledGlueUnitProbePath ((M : ℝ) / H)
      (probeBlockScale W (u + k) M / Q) (probeBlockScale W u M / Q)
      ((center - a.val) / H) ((stepMean W u - stepMean W (u + k)) * H / Q)
      (scaledProbePath W (u + k) (x ∘ leftProbeIndex a hL),
        scaledProbePath W u (x ∘ rightProbeIndex a hR)) t := by
  let q := center + H * t - a.val
  let o := (center - a.val) / H
  let z (i : Fin N) := (x i : ℝ) - stepMean W u
  let zR (i : Fin M) := ((x ∘ rightProbeIndex a hR) i : ℝ) - stepMean W u
  let zL (i : Fin M) := ((x ∘ leftProbeIndex a hL) i : ℝ) - stepMean W (u + k)
  let D := stepMean W (u + k) - stepMean W u
  have hE : center + H * t = (a.val : ℝ) + q := by unfold q; ring
  have hq : q = H * (t + o) := by unfold q o; field_simp [hH.ne']; ring
  have heR : (z ∘ rightProbeIndex a hR) = zR := rfl
  have heL : (z ∘ leftProbeIndex a hL) = fun i => zL i + D := by
    funext i
    change (x (leftProbeIndex a hL i) : ℝ) - stepMean W u =
      ((x (leftProbeIndex a hL i) : ℝ) - stepMean W (u + k)) + D
    unfold D
    ring
  have hy : max (-q) 0 = H * max (-(t + o)) 0 := by
    rw [hq, show -(H * (t + o)) = H * (-(t + o)) by ring,
      mul_max_of_nonneg _ _ hH.le, mul_zero]
  have hRight : q / (M : ℝ) = (t + o) / ((M : ℝ) / H) := by rw [hq, div_div_eq_mul_div, mul_comm H]
  have hLeft : -q / (M : ℝ) = -(t + o) / ((M : ℝ) / H) := by
    rw [hq, div_div_eq_mul_div]
    ring
  have hpL := (probeBlockScale_pos W huk hM).ne'
  have hpR := (probeBlockScale_pos W hu hM).ne'
  change (rawWalkInterpolation z (center + H * t) - rawWalkInterpolation z a.val) / Q = _
  rw [hE, rawWalkInterpolation_sub_anchor a hL hR z ht, heR, heL, rawWalkInterpolation_add,
    rawWalkInterpolation_const D (-q) (by linarith only [(abs_le.mp ht).1]),
    rawWalkInterpolation_eq_clipped hM zR (abs_le.mp ht).2,
    rawWalkInterpolation_eq_clipped hM zL (by linarith only [(abs_le.mp ht).1]), hRight, hLeft, hy]
  let R := walkInterpolation zR (clippedTime ((t + o) / ((M : ℝ) / H)))
  let L := walkInterpolation zL (clippedTime (-(t + o) / ((M : ℝ) / H)))
  change (R - (L + D * (H * max (-(t + o)) 0))) / Q =
    probeBlockScale W u M / Q * ((probeBlockScale W u M)⁻¹ * R) -
    probeBlockScale W (u + k) M / Q * ((probeBlockScale W (u + k) M)⁻¹ * L) +
    ((stepMean W u - stepMean W (u + k)) * H / Q) * max (-(t + o)) 0
  unfold D
  field_simp [hpL, hpR, hQ.ne']
  ring

end

end SixVertexJams.Probe
