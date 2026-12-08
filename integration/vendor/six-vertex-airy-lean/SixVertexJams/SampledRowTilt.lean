import SixVertexJams.RowWalk
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The auxiliary tilt of the sampled row

The positive solution of (4.2) is obtained by solving the quadratic in
(exp(λ)−1). This also gives joint analyticity of the solution.
-/

namespace SixVertexJams

open Set Filter
open scoped Topology

noncomputable section

private def samplingQuadraticA (k h : ℝ) : ℝ :=
  Real.exp k * (1 - Real.exp h)

private def samplingQuadraticB (q k h : ℝ) : ℝ :=
  (Real.exp k - 1 + q) - Real.exp h * (Real.exp k - 1 + Real.exp k * q)

private def samplingQuadraticC (q k h : ℝ) : ℝ :=
  Real.exp h * (Real.exp k - 1) * q

private def positiveQuadraticRoot (a b c : ℝ) : ℝ :=
  (Real.sqrt (b ^ 2 + 4 * a * c) - b) / (2 * a)

private theorem positiveQuadraticRoot_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < positiveQuadraticRoot a b c := by
  have hD : 0 ≤ b ^ 2 + 4 * a * c := by positivity
  have hSq := Real.sq_sqrt hD
  have hs : 0 ≤ Real.sqrt (b ^ 2 + 4 * a * c) := Real.sqrt_nonneg _
  have hB : b < Real.sqrt (b ^ 2 + 4 * a * c) := by
    by_contra! h'
    have hnn := (show Real.sqrt (b ^ 2 + 4 * a * c) ^ 2 ≤ b ^ 2 from
      pow_le_pow_left₀ hs h' _)
    have hpos : 0 < a * c := mul_pos ha hc
    linarith
  exact div_pos (sub_pos.mpr hB) (by positivity)

private theorem positiveQuadraticRoot_eq {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    let t := positiveQuadraticRoot a b c
    a * t ^ 2 + b * t - c = 0 := by
  let t := positiveQuadraticRoot a b c
  let s := Real.sqrt (b ^ 2 + 4 * a * c)
  have hs : s ^ 2 = b ^ 2 + 4 * a * c := Real.sq_sqrt (by positivity)
  have ht : 2 * a * t + b = s := by
    unfold t positiveQuadraticRoot s
    field_simp [ha.ne']
    ring
  have hEq : 4 * a * (a * t ^ 2 + b * t - c) = (2 * a * t + b) ^ 2 - (b ^ 2 + 4 * a * c) := by
    ring
  rw [ht, hs, sub_self] at hEq
  exact (mul_eq_zero.mp hEq).resolve_left (by positivity)

/-- The positive tilt solving (4.2) for fixed row weight parameter (q>0). -/
def sampledRowTilt (q k h : ℝ) : ℝ :=
  Real.log (1 + positiveQuadraticRoot (samplingQuadraticA k h)
    (samplingQuadraticB q k h) (samplingQuadraticC q k h))

private theorem samplingQuadraticA_pos {k h : ℝ} (hh : h < 0) :
    0 < samplingQuadraticA k h :=
  mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr hh))

private theorem samplingQuadraticC_pos {q k h : ℝ} (hq : 0 < q) (hk : 0 < k) :
    0 < samplingQuadraticC q k h :=
  mul_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hk))) hq

theorem sampledRowTilt_pos {q k h : ℝ} (hq : 0 < q) (hk : 0 < k) (hh : h < 0) :
    0 < sampledRowTilt q k h :=
  Real.log_pos (lt_add_of_pos_right _ (positiveQuadraticRoot_pos
    (samplingQuadraticA_pos hh) (samplingQuadraticC_pos hq hk)))

theorem sampledRowTilt_solves {q k h : ℝ} (hq : 0 < q) (hk : 0 < k) (hh : h < 0) :
    rowEnergy q (sampledRowTilt q k h + k) - rowEnergy q (sampledRowTilt q k h) = h := by
  let e := Real.exp k
  let p := Real.exp h
  let z := e - 1
  let a := samplingQuadraticA k h
  let b := samplingQuadraticB q k h
  let c := samplingQuadraticC q k h
  let t := positiveQuadraticRoot a b c
  let u := sampledRowTilt q k h
  have ha : 0 < a := samplingQuadraticA_pos hh
  have hc : 0 < c := samplingQuadraticC_pos hq hk
  have ht : 0 < t := positiveQuadraticRoot_pos ha hc
  have he : 0 < e := Real.exp_pos _
  have hz : 0 < z := sub_pos.mpr (Real.one_lt_exp_iff.mpr hk)
  have heq : a * t ^ 2 + b * t - c = 0 := positiveQuadraticRoot_eq ha hc
  have hT : Real.exp u - 1 = t := by
    change Real.exp (Real.log (1 + t)) - 1 = t
    rw [Real.exp_log (by positivity)]
    ring
  have heT : Real.exp (u + k) - 1 = e * t + z := by
    have h := (eq_add_of_sub_eq hT)
    rw [Real.exp_add, h]
    unfold z e
    ring
  have hDen1 : 0 < e * t + z := by positivity
  have hDen2 : 0 < 1 + q / t := by positivity
  have hDen3 : 0 < 1 + q / (e * t + z) := by positivity
  apply Real.exp_injective
  rw [Real.exp_sub]
  change Real.exp (rowEnergy q (u + k)) / Real.exp (rowEnergy q u) = Real.exp h
  rw [rowEnergy, rowEnergy, hT, heT, Real.exp_log hDen3, Real.exp_log hDen2]
  change (1 + q / (e * t + z)) / (1 + q / t) = p
  apply (div_eq_iff hDen2.ne').mpr
  field_simp [ht.ne', hDen1.ne']
  change e * (1 - p) * t ^ 2 + (z + q - p * (z + e * q)) * t - p * z * q = 0 at heq
  linear_combination heq

theorem samplingEnergyDifference_strictMonoOn {q k : ℝ} (hq : 0 < q) (hk : 0 < k) :
    StrictMonoOn (fun u => rowEnergy q (u + k) - rowEnergy q u) (Ioi 0) := by
  have hDeriv (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun v => rowEnergy q (v + k) - rowEnergy q v)
        (rowSlope q u - rowSlope q (u + k)) u := by
    have h := ((hasDerivAt_rowEnergy hq (add_pos hu hk)).comp u
      ((hasDerivAt_id' u).add_const k)).sub (hasDerivAt_rowEnergy hq hu)
    convert h using 1
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun u hu => (hDeriv u hu).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro u hu
    rw [(hDeriv u hu).deriv]
    exact sub_pos.mpr (rowSlope_strictAntiOn hq hu (add_pos hu hk) (lt_add_of_pos_right _ hk))

theorem existsUnique_sampledRowTilt {q k h : ℝ} (hq : 0 < q) (hk : 0 < k) (hh : h < 0) :
    ∃! u : ℝ, 0 < u ∧ rowEnergy q (u + k) - rowEnergy q u = h := by
  refine ⟨sampledRowTilt q k h, ⟨sampledRowTilt_pos hq hk hh, sampledRowTilt_solves hq hk hh⟩,
    fun v hv => ?_⟩
  apply (samplingEnergyDifference_strictMonoOn hq hk).injOn hv.1 (sampledRowTilt_pos hq hk hh)
  exact hv.2.trans (sampledRowTilt_solves hq hk hh).symm

private theorem analyticAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (fun t => Real.exp (Real.log t * (1 / 2 : ℝ))) x :=
    analyticAt_rexp.comp ((analyticAt_log hx).mul analyticAt_const)
  apply h.congr
  filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]

theorem analyticAt_sampledRowTilt {q k h : ℝ} (hq : 0 < q) (hk : 0 < k) (hh : h < 0) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => sampledRowTilt q p.1 p.2) (k, h) := by
  let z := (k, h)
  let e (p : ℝ × ℝ) := Real.exp p.1
  let f (p : ℝ × ℝ) := Real.exp p.2
  let a (p : ℝ × ℝ) := samplingQuadraticA p.1 p.2
  let b (p : ℝ × ℝ) := samplingQuadraticB q p.1 p.2
  let c (p : ℝ × ℝ) := samplingQuadraticC q p.1 p.2
  let d (p : ℝ × ℝ) := b p ^ 2 + 4 * a p * c p
  have ha : 0 < a z := samplingQuadraticA_pos hh
  have hc : 0 < c z := samplingQuadraticC_pos hq hk
  have hD : 0 < d z := by dsimp [d]; positivity
  have hE : AnalyticAt ℝ e z := analyticAt_rexp.comp analyticAt_fst
  have hF : AnalyticAt ℝ f z := analyticAt_rexp.comp analyticAt_snd
  have hA : AnalyticAt ℝ a z := hE.mul (analyticAt_const.sub hF)
  have hB : AnalyticAt ℝ b z :=
    ((hE.sub analyticAt_const).add analyticAt_const).sub
      (hF.mul ((hE.sub analyticAt_const).add (hE.mul analyticAt_const)))
  have hC : AnalyticAt ℝ c z := (hF.mul (hE.sub analyticAt_const)).mul analyticAt_const
  have hDisc : AnalyticAt ℝ d z :=
    (hB.pow 2).add ((analyticAt_const.mul hA).mul hC)
  have hRoot : AnalyticAt ℝ (fun p => positiveQuadraticRoot (a p) (b p) (c p)) z :=
    (((analyticAt_sqrt_of_pos hD).comp hDisc).sub hB).div (analyticAt_const.mul hA)
      (mul_ne_zero (by norm_num) ha.ne')
  have hValue : 0 < 1 + positiveQuadraticRoot (a z) (b z) (c z) :=
    add_pos zero_lt_one (positiveQuadraticRoot_pos ha hc)
  have hOne : AnalyticAt ℝ (fun _: ℝ × ℝ => (1 : ℝ)) z := analyticAt_const
  have hLog : AnalyticAt ℝ Real.log
      (((fun _ : ℝ × ℝ => (1 : ℝ)) + fun p => positiveQuadraticRoot (a p) (b p) (c p)) z) :=
    analyticAt_log hValue
  exact hLog.comp (hOne.add hRoot)

end

end SixVertexJams
