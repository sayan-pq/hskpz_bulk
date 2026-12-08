import SixVertexJams.TopLineProbeAlignment
import SixVertexJams.ArcticProbeWindowComparison
import SixVertexJams.ProbeWindowSequence
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# The top line as a probability law on continuous paths
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Spectral WindowLowerTail Brownian
open scoped Topology BigOperators

noncomputable section

private theorem rawWalkInterpolation_of_nonpos {n : ℕ} (z : Fin n → ℝ) {s : ℝ}
    (hs : s ≤ 0) : rawWalkInterpolation z s = 0 := by
  unfold rawWalkInterpolation
  apply Finset.sum_eq_zero
  intro i _
  rw [clipUnit_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) i.val]), mul_zero]

private theorem rawWalkInterpolation_saturated {n : ℕ} (z : Fin n → ℝ) {s : ℝ} (hs : (n : ℝ) ≤ s) :
    rawWalkInterpolation z s = rawWalkInterpolation z n := by
  unfold rawWalkInterpolation
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  rw [clipUnit_of_one_le (by linarith only [hi, hs]), clipUnit_of_one_le (by linarith only [hi])]

theorem continuous_outerInterpolation {N : ℕ} (σ : Configuration N) :
    Continuous (outerInterpolation σ) := by
  let a (j : ℕ) := (outerPosition σ j : ℝ)
  let z (i : Fin (N + 1)) := a (i.val + 1) - a i.val
  have hZero : a 0 = 0 := by simp [a, outerPosition]
  have hAfter (j : ℕ) (hj : N < j) : a j = 0 := by simp [a, outerPosition, not_le_of_gt hj]
  have hSat : rawWalkInterpolation z (N + 1 : ℕ) = 0 := by
    have h := rawWalkInterpolation_differences_nat a (n := N + 1) (j := N + 1) le_rfl
    rw [hZero, zero_add, hAfter _ (Nat.lt_succ_self _)] at h
    exact h
  have he : outerInterpolation σ = fun s => rawWalkInterpolation z s + min s 0 * a 1 := by
    funext s
    by_cases hs : 0 ≤ s
    · rw [min_eq_right hs, zero_mul, add_zero]
      let j := ⌊s⌋₊
      let θ := s - (j : ℝ)
      have hθ := bracket_weight hs
      have hs' : (j : ℝ) + θ = s := by dsimp [θ]; ring
      by_cases hj : j < N + 1
      · have h₀ := rawWalkInterpolation_differences_nat a (Nat.le_of_lt hj)
        have h₁ := rawWalkInterpolation_differences_nat a (Nat.succ_le_of_lt hj)
        rw [hZero, zero_add] at h₀ h₁
        change (1 - θ) * a j + θ * a (j + 1) = rawWalkInterpolation z s
        conv_rhs => rw [← hs']
        rw [rawWalkInterpolation_between z j hθ]
        change _ = (1 - θ) * rawWalkInterpolation z j + θ * rawWalkInterpolation z (j + 1 : ℕ)
        rw [h₀, h₁]
      · have hj' : N + 1 ≤ j := Nat.le_of_not_gt hj
        have hRow : ((N + 1 : ℕ) : ℝ) ≤ s := (by exact_mod_cast hj' : ((N + 1 : ℕ) : ℝ) ≤ j).trans
          (Nat.floor_le hs)
        rw [rawWalkInterpolation_saturated z hRow, hSat]
        change (1 - θ) * a j + θ * a (j + 1) = 0
        rw [hAfter _ ((Nat.lt_succ_self N).trans_le hj'), hAfter _ (by omega)]
        ring
    · have hs₀ := le_of_not_ge hs
      rw [min_eq_left hs₀, rawWalkInterpolation_of_nonpos z hs₀, zero_add]
      unfold outerInterpolation
      have h := Nat.floor_of_nonpos hs₀
      simp only [h, Nat.cast_zero, zero_add, sub_zero]
      change (1 - s) * a 0 + s * a 1 = s * a 1
      rw [hZero, mul_zero, zero_add]
  rw [he]
  exact (continuous_rawWalkInterpolation z).add ((continuous_id.min continuous_const).mul continuous_const)

theorem continuous_topScaledLine (P : Parameters) {n : ℕ} (σ : Configuration (n + 1)) (u : ℝ) :
    Continuous (topScaledLine P σ u) := by
  unfold topScaledLine
  dsimp only
  exact (((continuous_outerInterpolation σ).comp
    (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const
    |>.sub (continuous_const.mul continuous_id)).div_const _

def topScaledLinePath (P : Parameters) {n : ℕ} (σ : Configuration (n + 1)) (u : ℝ) : ContinuousPath :=
  ⟨topScaledLine P σ u, continuous_topScaledLine P σ u⟩

def topScaledLineLaw (P : Parameters) (n : ℕ) (u : ℝ) : ProbabilityMeasure ContinuousPath :=
  ⟨(Configuration.probabilityMeasure P.weights (n + 1)).map (fun σ => topScaledLinePath P σ u),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

private def translateTopPath (z : (ℝ × ℝ) × ContinuousPath) : ContinuousPath :=
  ⟨fun t => z.2 (t + z.1.1) + z.1.2, (z.2.continuous.comp (continuous_id.add continuous_const)).add continuous_const⟩

private theorem continuous_translateTopPath : Continuous translateTopPath := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : ((ℝ × ℝ) × ContinuousPath) × ℝ => z.1.2 (z.2 + z.1.1.1) + z.1.1.2
  fun_prop

set_option maxHeartbeats 2100000 in
/-- The deterministic one-row displacement in (6.5) disappears in the top path law. -/
theorem tendsto_arcticProbeHeightLaw_of_topScaledLineLaw (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hU : ∀ j, 0 < u j)
    {v : ℝ} (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) {μ : ProbabilityMeasure ContinuousPath}
    (hμ : Tendsto (fun j => topScaledLineLaw P (N j) (u j)) atTop (𝓝 μ)) :
    Tendsto (fun j => arcticProbeHeightLaw P (N j) (u j)) atTop (𝓝 μ) := by
  let time (j : ℕ) := probeTimeScale P (N j) (u j)
  let height (j : ℕ) := probeVerticalScale P (N j) (u j)
  let d (j : ℕ) := ((time j)⁻¹, stepMean P.weights (u j) / height j)
  let m := continuous_translateTopPath.measurable
  let ζ (j : ℕ) := ((diracProba (d j)).prod (topScaledLineLaw P (N j) (u j))).map m.aemeasurable
  obtain ⟨hHeight, hTime, _⟩ := tendsto_probe_scales P N hN u hv hu
  have hStepMean := (hasDerivAt_stepMean P.weights hv).continuousAt.tendsto.comp hu
  have hDv : Tendsto (fun j => stepMean P.weights (u j) / height j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hStepMean.mul (tendsto_inv_atTop_zero.comp hHeight)
  have hd : Tendsto d atTop (𝓝 ((0, 0) : ℝ × ℝ)) :=
    (tendsto_inv_atTop_zero.comp hTime).prodMk_nhds hDv
  have hdLaw := continuous_diracProba.continuousAt.tendsto.comp hd
  have hProd := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hdLaw.prodMk_nhds hμ)
  have hζ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hProd continuous_translateTopPath
  have hDec : (((diracProba ((0, 0) : ℝ × ℝ)).prod μ).map m.aemeasurable) = μ := by
    apply Subtype.ext
    change ((Measure.dirac ((0, 0) : ℝ × ℝ)).prod (μ : Measure ContinuousPath)).map translateTopPath = _
    rw [Measure.dirac_prod, Measure.map_map m measurable_prodMk_left]
    have he : translateTopPath ∘ Prod.mk ((0, 0) : ℝ × ℝ) = id := by
      funext f
      apply ContinuousMap.ext
      intro t
      simp [translateTopPath]
    rw [he, Measure.map_id]; rfl
  rw [hDec] at hζ
  apply tendsto_continuousPathLaw_of_windows
  intro T
  let f : ContinuousPath → C(Icc (-(T : ℝ)) T, ℝ) := fun p => p.restrict _
  have hf : Continuous f := ContinuousMap.continuous_restrict _
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ζ μ hζ hf
  refine h.congr' ?_
  filter_upwards [eventually_arcticProbe_inside P hN hv hu T] with j hj
  apply Subtype.ext
  let μj := Configuration.probabilityMeasure P.weights (N j + 1)
  let F (σ : Configuration (N j + 1)) := topScaledLinePath P σ (u j)
  let G (σ : Configuration (N j + 1)) := arcticProbeHeightPath P (u j) σ
  let d' : ContinuousPath → (ℝ × ℝ) × ContinuousPath := Prod.mk (d j)
  have hF : Measurable F := measurable_of_countable _
  have hG : Measurable G := measurable_of_countable _
  have hd' : Measurable d' := measurable_prodMk_left
  change ((((Measure.dirac (d j)).prod (μj.map F)).map translateTopPath).map f) = (μj.map G).map f
  rw [Measure.dirac_prod, Measure.map_map hd' hF, Measure.map_map m (hd'.comp hF),
    Measure.map_map hf.measurable (m.comp (hd'.comp hF)), Measure.map_map hf.measurable hG]
  congr 1
  funext σ
  apply ContinuousMap.ext
  intro t
  have hH0 := (probeTimeScale_pos P (N j) (hU j)).le
  have hleft := mul_le_mul_of_nonneg_left t.prop.1 hH0
  have hright := mul_le_mul_of_nonneg_left t.prop.2 hH0
  have hL : 0 ≤ probeRowCenter P (N j) (u j) + probeTimeScale P (N j) (u j) * (t : ℝ) := by
    have hh := hj.1
    rw [mul_neg] at hleft
    linarith only [hleft, hh]
  have hR : probeRowCenter P (N j) (u j) + probeTimeScale P (N j) (u j) * (t : ℝ) < N j := by
    linarith only [hright, hj.2.1]
  exact (probeHeightPath_eq_topScaledLine_add P σ (hU j) hL hR).symm

end

end SixVertexJams.Probe
