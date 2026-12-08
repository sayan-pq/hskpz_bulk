import SixVertexJams.SampledRowConcentration

/-!
# The fixed-row large-deviation comparison

The sampled-row change of measure supplies a lower bound at nearby gradient
points above and to the left of the desired threshold. The finite exponential
bound gives the upper bound at the target itself.
-/

namespace SixVertexJams.Probe

open Filter
open scoped Topology

noncomputable section

def fixedRowLogTail (P : Spectral.Parameters) {n : ℕ} (r : Fin (n + 1)) (u : ℝ) : ℝ :=
  Real.log (upperTailProbability P.weights r u) / (n + 1 : ℝ)

def fixedRowExponent (P : Spectral.Parameters) (θ : ℝ × ℝ) (x y : ℝ) : ℝ :=
  jointRowRateForRegime P θ.1 θ.2 - θ.1 * x - θ.2 * y

theorem fixedRowLogTail_eventually_upper (P : Spectral.Parameters) {θ : ℝ × ℝ}
    (hθ : θ ∈ sampledRowTransformDomain) (r : (n : ℕ) → Fin (n + 1)) (u : ℕ → ℝ)
    {x y a : ℝ} (hx : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun n => ((r n).val : ℝ) / (n + 1 : ℝ)) atTop (𝓝 y))
    (hpos : ∀ᶠ n in atTop, 0 < upperTailProbability P.weights (r n) (u n))
    (ha : fixedRowExponent P θ x y < a) :
    ∀ᶠ n in atTop, fixedRowLogTail P (r n) (u n) < a := by
  have hdom : 0 < θ.1 ∧ θ.2 < 0 := hθ
  have h := (((tendsto_jointRowLogMoment P hθ).sub (hx.const_mul θ.1)).sub
    (hy.const_mul θ.2)).add tendsto_log_add_div_nat
  rw [add_zero] at h
  filter_upwards [hpos, h.eventually (gt_mem_nhds ha)] with n hn hLimit
  let N : ℝ := n + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hZ := jointRowTransform_pos P.weights n θ.1 θ.2
  have h := Real.log_le_log hn
    (upperTail_le_jointRowTransform P.weights (h := θ.2) hdom.1.le (r n) (u n))
  rw [Real.log_mul (Real.exp_ne_zero _) hZ.ne', Real.log_exp] at h
  have hLog : Real.log (jointRowTransform P.weights n θ.1 θ.2) =
      N * jointRowLogMoment P.weights n θ.1 θ.2 + Real.log N := by
    dsimp only [jointRowLogMoment, N]
    rw [Real.log_div hZ.ne' hN.ne', ← mul_div_assoc, mul_div_cancel_left₀ _ hN.ne']
    ring
  rw [hLog] at h
  apply lt_of_le_of_lt _ hLimit
  change Real.log (upperTailProbability P.weights (r n) (u n)) / N ≤
    jointRowLogMoment P.weights n θ.1 θ.2 - θ.1 * (u n / N) -
      θ.2 * ((r n).val / N) + Real.log N / N
  apply (div_le_iff₀ hN).mpr
  convert h using 1
  field_simp
  ring

theorem fixedRowLogTail_eventually_lower (P : Spectral.Parameters) {θ : ℝ × ℝ}
    (hθ : θ ∈ sampledRowTransformDomain) (r : (n : ℕ) → Fin (n + 1)) (u : ℕ → ℝ)
    {x y a : ℝ} (hx : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun n => ((r n).val : ℝ) / (n + 1 : ℝ)) atTop (𝓝 y))
    (hx' : x < jointRowGradientAbscissa P θ.1 θ.2)
    (hy' : jointRowGradientHeight P θ.1 θ.2 < y)
    (ha : a < fixedRowExponent P θ (jointRowGradientAbscissa P θ.1 θ.2)
      (jointRowGradientHeight P θ.1 θ.2)) :
    ∀ᶠ n in atTop, 0 < upperTailProbability P.weights (r n) (u n) ∧
      a < fixedRowLogTail P (r n) (u n) := by
  let x' := jointRowGradientAbscissa P θ.1 θ.2
  let y' := jointRowGradientHeight P θ.1 θ.2
  let E := fixedRowExponent P θ x' y'
  let M := |θ.1| + |θ.2|
  let ε := min (min (x' - x) (y - y')) ((E - a) / (M + 1)) / 2
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hE : 0 < E - a := sub_pos.mpr ha
  have hε : 0 < ε := div_pos (lt_min (lt_min (sub_pos.mpr hx') (sub_pos.mpr hy'))
    (div_pos hE (by linarith))) (by norm_num)
  have hεx : 2 * ε ≤ x' - x := by
    dsimp only [ε]
    linarith only [min_le_left (min (x' - x) (y - y')) ((E - a) / (M + 1)),
      min_le_left (x' - x) (y - y')]
  have hεy : 2 * ε ≤ y - y' := by
    dsimp only [ε]
    linarith only [min_le_left (min (x' - x) (y - y')) ((E - a) / (M + 1)),
      min_le_right (x' - x) (y - y')]
  have hεE : 2 * ε ≤ (E - a) / (M + 1) := by
    dsimp only [ε]
    linarith only [min_le_right (min (x' - x) (y - y')) ((E - a) / (M + 1))]
  have hεcost : a < E - ε * M := by
    have h := (le_div_iff₀ (by linarith : 0 < M + 1)).mp hεE
    nlinarith only [h, mul_nonneg hε.le hM, hε]
  have hRect := sampledRowRectangle_eventually_log_lower P hθ hε hεcost
  have hX := hx.eventually (gt_mem_nhds (show x < x' - ε by linarith))
  have hY := hy.eventually (lt_mem_nhds (show y' + ε < y by linarith))
  filter_upwards [hRect, hX, hY] with n hn hxn hyn
  let p := sampledRowEventMass (sampledRowMass P.weights) (sampledRowRectangle n x' y' ε)
  have hp : p ≤ upperTailProbability P.weights (r n) (u n) :=
    sampledRowRectangle_le_upperTail P.weights (r n) (u n) x' y' ε hxn.le hyn.le
  refine ⟨hn.1.trans_le hp, hn.2.trans_le ?_⟩
  exact div_le_div_of_nonneg_right (Real.log_le_log hn.1 hp) (by positivity)

/-- The argument in §4.2 applied to a gradient chart with the required
approximation from above in abscissa and below in height. -/
theorem tendsto_fixedRowLogTail_of_gradient_approximation (P : Spectral.Parameters)
    {θ : ℝ × ℝ} (hθ : θ ∈ sampledRowTransformDomain)
    (r : (n : ℕ) → Fin (n + 1)) (u : ℕ → ℝ) {x y : ℝ}
    (hx : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun n => ((r n).val : ℝ) / (n + 1 : ℝ)) atTop (𝓝 y))
    (happrox : ∀ a < fixedRowExponent P θ x y, ∃ η ∈ sampledRowTransformDomain,
      x < jointRowGradientAbscissa P η.1 η.2 ∧ jointRowGradientHeight P η.1 η.2 < y ∧
      a < fixedRowExponent P η (jointRowGradientAbscissa P η.1 η.2)
        (jointRowGradientHeight P η.1 η.2)) :
    Tendsto (fun n => fixedRowLogTail P (r n) (u n)) atTop (𝓝 (fixedRowExponent P θ x y)) := by
  have hLower (a : ℝ) (ha : a < fixedRowExponent P θ x y) :
      ∀ᶠ n in atTop, 0 < upperTailProbability P.weights (r n) (u n) ∧
        a < fixedRowLogTail P (r n) (u n) := by
    obtain ⟨η, hη, hX, hY, ha'⟩ := happrox a ha
    exact fixedRowLogTail_eventually_lower P hη r u hx hy hX hY ha'
  have hpos := (hLower _ (sub_lt_self (fixedRowExponent P θ x y) zero_lt_one)).mono
    fun _ hn => hn.1
  refine tendsto_order.mpr ⟨fun a ha => (hLower a ha).mono (fun _ hn => hn.2), ?_⟩
  exact fun a ha => fixedRowLogTail_eventually_upper P hθ r u hx hy hpos ha

end

end SixVertexJams.Probe
