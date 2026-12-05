module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaOdd
public import HalfSpaceKPZ.Probability.BoundedDensityLimit

/-! # Weak limits of endpoint conditioning weights for the free bridge -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

/-- A varying uniformly convergent bounded continuous density tilt can be
passed through weak convergence of its reference probability measure. -/
theorem tendsto_probabilityTilt_of_uniform {S J : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {l : Filter J}
    {μ : ProbabilityMeasure S} {μs : J → ProbabilityMeasure S} (hμ : Tendsto μs l (𝓝 μ))
    (w : J → S →ᵇ ℝ) (W : S →ᵇ ℝ) (hw : ∀ j s, 0 < w j s) (hW : ∀ s, 0 < W s)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ s, ‖w j s-W s‖ < ε) :
    Tendsto (fun j => probabilityTilt (μs j) (w j) (hw j)) l (𝓝 (probabilityTilt μ W hW)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hμ ⊢
  have hnum (g : S →ᵇ ℝ) : Tendsto (fun j => ∫ s, w j s*g s ∂(μs j : Measure S)) l
      (𝓝 (∫ s, W s*g s ∂(μ : Measure S))) := by
    have hzero : Tendsto (fun j => (∫ s, w j s*g s ∂(μs j : Measure S)) -
        (∫ s, W s*g s ∂(μs j : Measure S))) l (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [h (ε/(‖g‖+1)) (by positivity)] with j hj
      have hi₁ : Integrable (fun s => w j s*g s) (μs j : Measure S) := (w j*g).integrable _
      have hi₂ : Integrable (fun s => W s*g s) (μs j : Measure S) := (W*g).integrable _
      rw [dist_zero_right,← integral_sub hi₁ hi₂]
      refine (norm_integral_le_integral_norm _).trans_lt ?_
      have hi : Integrable (fun s : S => ‖w j s*g s-W s*g s‖) (μs j : Measure S) :=
        (hi₁.sub hi₂).norm
      have hle : (∫ s, ‖w j s*g s-W s*g s‖ ∂(μs j : Measure S)) ≤ ε/(‖g‖+1)*‖g‖ := by
        calc
          _ ≤ ∫ _ : S, ε/(‖g‖+1)*‖g‖ ∂(μs j : Measure S) := integral_mono hi (integrable_const _) fun s => by
            rw [← sub_mul,norm_mul]
            exact mul_le_mul (hj s).le (g.norm_coe_le_norm s) (norm_nonneg _) (by positivity)
          _ = _ := by simp
      apply hle.trans_lt
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity)).2
      linarith [mul_pos hε (show (0:ℝ) < 1 by norm_num)]
    have hh := hzero.add (hμ (W*g))
    simp only [zero_add] at hh
    exact hh.congr (fun _ => sub_add_cancel _ _)
  intro g
  simp only [integral_probabilityTilt]
  have hden : Tendsto (fun j => ∫ s, w j s ∂(μs j : Measure S)) l (𝓝 (∫ s, W s ∂(μ : Measure S))) := by
    simpa using hnum (1:S →ᵇ ℝ)
  exact (hnum g).div hden (integral_boundedWeight_pos μ W hW).ne'

/-- Transition density of an even or odd block having at least one
complete pair. `forward` indicates whether an odd block starts even-to-odd. -/
@[expose] def freeLogGammaBlockDensity (a : ℝ) (m : ℕ) (odd forward : Bool) : ℝ → ℝ :=
  if odd then freeLogGammaOddBlockDensity a m forward else freeLogGammaPairsDensity a m

/-- The reference bridge reweights a free prefix by the density of the
remaining steps going from the prefix endpoint to the prescribed endpoint. -/
@[expose] def freeLogGammaBridgeWeight {S : Type*} [TopologicalSpace S] (endpoint : C(S,ℝ))
    (a : ℝ) (ha : 0 < a) (m : ℕ) (odd forward : Bool) (b : ℝ) : S →ᵇ ℝ := by
  let f := freeLogGammaBlockDensity a m odd forward
  have hc : Continuous f := by
    cases odd <;> simp only [f,freeLogGammaBlockDensity,Bool.false_eq_true,ite_false,ite_true]
    · exact continuous_freeLogGammaPairsDensity ha m
    · exact continuous_freeLogGammaOddBlockDensity ha m forward
  have hB (x : ℝ) : ‖f x‖ ≤ Real.exp (a*Real.log a-a)/Real.Gamma a := by
    cases odd <;> simp only [f,freeLogGammaBlockDensity,Bool.false_eq_true,ite_false,ite_true]
    · exact freeLogGammaPairsDensity_norm_le ha m x
    · exact freeLogGammaOddBlockDensity_norm_le ha m forward x
  refine BoundedContinuousFunction.mkOfBound ⟨fun s => f (b-endpoint s),
    hc.comp (continuous_const.sub endpoint.continuous)⟩ (2*(Real.exp (a*Real.log a-a)/Real.Gamma a)) ?_
  intro s t
  change dist (f (b-endpoint s)) (f (b-endpoint t)) ≤ _
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hB (b-endpoint s),hB (b-endpoint t)])

theorem freeLogGammaBridgeWeight_apply {S : Type*} [TopologicalSpace S] (endpoint : C(S,ℝ))
    (a : ℝ) (ha : 0 < a) (m : ℕ) (odd forward : Bool) (b : ℝ) (s : S) :
    freeLogGammaBridgeWeight endpoint a ha m odd forward b s = freeLogGammaBlockDensity a m odd forward (b-endpoint s) :=
  rfl

theorem freeLogGammaBridgeWeight_pos {S : Type*} [TopologicalSpace S] (endpoint : C(S,ℝ))
    (a : ℝ) (ha : 0 < a) (m : ℕ) (odd forward : Bool) (b : ℝ) (s : S) :
    0 < freeLogGammaBridgeWeight endpoint a ha m odd forward b s := by
  rw [freeLogGammaBridgeWeight_apply]
  cases odd <;> simp only [freeLogGammaBlockDensity,Bool.false_eq_true,ite_false,ite_true]
  · exact freeLogGammaPairsDensity_pos ha m _
  · exact freeLogGammaOddBlockDensity_pos ha m forward _

/-- The Gaussian bridge endpoint weight on a fixed reference prefix space. -/
@[expose] def gaussianBridgeEndpointWeight {S : Type*} [TopologicalSpace S] (endpoint : C(S,ℝ))
    (d : ℝ) (hd : 0 < d) (b : ℝ) : S →ᵇ ℝ := by
  let f := gaussianPDFReal 0 ⟨d,hd.le⟩
  let A := (√(2*π*d))⁻¹
  have hE : f = fun z : ℝ => A*Real.exp (-z^2/(2*d)) :=
    (gaussianPDFReal_def 0 ⟨d,hd.le⟩).trans (funext fun z => by rw [sub_zero]; rfl)
  have hf : Continuous f := by rw [hE]; fun_prop
  have hB (z : ℝ) : ‖f z‖ ≤ A := by
    rw [hE,Real.norm_of_nonneg (by dsimp [A]; positivity)]
    exact mul_le_of_le_one_right (by dsimp [A]; positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  refine BoundedContinuousFunction.mkOfBound ⟨fun s => f (b-endpoint s),
    hf.comp (continuous_const.sub endpoint.continuous)⟩ (2*A) ?_
  intro s t
  change dist (f (b-endpoint s)) (f (b-endpoint t)) ≤ _
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hB (b-endpoint s),hB (b-endpoint t)])

theorem gaussianBridgeEndpointWeight_apply {S : Type*} [TopologicalSpace S] (endpoint : C(S,ℝ))
    (d : ℝ) (hd : 0 < d) (b : ℝ) (s : S) :
    gaussianBridgeEndpointWeight endpoint d hd b s = gaussianPDFReal 0 ⟨d,hd.le⟩ (b-endpoint s) :=
  rfl

theorem gaussianBridgeEndpointWeight_pos {S : Type*} [TopologicalSpace S] (endpoint : C(S,ℝ))
    (d : ℝ) (hd : 0 < d) (b : ℝ) (s : S) :
    0 < gaussianBridgeEndpointWeight endpoint d hd b s := by
  rw [gaussianBridgeEndpointWeight_apply]
  exact gaussianPDFReal_pos _ _ _ (ne_of_gt hd)

/-- Once the unconditioned prefixes converge, the checked local CLTs give
weak convergence of the exactly endpoint-tilted prefixes. Both parity and
the deterministic target height may vary. -/
theorem tendsto_freeLogGammaBridge_prefix_tilt {S J : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {l : Filter J} [l.IsCountablyGenerated]
    {μ : ProbabilityMeasure S} {μs : J → ProbabilityMeasure S} (hμ : Tendsto μs l (𝓝 μ))
    (endpoint : C(S,ℝ)) (a : J → ℝ) (ha₀ : ∀ j, 0 < a j) (ha : Tendsto a l atTop)
    (m : J → ℕ) (odd forward : J → Bool) {d : ℝ} (hd : 0 < d)
    (hm : Tendsto (fun j => (m j:ℝ)/a j) l (𝓝 (d/2)))
    (b : J → ℝ) (b₀ : ℝ) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto
      (fun j => probabilityTilt (μs j) (freeLogGammaBridgeWeight endpoint (a j) (ha₀ j) (m j) (odd j) (forward j) (b j))
        (freeLogGammaBridgeWeight_pos endpoint _ (ha₀ j) _ _ _ _))
      l (𝓝 (probabilityTilt μ (gaussianBridgeEndpointWeight endpoint d hd b₀)
        (gaussianBridgeEndpointWeight_pos endpoint _ hd _))) := by
  apply tendsto_probabilityTilt_of_uniform hμ
  intro ε hε
  obtain ⟨C,hC,hLip⟩ := exists_gaussianPDFReal_sub_le_lipschitz hd
  filter_upwards [eventually_freeLogGammaPairsDensity_gaussian_uniform a m ha hd hm (ε/2) (half_pos hε),
    eventually_freeLogGammaOddBlockDensity_gaussian_uniform a m ha hd hm (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp hb (ε/(2*C)) (by positivity)] with j he ho hj s
  rw [freeLogGammaBridgeWeight_apply,gaussianBridgeEndpointWeight_apply]
  let p := freeLogGammaBlockDensity (a j) (m j) (odd j) (forward j)
  let G := gaussianPDFReal 0 ⟨d,hd.le⟩
  have h₁ : ‖p (b j-endpoint s)-G (b j-endpoint s)‖ < ε/2 := by
    rw [Real.norm_eq_abs]
    cases hpar : odd j
    · simpa [p,freeLogGammaBlockDensity,hpar] using he (b j-endpoint s)
    · simpa [p,freeLogGammaBlockDensity,hpar] using ho (forward j) (b j-endpoint s)
  have h₂ : ‖G (b j-endpoint s)-G (b₀-endpoint s)‖ < ε/2 := by
    have h := hLip (b₀-endpoint s) (b j-endpoint s)
    rw [show b j-endpoint s-(b₀-endpoint s) = b j-b₀ by ring] at h
    have hj' : ‖b j-b₀‖ < ε/(2*C) := by rwa [dist_eq_norm] at hj
    exact h.trans_lt ((mul_lt_mul_of_pos_left hj' hC).trans_eq (by field_simp [hC.ne']))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)

end HalfSpaceKPZ.Polymer
