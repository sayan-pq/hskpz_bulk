import AHMeasureCompat
import SixVertexJams.ProbeBridgePrefixLaw

/-!
# Weak limit of a proper conditioned prefix

The prefix has the free walk measure times an endpoint likelihood. The
likelihoods converge uniformly on compact standardized displacements, and
the bound on their tails lets us pass to bounded continuous tests.
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable section

private theorem abs_integral_sub_le_of_outside {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {F G : X → ℝ} (hF : Integrable F μ) (hG : Integrable G μ)
    {A : Set X} (hA : MeasurableSet A) {ε C : ℝ} (hε : 0 ≤ ε)
    (h1 : ∀ x ∉ A, |F x - G x| ≤ ε) (h2 : ∀ x, |F x - G x| ≤ C) :
    |(∫ x, F x ∂μ) - ∫ x, G x ∂μ| ≤ ε + μ.real A * C := by
  let B (x : X) := ε + A.indicator (fun _ => C) x
  have hBi : Integrable B μ := (integrable_const ε).add ((integrable_const C).indicator hA)
  have hB (x : X) : |F x - G x| ≤ B x := by
    by_cases h : x ∈ A
    · dsimp only [B]
      rw [indicator_of_mem h]
      exact (h2 x).trans (le_add_of_nonneg_left hε)
    · dsimp only [B]
      rw [indicator_of_notMem h, add_zero]
      exact h1 x h
  have hM := integral_mono ((hF.sub hG).abs) hBi hB
  have hI := norm_integral_le_integral_norm (μ := μ) (fun x => F x - G x)
  rw [integral_sub hF hG] at hI
  simp only [Real.norm_eq_abs] at hI
  refine hI.trans (hM.trans_eq ?_)
  unfold B
  rw [integral_add (integrable_const ε) ((integrable_const C).indicator hA), integral_const,
    measureReal_univ_eq_one, one_smul, integral_indicator_const _ hA, smul_eq_mul]

private theorem eventually_weight_scaled_uniform (G : ℝ → ℝ) (hG : Continuous G)
    {c : ℝ} (hc : c ∈ Icc 0 1) (C : ℕ → ℝ) (hC : Tendsto C atTop (𝓝 c))
    (hC' : ∀ᶠ j in atTop, C j ∈ Icc 0 1) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x, |x| ≤ R → |G (C j * x) - G (c * x)| < ε := by
  let I := Icc (-R) R
  have hIC : IsCompact I := isCompact_Icc
  have hUC := hIC.uniformContinuousOn_of_continuous ((hG.continuousOn : ContinuousOn G I))
  obtain ⟨δ, hδ, hNear⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  have hC₀ : Tendsto (fun j => |C j - c|) atTop (𝓝 0) := by
    have h := (hC.sub_const c).abs
    simpa only [sub_self, abs_zero] using h
  filter_upwards [hC', hC₀.eventually_lt_const (div_pos hδ hR)] with j hj hjδ
  intro x hx
  have hMem {a : ℝ} (ha : a ∈ Icc 0 1) : a * x ∈ I := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hx
  have hDist : dist (C j * x) (c * x) < δ := by
    rw [Real.dist_eq, ← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_lt ((lt_div_iff₀ hR).mp hjδ)
  simpa only [Real.dist_eq] using hNear _ (hMem hj) _ (hMem hc) hDist

/-- The limiting reweighting on Brownian paths in their own prefix scale. -/
def brownianWeightedPrefix (b r : ℝ) : Measure UnitPath :=
  brownianUnitMeasure.withDensity (fun p => ENNReal.ofReal (gaussianBridgeWeight b r
    (Real.sqrt (1 - r) * p unitTimeOne)))

/-- Convergence of every bounded continuous function of the standardized conditional prefix. -/
theorem tendsto_scalarBridgePrefix_test (W : Weights) {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (l m d : ℕ → ℕ) (hlam : ∀ j, 0 < lam j) (hn : ∀ j, 0 < l j + m j)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hL : Tendsto l atTop atTop) (hM : Tendsto m atTop atTop)
    {b r : ℝ} (hr : r ∈ Ioo 0 1)
    (hR : Tendsto (fun j => (m j : ℝ) / ((l j + m j : ℕ) : ℝ)) atTop (𝓝 r))
    (hB : Tendsto (fun j => standardizedEndpoint W (lam j) (l j + m j) (d j)) atTop (𝓝 b))
    (f : UnitPath →ᵇ ℝ) :
    Tendsto (fun j => ∫ p, f p ∂(scaledScalarBridgePrefixLaw W (hlam j) (hn j) (d j)).toMeasure)
      atTop (𝓝 (∫ p, f p ∂brownianWeightedPrefix b r)) := by
  let c (j : ℕ) := Real.sqrt ((l j : ℝ) / ((l j + m j : ℕ) : ℝ))
  let c₀ := Real.sqrt (1 - r)
  let g := gaussianBridgeWeight b r
  let z (j : ℕ) (x : Fin (l j) → ℕ) := scaledProbePath W (lam j) x
  let μ (j : ℕ) := probeProductMeasure W (hlam j) (l j)
  let w (p : UnitPath) := g (c₀ * p unitTimeOne)
  let w₀ (j : ℕ) (x : Fin (l j) → ℕ) := bridgePrefixWeight W (lam j) (l j) (m j) (d j) (∑ i, x i)
  let L := ‖f‖ + 1
  have hL₀ : 0 < L := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hFbd (p : UnitPath) : ‖f p‖ ≤ L := (f.norm_coe_le_norm p).trans (le_add_of_nonneg_right zero_le_one)
  have hc : Tendsto c atTop (𝓝 c₀) := by
    apply Tendsto.sqrt
    refine (hR.const_sub 1).congr fun j => ?_
    have hN : 0 < ((l j + m j : ℕ) : ℝ) := by exact_mod_cast hn j
    have h : (1 : ℝ) - (m j : ℝ) / ((l j + m j : ℕ) : ℝ) = (l j : ℝ) / ((l j + m j : ℕ) : ℝ) := by
      field_simp [hN.ne']
      push_cast
      ring
    exact h
  have hc₀ : c₀ ∈ Icc 0 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith only [hr.1])⟩
  have hcB (j : ℕ) : c j ∈ Icc 0 1 := by
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
    have hN : 0 < ((l j + m j : ℕ) : ℝ) := by exact_mod_cast hn j
    apply (div_le_one hN).mpr
    exact_mod_cast Nat.le_add_right (l j) (m j)
  obtain ⟨C, hC, hW⟩ := eventually_bridgePrefixWeight_bdd W hK hPos lam l m d hr.1 hLam hM hR hB
  let B := (gaussianDensity 1 0 / gaussianDensity 1 b) / Real.sqrt r
  have hB₀ : 0 < B := div_pos (div_pos (gaussianDensity_pos one_pos _) (gaussianDensity_pos one_pos _))
    (Real.sqrt_pos.mpr hr.1)
  have hWbd (p : UnitPath) : 0 ≤ w p ∧ w p ≤ B :=
    ⟨gaussianBridgeWeight_nonneg b hr.1 _, gaussianBridgeWeight_le b r _⟩
  have hw : Continuous w := (continuous_gaussianBridgeWeight b r).comp
    (continuous_const.mul (continuous_eval_const (x := unitTimeOne)))
  let fw : UnitPath →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun p => w p * f p)
    (hw.mul f.continuous) (B * L) fun p => by
      rw [norm_mul, Real.norm_of_nonneg (hWbd p).1]
      exact mul_le_mul (hWbd p).2 (hFbd p) (norm_nonneg _) hB₀.le
  have hTest := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_scaledProbePathLaw W hK hPos lam l hlam hLam hL)) fw
  have hTest' : Tendsto (fun j => ∫ x, w (z j x) * f (z j x) ∂μ j) atTop
      (𝓝 (∫ p, f p ∂brownianWeightedPrefix b r)) := by
    have heq (j : ℕ) : (∫ p, fw p ∂(scaledProbePathLaw W (hlam j) (l j)).toMeasure) =
        ∫ x, w (z j x) * f (z j x) ∂μ j := by
      change (∫ p, fw p ∂(μ j).map (z j)) = _
      rw [integral_map (measurable_of_countable _).aemeasurable fw.continuous.measurable.aestronglyMeasurable]
      rfl
    have hB' : (∫ p, f p ∂brownianWeightedPrefix b r) = ∫ p, fw p ∂brownianUnitMeasure := by
      change (∫ p, f p ∂brownianUnitMeasure.withDensity (fun p => ENNReal.ofReal (w p))) = _
      rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      change (ENNReal.ofReal (w p)).toReal • f p = w p * f p
      rw [ENNReal.toReal_ofReal (hWbd p).1, smul_eq_mul]
    rw [hB']
    exact hTest.congr heq
  have hDiff : Tendsto (fun j =>
      (∫ x, w₀ j x * f (z j x) ∂μ j) - ∫ x, w (z j x) * f (z j x) ∂μ j) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε / (4 * L)
    let D := L * (C + B)
    have hη : 0 < η := div_pos hε (by positivity)
    have hD : 0 < D := mul_pos hL₀ (add_pos hC hB₀)
    obtain ⟨a, ha, hTail⟩ := eventually_scaledProbePath_endpoint_tail W hK hPos lam l hlam hLam hL
    have hDecay : Tendsto (fun R : ℝ => 2 * Real.exp (-a * R ^ 2)) atTop (𝓝 0) := by
      have hSq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := by
        simpa only [Real.rpow_two] using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2))
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hSq.const_mul_atTop ha)).const_mul 2
      simpa only [Function.comp_apply, neg_mul, mul_zero] using h
    obtain ⟨R, hR₀, hRSmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (hDecay.eventually_lt_const (div_pos hε (by positivity : 0 < 2 * D)))).exists
    have hComp := eventually_bridgePrefixWeight_uniform W hK hPos lam l m d hr.1 hR₀.le hη hLam hM hR hB
    have hTime := eventually_weight_scaled_uniform g (continuous_gaussianBridgeWeight b r) hc₀ c hc
      (Eventually.of_forall hcB) hR₀ hη
    filter_upwards [hW, hComp, hTime, hTail R hR₀, hL.eventually_gt_atTop 0] with j hjW hjC hjT hjTail hjL
    let A : Set (Fin (l j) → ℕ) := {x | R < |z j x unitTimeOne|}
    let F (x : Fin (l j) → ℕ) := w₀ j x * f (z j x)
    let G (x : Fin (l j) → ℕ) := w (z j x) * f (z j x)
    have hN₀ (x : Fin (l j) → ℕ) : 0 ≤ w₀ j x := bridgePrefixWeight_nonneg W (hlam j) _ _ _ _
    have hN₁ (x : Fin (l j) → ℕ) : w₀ j x ≤ C := hjW _
    letI : IsProbabilityMeasure (μ j) := probeProductMeasure_isProbability W (hlam j) (l j)
    have hFi : Integrable F (μ j) := Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable (C * L)
      (ae_of_all _ fun x => by
        change ‖w₀ j x * f (z j x)‖ ≤ C * L
        rw [norm_mul, Real.norm_of_nonneg (hN₀ x)]
        exact mul_le_mul (hN₁ x) (hFbd _) (norm_nonneg _) hC.le)
    have hGi : Integrable G (μ j) := Integrable.of_bound (measurable_of_countable G).aestronglyMeasurable (B * L)
      (ae_of_all _ fun x => by
        change ‖w (z j x) * f (z j x)‖ ≤ B * L
        rw [norm_mul, Real.norm_of_nonneg (hWbd _).1]
        exact mul_le_mul (hWbd _).2 (hFbd _) (norm_nonneg _) hB₀.le)
    have hAll (x : Fin (l j) → ℕ) : |F x - G x| ≤ D := by
      change |w₀ j x * f (z j x) - w (z j x) * f (z j x)| ≤ D
      rw [← sub_mul, abs_mul, abs_sub_comm]
      have hW' : |w (z j x) - w₀ j x| ≤ C + B := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (hN₀ x), abs_of_nonneg (hWbd _).1, add_comm]
        exact add_le_add (hN₁ x) (hWbd _).2
      change |w (z j x) - w₀ j x| * |f (z j x)| ≤ L * (C + B)
      rw [mul_comm L]
      exact mul_le_mul hW' (hFbd _) (abs_nonneg _) (add_nonneg hC.le hB₀.le)
    have hOn (x : Fin (l j) → ℕ) (hx : x ∉ A) : |F x - G x| ≤ (2 * η) * L := by
      have hX : |z j x unitTimeOne| ≤ R := le_of_not_gt hx
      have hEq := bridgePrefixPosition_eq_scaled_end W (hlam j) (m := m j) hjL x
      have hCb : |c j * z j x unitTimeOne| ≤ R := by
        rw [abs_mul, abs_of_nonneg (hcB j).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hcB j).2).trans hX
      have hComp' := hjC (∑ i, x i) (by rwa [hEq])
      rw [hEq] at hComp'
      have hTime' := hjT _ hX
      have hW' : |w₀ j x - w (z j x)| ≤ 2 * η := by
        rw [two_mul]
        calc
          _ ≤ |w₀ j x - g (c j * z j x unitTimeOne)| +
              |g (c j * z j x unitTimeOne) - w (z j x)| := abs_sub_le _ _ _
          _ ≤ _ := add_le_add hComp'.le hTime'.le
      change |w₀ j x * f (z j x) - w (z j x) * f (z j x)| ≤ _
      rw [← sub_mul, abs_mul]
      exact mul_le_mul hW' (hFbd _) (abs_nonneg _) (by positivity)
    have hI := abs_integral_sub_le_of_outside (μ j) hFi hGi (A := A) MeasurableSet.of_discrete
      (by positivity : 0 ≤ (2 * η) * L) hOn hAll
    have hMass : (μ j).real A * D < ε / 2 := by
      have h₁ : (μ j).real A < ε / (2 * D) := hjTail.trans_lt hRSmall
      have h₂ := (lt_div_iff₀ (by positivity : 0 < 2 * D)).mp h₁
      linarith only [h₂]
    have hSize : (2 * η) * L = ε / 2 := by unfold η; field_simp [hL₀.ne']; ring
    rw [Real.dist_eq, sub_zero]
    apply hI.trans_lt
    linarith only [hMass, hSize]
  have h := hDiff.add hTest'
  rw [zero_add] at h
  refine h.congr fun j => ?_
  rw [integral_scaledScalarBridgePrefixLaw W (hlam j) (hn j) (d j) f.continuous.measurable]
  apply sub_add_cancel

end

end SixVertexJams.Probe
