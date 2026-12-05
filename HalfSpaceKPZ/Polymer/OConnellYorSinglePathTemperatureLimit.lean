module

public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveLimit
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingTemperaturePerturbation
public import HalfSpaceKPZ.Polymer.WickPullbackContinuity

/-! # Temperature perturbation and noise pullbacks for the ordinary continuum polymer -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

/-- The normalized full-space SHE kernel at a positive duration. -/
@[expose] def oyNormalizedSHEKernel (t x y : ℝ) (ht : 0 < t) : Lp ℝ 2 whiteNoiseLaw :=
  (heatKernel t.toNNReal (y-x))⁻¹ • sheChaosKernel (a := (x,0)) (b := (y,t)) (fullSHEKernelBound (t-0)) ht

theorem orderedWienerCoefficient_oyRescaledWickPartitionL2_temperature_mul {N : ℕ} (hN : 0 < N)
    (β c : ℝ) (b k n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    orderedWienerCoefficient n (oyRescaledWickPartitionL2 N (β*c) b k s t) =
      c^n • orderedWienerCoefficient n (oyRescaledWickPartitionL2 N β b k s t) := by
  rw [orderedWienerCoefficient_oyRescaledWickPartitionL2 hN _ _ _ _ hs hst,
    orderedWienerCoefficient_oyRescaledWickPartitionL2 hN _ _ _ _ hs hst]
  have hTest (u : Fin (k+2) → ℝ) : oyWickPathTest (β*c) b k u = c • oyWickPathTest β b k u := by
    simp only [oyWickPathTest,mul_comm β c,mul_smul]
  simp_rw [hTest,oyDiffusiveNoisePullback_smul hN,orderedWickTest_smul,integral_smul]

/-- Arbitrarily small multiplicative changes of the inverse temperature
preserve ordinary common-noise intermediate-disorder convergence. -/
theorem tendsto_oyRescaledWickPartitionL2_temperature_mul {t : ℝ} (ht : 0 < t) (x y : ℝ)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun N ↦ oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N*c N)
      (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) 0 t) atTop
      (𝓝 (oyNormalizedSHEKernel t x y ht)) := by
  let Z (N : ℕ) := oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N*c N)
    (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) 0 t
  let A := (heatKernel t.toNNReal (y-x))⁻¹
  let G (m : ℕ) := A • kernelChainTest (a := (x,0)) (b := (y,t)) (fullSHEKernelBound (t-0)) ht m
  let k (N : ℕ) := oyDiffusiveCount N 0 x t y
  let b (N : ℕ) := (oyDiffusiveRank N y t).toNat
  let L := t/√(t/2)
  have hL : 0 ≤ L := by unfold L; positivity
  have hκ : ∀ᶠ N : ℕ in atTop, 0 < c N ∧ c N < 2 :=
    (hc.eventually_const_lt (by norm_num)).and (hc.eventually_lt_const (by norm_num))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((eventually_oyDiffusiveDisorder_bound ht x y).and hκ)
  let p (N : ℕ) := N+J
  have hN (N : ℕ) : 0 < p N := (hJ _ (Nat.le_add_left J N)).1.1
  have hk (N : ℕ) : 0 < k (p N) := (hJ _ (Nat.le_add_left J N)).1.2.1
  have hB (N : ℕ) : (oyDiffusiveTemperature (p N)*c (p N))^2*((t-0)/√(k (p N):ℝ)) ≤ 4*L := by
    obtain ⟨⟨_,_,h₀⟩,h₁,h₂⟩ := hJ _ (Nat.le_add_left J N)
    change (oyDiffusiveTemperature (p N))^2*(t/√(k (p N):ℝ)) ≤ L at h₀
    rw [sub_zero,mul_pow,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans
      (by rw [mul_comm L]; exact mul_le_mul_of_nonneg_right (by nlinarith) hL)
  have hG (m : ℕ) : Tendsto (fun N ↦ orderedWienerCoefficient m (Z N)) atTop (𝓝 (G m)) := by
    have h := (hc.pow m).smul (tendsto_oyActualDiffusiveOrderTest ht x y m)
    rw [one_pow,one_smul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact (orderedWienerCoefficient_oyRescaledWickPartitionL2_temperature_mul hN _ _ _ _ _ le_rfl ht).symm
  have hC := tendsto_oyWickMixture_of_orderedCoefficients (b ∘ p) (k ∘ p) (fun _ ↦ 0)
    (fun _ ↦ t) (fun N ↦ oyDiffusiveTemperature (p N)*c (p N)) (oyDiffusiveNoisePullback ∘ p)
    hk (fun _ ↦ le_rfl) (fun _ ↦ ht) (fun n ↦ continuous_oyDiffusiveNoisePullback (hN n))
    (fun n f g ↦ inner_oyDiffusiveNoisePullback (hN n) f g) (4*L) (by positivity) hB G
  have hConv : Tendsto (fun N ↦ Z (N+J)) atTop (𝓝 (∑' m, orderedWienerIntegral m (G m))) := by
    apply hC
    intro m
    exact (hG m).comp (tendsto_add_atTop_nat J)
  have hSeries : (∑' m, orderedWienerIntegral m (G m)) = oyNormalizedSHEKernel t x y ht := by
    simp only [G,LinearIsometry.map_smul]
    change (∑' m, A • sheChaosTerm (a := (x,0)) (b := (y,t)) (fullSHEKernelBound (t-0)) ht m) = _
    rw [tsum_const_smul'',← sheChaosKernel_eq_tsum,oyNormalizedSHEKernel]
  rw [hSeries] at hConv
  exact (tendsto_add_atTop_iff_nat J).mp hConv

/-- Noise-test pullbacks that converge strongly on every test converge
strongly on the actual normalized SHE kernel. This uses the ordinary
finite OY Wick approximations as bounded Wick averages. -/
theorem tendsto_pullback_oyNormalizedSHEKernel {t : ℝ} (ht : 0 < t) (x y : ℝ)
    (T : ℕ → NoiseTests →ₗᵢ[ℝ] NoiseTests) (U : NoiseTests →ₗᵢ[ℝ] NoiseTests)
    (V : ℕ → Lp ℝ 2 whiteNoiseLaw →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw)
    (W : Lp ℝ 2 whiteNoiseLaw →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw)
    (hT : ∀ g, Tendsto (fun N ↦ T N g) atTop (𝓝 (U g)))
    (hV : ∀ N g,V N (whiteNoiseWickExpL2 g) = whiteNoiseWickExpL2 (T N g))
    (hW : ∀ g,W (whiteNoiseWickExpL2 g) = whiteNoiseWickExpL2 (U g)) :
    Tendsto (fun N ↦ V N (oyNormalizedSHEKernel t x y ht)) atTop (𝓝 (W (oyNormalizedSHEKernel t x y ht))) := by
  let A := oyNormalizedSHEKernel t x y ht
  let Y (N : ℕ) := oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N)
    (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) 0 t
  have hY : Tendsto Y atTop (𝓝 A) := tendsto_oyRescaledWickPartitionL2 ht x y
  apply tendsto_isometry_apply_of_approximations _ _ (fun N ↦ (V N).isometry) W.isometry A
  intro ε hε
  obtain ⟨m,hm,hD⟩ := ((eventually_gt_atTop (0:ℕ)).and (Metric.tendsto_nhds.mp hY ε hε)).exists
  refine ⟨Y m,(dist_comm (Y m) A) ▸ hD.le,?_⟩
  let b := (oyDiffusiveRank m y t).toNat
  let k := oyDiffusiveCount m 0 x t y
  let β := oyDiffusiveTemperature m
  let μ := oyJumpLaw k 0 t
  let f (u : Fin k → ℝ) := oyDiffusiveNoisePullback m (oyWickPathTest β b k (oyPathTimes 0 t u))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyJumpLaw k ht
  have hf : StronglyMeasurable f := ((continuous_oyDiffusiveNoisePullback hm).comp
    ((continuous_oyWickPathTest β b k).comp (continuous_oyPathTimes 0 t))).stronglyMeasurable
  have hNorm : ∀ᵐ u ∂μ, ‖f u‖ ≤ √((t-0)*β^2) := by
    filter_upwards [Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k 0 t).measurableSet)
      (volume (oyJumpSimplex k 0 t))⁻¹] with u hu
    have hSq : ‖f u‖^2 = ‖oyWickPathTest β b k (oyPathTimes 0 t u)‖^2 := by
      unfold f
      rw [← real_inner_self_eq_norm_sq,inner_oyDiffusiveNoisePullback hm,real_inner_self_eq_norm_sq]
    rw [←norm_sq_oyWickPathTest β b k (show (0:ℝ) ≤ 0 by rfl) (oyPathTimes_mem_lineEnsembleJumpTimes ht hu),
      ←hSq,Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_pullback_whiteNoiseWickAverage μ hf hNorm T U V W hT hV hW

end HalfSpaceKPZ.Polymer
