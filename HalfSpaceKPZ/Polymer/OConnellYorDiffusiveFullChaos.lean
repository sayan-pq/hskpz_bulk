module

public import HalfSpaceKPZ.Polymer.OConnellYorRescaledWick
public import HalfSpaceKPZ.Polymer.OConnellYorWickTailBound
public import HalfSpaceKPZ.Probability.SHEContinuousVersions
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # The actual diffusive partition limit from its fixed Wiener orders -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The exact intermediate-disorder parameter stays uniformly bounded in
the fixed spacetime and spatial endpoint scaling. -/
theorem eventually_oyDiffusiveDisorder_bound {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ 0 < oyDiffusiveCount N 0 x t y ∧
      (oyDiffusiveTemperature N)^2*(t/√(oyDiffusiveCount N 0 x t y:ℝ)) ≤ t/√(t/2) := by
  have hCount := (oyDiffusiveCount_scaling (x := x) (y := y) ht).2.1
  have hRatio : ∀ᶠ N : ℕ in atTop, t/2 < (oyDiffusiveCount N 0 x t y:ℝ)/N :=
    hCount.eventually_const_lt (by simpa only [sub_zero] using half_lt_self ht)
  filter_upwards [eventually_gt_atTop 0,hRatio] with N hN hR
  let k := oyDiffusiveCount N 0 x t y
  have hk : 0 < k := by
    apply (Nat.cast_pos (α := ℝ)).mp
    have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    exact (mul_pos (half_pos ht) hN').trans ((lt_div_iff₀ hN').mp hR)
  refine ⟨hN,hk,?_⟩
  rw [sq_oyDiffusiveTemperature]
  calc
    √(N:ℝ)*(t/√(k:ℝ)) = t/√((k:ℝ)/N) := by
      rw [sqrt_div (Nat.cast_nonneg _),div_div_eq_mul_div]
      ring
    _ ≤ _ :=
      div_le_div_of_nonneg_left ht.le (sqrt_pos_of_pos (half_pos ht)) (sqrt_le_sqrt hR.le)

/-- The common-noise diffusive O'Connell–Yor partition converges to the
normalized full-space SHE chaos whenever each fixed actual Wiener
coefficient converges to the corresponding heat-kernel chain test. -/
theorem tendsto_oyRescaledWickPartitionL2_of_fixedOrders {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    let Z (N : ℕ) := oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N) (oyDiffusiveRank N y t).toNat
      (oyDiffusiveCount N 0 x t y) 0 t
    let A := (heatKernel t.toNNReal (y-x))⁻¹
    let h := fullSHEKernelBound (t-0)
    (∀ m, Tendsto (fun N ↦ orderedWienerCoefficient m (Z N)) atTop
      (𝓝 (A • kernelChainTest (a := (x,0)) (b := (y,t)) h ht m))) →
    Tendsto Z atTop (𝓝 (A • sheChaosKernel (a := (x,0)) (b := (y,t)) h ht)) := by
  intro Z A h hG
  let G (m : ℕ) := A • kernelChainTest (a := (x,0)) (b := (y,t)) h ht m
  let K (N : ℕ) := oyDiffusiveCount N 0 x t y
  let b (N : ℕ) := (oyDiffusiveRank N y t).toNat
  let L := t/√(t/2)
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (eventually_oyDiffusiveDisorder_bound ht x y)
  let p (N : ℕ) := N+J
  have hN (N : ℕ) : 0 < p N := (hJ (p N) (Nat.le_add_left J N)).1
  have hk (N : ℕ) : 0 < K (p N) := (hJ (p N) (Nat.le_add_left J N)).2.1
  have hβ (N : ℕ) :
      (oyDiffusiveTemperature (p N))^2*((t-0)/√(K (p N):ℝ)) ≤ L := by
    simpa only [sub_zero] using (hJ (p N) (Nat.le_add_left J N)).2.2
  have hL : 0 ≤ L := by unfold L; positivity
  have hC := tendsto_oyWickMixture_of_orderedCoefficients (b ∘ p) (K ∘ p) (fun _ ↦ 0)
    (fun _ ↦ t) (oyDiffusiveTemperature ∘ p) (oyDiffusiveNoisePullback ∘ p) hk (fun _ ↦ le_rfl)
      (fun _ ↦ ht) (fun n ↦ continuous_oyDiffusiveNoisePullback (hN n))
      (fun n f g ↦ inner_oyDiffusiveNoisePullback (hN n) f g) L hL hβ G
  have hConv : Tendsto (fun N ↦ Z (N+J)) atTop (𝓝 (∑' m, orderedWienerIntegral m (G m))) := by
    apply hC
    intro m
    exact (hG m).comp (tendsto_add_atTop_nat J)
  have hSeries : (∑' m, orderedWienerIntegral m (G m)) =
      A • sheChaosKernel (a := (x,0)) (b := (y,t)) h ht := by
    simp only [G,LinearIsometry.map_smul]
    change (∑' m, A • sheChaosTerm (a := (x,0)) (b := (y,t)) h ht m) =
      A • sheChaosKernel (a := (x,0)) (b := (y,t)) h ht
    rw [tsum_const_smul'',← sheChaosKernel_eq_tsum (a := (x,0)) (b := (y,t)) h ht]
  rw [hSeries] at hConv
  exact (tendsto_add_atTop_iff_nat J).mp hConv

/-- With the same-noise reindexing, fixed-order convergence implies convergence
in probability of the normalized Brownian partition to the actual continuous
full-space SHE kernel, divided by its heat-kernel mean. -/
theorem tendstoInMeasure_oyDiffusiveBrownianPartition_of_fixedOrders
    (F : ContinuousSHEVersion fullSHEKernelBound Set.univ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    let Z (N : ℕ) := oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N) (oyDiffusiveRank N y t).toNat
      (oyDiffusiveCount N 0 x t y) 0 t
    let A := (heatKernel t.toNNReal (y-x))⁻¹
    let h := fullSHEKernelBound (t-0)
    (∀ m, Tendsto (fun N ↦ orderedWienerCoefficient m (Z N)) atTop
      (𝓝 (A • kernelChainTest (a := (x,0)) (b := (y,t)) h ht m))) →
    TendstoInMeasure whiteNoiseLaw
      (fun N ω ↦ oyPartition (oyDiffusiveTemperature N)
        (oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω))) (oyDiffusiveRank N y t).toNat
        (oyDiffusiveCount N 0 x t y) 0 t /
        (Real.exp (t*(oyDiffusiveTemperature N)^2/2)*
          (t^(oyDiffusiveCount N 0 x t y)/((oyDiffusiveCount N 0 x t y).factorial:ℝ)))) atTop
      (fun ω ↦ F.kernel ⟨((x,0),(y,t)),Set.mem_univ _,Set.mem_univ _,ht⟩ ω/heatKernel t.toNNReal (y-x)) := by
  intro Z A h hG
  let e : SHEEndpointDomain Set.univ := ⟨((x,0),(y,t)),Set.mem_univ _,Set.mem_univ _,ht⟩
  let G := sheChaosKernel (a := (x,0)) (b := (y,t)) h ht
  have hW : Tendsto Z atTop (𝓝 (A • G)) := tendsto_oyRescaledWickPartitionL2_of_fixedOrders ht x y hG
  apply TendstoInMeasure.congr' _ _ (tendstoInMeasure_of_tendsto_Lp hW)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    simpa only [Z,sub_zero] using ae_oyRescaledWickPartitionL2_eq_normalized hN (oyDiffusiveTemperature N)
      (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) (s := 0) (t := t) le_rfl ht
  · filter_upwards [Lp.coeFn_smul A G,F.ae_eq e] with ω hS hF
    rw [hS,Pi.smul_apply,smul_eq_mul]
    change A*G ω = F.kernel e ω/heatKernel t.toNNReal (y-x)
    change G ω = F.kernel e ω at hF
    rw [hF,div_eq_mul_inv,mul_comm]

/-- Coordinatewise convergence in probability on the common noise implies
joint convergence of a finite tuple. -/
theorem tendstoInMeasure_oyFiniteEndpoints {n : ℕ}
    {X : ℕ → (NoiseTests → ℝ) → Fin n → ℝ} {Y : (NoiseTests → ℝ) → Fin n → ℝ}
    (h : ∀ i, TendstoInMeasure whiteNoiseLaw (fun N ω ↦ X N ω i) atTop (fun ω ↦ Y ω i)) :
    TendstoInMeasure whiteNoiseLaw X atTop Y := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let A (N : ℕ) (i : Fin n) := {ω | ε/2 ≤ dist (X N ω i) (Y ω i)}
  have hSum : Tendsto (fun N ↦ ∑ i, whiteNoiseLaw (A N i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦
      (tendstoInMeasure_iff_dist.mp (h i)) (ε/2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ ↦ zero_le) (fun N ↦ ?_)
  have hSub : {ω | ε ≤ dist (X N ω) (Y ω)} ⊆ ⋃ i, A N i := by
    intro ω hw
    by_contra hnot
    have hC (i : Fin n) : dist (X N ω i) (Y ω i) ≤ ε/2 :=
      (lt_of_not_ge (fun hi ↦ hnot (Set.mem_iUnion.mpr ⟨i,hi⟩))).le
    exact (not_lt_of_ge hw) (((dist_pi_le_iff (half_pos hε).le).mpr hC).trans_lt (half_lt_self hε))
  exact (measure_mono hSub).trans (by simpa only [tsum_fintype] using measure_iUnion_le (A N))

/-- The same noise reindexing works for an arbitrary finite tuple of fixed
endpoints. The resulting convergence in probability is joint over the tuple. -/
theorem tendstoInMeasure_oyDiffusiveBrownianPartition_finiteEndpoints_of_fixedOrders {n : ℕ}
    (F : ContinuousSHEVersion fullSHEKernelBound Set.univ) (t x y : Fin n → ℝ) (ht : ∀ i, 0 < t i) :
    let Z (N : ℕ) (i : Fin n) := oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N)
      (oyDiffusiveRank N (y i) (t i)).toNat (oyDiffusiveCount N 0 (x i) (t i) (y i)) 0 (t i)
    let A (i : Fin n) := (heatKernel (t i).toNNReal (y i-x i))⁻¹
    (∀ i m, Tendsto (fun N ↦ orderedWienerCoefficient m (Z N i)) atTop
      (𝓝 (A i • kernelChainTest (a := (x i,0)) (b := (y i,t i)) (fullSHEKernelBound (t i-0)) (ht i) m))) →
    TendstoInMeasure whiteNoiseLaw
      (fun N ω i ↦ oyPartition (oyDiffusiveTemperature N)
        (oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω))) (oyDiffusiveRank N (y i) (t i)).toNat
        (oyDiffusiveCount N 0 (x i) (t i) (y i)) 0 (t i) /
        (Real.exp (t i*(oyDiffusiveTemperature N)^2/2)*
          ((t i)^(oyDiffusiveCount N 0 (x i) (t i) (y i))/((oyDiffusiveCount N 0 (x i) (t i) (y i)).factorial:ℝ)))) atTop
      (fun ω i ↦ F.kernel ⟨((x i,0),(y i,t i)),Set.mem_univ _,Set.mem_univ _,ht i⟩ ω/
        heatKernel (t i).toNNReal (y i-x i)) := by
  intro Z A hG
  exact tendstoInMeasure_oyFiniteEndpoints (fun i ↦
    tendstoInMeasure_oyDiffusiveBrownianPartition_of_fixedOrders F (ht i) (x i) (y i) (hG i))

end HalfSpaceKPZ.Polymer
