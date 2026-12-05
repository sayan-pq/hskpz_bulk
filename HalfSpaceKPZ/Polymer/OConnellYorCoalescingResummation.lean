module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingCoefficient
public import HalfSpaceKPZ.Polymer.OConnellYorMultipathChaosTail
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Full-chaos reconstruction for coalescing O'Connell–Yor partitions -/

noncomputable section

public section

open Filter MeasureTheory
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem orderedWickTest_zero_eq (f : NoiseTests) : orderedWickTest f 0 = orderedWickTest 0 0 := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [coeFn_orderedWickTest f 0,coeFn_orderedWickTest 0 0] with z hz h₀
  simp only [hz,h₀,Fin.prod_univ_zero]

theorem coalescingWick_coefficient_and_expansion (m N k : ℕ) {t : ℝ} (ht : 0 < t)
    (hN : 0 < N) (hk : k+m ≤ N^2) :
    let Z := oyCoalescingWickPartition m N k t
    orderedWienerCoefficient 0 Z = orderedWickTest 0 0 ∧
      Z = ∑' n, orderedWienerIntegral n (orderedWienerCoefficient n Z) := by
  intro Z
  let a := (oyCoalescingStartPin m k).val
  let b := (oyCoalescingEndPin m k).val
  let L := N^2
  let β := oyDiffusiveTemperature N
  let μ := oyHistoryClockLaw a b 0 t
  let F := oyRescaledHistoryClockTest (a := a) (b := b) N β L 0 t
  have hab (i : Fin (m+1)) : a.level i ≤ b.level i := by
    dsimp [a,b,oyCoalescingStartPin,oyCoalescingEndPin,oyConsecutiveParticleConfiguration]
    omega
  have hL (i : Fin (m+1)) : b.level i ≤ L :=
    (mem_oyBoundedConfigurations.mp (oyCoalescingEndPin m k).property i).trans hk
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw a b ht hab
  have hF : StronglyMeasurable F := (continuous_oyRescaledHistoryClockTest hN β L 0 t).stronglyMeasurable
  have hNorm : ∀ᵐ u ∂μ, ‖F u‖ ≤ Real.sqrt (β^2*((m+1:ℕ):ℝ)*(t-0)) := by
    filter_upwards [ae_oyHistoryClockLaw_mem a b 0 t] with u hu
    exact (norm_oyRescaledHistoryClockTest hN β L hL le_rfl ht u hu).le.trans_eq (by congr 1; ring)
  have hI := integrable_whiteNoiseWickExpL2_comp hF hNorm
  have hZ : (∫ u,whiteNoiseWickExpL2 (F u) ∂μ) = Z :=
    integral_oyRescaledHistoryClockWick_eq hN β L hL le_rfl ht
  have hCoeff (n : ℕ) : orderedWienerCoefficient n Z = ∫ u, orderedWickTest (F u) n ∂μ :=
    hZ ▸ orderedWienerCoefficient_integral_whiteNoiseWickExpL2 hI n
  constructor
  · rw [hCoeff]
    simp_rw [orderedWickTest_zero_eq]
    rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  · simp_rw [hCoeff]
    exact hZ.symm.trans (tsum_orderedWienerIntegral_integral_orderedWickTest hF hNorm).symm

/-- The exact normalized zero-order coefficient is the unit test. -/
theorem orderedWienerCoefficient_zero_oyCoalescingWickPartition (m N k : ℕ) {t : ℝ}
    (ht : 0 < t) (hN : 0 < N) (hk : k+m ≤ N^2) :
    orderedWienerCoefficient 0 (oyCoalescingWickPartition m N k t) = orderedWickTest 0 0 :=
  (coalescingWick_coefficient_and_expansion m N k ht hN hk).1

/-- Strong convergence of the positive ordered coefficients gives convergence
of the entire actual coalescing partition on the same white noise. -/
theorem tendsto_oyCoalescingWickPartition_of_orderedCoefficients (m : ℕ)
    {t x : ℝ} {k : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/Real.sqrt (N:ℝ)) atTop (𝓝 x))
    (G : ∀ n, OrderedWienerTests n) (hZero : G 0 = orderedWickTest 0 0)
    (hCut : ∀ n, Tendsto (fun N : ℕ ↦ orderedWienerCoefficient (n+1)
      (oyCoalescingWickPartition m N (k N) t)) atTop (𝓝 (G (n+1)))) :
    Tendsto (fun N : ℕ ↦ oyCoalescingWickPartition m N (k N) t) atTop
      (𝓝 (∑' n, orderedWienerIntegral n (G n))) := by
  let Z (N : ℕ) := oyCoalescingWickPartition m N (k N) t
  have hBox := eventually_oyPoissonTerminalBox_le_sq m hk
  have hN := eventually_gt_atTop (0:ℕ)
  have hZ : ∀ᶠ N in atTop, Z N = ∑' n, orderedWienerIntegral n (orderedWienerCoefficient n (Z N)) :=
    (hN.and hBox).mono fun N h ↦ (coalescingWick_coefficient_and_expansion m N (k N) ht h.1 h.2).2
  have hCoeff (n : ℕ) : Tendsto (fun N ↦ orderedWienerCoefficient n (Z N)) atTop (𝓝 (G n)) := by
    cases n with
    | zero =>
      rw [hZero]
      refine tendsto_const_nhds.congr' ((hN.and hBox).mono fun N h ↦ ?_)
      exact (orderedWienerCoefficient_zero_oyCoalescingWickPartition m N (k N) ht h.1 h.2).symm
    | succ n => exact hCut n
  obtain ⟨K,hK⟩ := exists_eventually_oyRescaledNonintersectingWick_coeff_norm_le
    (m := m+1) (Nat.succ_pos m) ht hk hx (L := fun N ↦ N^2) (by simpa only [Nat.add_sub_cancel] using hBox)
  refine (tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left K)
    (fun n ↦ (orderedWienerIntegral n).continuous.continuousAt.tendsto.comp (hCoeff n)) ?_).congr'
      (hZ.mono fun _ h ↦ h.symm)
  filter_upwards [hK] with N hK n
  change ‖orderedWienerIntegral n (orderedWienerCoefficient n (Z N))‖ ≤ _
  rw [(orderedWienerIntegral n).norm_map]
  exact hK n

end HalfSpaceKPZ.Polymer
