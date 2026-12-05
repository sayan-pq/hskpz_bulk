module

public import HalfSpaceKPZ.Polymer.OConnellYorRankedPaths
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingCoefficient

/-! # Consecutive coalescing partitions in the actual ranked OY environment -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Shift the raw strip index of a single path by restricting to a translated
half-line of the same continuous-line environment. -/
theorem oyPartition_shiftLines (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (d base k : ℕ) (s t : ℝ) :
    oyPartition β (fun j ↦ f (d+j)) base k s t = oyPartition β f (d+base) k s t := by
  simp only [oyPartition,lineEnsemblePathWeight,Nat.add_assoc]

theorem oyNonintersectingLinePartition_shiftLines {m L n : ℕ} (hn : n ≤ L)
    (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (a b : OYParticleConfiguration m)
    {s t : ℝ} (hst : s ≤ t) (hb : ∀ j, b.level j ≤ n) :
    oyNonintersectingLinePartition β f L a b s t =
      oyNonintersectingLinePartition β (fun j ↦ f (L-n+j)) n a b s t := by
  rw [← det_oyPartition_eq_nonintersecting β f L a b hst (fun j ↦ (hb j).trans hn),
    ← det_oyPartition_eq_nonintersecting β (fun j ↦ f (L-n+j)) n a b hst hb]
  congr 1
  ext i j
  simp only [Matrix.of_apply,oyPartition_shiftLines]
  have hj := hb j
  rw [show L-n+(n-b.level j) = L-b.level j by omega]

/-- A width `w` bridge beginning at consecutive zero and ending at
consecutive `k` is the width-`w` ranked partition in ambient size
`k+w`, evaluated on the matching raw lines. -/
theorem oyNonintersectingLinePartition_consecutive_eq_ranked {w k L n : ℕ}
    (hn : n ≤ L) (hw : w ≤ n+1) (hk : k = n+1-w)
    (β : ℝ) (f : ℕ → C(ℝ,ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    oyNonintersectingLinePartition β f L (oyConsecutiveParticleConfiguration w 0)
        (oyConsecutiveParticleConfiguration w k) 0 t =
      oyRankedPartition n w β (fun j ↦ f (L-n+j)) t := by
  have hb (j : Fin w) : (oyConsecutiveParticleConfiguration w k).level j ≤ n := by
    have hj := j.isLt
    change k + j.val ≤ n
    omega
  rw [oyNonintersectingLinePartition_shiftLines hn β f _ _ ht hb,oyRankedPartition,hk]

/-- The normalized killed Poisson determinant carrying the deterministic
Gaussian scale of the coalescing bridge. -/
@[expose] def oyCoalescingPoissonNormalizer (w N k : ℕ) (t : ℝ) : ℝ :=
  (∏ i : Fin w, √(N:ℝ)*(N:ℝ)^i.val) *
    oyPoissonNonintersectingTransition (N:ℝ≥0) t
      (oyConsecutiveParticleConfiguration w 0) (oyConsecutiveParticleConfiguration w k)

theorem oyCoalescingPoissonNormalizer_pos (w : ℕ) {N : ℕ} (hN : 0 < N) (k : ℕ)
    {t : ℝ} (ht : 0 < t) : 0 < oyCoalescingPoissonNormalizer w N k t := by
  apply mul_pos
  · exact Finset.prod_pos (fun i _ ↦ mul_pos (sqrt_pos.mpr (Nat.cast_pos.mpr hN))
      (pow_pos (Nat.cast_pos.mpr hN) i.val))
  · simpa only [sub_zero] using
      (oyPoissonNonintersectingTransition_pos_iff (Nat.cast_pos.mpr hN : 0 < (N:ℝ≥0)) ht
        (oyConsecutiveParticleConfiguration w 0) (oyConsecutiveParticleConfiguration w k)).2
        (fun j ↦ by change 0 + j.val ≤ k + j.val; omega)

theorem tendsto_oyCoalescingPoissonNormalizer (w : ℕ) {t x : ℝ} {k : ℕ → ℕ}
    (ht : 0 < t) (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/(N:ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun N ↦ oyCoalescingPoissonNormalizer w N (k N) t) atTop
      (𝓝 (oyGaussianConsecutiveNormalizer w t x)) := by
  simpa only [oyCoalescingPoissonNormalizer,oyPoissonNonintersectingTransition,
    oyConsecutiveParticleConfiguration,zero_add,NNReal.coe_natCast,oyGaussianConsecutiveNormalizer] using
    tendsto_det_oyPoissonAtom_consecutiveBlocks (m := w) ht hk hx

private theorem displacement_oyConsecutiveParticleConfiguration (w k : ℕ) :
    (∑ i, (oyConsecutiveParticleConfiguration w k).level i) -
      (∑ i, (oyConsecutiveParticleConfiguration w 0).level i) = w*k := by
  simp only [oyConsecutiveParticleConfiguration,zero_add,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.add_sub_cancel]

/-- The exact multiplier converting the unweighted multipath partition to
the heat-scaled Wick partition. -/
@[expose] def oyCoalescingRankedScale (w N k : ℕ) (t : ℝ) : ℝ :=
  (∏ i : Fin w, √(N:ℝ)*(N:ℝ)^i.val) *
    exp (-(w:ℝ)*((N:ℝ)*t) - (oyDiffusiveTemperature N)^2*((w:ℝ)*t)/2) * (N:ℝ)^(w*k)

theorem oyCoalescingRankedScale_pos (w : ℕ) {N : ℕ} (hN : 0 < N) (k : ℕ) (t : ℝ) :
    0 < oyCoalescingRankedScale w N k t := by
  have h : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  exact mul_pos (mul_pos (Finset.prod_pos (fun i _ ↦ mul_pos (sqrt_pos.mpr h) (pow_pos h i.val)))
    (exp_pos _)) (pow_pos h _)

/-- This is the actual continuous ranked partition on the restricted raw
Brownian environment, with its exact Poisson clock and Gaussian Wick factors. -/
theorem ae_oyRescaledNonintersectingWickPartitionL2_mul_poissonNormalizer_eq_ranked
    {w N k L n : ℕ} (hN : 0 < N) (hn : n ≤ L) (hw : w ≤ n+1) (hk : k = n+1-w)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      oyCoalescingPoissonNormalizer w N k t *
          oyRescaledNonintersectingWickPartitionL2 (oyConsecutiveParticleConfiguration w 0)
            (oyConsecutiveParticleConfiguration w k) N (oyDiffusiveTemperature N) L 0 t ω =
        oyCoalescingRankedScale w N k t *
          oyRankedPartition n w (oyDiffusiveTemperature N)
            (fun j ↦ oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)) (L-n+j)) t := by
  let a := oyConsecutiveParticleConfiguration w 0
  let b := oyConsecutiveParticleConfiguration w k
  let β := oyDiffusiveTemperature N
  have hb (j : Fin w) : b.level j ≤ L := by
    have hj := j.isLt
    change k + j.val ≤ L
    omega
  have hClock : 0 < oyNonintersectingClockVolume a b L 0 t := by
    exact (oyNonintersectingLinePartition_pos_iff 0 (fun _ ↦ 0) L a b ht).2
      (fun j ↦ by change 0+j.val ≤ k+j.val; omega)
  have hRaw := ae_oyRescaledNonintersectingWickPartitionL2_eq_normalized a b hN β L hb le_rfl ht
  filter_upwards [hRaw] with ω hω
  change oyRescaledNonintersectingWickPartitionL2 a b N β L 0 t ω = _ at hω
  rw [hω,oyNonintersectingLinePartition_consecutive_eq_ranked hn hw hk β _ ht.le]
  unfold oyCoalescingPoissonNormalizer oyCoalescingRankedScale
  have hC := oyPoissonNonintersectingTransition_eq_clockVolume a b L (N:ℝ≥0) ht.le
  rw [sub_zero,NNReal.coe_natCast,displacement_oyConsecutiveParticleConfiguration] at hC
  change (_ * oyPoissonNonintersectingTransition (N:ℝ≥0) t a b) * (_ / _) = _
  rw [hC,exp_sub]
  simp only [sub_zero,β]
  field_simp [hClock.ne',exp_ne_zero]

end HalfSpaceKPZ.Polymer
