module

public import HalfSpaceKPZ.Polymer.OConnellYorWickChaos

/-! # White-noise weight of an ordered finite multipath history -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace

namespace HalfSpaceKPZ.Polymer

/-- Sum all occupied line increments on the common ordered clock, using
primitive differences to keep the test continuous in the input clocks. -/
@[expose] def oyHistoryNoiseTest {m k : ℕ} (β : ℝ) (p : Fin (k+1) → Fin m → ℕ)
    (τ : Fin (k+2) → ℝ) : NoiseTests :=
  β • ∑ ji : Fin (k+1) × Fin m, (oyStripIncrementTest (p ji.1 ji.2) 0 (τ ji.1.succ) -
    oyStripIncrementTest (p ji.1 ji.2) 0 (τ ji.1.castSucc))

theorem continuous_oyHistoryNoiseTest {m k : ℕ} (β : ℝ) (p : Fin (k+1) → Fin m → ℕ) :
    Continuous (oyHistoryNoiseTest β p) := by
  apply Continuous.const_smul _ β
  exact continuous_finsetSum _ fun ji _ ↦ ((continuous_oyStripPrimitive (p ji.1 ji.2)).comp
    (continuous_apply ji.1.succ)).sub ((continuous_oyStripPrimitive (p ji.1 ji.2)).comp
    (continuous_apply ji.1.castSucc))

/-- The energy of the history is the sum of its line increments. -/
@[expose] def oyHistoryPathWeight {m k : ℕ} (f : ℕ → C(ℝ,ℝ)) (p : Fin (k+1) → Fin m → ℕ)
    (τ : Fin (k+2) → ℝ) : ℝ :=
  ∑ ji : Fin (k+1) × Fin m, (f (p ji.1 ji.2) (τ ji.1.succ) - f (p ji.1 ji.2) (τ ji.1.castSucc))

theorem continuous_oyHistoryPathWeight {m k : ℕ} (f : ℕ → C(ℝ,ℝ))
    (p : Fin (k+1) → Fin m → ℕ) : Continuous (oyHistoryPathWeight f p) :=
  continuous_finsetSum _ fun ji _ ↦ ((f (p ji.1 ji.2)).continuous.comp (continuous_apply ji.1.succ)).sub
    ((f (p ji.1 ji.2)).continuous.comp (continuous_apply ji.1.castSucc))

private theorem inner_oyStrip_of_time_disjoint (n : ℕ) {a b c d : ℝ} (h : b ≤ c) :
    ⟪oyStripIncrementTest n a b,oyStripIncrementTest n c d⟫_ℝ = 0 := by
  rw [inner_oyStripIncrementTest_same]
  exact max_eq_left (sub_nonpos.mpr ((min_le_left b d).trans (h.trans (le_max_right a c))))

/-- Distinct particles occupy distinct strips on each time interval.
Different intervals are disjoint in time even if they reuse a strip. -/
theorem norm_sq_oyHistoryNoiseTest {m k : ℕ} (β : ℝ) (p : Fin (k+1) → Fin m → ℕ)
    (hp : ∀ j, Function.Injective (p j)) {s t : ℝ} (hs : 0 ≤ s)
    {τ : Fin (k+2) → ℝ} (hτ : τ ∈ lineEnsembleJumpTimes k s t) :
    ‖oyHistoryNoiseTest β p τ‖^2 = β^2*((m:ℝ)*(t-s)) := by
  let I := Fin (k+1) × Fin m
  let T (ji : I) := oyStripIncrementTest (p ji.1 ji.2) (τ ji.1.castSucc) (τ ji.1.succ)
  have hTime (j : Fin (k+2)) : 0 ≤ τ j := hs.trans (hτ.2.1 ▸ hτ.1 (Fin.zero_le _))
  have hMono (j : Fin (k+1)) : τ j.castSucc ≤ τ j.succ := hτ.1 j.castSucc_le_succ
  have hD (ji : I) : oyStripIncrementTest (p ji.1 ji.2) 0 (τ ji.1.succ) -
      oyStripIncrementTest (p ji.1 ji.2) 0 (τ ji.1.castSucc) = T ji :=
    oyStripIncrementTest_sub (p ji.1 ji.2) (hTime _) (hMono ji.1)
  have hSep {i j : Fin (k+1)} (hij : i < j) : τ i.succ ≤ τ j.castSucc :=
    hτ.1 (by change i.val+1 ≤ j.val; exact hij)
  have hOrth (i j : I) (hij : i ≠ j) : ⟪T i,T j⟫_ℝ = 0 := by
    obtain ⟨a,b⟩ := i
    obtain ⟨c,d⟩ := j
    by_cases h : p a b = p c d
    · by_cases hac : a = c
      · subst c
        exact (hij (Prod.ext rfl (hp a h))).elim
      · rcases lt_or_gt_of_ne hac with hac'|hca'
        · change ⟪oyStripIncrementTest (p a b) (τ a.castSucc) (τ a.succ),
            oyStripIncrementTest (p c d) (τ c.castSucc) (τ c.succ)⟫_ℝ = 0
          rw [← h]
          exact inner_oyStrip_of_time_disjoint _ (hSep hac')
        · rw [← real_inner_comm]
          change ⟪oyStripIncrementTest (p c d) (τ c.castSucc) (τ c.succ),
            oyStripIncrementTest (p a b) (τ a.castSucc) (τ a.succ)⟫_ℝ = 0
          rw [h]
          exact inner_oyStrip_of_time_disjoint _ (hSep hca')
    · exact inner_oyStripIncrementTest_of_ne h _ _ _ _
  have hNorm : ‖∑ ji, T ji‖^2 = ∑ ji : I, (τ ji.1.succ-τ ji.1.castSucc) := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum,Finset.sum_eq_single i]
    · unfold T
      rw [inner_oyStripIncrementTest_same,min_self,max_self,max_eq_right (sub_nonneg.mpr (hMono i.1))]
    · exact fun j _ hij ↦ hOrth i j hij.symm
    · simp
  have hTel : (∑ j : Fin (k+1), (τ j.succ-τ j.castSucc)) = t-s := by
    have h₁ := Fin.sum_univ_succ τ
    have h₂ := Fin.sum_univ_castSucc τ
    rw [hτ.2.1] at h₁
    rw [hτ.2.2] at h₂
    rw [Finset.sum_sub_distrib]
    linarith
  have hSum : (∑ ji : I, (τ ji.1.succ-τ ji.1.castSucc)) = (m:ℝ)*(t-s) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← Finset.mul_sum,hTel]
  unfold oyHistoryNoiseTest
  simp_rw [hD]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hNorm,hSum]

/-- On the canonical common white noise the Gaussian history weight is
the sum of the increments of the sampled Brownian lines. -/
theorem ae_whiteNoiseIntegral_oyHistoryNoiseTest {m k : ℕ} (β : ℝ)
    (p : Fin (k+1) → Fin m → ℕ) {s t : ℝ} (hs : 0 ≤ s)
    {τ : Fin (k+2) → ℝ} (hτ : τ ∈ lineEnsembleJumpTimes k s t) :
    ⇑(whiteNoiseIntegral (oyHistoryNoiseTest β p τ)) =ᵐ[whiteNoiseLaw] fun ω ↦
      β*oyHistoryPathWeight (oyBrownianLines (oyWhiteNoiseSample ω)) p τ := by
  let I := Fin (k+1) × Fin m
  let G (ji : I) := oyStripIncrementTest (p ji.1 ji.2) 0 (τ ji.1.succ) -
    oyStripIncrementTest (p ji.1 ji.2) 0 (τ ji.1.castSucc)
  have hTime (j : Fin (k+2)) : 0 ≤ τ j := hs.trans (hτ.2.1 ▸ hτ.1 (Fin.zero_le _))
  have hE (ji : I) : ⇑(whiteNoiseIntegral (G ji)) =ᵐ[whiteNoiseLaw] fun ω ↦
      (oyBrownianLines (oyWhiteNoiseSample ω)) (p ji.1 ji.2) (τ ji.1.succ) -
        (oyBrownianLines (oyWhiteNoiseSample ω)) (p ji.1 ji.2) (τ ji.1.castSucc) := by
    have hMono : τ ji.1.castSucc ≤ τ ji.1.succ := hτ.1 ji.1.castSucc_le_succ
    have he : G ji = oyStripIncrementTest (p ji.1 ji.2) (τ ji.1.castSucc) (τ ji.1.succ) :=
      oyStripIncrementTest_sub (p ji.1 ji.2) (hTime _) hMono
    rw [he]
    exact (ae_oyWhiteNoiseSample_increment (p ji.1 ji.2) (hTime _) hMono).symm
  change ⇑(whiteNoiseIntegral (β • ∑ ji, G ji)) =ᵐ[whiteNoiseLaw] _
  rw [map_smul,map_sum]
  filter_upwards [Lp.coeFn_smul β (∑ ji, whiteNoiseIntegral (G ji)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun ji ↦ whiteNoiseIntegral (G ji)),
    ae_all_iff.mpr hE] with ω hβ hsum hω
  rw [hβ,Pi.smul_apply,smul_eq_mul,hsum]
  congr 1
  exact Finset.sum_congr rfl fun ji _ ↦ hω ji

/-- Multipath Wick normalization uses the total occupied time across
all particles, which is the same for every legal history. -/
theorem ae_whiteNoiseWickExp_oyHistoryNoiseTest {m k : ℕ} (β : ℝ)
    (p : Fin (k+1) → Fin m → ℕ) (hp : ∀ j, Function.Injective (p j))
    {s t : ℝ} (hs : 0 ≤ s) {τ : Fin (k+2) → ℝ} (hτ : τ ∈ lineEnsembleJumpTimes k s t) :
    whiteNoiseWickExp (oyHistoryNoiseTest β p τ) =ᵐ[whiteNoiseLaw] fun ω ↦
      exp (β*oyHistoryPathWeight (oyBrownianLines (oyWhiteNoiseSample ω)) p τ - β^2*((m:ℝ)*(t-s))/2) := by
  filter_upwards [ae_whiteNoiseIntegral_oyHistoryNoiseTest β p hs hτ] with ω hω
  unfold whiteNoiseWickExp
  rw [hω,norm_sq_oyHistoryNoiseTest β p hp hs hτ]

private theorem measurable_oyBrownianHistoryWeight {m k : ℕ} (p : Fin (k+1) → Fin m → ℕ) (s t : ℝ) :
    Measurable (fun z : (Fin k → ℝ) × (NoiseTests → ℝ) ↦
      oyHistoryPathWeight (oyBrownianLines (oyWhiteNoiseSample z.2)) p (oyPathTimes s t z.1)) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun u ω ↦ oyHistoryPathWeight (oyBrownianLines (oyWhiteNoiseSample ω)) p (oyPathTimes s t u)) ?_ ?_
  · intro ω
    exact (continuous_oyHistoryPathWeight _ p).comp (continuous_oyPathTimes s t)
  · intro u
    unfold oyHistoryPathWeight
    apply Finset.measurable_fun_sum
    intro ji _
    have h := measurable_twoSidedBrownianPath.comp
      ((measurable_pi_apply (p ji.1 ji.2)).comp measurable_oyWhiteNoiseSample)
    exact ((ContinuousMap.measurable_eval _).comp h).sub ((ContinuousMap.measurable_eval _).comp h)

/-- Any finite clock measure on a legal history gives an integrable
family of Wick weights at the exact variance of the total occupied time. -/
theorem integrable_oyHistoryWickWeight {m k : ℕ} (β : ℝ) (p : Fin (k+1) → Fin m → ℕ)
    (hp : ∀ j, Function.Injective (p j)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ν : Measure (Fin k → ℝ)) [IsFiniteMeasure ν] (hν : ∀ᵐ u ∂ν, u ∈ oyJumpSimplex k s t) :
    Integrable (fun u ↦ whiteNoiseWickExpL2 (oyHistoryNoiseTest β p (oyPathTimes s t u))) ν := by
  have hC := (continuous_oyHistoryNoiseTest β p).comp (continuous_oyPathTimes s t)
  refine integrable_whiteNoiseWickExpL2_comp hC.stronglyMeasurable
    (C := Real.sqrt (β^2*((m:ℝ)*(t-s)))) (hν.mono fun u hu ↦ ?_)
  rw [← norm_sq_oyHistoryNoiseTest β p hp hs (oyPathTimes_mem_lineEnsembleJumpTimes hst hu),
    Real.sqrt_sq (norm_nonneg _)]

/-- The Bochner mixture of Wick weights is represented almost surely by
the normalized actual Brownian weight integrated over a fixed history's clocks. -/
theorem ae_integral_oyHistoryWickWeight_eq_brownian {m k : ℕ} (β : ℝ) (p : Fin (k+1) → Fin m → ℕ)
    (hp : ∀ j, Function.Injective (p j)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ν : Measure (Fin k → ℝ)) [IsFiniteMeasure ν] (hν : ∀ᵐ u ∂ν, u ∈ oyJumpSimplex k s t) :
    ⇑(∫ u, whiteNoiseWickExpL2 (oyHistoryNoiseTest β p (oyPathTimes s t u)) ∂ν) =ᵐ[whiteNoiseLaw]
      fun ω ↦ (∫ u, exp (β*oyHistoryPathWeight (oyBrownianLines (oyWhiteNoiseSample ω)) p
        (oyPathTimes s t u)) ∂ν) / exp (β^2*((m:ℝ)*(t-s))/2) := by
  let P := oyHistoryNoiseTest β p ∘ oyPathTimes (k := k) s t
  let F (u : Fin k → ℝ) := whiteNoiseWickExpL2 (P u)
  let C := β^2*((m:ℝ)*(t-s))/2
  let H (z : (Fin k → ℝ) × (NoiseTests → ℝ)) :=
    exp (β*oyHistoryPathWeight (oyBrownianLines (oyWhiteNoiseSample z.2)) p (oyPathTimes s t z.1)-C)
  have hF : StronglyMeasurable F := (continuous_whiteNoiseWickExpL2.comp
    ((continuous_oyHistoryNoiseTest β p).comp (continuous_oyPathTimes s t))).stronglyMeasurable
  have hH : Measurable H := (((measurable_oyBrownianHistoryWeight p s t).const_mul β).sub_const _).exp
  obtain ⟨G,hG,hGF⟩ := exists_measurable_version_of_stronglyMeasurable_L2 hF
  have hEq (u : Fin k → ℝ) (hu : u ∈ oyJumpSimplex k s t) :
      (fun ω ↦ G (u,ω)) =ᵐ[whiteNoiseLaw] fun ω ↦ H (u,ω) :=
    ((hGF u).trans (coeFn_whiteNoiseWickExpL2 (P u))).trans
      (ae_whiteNoiseWickExp_oyHistoryNoiseTest β p hp hs (oyPathTimes_mem_lineEnsembleJumpTimes hst hu))
  have hEq' : ∀ᵐ ω ∂whiteNoiseLaw, ∀ᵐ u ∂ν, G (u,ω) = H (u,ω) :=
    (Measure.ae_ae_comm (p := fun u ω ↦ G (u,ω) = H (u,ω)) (measurableSet_eq_fun hG hH)).mp
      (hν.mono fun u hu ↦ hEq u hu)
  refine (coeFn_integral_L2_eq_integral_pointwise hG hGF (integrable_oyHistoryWickWeight β p hp hs hst ν hν)).trans ?_
  filter_upwards [hEq'] with ω hω
  change (∫ u, G (u,ω) ∂ν) = _
  rw [integral_congr_ae hω]
  unfold H
  simp_rw [Real.exp_sub,div_eq_mul_inv]
  rw [integral_mul_const]
  simp only [C,div_eq_mul_inv]

end HalfSpaceKPZ.Polymer
