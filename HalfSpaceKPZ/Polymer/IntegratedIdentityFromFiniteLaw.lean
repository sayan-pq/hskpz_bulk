module

public import HalfSpaceKPZ.Polymer.ExceptionalRowCanonical
public import HalfSpaceKPZ.Polymer.RobinWallTailLimit
public import HalfSpaceKPZ.Polymer.BoundPhaseIntegrated
public import HalfSpaceKPZ.Polymer.PolymerWindowMesh
import Mathlib.MeasureTheory.Integral.Bochner.Set
import HalfSpaceKPZ.Probability.SHEContinuousComposition

/-! # Matching the two endpoint meshes for the integrated identity -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The left edge of the even cell containing the fixed continuum cutoff. -/
@[expose] noncomputable def roundedRobinWallTailCutoff (N : ℕ) (x : ℝ) : ℝ :=
  2 * (⌊x * sqrt (N : ℝ) / 2⌋ : ℝ) / sqrt (N : ℝ)

theorem tendsto_roundedRobinWallTailCutoff (x : ℝ) :
    Tendsto (fun N ↦ roundedRobinWallTailCutoff N x) atTop (𝓝 x) := by
  have h := (continuous_fst.tendsto (x,0)).comp (tendsto_scaled_approximateEvenSite (x,0))
  change Tendsto (fun N ↦ (position (approximateEvenSite N (x,0)) : ℝ) / sqrt (N : ℝ))
    atTop (𝓝 x) at h
  simp only [position_approximateEvenSite, Int.cast_mul, Int.cast_ofNat] at h
  exact h

theorem roundedRobinWallTailCutoff_nonneg (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ roundedRobinWallTailCutoff N x := by
  have hm : 0 ≤ ⌊x * sqrt (N : ℝ) / 2⌋ := Int.floor_nonneg.mpr (by positivity)
  unfold roundedRobinWallTailCutoff
  positivity

theorem roundedRobinWallTailCutoff_le (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    roundedRobinWallTailCutoff N x ≤ x := by
  unfold roundedRobinWallTailCutoff
  by_cases hN : N = 0
  · simpa [hN] using hx
  · have hs := sqrt_pos.2 (show (0 : ℝ) < N by exact_mod_cast Nat.pos_of_ne_zero hN)
    exact (div_le_iff₀ hs).mpr (by linarith [Int.floor_le (x * sqrt (N : ℝ) / 2)])

/-- The time slice endpoint with even spatial coordinate `2k`. -/
@[expose] def robinWallTailSite (T k : ℤ) : EvenSite :=
  ⟨(T+k,T-k),⟨k, by unfold position; ring⟩⟩

private theorem approximated_tailSite (N : ℕ) (x t : ℝ) :
    approximateEvenSite N (x,t) =
      robinWallTailSite ⌊t * (N : ℝ) / 2⌋ ⌊x * sqrt (N : ℝ) / 2⌋ := rfl

/-- The exact finite sum of unnormalized half-space polymer weights whose
terminal coordinate is on or beyond the cutoff cell. -/
@[expose] noncomputable def unnormalizedRobinWallTailSum (N : ℕ) (α t x : ℝ)
    (ω : Environment) : ℝ :=
  ∑ k ∈ Finset.Icc ⌊x * sqrt (N : ℝ) / 2⌋ ⌊t * (N : ℝ) / 2⌋,
    partition (halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω))
      (0,0) (robinWallTailSite ⌊t * (N : ℝ) / 2⌋ k)

/-- Reflect the leftmost endpoint about the diagonal to obtain a rectangle
with the same terminal time and opposite spatial coordinate. -/
@[expose] noncomputable def exceptionalRectangleTailSite (N : ℕ) (t x : ℝ) : EvenSite :=
  let q := approximateEvenSite N (x,t)
  ⟨(q : Site).swap, by
    obtain ⟨k,hk⟩ := q.property
    refine ⟨-k,?_⟩
    change (q : Site).2 - (q : Site).1 = -k + -k
    change (q : Site).1 - (q : Site).2 = k + k at hk
    omega⟩

theorem tendsto_scaled_exceptionalRectangleTailSite (t x : ℝ) :
    Tendsto (fun N ↦ scaledWalkSite N (exceptionalRectangleTailSite N t x)) atTop (𝓝 (-x,t)) := by
  have h := (continuous_fst.neg.prodMk continuous_snd).continuousAt.tendsto.comp
    (tendsto_scaled_approximateEvenSite (x,t))
  refine h.congr' (Eventually.of_forall fun N ↦ ?_)
  let p : Site := approximateEvenSite N (x,t)
  change (-((position p : ℝ) / sqrt (N : ℝ)), (time p : ℝ) / (N : ℝ)) =
    ((position p.swap : ℝ) / sqrt (N : ℝ), (time p.swap : ℝ) / (N : ℝ))
  unfold position time
  simp only [Prod.fst_swap, Prod.snd_swap, Int.cast_add, Int.cast_sub]
  congr 1 <;> ring

/-- Unnormalized partition function of the rectangle with the exceptional
bottom row, entered at the origin and ending at the reflected cutoff. -/
@[expose] noncomputable def unnormalizedExceptionalWallRectangle (N : ℕ) (t x : ℝ)
    (z : (ℕ → ℝ) × Environment) : ℝ :=
  partition (replaceRowWeights (bulkWeight z.2) (fun i ↦ z.1 i.toNat) 0)
    (0,0) (exceptionalRectangleTailSite N t x)

private theorem zero_approximateEvenSite (N : ℕ) : (approximateEvenSite N (0,0) : Site) = (0,0) := by
  simp [approximateEvenSite]

private theorem time_wallTailSite (T k : ℤ) : time (robinWallTailSite T k) = 2*T := by
  unfold robinWallTailSite time
  ring

private theorem stepCount_wallTailSite {T : ℤ} (hT : 0 ≤ T) (k : ℤ) :
    stepCount (0,0) (robinWallTailSite T k) / 2 = T.toNat := by
  unfold stepCount
  rw [time_wallTailSite, show time (0,0) = 0 by rfl]
  omega

theorem eventually_wallTailCutoff_le_time {t x : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, ⌊x * sqrt (N : ℝ) / 2⌋ ≤ ⌊t * (N : ℝ) / 2⌋ := by
  have hs : Tendsto (fun N : ℕ ↦ sqrt (N : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_ge_atTop (x / t)] with N hN
  have h := (div_le_iff₀ ht).mp hN
  apply Int.floor_mono
  have hs₀ := sqrt_nonneg (N : ℝ)
  have hmul := mul_le_mul_of_nonneg_right h hs₀
  rw [mul_comm (sqrt (N : ℝ)) t, mul_assoc, ← pow_two, sq_sqrt (Nat.cast_nonneg N)] at hmul
  linarith

private theorem integral_polymerEvenCell_exact_tail {N : ℕ} (hN : 0 < N)
    {m T : ℤ} (hmT : m ≤ T) (f : ℤ → ℝ) (hf : ∀ k > T, f k = 0) :
    (∫ z in Ioi (2*(m : ℝ)/sqrt (N : ℝ)), f ⌊z * sqrt (N : ℝ) / 2⌋) =
      (2/sqrt (N : ℝ)) * ∑ k ∈ Finset.Icc m T, f k := by
  let s := sqrt (N : ℝ)
  let a := 2*(m : ℝ)/s
  let b := 2*((T+1 : ℤ) : ℝ)/s
  have hs : 0 < s := sqrt_pos.2 (by exact_mod_cast hN)
  have hab : a ≤ b := by
    dsimp [a,b]
    gcongr
    exact_mod_cast (show m ≤ T+1 by omega)
  have ha : ⌊a*s/2⌋ = m := by
    have he : a*s/2 = (m : ℝ) := by dsimp [a]; field_simp
    rw [he, Int.floor_intCast]
  have hb : ⌊b*s/2⌋ = T+1 := by
    have he : b*s/2 = ((T+1 : ℤ) : ℝ) := by dsimp [b]; field_simp
    rw [he, Int.floor_intCast]
  have hzero (z : ℝ) (hz : b ≤ z) : f ⌊z*s/2⌋ = 0 := by
    apply hf
    have h := Int.floor_mono (show b*s/2 ≤ z*s/2 by gcongr)
    rw [hb] at h
    omega
  have htail :
      (∫ z in Ioi a, f ⌊z*s/2⌋) = ∫ z in Ico a b, f ⌊z*s/2⌋ := by
    rw [← integral_Ici_eq_integral_Ioi]
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      by_cases hz : a ≤ z
      · by_cases hzb : z < b
        · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Ico a b from ⟨hz,hzb⟩)]
        · rw [indicator_of_mem hz, indicator_of_notMem (show z ∉ Ico a b from fun h ↦ hzb h.2),
            hzero z (le_of_not_gt hzb)]
      · rw [indicator_of_notMem (show z ∉ Ici a from hz),
          indicator_of_notMem (show z ∉ Ico a b from fun h ↦ hz h.1)]
  change (∫ z in Ioi a, f ⌊z*s/2⌋) = _
  rw [htail, integral_polymerEvenCell_window hN a b f, ha, hb]
  have hset : Finset.Icc m (T+1) = insert (T+1) (Finset.Icc m T) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp), hf _ (by omega), mul_zero, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
  have hsub : polymerEvenCell N k ⊆ Ico a b := by
    intro z hz
    rw [polymerEvenCell, mem_Ico] at hz
    have hka : a ≤ 2 * (k : ℝ) / s := by dsimp [a]; gcongr
    have hkb : 2 * ((k : ℝ)+1) / s ≤ b := by
      dsimp [b]
      push_cast
      gcongr
    exact ⟨hka.trans hz.1, hz.2.trans_le hkb⟩
  rw [inter_eq_right.mpr hsub, volume_polymerEvenCell hN]


/-- The aligned even-endpoint interpolation integrates to the unnormalized
finite half-space sum times the even-cell width and the common normalization. -/
theorem integral_roundedRobinWallTailCutoff_eq_sum {N : ℕ} (hN : 0 < N) (α : ℝ)
    {t x : ℝ} (ht : 0 ≤ t)
    (hcut : ⌊x * sqrt (N : ℝ) / 2⌋ ≤ ⌊t * (N : ℝ) / 2⌋) (ω : Environment) :
    (∫ y in Ioi (roundedRobinWallTailCutoff N x), normalizedLogGammaPartition N .reflected α
      (approximateEvenSite N (0,0)) (approximateEvenSite N (y,t)) ω) =
    (2 / sqrt (N : ℝ)) * (N : ℝ) ^ (⌊t * (N : ℝ) / 2⌋.toNat + 1) *
      unnormalizedRobinWallTailSum N α t x ω := by
  let T := ⌊t * (N : ℝ) / 2⌋
  let w := halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)
  let f (k : ℤ) := partition w (0,0) (robinWallTailSite T k)
  have hT : 0 ≤ T := Int.floor_nonneg.mpr (by positivity)
  have hf (k : ℤ) (hk : T < k) : f k = 0 := by
    apply partition_eq_zero_of_not_le
    change ¬ ((0 : ℤ) ≤ T + k ∧ (0 : ℤ) ≤ T - k)
    omega
  have hNorm (y : ℝ) :
      normalizedLogGammaPartition N .reflected α (approximateEvenSite N (0,0))
        (approximateEvenSite N (y,t)) ω =
        (N : ℝ)^(T.toNat+1) * f ⌊y * sqrt (N : ℝ) / 2⌋ := by
    rw [normalizedLogGammaPartition, zero_approximateEvenSite, approximated_tailSite,
      stepCount_wallTailSite hT]
  simp_rw [hNorm]
  rw [integral_const_mul, roundedRobinWallTailCutoff,
    integral_polymerEvenCell_exact_tail hN hcut f hf]
  unfold unnormalizedRobinWallTailSum
  change (N : ℝ) ^ (T.toNat + 1) *
      ((2 / sqrt (N : ℝ)) * ∑ k ∈ Finset.Icc ⌊x * sqrt (N : ℝ) / 2⌋ T, f k) =
    (2 / sqrt (N : ℝ)) * (N : ℝ) ^ (T.toNat + 1) *
      ∑ k ∈ Finset.Icc ⌊x * sqrt (N : ℝ) / 2⌋ T, f k
  ring

/-- The rectangle time matches the half-space slice exactly. Twice the
one-column mesh normalization is the common factor on the left. -/
theorem twice_scaled_exceptionalRectangleTailSite_eq_unnormalized (N : ℕ)
    {t x : ℝ} (ht : 0 ≤ t) (z : (ℕ → ℝ) × Environment) :
    2 * (scaledSitePartition (sqrt (N : ℝ))
        (replaceRowWeights (bulkWeight z.2) (fun i ↦ z.1 i.toNat) 0)
        (0,0) (exceptionalRectangleTailSite N t x) / sqrt (N : ℝ)) =
      (2 / sqrt (N : ℝ)) * (N : ℝ) ^ (⌊t * (N : ℝ) / 2⌋.toNat + 1) *
        unnormalizedExceptionalWallRectangle N t x z := by
  let T := ⌊t * (N : ℝ) / 2⌋
  have hT : 0 ≤ T := Int.floor_nonneg.mpr (by positivity)
  have htime : time (exceptionalRectangleTailSite N t x) = 2*T := by
    change time (approximateEvenSite N (x,t) : Site).swap = _
    unfold time
    rw [Prod.fst_swap, Prod.snd_swap, add_comm]
    exact time_approximateEvenSite N (x,t)
  have hd : stepCount (0,0) (exceptionalRectangleTailSite N t x) = 2*T.toNat := by
    unfold stepCount
    rw [htime, show time (0,0) = 0 by rfl]
    omega
  rw [scaledSitePartition, unnormalizedExceptionalWallRectangle, hd]
  rw [show 2 * T.toNat + 2 = 2*(T.toNat+1) by omega, pow_mul, sq_sqrt (Nat.cast_nonneg N)]
  ring


/-- The finite unnormalized equality at the actual cutoff suffices to
obtain the integrated continuum identity, including the factor two. -/
theorem map_robinWallTail_eq_twice_brownianSHE_of_finite_law
    {α t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    (hfinite : ∀ᶠ N : ℕ in atTop,
      (environmentLaw (latticeTheta N)).map (unnormalizedRobinWallTailSum N α t x) =
        ((exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))).map
          (unnormalizedExceptionalWallRectangle N t x)) :
    whiteNoiseLaw.map (robinWallTail ht R x) =
      brownianNoiseLaw.map (fun z ↦ 2 * brownianSHESuperposition fullSHEKernelBound α 0 t (-x) ht z) := by
  let μ (N : ℕ) := environmentLaw (latticeTheta N)
  let ν (N : ℕ) := (exceptionalRowLaw α N).prod (μ N)
  let L (N : ℕ) := roundedRobinWallTail N α t (roundedRobinWallTailCutoff N x)
  let q (N : ℕ) := exceptionalRectangleTailSite N t x
  let U (N : ℕ) (z : (ℕ → ℝ) × Environment) :=
    scaledSitePartition (sqrt (N : ℝ))
      (replaceRowWeights (bulkWeight z.2) (fun i ↦ z.1 i.toNat) 0) (0,0) (q N) /
      sqrt (N : ℝ)
  let A := robinWallTail ht R x
  let B (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) :=
    2 * brownianSHESuperposition fullSHEKernelBound α 0 t (-x) ht z
  have hL : TendstoInDistribution L atTop A μ whiteNoiseLaw :=
    tendstoInDistribution_roundedRobinWallTail_moving ht hx R mR
      (fun N ↦ roundedRobinWallTailCutoff N x) (tendsto_roundedRobinWallTailCutoff x)
      (Eventually.of_forall fun N ↦
        ⟨roundedRobinWallTailCutoff_nonneg N hx, roundedRobinWallTailCutoff_le N hx⟩)
  have hU : TendstoInDistribution U atTop
      (⇑(brownianSHESuperposition fullSHEKernelBound α 0 t (-x) ht)) ν brownianNoiseLaw :=
    tendstoInDistribution_exceptionalRow_partition_brownianSHE α ht q
      (tendsto_scaled_exceptionalRectangleTailSite t x)
  have hB : TendstoInDistribution (fun N z ↦ 2 * U N z) atTop B ν brownianNoiseLaw :=
    hU.continuous_comp (g := fun r : ℝ ↦ 2*r) (continuous_const.mul continuous_id)
  have hsame : ∀ᶠ N in atTop, (μ N).map (L N) = (ν N).map (fun z ↦ 2*U N z) := by
    filter_upwards [hfinite, eventually_wallTailCutoff_le_time ht, eventually_gt_atTop (0 : ℕ)]
      with N hfinite hcut hN
    let a := (2 / sqrt (N : ℝ)) * (N : ℝ) ^ (⌊t * (N : ℝ) / 2⌋.toNat + 1)
    have ha : 0 < a := by dsimp [a]; positivity
    have hleft : L N = (fun r : ℝ ↦ a * r) ∘ unnormalizedRobinWallTailSum N α t x :=
      funext (integral_roundedRobinWallTailCutoff_eq_sum hN α ht.le hcut)
    have hright : (fun z ↦ 2*U N z) =
        (fun r : ℝ ↦ a * r) ∘ unnormalizedExceptionalWallRectangle N t x :=
      funext (twice_scaled_exceptionalRectangleTailSite_eq_unnormalized N ht.le)
    have hleft_meas : AEMeasurable (unnormalizedRobinWallTailSum N α t x) (μ N) := by
      have he : unnormalizedRobinWallTailSum N α t x =
          fun ω ↦ L N ω / a := by
        funext ω
        rw [hleft]
        change _ = (a * unnormalizedRobinWallTailSum N α t x ω) / a
        field_simp [ha.ne']
      rw [he]
      exact (hL.forall_aemeasurable N).div_const _
    have hright_meas : AEMeasurable (unnormalizedExceptionalWallRectangle N t x) (ν N) := by
      have he : unnormalizedExceptionalWallRectangle N t x = fun z ↦ (2 * U N z) / a := by
        funext z
        rw [show 2*U N z = a*unnormalizedExceptionalWallRectangle N t x z from congrFun hright z]
        field_simp [ha.ne']
      rw [he]
      exact (hB.forall_aemeasurable N).div_const _
    let scale (r : ℝ) := a*r
    have hscale : Measurable scale := measurable_id.const_mul a
    rw [hleft, hright, ← AEMeasurable.map_map_of_aemeasurable hscale.aemeasurable hleft_meas,
      ← AEMeasurable.map_map_of_aemeasurable hscale.aemeasurable hright_meas]
    exact congrArg (fun μ' : Measure ℝ ↦ μ'.map scale) hfinite
  have hBT : Tendsto (fun N ↦ ((μ N).map (L N)).toProbabilityMeasure) atTop
      (𝓝 ((brownianNoiseLaw.map B).toProbabilityMeasure)) :=
    hB.tendsto.congr' (hsame.mono fun N h ↦ (Measure.toProbabilityMeasure_inj _ _).mpr h.symm)
  exact (Measure.toProbabilityMeasure_inj _ _).mp (tendsto_nhds_unique hL.tendsto hBT)


/-- The finite distributional identity implies the integrated wall-mass input
of the bound-phase argument for any jointly measurable continuous versions. -/
private theorem integratedRobinWallLaw_of_finite_law_of_measurable {b t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    (F : ContinuousSHEVersion fullSHEKernelBound (univ : Set ℝ))
    (mF : Measurable (Function.uncurry F.kernel))
    (hfinite : ∀ᶠ N : ℕ in atTop,
      (environmentLaw (latticeTheta N)).map (unnormalizedRobinWallTailSum N (-b) t x) =
        ((exceptionalRowLaw (-b) N).prod (environmentLaw (latticeTheta N))).map
          (unnormalizedExceptionalWallRectangle N t x)) :
    IntegratedRobinWallLaw ht R F x := by
  unfold IntegratedRobinWallLaw
  refine ⟨(measurable_robinWallTail ht R mR x).aemeasurable,?_⟩
  rw [map_robinWallTail_eq_twice_brownianSHE_of_finite_law ht hx R mR hfinite]
  apply Measure.map_congr
  filter_upwards [ae_brownianSHESuperposition_full_eq_integral (-b) (y := -x) ht F mF]
    with z hz
  rw [hz]
  congr 1
  unfold fullHalfBrownianMass fullSHEInitialMass
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
  simp only [brownianInitialWeight, Real.coe_toNNReal _ (le_of_lt hu), neg_mul, sub_neg_eq_add]


/-- The finite-law premise gives the bound-phase integrated hypothesis for
arbitrary continuous versions of both kernels. -/
theorem integratedRobinWallLaw_of_finite_law {b t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound (univ : Set ℝ))
    (hfinite : ∀ᶠ N : ℕ in atTop,
      (environmentLaw (latticeTheta N)).map (unnormalizedRobinWallTailSum N (-b) t x) =
        ((exceptionalRowLaw (-b) N).prod (environmentLaw (latticeTheta N))).map
          (unnormalizedExceptionalWallRectangle N t x)) :
    IntegratedRobinWallLaw ht R F x := by
  obtain ⟨R',mR',_, hR⟩ := R.exists_jointlyMeasurable
  obtain ⟨F',mF',_, hF⟩ := F.exists_jointlyMeasurable
  have h := integratedRobinWallLaw_of_finite_law_of_measurable ht hx R' mR' F' mF' hfinite
  unfold IntegratedRobinWallLaw at h ⊢
  have hleft : robinWallTail ht R x =ᵐ[whiteNoiseLaw] robinWallTail ht R' x := by
    filter_upwards [hR] with ω hω
    unfold robinWallTail stationaryRobinSHEKernel
    simp_rw [hω]
  have hright : (fun z ↦ 2 * fullHalfBrownianMass ht F b (-x) z) =ᵐ[brownianNoiseLaw]
      fun z ↦ 2 * fullHalfBrownianMass ht F' b (-x) z := by
    have hF' : ∀ᵐ z ∂brownianNoiseLaw, ∀ e, F.kernel e z.2 = F'.kernel e z.2 :=
      Measure.quasiMeasurePreserving_snd.ae hF
    filter_upwards [hF'] with z hz
    unfold fullHalfBrownianMass fullSHEInitialMass
    simp_rw [hz]
  rw [Measure.map_congr hright]
  exact h.congr hleft

end HalfSpaceKPZ.Polymer
