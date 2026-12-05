module

public import HalfSpaceKPZ.Polymer.ExceptionalRowBulkParity
public import HalfSpaceKPZ.Polymer.ExceptionalRowBrownian
public import HalfSpaceKPZ.Polymer.IndependentSpatialWindow
public import HalfSpaceKPZ.Probability.BrownianSuperposition
public import HalfSpaceKPZ.Probability.SHEContinuousVersions
import HalfSpaceKPZ.Polymer.PolymerOrder
import Mathlib.MeasureTheory.Function.Floor

/-! # Compact propagation from an independent exceptional row -/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The departure column in the cell whose prefix has `floor(x√N)` sites.
The first nonzero cell begins at `1/√N` and uses departure column zero. -/
@[expose] noncomputable def exceptionalDepartureSite (N : ℕ) (x : ℝ≥0) : Site :=
  (↑(⌊(x : ℝ) * sqrt (N : ℝ)⌋₊ - 1), 1)

private theorem eventually_exceptionalDepartureIndex_pos {x : ℝ≥0} (hx : 0 < x) :
    ∀ᶠ N : ℕ in atTop, 0 < ⌊(x : ℝ) * sqrt (N : ℝ)⌋₊ := by
  have hx₀ : 0 < (x : ℝ) := by exact_mod_cast hx
  have hs : Tendsto (fun N : ℕ ↦ sqrt (N : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_ge_atTop (1 / (x : ℝ))] with N hN
  have h := (div_le_iff₀ hx₀).mp hN
  rw [mul_comm] at h
  exact Nat.floor_pos.mpr h

theorem tendsto_scaled_exceptionalDepartureSite {x : ℝ≥0} (hx : 0 < x) :
    Tendsto (fun N ↦ scaledWalkSite N (exceptionalDepartureSite N x)) atTop (𝓝 ((x : ℝ),0)) := by
  let s (N : ℕ) := sqrt (N : ℝ)
  let m (N : ℕ) := ⌊(x : ℝ) * s N⌋₊
  have hs : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun N ↦ (m N : ℝ) / s N) atTop (𝓝 (x : ℝ)) :=
    (tendsto_nat_floor_mul_div_atTop x.property).comp hs
  have herr := hs.const_div_atTop (2 : ℝ)
  have hspace : Tendsto (fun N ↦ (position (exceptionalDepartureSite N x) : ℝ) / s N)
      atTop (𝓝 (x : ℝ)) := by
    refine (by simpa only [sub_zero] using hm.sub herr :
      Tendsto (fun N ↦ (m N : ℝ) / s N - 2 / s N) atTop (𝓝 (x : ℝ))).congr' ?_
    filter_upwards [eventually_exceptionalDepartureIndex_pos hx] with N hN
    change 0 < m N at hN
    have hpred : (↑(m N - 1) : ℝ) = (m N : ℝ) - 1 :=
      by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m N))
    unfold exceptionalDepartureSite position
    change _ = ((↑(m N - 1) : ℤ) - 1 : ℤ) / (s N)
    push_cast
    rw [hpred, ← sub_div]
    ring
  have htime : Tendsto (fun N ↦ (time (exceptionalDepartureSite N x) : ℝ) / N)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun N ↦ (m N : ℝ) / s N * (1 / s N)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hm.mul (hs.const_div_atTop (1 : ℝ))
    refine h0.congr' ?_
    filter_upwards [eventually_exceptionalDepartureIndex_pos hx] with N hN
    change 0 < m N at hN
    have hpred : (↑(m N - 1) : ℝ) = (m N : ℝ) - 1 :=
      by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m N))
    change (m N : ℝ) / s N * (1 / s N) =
      ((↑(m N - 1) : ℤ) + 1 : ℤ) / (N : ℝ)
    push_cast
    rw [hpred, sub_add_cancel, div_mul_div_comm, mul_one, ← pow_two,
      sq_sqrt (Nat.cast_nonneg N)]
  exact hspace.prodMk_nhds htime

/-- The ordinary bulk partition after leaving the horizontal exceptional row
at its first north step, using one cell per departure column. -/
@[expose] noncomputable def exceptionalDepartureBulk (N : ℕ) (q : Site)
    (x : ℝ≥0) (ω : Environment) : ℝ :=
  if ⌊(x : ℝ) * sqrt (N : ℝ)⌋₊ = 0 then 0 else
    scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) (exceptionalDepartureSite N x) q

theorem measurable_exceptionalDepartureBulk (N : ℕ) (q : Site) :
    Measurable (Function.uncurry (exceptionalDepartureBulk N q)) := by
  let S (z : ℕ × Environment) :=
    if z.1 = 0 then 0 else
      scaledSitePartition (sqrt (N : ℝ)) (bulkWeight z.2) (↑(z.1 - 1),1) q
  have hS : Measurable S := measurable_from_prod_countable_right fun m ↦ by
    change Measurable (fun ω ↦ if m = 0 then (0 : ℝ) else
      scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) (↑(m - 1),1) q)
    split_ifs
    · exact measurable_const
    · exact measurable_scaledSitePartition_full N _ q
  have hm : Measurable (fun x : ℝ≥0 ↦ ⌊(x : ℝ) * sqrt (N : ℝ)⌋₊) :=
    Nat.measurable_floor.comp (measurable_subtypeVal.mul_const _)
  exact hS.comp ((hm.comp measurable_fst).prodMk measurable_snd)

/-- Mixed departure parities give the full-space SHE kernel from `(x,0)`. -/
theorem tendstoInDistribution_exceptionalDepartureBulk {J : Type*} [Fintype J]
    (x : J → ℝ≥0) (hx : ∀ j, 0 < x j) (q : J → ℕ → EvenSite) (y t : J → ℝ)
    (ht : ∀ j, 0 < t j) (hq : ∀ j,
      Tendsto (fun N ↦ scaledWalkSite N (q j N)) atTop (𝓝 (y j,t j))) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ WithLp.toLp 2 (fun j ↦
        exceptionalDepartureBulk N (q j N) (x j) ω)) atTop
      (fun ω ↦ WithLp.toLp 2 (fun j ↦ fullSHEKernel 0 (x j) (t j) (y j) (ht j) ω))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  refine tendstoInDistribution_of_eventuallyEq
    (tendstoInDistribution_scaledSitePartition_full
      (fun j N ↦ exceptionalDepartureSite N (x j)) q
      (fun j ↦ ((x j : ℝ),0)) (fun j ↦ (y j,t j)) ht
      (fun j ↦ tendsto_scaled_exceptionalDepartureSite (hx j)) hq) ?_ ?_
  · intro N
    apply ((MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp <| Measurable.of_eval fun j ↦ ?_).aemeasurable
    exact (measurable_exceptionalDepartureBulk N (q j N)).comp measurable_prodMk_left
  · filter_upwards [eventually_all.mpr (fun j ↦ eventually_exceptionalDepartureIndex_pos (hx j))]
      with N hN
    funext ω
    apply congrArg (WithLp.toLp 2)
    funext j
    rw [exceptionalDepartureBulk, ite_eq_right (hN j).ne']


/-- During any bounded departure window, the first-exit bulk kernels have
uniform second moments. -/
theorem eventually_exceptionalDepartureBulk_sq_le {t y : ℝ} (ht : 0 < t)
    (q : ℕ → EvenSite) (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 (y,t)))
    (L : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N : ℕ in atTop, ∀ x : ℝ≥0, (x : ℝ) ≤ L →
      let μ := environmentLaw (latticeTheta N)
      Integrable (fun ω ↦ exceptionalDepartureBulk N (q N) x ω ^ 2) μ ∧
        (∫ ω, exceptionalDepartureBulk N (q N) x ω ^ 2 ∂μ) ≤ A := by
  obtain ⟨A, hA, hK⟩ := eventually_scaledSitePartition_full_sq_le (half_pos ht)
    (show 0 < t + 1 by linarith)
  refine ⟨A, hA, ?_⟩
  have hqtime := ((continuous_snd.tendsto (y,t)).comp hq : Tendsto
    (fun N ↦ (time (q N) : ℝ) / (N : ℝ)) atTop (𝓝 t))
  have hs : Tendsto (fun N : ℕ ↦ sqrt (N : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hqt₁ := hqtime.eventually_const_le (show 3 * t / 4 < t by linarith)
  have hqt₂ := hqtime.eventually_le_const (show t < t + 1 by linarith)
  filter_upwards [hK, hqt₁, hqt₂, hs.eventually_ge_atTop (max 1 (4 * (L + 1) / t)),
    eventually_gt_atTop (0 : ℕ)] with N hK hqt₁ hqt₂ hsN hN
  intro x hx μ
  by_cases hm : ⌊(x : ℝ) * sqrt (N : ℝ)⌋₊ = 0
  · simp only [exceptionalDepartureBulk, hm, ite_true, zero_pow (by decide : (2 : ℕ) ≠ 0),
      integral_zero]
    exact ⟨integrable_zero _ _ _, hA⟩
  · simp only [exceptionalDepartureBulk, ite_eq_right hm]
    have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
    let s := sqrt (N : ℝ)
    have hs₁ : 1 ≤ s := (le_max_left _ _).trans hsN
    have hL : 0 ≤ L := x.property.trans hx
    have hp : (time (exceptionalDepartureSite N x) : ℝ) ≤ L * s + 1 := by
      have hm := Nat.floor_le (show 0 ≤ (x : ℝ) * s by positivity)
      have hpred : ((⌊(x : ℝ) * s⌋₊ - 1 : ℕ) : ℝ) ≤ (⌊(x : ℝ) * s⌋₊ : ℝ) := by
        exact_mod_cast (Nat.sub_le _ _)
      unfold exceptionalDepartureSite time
      push_cast
      linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ s from sqrt_nonneg _)]
    have hp₀ : 0 ≤ (time (exceptionalDepartureSite N x) : ℝ) := by
      unfold exceptionalDepartureSite time
      push_cast
      positivity
    have hsmall : L * s + 1 ≤ t / 4 * N := by
      have hh := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hsN)
      change 4 * (L + 1) ≤ s * t at hh
      have hh' : (L + 1) * s ≤ (t / 4 * s) * s :=
        mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hs₁)
      rw [mul_assoc, ← pow_two, sq_sqrt (Nat.cast_nonneg N)] at hh'
      linarith
    have hqlo := (le_div_iff₀ hN₀).mp hqt₁
    have hqhi := (div_le_iff₀ hN₀).mp hqt₂
    have htimeR : (time (exceptionalDepartureSite N x) : ℝ) ≤ (time (q N) : ℝ) := by
      nlinarith [hp.trans hsmall, mul_nonneg ht.le hN₀.le]
    have htime : time (exceptionalDepartureSite N x) ≤ time (q N) := by exact_mod_cast htimeR
    have hd : (stepCount (exceptionalDepartureSite N x) (q N) : ℝ) =
        (time (q N) : ℝ) - (time (exceptionalDepartureSite N x) : ℝ) := by
      have h := time_add_stepCount htime
      exact (eq_sub_iff_add_eq).mpr (by exact_mod_cast (add_comm _ _).trans h)
    exact hK _ _ htime (by rw [hd]; linarith [hp.trans hsmall]) (by rw [hd]; linarith)

/-- The independent exceptional prefix and its first-exit bulk kernel converge
after compact-window spatial integration. A finite-dimensional limit with the
uniform second moments suffices for this integrated statement. -/
theorem tendstoInDistribution_exceptionalRow_spatial_window {X : Type u}
    [MeasurableSpace X] [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [Nonempty X]
    (ρ : Measure X) [IsFiniteMeasure ρ] (α : ℝ) {t y : ℝ} (ht : 0 < t)
    (q : ℕ → EvenSite) (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 (y,t)))
    (R : ContinuousSHEVersion fullSHEKernelBound (univ : Set ℝ))
    (mR : Measurable (Function.uncurry R.kernel))
    (cR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ R.kernel e ω))
    (x : X → ℝ≥0) (cx : Continuous x) (hx : ∀ z, 0 < x z) {L : ℝ} (hL : ∀ z, (x z : ℝ) ≤ L) :
    TendstoInDistribution
      (fun (N : ℕ) z ↦ ∫ u, exceptionalRowPrefixWeight N (x u) z.1 •
        exceptionalDepartureBulk N (q N) (x u) z.2 ∂ρ) atTop
      (fun z ↦ ∫ u, brownianInitialWeight α (x u) z.1 •
        R.kernel ⟨(((x u : ℝ),0),(y,t)), trivial, trivial, ht⟩ z.2 ∂ρ)
      (fun N ↦ (exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N)))
      (brownianPathLaw.prod whiteNoiseLaw) := by
  let K (N : ℕ) (u : X) := exceptionalDepartureBulk N (q N) (x u)
  let e (u : X) : SHEEndpointDomain (univ : Set ℝ) :=
    ⟨(((x u : ℝ),0),(y,t)), trivial, trivial, ht⟩
  let H (u : X) := R.kernel (e u)
  have ce : Continuous e :=
    ((((continuous_subtypeVal.comp cx).prodMk continuous_const).prodMk continuous_const).subtype_mk _)
  have hK (N : ℕ) : Measurable (Function.uncurry (K N)) :=
    (measurable_exceptionalDepartureBulk N (q N)).comp
      ((cx.measurable.comp measurable_fst).prodMk measurable_snd)
  have hH : Measurable (Function.uncurry H) :=
    mR.comp ((ce.measurable.comp measurable_fst).prodMk measurable_snd)
  have cH : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun u ↦ H u ω) :=
    cR.mono fun _ h ↦ h.comp ce
  have hfd (I : Type u) [Fintype I] (z : I → X) :
      TendstoInDistribution (fun N ω ↦ WithLp.toLp 2 (fun i ↦ K N (z i) ω)) atTop
        (fun ω ↦ WithLp.toLp 2 (fun i ↦ H (z i) ω))
        (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
    refine (tendstoInDistribution_exceptionalDepartureBulk (x ∘ z) (fun i ↦ hx (z i))
      (fun _ ↦ q) (fun _ ↦ y) (fun _ ↦ t) (fun _ ↦ ht) (fun _ ↦ hq)).congr
      (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_all.mpr (fun i : I ↦ R.ae_eq (e (z i)))] with ω hω
    exact congrArg (WithLp.toLp 2) (funext hω)
  obtain ⟨A,hA,hArow⟩ := eventually_exceptionalDepartureBulk_sq_le ht q hq L
  obtain ⟨C₀,hC₀,hCrow⟩ := eventually_exceptionalRowPrefixWeight_sq_le α
  let B := sheKernelEnvelope (fullSHEKernelBound t).constant t * heatKernel t.toNNReal 0
  let C := exp (max C₀ (2 * (1 + |α|)) * L)
  let D := max A (B^2)
  have hL₀ : 0 ≤ L := (x (Classical.choice inferInstance)).property.trans (hL _)
  have hEnv := sheKernelEnvelope_nonneg (fullSHEKernelBound t).constant_nonneg t
  have hsH (u : X) :
      Integrable (fun ω ↦ H u ω ^ 2) whiteNoiseLaw ∧
      (∫ ω, H u ω ^ 2 ∂whiteNoiseLaw) ≤ B^2 := by
    let Q := fullSHEKernel 0 (x u) t y ht
    have hQ : ‖Q‖ ≤ B := by
      have h := norm_sheChaosKernel_le (a := ((x u : ℝ),0)) (b := (y,t))
        (fullSHEKernelBound (t-0)) ht
      change ‖Q‖ ≤ sheKernelEnvelope (fullSHEKernelBound (t-0)).constant (t-0) *
        heatKernel (t-0).toNNReal (y-(x u : ℝ)) at h
      rw [sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero _ _) hEnv)
    have he : (fun ω ↦ (Q ω)^2) =ᵐ[whiteNoiseLaw] fun ω ↦ H u ω ^ 2 :=
      (R.ae_eq (e u)).mono fun _ h ↦ congrArg (· ^ 2) h
    refine ⟨(Lp.memLp Q).integrable_sq.congr he,?_⟩
    rw [← integral_congr_ae he, ← norm_sq_L2_eq_integral_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hQ 2
  refine tendstoInDistribution_independent_spatial_integral ρ
    (A := fun N u ↦ exceptionalRowPrefixWeight N (x u))
    (A' := fun u ↦ brownianInitialWeight α (x u)) (B := K) (B' := H) ?_ ?_ hK hH ?_ cH
    (fun _ _ z ↦ tendstoInDistribution_exceptionalRowPrefixWeight α (x ∘ z)) hfd
    (show 0 ≤ C by positivity) (show 0 ≤ D by positivity) ?_ ?_ ?_ ?_
  · exact fun N ↦ (measurable_exceptionalRowPrefixWeight N).comp
      ((cx.measurable.comp measurable_fst).prodMk measurable_snd)
  · exact (measurable_brownianInitialWeight α).comp
      ((cx.measurable.comp measurable_fst).prodMk measurable_snd)
  · exact Eventually.of_forall fun p ↦ continuous_exp.comp
      (((ContinuousMap.continuous p).comp cx).sub ((continuous_subtypeVal.comp cx).const_mul _))
  · filter_upwards [hCrow] with N hN
    intro u
    simpa only [Real.norm_eq_abs,sq_abs] using (hN (x u)).imp_right (fun h ↦
      h.trans (exp_le_exp.mpr (mul_le_mul (le_max_left _ _) (hL u) (x u).property
        (hC₀.trans (le_max_left _ _)))))
  · intro u
    have hc := (coeFn_brownianInitialL2 α (x u)).mono fun _ h ↦ congrArg (· ^ 2) h
    simp only [Real.norm_eq_abs,sq_abs]
    refine ⟨(memLp_brownianInitialWeight α (x u)).integrable_sq,?_⟩
    rw [← integral_congr_ae hc,← norm_sq_L2_eq_integral_sq, norm_brownianInitialL2,
      pow_two,← exp_add]
    apply exp_le_exp.mpr
    rw [← add_mul]
    exact mul_le_mul ((show (1 - α) + (1 - α) ≤ 2 * (1 + |α|) by linarith [neg_abs_le α]).trans
      (le_max_right _ _)) (hL u) (x u).property (hC₀.trans (le_max_left _ _))
  · filter_upwards [hArow] with N hN
    intro u
    simpa only [Real.norm_eq_abs,sq_abs] using
      (hN (x u) (hL u)).imp_right (fun h ↦ h.trans (le_max_left _ _))
  · intro u
    simpa only [Real.norm_eq_abs,sq_abs] using
      (hsH u).imp_right (fun h ↦ h.trans (le_max_right _ _))

end HalfSpaceKPZ.Polymer
