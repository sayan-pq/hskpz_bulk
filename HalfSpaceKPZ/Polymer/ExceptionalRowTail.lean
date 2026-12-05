module

public import HalfSpaceKPZ.Polymer.ExceptionalRowMesh
public import HalfSpaceKPZ.Polymer.SpatialGaussianTail
import HalfSpaceKPZ.Polymer.WalkTerminal
import HalfSpaceKPZ.Polymer.WalkKernelBounds

/-! # Uniform spatial tails after first departure from the exceptional row -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem integral_full_prefix {N : ℕ} (hN : 1 ≤ sqrt (N : ℝ)) (p q : Site) :
    (∫ ω, walkPrefixExpectation .full (fun v ↦ bulkLogGammaWalkWeight N v ω) p q
      ∂environmentLaw (latticeTheta N)) =
      walkPrefixExpectation .full (fun _ ↦ 1) p q := by
  classical
  let μ := environmentLaw (latticeTheta N)
  let X := bulkLogGammaWalkWeight N
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hX : iIndepFun X μ := iIndepFun_bulkLogGammaWalkWeight hθ
  have hm := measurable_bulkLogGammaWalkWeight N
  have hdata v := bulkLogGammaWalkWeight_moments hN v
  change (∫ ω, walkPrefixExpectation .full (fun v ↦ X v ω) p q ∂μ) = _
  unfold walkPrefixExpectation
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro word _
    split_ifs
    · simp only [prefixWeight_eq_prod_departures, integral_const_mul, Finset.prod_const_one]
      congr 1
      let S := (vertices p (List.ofFn word)).dropLast.toFinset
      have hind := hX.precomp (Subtype.val_injective : Function.Injective (Subtype.val : S → Site))
      have hh := hind.integral_fun_prod_eq_prod_integral (fun v ↦ (hm v.val).aestronglyMeasurable)
      change (∫ ω, ∏ v : S, X v.val ω ∂μ) = ∏ v : S, ∫ ω, X v.val ω ∂μ at hh
      simp only [show ∀ v : S, (∫ ω, X v.val ω ∂μ) = 1 from fun v ↦ (hdata v.val).2.2.1,
        Finset.prod_const_one] at hh
      exact (show (∫ ω, ∏ v ∈ S, X v ω ∂μ) = 1 by
        rw [← integral_congr_ae (Eventually.of_forall fun ω ↦
          Finset.prod_coe_sort S (fun v ↦ X v ω))]
        exact hh)
    · exact integral_zero _ _
  · intro word _
    split_ifs
    · simp only [prefixWeight_eq_prod_departures]
      let S := (vertices p (List.ofFn word)).dropLast.toFinset
      have hi := integrable_independent_product_pair X hX hm
        (fun v ↦ (hdata v).1) (fun v ↦ (hdata v).2.1) S S
      have hmeas : Measurable (fun ω ↦ ∏ v ∈ S, X v ω) := Finset.measurable_fun_prod _ fun v _ ↦ hm v
      exact (((memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
        (by simpa only [pow_two] using hi)).integrable (by norm_num)).const_mul _
    · exact integrable_zero _ _ _

/-- The annealed full-space kernel formula holds at mixed parities as well. -/
theorem integral_scaledSitePartition_full {N : ℕ} (hN : 1 ≤ sqrt (N : ℝ)) (p q : Site)
    (hpq : time p ≤ time q) :
    (∫ ω, scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) p q
      ∂environmentLaw (latticeTheta N)) =
      sqrt (N : ℝ) / 2 * simpleWalkMass (stepCount p q) (position q - position p) := by
  let μ := environmentLaw (latticeTheta N)
  let X := bulkLogGammaWalkWeight N
  let H (ω : Environment) := walkPrefixExpectation .full (fun v ↦ X v ω) p q
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hXi : iIndepFun X μ := iIndepFun_bulkLogGammaWalkWeight hθ
  have hm := measurable_bulkLogGammaWalkWeight N
  have hInd : H ⟂ᵢ[μ] X q := (indepFun_terminal_walkPrefix X hXi hm .full p q).symm
  simp_rw [scaledSitePartition_sqrt_eq_bulkPrefix N hpq, bulkLogGammaPrefix, mul_assoc]
  change (∫ ω, sqrt (N : ℝ) / 2 * (H ω * X q ω) ∂μ) = _
  rw [integral_const_mul, hInd.integral_fun_mul_eq_mul_integral
    (measurable_walkPrefix _ hm .full p q).aestronglyMeasurable (hm q).aestronglyMeasurable,
    (bulkLogGammaWalkWeight_moments hN q).2.2.1, mul_one]
  unfold H X μ
  rw [integral_full_prefix hN]
  congr 1
  rw [← walkTransitionMass_full]
  simp [walkPrefixExpectation, walkTransitionMass, walkEnd_eq_position_endpoint, prefixWeight_const]

private theorem scaledSitePartition_nonneg {a : ℝ} (ha : 0 ≤ a)
    {w : Site → ℝ} (hw : ∀ p, 0 ≤ w p) (p q : Site) :
    0 ≤ scaledSitePartition a w p q := by
  unfold scaledSitePartition partition
  apply mul_nonneg (pow_nonneg ha _)
  apply Finset.sum_nonneg
  intro word _
  split_ifs
  · exact List.prod_nonneg fun u hu ↦ by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
      exact hw v
  · exact le_rfl

/-- Compact positive duration windows retain the Gaussian annealed bound
for the full-space kernels at all departure parities. -/
theorem eventually_scaledSitePartition_full_norm_le_gaussian {τ T : ℝ}
    (hτ : 0 < τ) (_hT : 0 < T) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ p q : Site,
      time p ≤ time q → τ * N ≤ (stepCount p q : ℝ) → (stepCount p q : ℝ) ≤ T * N →
      (∫ ω, ‖scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) p q‖
        ∂environmentLaw (latticeTheta N)) ≤
        D * exp (-((position q - position p : ℤ) : ℝ)^2 / (4 * T * N)) := by
  obtain ⟨G,hG,hfull⟩ := simpleWalkMass_le_gaussian
  refine ⟨G / (2 * sqrt τ), by positivity, ?_⟩
  have hs : Tendsto (fun N : ℕ ↦ sqrt (N : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hs.eventually_ge_atTop 1] with N hN hN₁
  intro p q hpq hlow hhigh
  let n := stepCount p q
  let k : ℝ := ((position q - position p : ℤ) : ℝ)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hn : 0 < n := by exact_mod_cast (mul_pos hτ hNr).trans_le hlow
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hnorm : (fun ω ↦ ‖scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) p q‖) =ᵐ[
      environmentLaw (latticeTheta N)] fun ω ↦
      scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) p q := by
    filter_upwards [ae_bulkWeight_pos hθ] with ω hω
    exact Real.norm_of_nonneg (scaledSitePartition_nonneg (sqrt_nonneg _) (fun v ↦ (hω v).le) p q)
  have hratio : sqrt (N : ℝ) / sqrt (n : ℝ) ≤ 1 / sqrt τ := by
    apply (div_le_div_iff₀ (sqrt_pos.2 hnr) (sqrt_pos.2 hτ)).2
    rw [one_mul, ← sqrt_mul hNr.le, mul_comm (N : ℝ)]
    exact sqrt_le_sqrt hlow
  have hexp : exp (-k^2 / (4 * n)) ≤ exp (-k^2 / (4 * T * N)) := by
    apply exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  rw [integral_congr_ae hnorm, integral_scaledSitePartition_full hN₁ p q hpq]
  calc
    _ ≤ (sqrt (N : ℝ) / 2) * (G / sqrt n * exp (-k^2 / (4*n))) :=
      mul_le_mul_of_nonneg_left (hfull n hn _) (by positivity)
    _ = G / 2 * (sqrt (N : ℝ) / sqrt n) * exp (-k^2 / (4*n)) := by ring
    _ ≤ G / 2 * (1 / sqrt τ) * exp (-k^2 / (4*T*N)) := by gcongr
    _ = _ := by ring


private theorem tendsto_scaled_stored_row {t y : ℝ}
    (q : ℕ → EvenSite) (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 (y,t))) :
    Tendsto (fun N ↦ (((q N : Site).2 : ℝ) - 1) / (N : ℝ)) atTop (𝓝 (t/2)) := by
  have hqtime := ((continuous_snd.tendsto (y,t)).comp hq : Tendsto
    (fun N ↦ (time (q N) : ℝ) / (N : ℝ)) atTop (𝓝 t))
  have hqpos := ((continuous_fst.tendsto (y,t)).comp hq : Tendsto
    (fun N ↦ (position (q N) : ℝ) / sqrt (N : ℝ)) atTop (𝓝 y))
  have hs : Tendsto (fun N : ℕ ↦ sqrt (N : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hscaledPos : Tendsto (fun N ↦ (position (q N) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have h := hqpos.mul (hs.const_div_atTop (1 : ℝ))
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun N ↦ ?_)
    change (position (q N) : ℝ) / sqrt (N : ℝ) * (1 / sqrt (N : ℝ)) = _
    rw [div_mul_div_comm, mul_one, ← pow_two, sq_sqrt (Nat.cast_nonneg N)]
  have hinv : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 1
  have h := ((hqtime.sub hscaledPos).div_const (2 : ℝ)).sub hinv
  rw [sub_zero, sub_zero] at h
  refine h.congr' (Eventually.of_forall fun N ↦ ?_)
  change (((time (q N) : ℝ) / (N : ℝ) - (position (q N) : ℝ) / (N : ℝ)) / 2) -
      1 / (N : ℝ) = _
  unfold time position
  push_cast
  ring

/-- The Gaussian envelope in the departure variable holds globally. A path
using a distant exit must still take all the remaining vertical steps. -/
theorem eventually_exceptionalDepartureBulk_norm_le_gaussian {t y : ℝ} (ht : 0 < t)
    (q : ℕ → EvenSite) (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 (y,t))) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ x : ℝ≥0,
      let μ := environmentLaw (latticeTheta N)
      Integrable (exceptionalDepartureBulk N (q N) x) μ ∧
      (∫ ω, ‖exceptionalDepartureBulk N (q N) x ω‖ ∂μ) ≤ D * exp (-c * ((x : ℝ)-y)^2) := by
  let T := t + 1
  let τ := t / 4
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨D,hD,hG⟩ := eventually_scaledSitePartition_full_norm_le_gaussian hτ hT
  obtain ⟨_,_,hM⟩ := eventually_scaledSitePartition_full_sq_le hτ hT
  refine ⟨D * exp (4 / T), 1 / (8*T), by positivity, by positivity, ?_⟩
  have hqtime := ((continuous_snd.tendsto (y,t)).comp hq : Tendsto
    (fun N ↦ (time (q N) : ℝ) / (N : ℝ)) atTop (𝓝 t))
  have hqpos := ((continuous_fst.tendsto (y,t)).comp hq : Tendsto
    (fun N ↦ (position (q N) : ℝ) / sqrt (N : ℝ)) atTop (𝓝 y))
  have hq₂ := (tendsto_scaled_stored_row q hq).eventually_const_le (show τ < t/2 by dsimp [τ]; linarith)
  have hqnorm := (Metric.tendsto_nhds.mp hqpos) 1 zero_lt_one
  have hs : Tendsto (fun N : ℕ ↦ sqrt (N : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hG,hM,hqtime.eventually_le_const (show t < T by dsimp [T]; linarith),
    hq₂,hqnorm,hs.eventually_ge_atTop 1,eventually_gt_atTop (0 : ℕ)]
    with N hG hM htime hq₂ hqnorm hs₁ hN
  intro x μ
  let m := ⌊(x : ℝ) * sqrt (N : ℝ)⌋₊
  let s := sqrt (N : ℝ)
  let p := exceptionalDepartureSite N x
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  change (time (q N) : ℝ) / (N : ℝ) ≤ T at htime
  have hqt := (div_le_iff₀ hNr).mp htime
  have hqv := (le_div_iff₀ hNr).mp hq₂
  have hq₂₁ : (1 : ℤ) ≤ (q N : Site).2 := by
    exact_mod_cast (show (1 : ℝ) ≤ ((q N : Site).2 : ℝ) by linarith [mul_pos hτ hNr])
  by_cases h : m = 0 ∨ ¬ p.1 ≤ (q N : Site).1
  · have hz : exceptionalDepartureBulk N (q N) x = 0 := by
      funext ω
      rcases h with h | h
      · exact ite_eq_left h
      · by_cases hm : m = 0
        · exact ite_eq_left hm
        · have hz := partition_eq_zero_of_not_le (bulkWeight ω)
            (show ¬ (p.1 ≤ (q N : Site).1 ∧ p.2 ≤ (q N : Site).2) from fun hp ↦ h hp.1)
          unfold exceptionalDepartureBulk
          rw [ite_eq_right hm, scaledSitePartition, hz, mul_zero]
          rfl
    rw [hz]
    simp only [Pi.zero_apply, norm_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  · have hm : m ≠ 0 := fun hm ↦ h (Or.inl hm)
    have hpq₁ : p.1 ≤ (q N : Site).1 := by by_contra! hn; exact h (Or.inr (not_le.mpr hn))
    have htime' : time p ≤ time (q N) := by
      have hp₂ : p.2 = 1 := rfl
      unfold time
      rw [hp₂]
      omega
    have hlength : (stepCount p (q N) : ℝ) = (time (q N) : ℝ) - (time p : ℝ) :=
      (eq_sub_iff_add_eq).mpr (by exact_mod_cast (add_comm _ _).trans (time_add_stepCount htime'))
    have hlow : τ * N ≤ (stepCount p (q N) : ℝ) := by
      have hp₁R : (p.1 : ℝ) ≤ ((q N : Site).1 : ℝ) := by exact_mod_cast hpq₁
      rw [hlength]
      simp only [time, Int.cast_add]
      have hp₂ : (p.2 : ℝ) = 1 := by exact_mod_cast (show p.2 = 1 from rfl)
      rw [hp₂]
      linarith
    have hhigh : (stepCount p (q N) : ℝ) ≤ T * N := by
      have hp₀ : 0 ≤ (time p : ℝ) := by
        unfold p time exceptionalDepartureSite
        push_cast
        positivity
      rw [hlength]
      linarith
    have heq : exceptionalDepartureBulk N (q N) x = fun ω ↦
        scaledSitePartition s (bulkWeight ω) p (q N) :=
      funext fun ω ↦ ite_eq_right hm
    rw [heq]
    obtain ⟨hi,_⟩ := hM p (q N) htime' hlow hhigh
    have hLp : MemLp (fun ω ↦ scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) p (q N))
        2 μ := (memLp_two_iff_integrable_sq
          (measurable_scaledSitePartition_full N p _).aestronglyMeasurable).mpr hi
    refine ⟨hLp.integrable (by norm_num), (hG p (q N) htime' hlow hhigh).trans ?_⟩
    let z := (position (q N) : ℝ) / s - (position p : ℝ) / s
    have hpErr : (x : ℝ) - 3 ≤ (position p : ℝ) / s ∧ (position p : ℝ) / s ≤ (x : ℝ) := by
      have hpcast : (position p : ℝ) = (m : ℝ) - 2 := by
        unfold p position exceptionalDepartureSite
        change ((↑(m - 1) : ℤ) - 1 : ℤ) = (m : ℝ) - 2
        push_cast
        rw [Nat.cast_sub (show 1 ≤ m by omega)]
        norm_num
        ring
      have hmLE : (m : ℝ) ≤ (x : ℝ) * s := Nat.floor_le (by positivity)
      have hmLT : (x : ℝ)*s < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      constructor
      · apply (le_div_iff₀ hs₀).mpr
        rw [hpcast, sub_mul]
        linarith
      · apply (div_le_iff₀ hs₀).mpr
        rw [hpcast]
        linarith
    change dist ((position (q N) : ℝ) / s) y < 1 at hqnorm
    rw [Real.dist_eq, abs_lt] at hqnorm
    have hd : |z - (y - (x : ℝ))| ≤ 4 := by
      rw [abs_le]
      dsimp only [z]
      constructor <;> linarith [hpErr.1, hpErr.2, hqnorm.1, hqnorm.2]
    have hsq : (y - (x : ℝ))^2 / 2 - 16 ≤ z^2 := by
      have he := sq_le_sq.mpr (show |z - (y - (x : ℝ))| ≤ |(4 : ℝ)| by simpa using hd)
      nlinarith [sq_nonneg (2*z - (y - (x : ℝ)))]
    have hExp : -((position (q N) - position p : ℤ) : ℝ)^2 / (4*T*N) =
        -z^2/(4*T) := by
      push_cast
      dsimp only [z]
      rw [← sub_div, div_pow, sq_sqrt (Nat.cast_nonneg N)]
      field_simp [hT.ne', hNr.ne']
    rw [hExp, mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hD.le
    rw [show 4 / T + -(1 / (8*T)) * ((x : ℝ)-y)^2 =
        (16 - (y-(x : ℝ))^2 / 2) / (4*T) by field_simp [hT.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)


/-- The row weight and bulk kernel together have an integrable
exponential-times-Gaussian bound on the full half-line. -/
theorem eventually_exceptionalRowIntegrand_norm_le_gaussian (α : ℝ) {t y : ℝ} (ht : 0 < t)
    (q : ℕ → EvenSite) (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 (y,t))) :
    ∃ D c d : ℝ, 0 < D ∧ 0 < c ∧ 0 ≤ d ∧ ∀ᶠ N : ℕ in atTop, ∀ x : ℝ≥0,
      let μ := (exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))
      let F (z : (ℕ → ℝ) × Environment) :=
        exceptionalRowPrefixWeight N x z.1 * exceptionalDepartureBulk N (q N) x z.2
      Integrable F μ ∧ (∫ z, ‖F z‖ ∂μ) ≤ D * exp (d * (x : ℝ) - c * ((x : ℝ)-y)^2) := by
  obtain ⟨D,c,hD,hc,hG⟩ := eventually_exceptionalDepartureBulk_norm_le_gaussian ht q hq
  obtain ⟨C,hC,hA⟩ := eventually_exceptionalRowPrefixWeight_sq_le α
  refine ⟨D,c,C/2,hD,hc,by positivity,?_⟩
  filter_upwards [hG,hA] with N hG hA
  intro x μ F
  let A := exceptionalRowPrefixWeight N x
  let K := exceptionalDepartureBulk N (q N) x
  have hmeasA : Measurable A := (measurable_exceptionalRowPrefixWeight N).comp measurable_prodMk_left
  have hAb := integrable_norm_of_integral_sq_le (ρ := exceptionalRowLaw α N)
    (exp_nonneg (C/2*(x : ℝ))) hmeasA.aestronglyMeasurable (by
      rw [show exp (C/2*(x : ℝ))^2 = exp (C*(x : ℝ)) by rw [pow_two, ← exp_add]; congr 1; ring]
      simpa only [Real.norm_eq_abs, sq_abs] using hA x)
  obtain ⟨hKi,hKb⟩ := hG x
  refine ⟨((integrable_norm_iff hmeasA.aestronglyMeasurable).mp hAb.1).mul_prod hKi,?_⟩
  have he : (fun z : (ℕ → ℝ) × Environment ↦ ‖F z‖) = fun z ↦ ‖A z.1‖ * ‖K z.2‖ :=
    funext fun z ↦ norm_mul _ _
  rw [he, integral_prod_mul (fun w ↦ ‖A w‖) (fun ω ↦ ‖K ω‖)]
  exact (mul_le_mul hAb.2 hKb (integral_nonneg fun _ ↦ norm_nonneg _) (exp_nonneg _)).trans_eq (by
    rw [mul_left_comm, ← exp_add, neg_mul, ← sub_eq_add_neg])

private theorem normMean_le_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Lp ℝ 2 μ) : (∫ z, ‖f z‖ ∂μ) ≤ ‖f‖ :=
  (integrable_norm_of_integral_sq_le (ρ := μ) (norm_nonneg f)
    (Lp.stronglyMeasurable f).aestronglyMeasurable ⟨by
      simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).integrable_sq,
      by rw [norm_sq_L2_eq_integral_sq]; simp only [Real.norm_eq_abs, sq_abs, le_refl]⟩).2

/-- The continuum Brownian-initial-data integrand has the same kind of
spatial domination with an independent full-space SHE noise. -/
theorem exceptionalRowContinuumIntegrand_norm_le_gaussian (α : ℝ) {t y : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion fullSHEKernelBound (univ : Set ℝ)) :
    ∃ D c d : ℝ, 0 ≤ D ∧ 0 < c ∧ 0 ≤ d ∧ ∀ x : ℝ≥0,
      let F (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) :=
        brownianInitialWeight α x z.1 *
          R.kernel ⟨(((x : ℝ),0),(y,t)), trivial, trivial, ht⟩ z.2
      Integrable F (brownianPathLaw.prod whiteNoiseLaw) ∧
      (∫ z, ‖F z‖ ∂brownianPathLaw.prod whiteNoiseLaw) ≤ D * exp (d * (x : ℝ) - c * ((x : ℝ)-y)^2) := by
  let C := sheKernelEnvelope (fullSHEKernelBound t).constant t
  let d := 1 + |α|
  have hC : 0 ≤ C := sheKernelEnvelope_nonneg (fullSHEKernelBound t).constant_nonneg t
  refine ⟨C*(sqrt (2*π*t))⁻¹,1/(2*t),d,by positivity,by positivity,by dsimp [d]; positivity,?_⟩
  intro x F
  let A := brownianInitialWeight α x
  let Z := R.kernel ⟨(((x : ℝ),0),(y,t)), trivial, trivial, ht⟩
  let f := brownianInitialL2 α x
  let g := fullSHEKernel 0 x t y ht
  have hA := coeFn_brownianInitialL2 α x
  have hZ : (fun ω ↦ g ω) =ᵐ[whiteNoiseLaw] Z :=
    R.ae_eq ⟨(((x : ℝ),0),(y,t)), trivial, trivial, ht⟩
  have hiA : Integrable A brownianPathLaw := ((Lp.memLp f).integrable (by norm_num)).congr hA
  have hiZ : Integrable Z whiteNoiseLaw := ((Lp.memLp g).integrable (by norm_num)).congr hZ
  refine ⟨hiA.mul_prod hiZ,?_⟩
  have he : (fun z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ) ↦ ‖F z‖) = fun z ↦ ‖A z.1‖ * ‖Z z.2‖ :=
    funext fun z ↦ norm_mul _ _
  have hA' : (fun a ↦ ‖f a‖) =ᵐ[brownianPathLaw] fun a ↦ ‖A a‖ :=
    hA.mono fun _ h ↦ congrArg norm h
  have hZ' : (fun ω ↦ ‖g ω‖) =ᵐ[whiteNoiseLaw] fun ω ↦ ‖Z ω‖ :=
    hZ.mono fun _ h ↦ congrArg norm h
  rw [he,integral_prod_mul (fun a ↦ ‖A a‖) (fun ω ↦ ‖Z ω‖),
    ← integral_congr_ae hA', ← integral_congr_ae hZ']
  have hh := norm_sheChaosKernel_le (a := ((x : ℝ),0)) (b := (y,t)) (fullSHEKernelBound (t-0)) ht
  change ‖g‖ ≤ sheKernelEnvelope (fullSHEKernelBound (t-0)).constant (t-0) *
    heatKernel (t-0).toNNReal (y-(x : ℝ)) at hh
  rw [sub_zero] at hh
  have hfD : ‖f‖ ≤ exp (d*(x : ℝ)) := by
    rw [norm_brownianInitialL2]
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by dsimp [d]; linarith [neg_abs_le α]) x.property
  have hprod := mul_le_mul ((normMean_le_L2 f).trans hfD) ((normMean_le_L2 g).trans hh)
    (integral_nonneg fun _ ↦ norm_nonneg _) (exp_nonneg _)
  refine hprod.trans_eq ?_
  rw [heatKernel_apply, Real.coe_toNNReal _ ht.le]
  have hExp : -(y-(x : ℝ))^2/(2*t) = -(1/(2*t)*((x : ℝ)-y)^2) := by ring
  rw [hExp, Real.exp_sub, Real.exp_neg]
  simp only [div_eq_mul_inv,C]
  ring


private theorem ae_integral_Ioi_sub_window {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] {F : ℝ → Ω → ℝ}
    (hF : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0:ℝ))).prod μ))
    {L : ℝ} (hL : 0 ≤ L) :
    (fun ω ↦ (∫ x in Ioi (0:ℝ), F x ω) - ∫ x in Ioc (0:ℝ) L, F x ω) =ᵐ[μ]
      fun ω ↦ ∫ x in Ioi L, F x ω := by
  filter_upwards [hF.prod_left_ae] with ω hω
  have hi : IntegrableOn (fun x ↦ F x ω) (Ioi (0:ℝ)) := hω
  rw [← Ioc_union_Ioi_eq_Ioi hL, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hL)), add_sub_cancel_left]

/-- Removal of both spatial cutoffs for the independent exceptional-row
evolution, for every positive limiting time and any convergent even terminal
sequence. -/
theorem tendstoInDistribution_exceptionalRow_spatial_superposition (α : ℝ) {t y : ℝ} (ht : 0 < t)
    (q : ℕ → EvenSite) (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 (y,t)))
    (R : ContinuousSHEVersion fullSHEKernelBound (univ : Set ℝ))
    (mR : Measurable (Function.uncurry R.kernel))
    (cR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ R.kernel e ω)) :
    TendstoInDistribution
      (fun (N : ℕ) z ↦ ∫ x in Ioi (0:ℝ), exceptionalRowPrefixWeight N x.toNNReal z.1 *
        exceptionalDepartureBulk N (q N) x.toNNReal z.2) atTop
      (fun z ↦ ∫ x in Ioi (0:ℝ), brownianInitialWeight α x.toNNReal z.1 *
        R.kernel ⟨(((x.toNNReal : ℝ),0),(y,t)), trivial, trivial, ht⟩ z.2)
      (fun N ↦ (exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N)))
      (brownianPathLaw.prod whiteNoiseLaw) := by
  let μ N := (exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))
  let ν := brownianPathLaw.prod whiteNoiseLaw
  let e (x : ℝ) : SHEEndpointDomain (univ : Set ℝ) :=
    ⟨(((x.toNNReal : ℝ),0),(y,t)),trivial,trivial,ht⟩
  let U (N : ℕ) (x : ℝ) (z : (ℕ → ℝ) × Environment) :=
    exceptionalRowPrefixWeight N x.toNNReal z.1 * exceptionalDepartureBulk N (q N) x.toNNReal z.2
  let V (x : ℝ) (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) :=
    brownianInitialWeight α x.toNNReal z.1 * R.kernel (e x) z.2
  have ce : Continuous e :=
    ((((continuous_subtypeVal.comp continuous_real_toNNReal).prodMk continuous_const).prodMk
      continuous_const).subtype_mk _)
  have mU (N : ℕ) : Measurable (Function.uncurry (U N)) := by
    exact ((measurable_exceptionalRowPrefixWeight N).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd.fst)).mul
      ((measurable_exceptionalDepartureBulk N (q N)).comp
        (measurable_fst.real_toNNReal.prodMk measurable_snd.snd))
  have mV : Measurable (Function.uncurry V) := by
    exact ((measurable_brownianInitialWeight α).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd.fst)).mul
      (mR.comp ((ce.measurable.comp measurable_fst).prodMk measurable_snd.snd))
  obtain ⟨D,c,d,_,hc,_,hdisc⟩ := eventually_exceptionalRowIntegrand_norm_le_gaussian α ht q hq
  obtain ⟨D',c',d',_,hc',_,hcont⟩ := exceptionalRowContinuumIntegrand_norm_le_gaussian α (y := y) ht R
  have hU : ∀ᶠ N : ℕ in atTop, ∀ L ≥ 0,
      Integrable (Function.uncurry (U N)) ((volume.restrict (Ioi L)).prod (μ N)) ∧
      (∫ ω, ‖∫ x in Ioi L, U N x ω‖ ∂μ N) ≤
        ∫ x in Ioi L, D*exp (d*x-c*(x-y)^2) := by
    filter_upwards [hdisc] with N hN
    intro L hL
    let ρ := (volume : Measure ℝ).restrict (Ioi L)
    have hbound : ∀ᵐ x ∂ρ, Integrable (U N x) (μ N) ∧
        (∫ ω, ‖U N x ω‖ ∂μ N) ≤ D * exp (d*x - c*(x-y)^2) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
      simpa only [Real.coe_toNNReal _ (hL.trans (le_of_lt hx))] using hN x.toNNReal
    exact spatial_integral_mean_norm_le ρ (μ N) (mU N) (hbound.mono fun _ h ↦ h.1)
      (((integrable_gaussian_with_drift c y d hc).const_mul D).integrableOn)
      (hbound.mono fun _ h ↦ h.2)
  have hV (L : ℝ) (hL : 0 ≤ L) :
      Integrable (Function.uncurry V) ((volume.restrict (Ioi L)).prod ν) ∧
      (∫ ω, ‖∫ x in Ioi L, V x ω‖ ∂ν) ≤
        ∫ x in Ioi L, D'*exp (d'*x-c'*(x-y)^2) := by
    let ρ := (volume : Measure ℝ).restrict (Ioi L)
    have hbound : ∀ᵐ x ∂ρ, Integrable (V x) ν ∧
        (∫ ω, ‖V x ω‖ ∂ν) ≤ D' * exp (d'*x - c'*(x-y)^2) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
      obtain ⟨hi,hb⟩ := hcont x.toNNReal
      refine ⟨hi, hb.trans_eq ?_⟩
      rw [Real.coe_toNNReal _ (hL.trans (le_of_lt hx))]
    exact spatial_integral_mean_norm_le ρ ν mV (hbound.mono fun _ h ↦ h.1)
      (((integrable_gaussian_with_drift c' y d' hc').const_mul D').integrableOn)
      (hbound.mono fun _ h ↦ h.2)
  have hmeasU (N : ℕ) : AEMeasurable (fun ω ↦ ∫ x in Ioi (0:ℝ), U N x ω) (μ N) :=
    (mU N).stronglyMeasurable.integral_prod_left'.aemeasurable
  have hmeasV : AEMeasurable (fun ω ↦ ∫ x in Ioi (0:ℝ), V x ω) ν :=
    mV.stronglyMeasurable.integral_prod_left'.aemeasurable
  refine tendstoInDistribution_of_meanNorm_approximation hmeasU hmeasV fun ε hε ↦ ?_
  obtain ⟨M,hm,hu,hv⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((tendsto_gaussian_with_drift_tail D c y d hc).eventually_lt_const hε).and
      ((tendsto_gaussian_with_drift_tail D' c' y d' hc').eventually_lt_const hε))).exists
  let L : ℝ := M
  have hL : 0 < L := by dsimp [L]; exact_mod_cast hm
  let X := Ioc (0:ℝ) L
  let ρ : Measure X := Measure.comap Subtype.val volume
  let _ : Nonempty X := ⟨⟨L,hL,le_rfl⟩⟩
  let _ : IsFiniteMeasure ρ := ⟨by
    change Measure.comap (Subtype.val : X → ℝ) volume univ < ⊤
    rw [(MeasurableEmbedding.subtypeVal measurableSet_Ioc).comap_apply]
    rw [Set.image_univ, Subtype.range_coe_subtype]
    change volume (Ioc (0:ℝ) L) < ⊤
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let x (u : X) := (u : ℝ).toNNReal
  have hwin := tendstoInDistribution_exceptionalRow_spatial_window ρ α ht q hq R mR cR x
    (continuous_real_toNNReal.comp continuous_subtypeVal)
    (fun u ↦ Real.toNNReal_pos.mpr u.property.1)
    (fun u ↦ (Real.coe_toNNReal _ u.property.1.le).trans_le u.property.2)
  refine ⟨fun N ω ↦ ∫ x in Ioc (0:ℝ) L, U N x ω,
    fun ω ↦ ∫ x in Ioc (0:ℝ) L, V x ω, ?_,?_,?_⟩
  · refine hwin.congr (fun N ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · change (∫ u : X, U N u.val z ∂ρ) = ∫ x in Ioc (0:ℝ) L, U N x z
      exact integral_subtype_comap measurableSet_Ioc (fun x ↦ U N x z)
    · change (∫ u : X, V u.val z ∂ρ) = ∫ x in Ioc (0:ℝ) L, V x z
      exact integral_subtype_comap measurableSet_Ioc (fun x ↦ V x z)
  · filter_upwards [hU] with N hN
    have hEq := (ae_integral_Ioi_sub_window (μ N) (hN 0 le_rfl).1 hL.le).mono fun _ h ↦ congrArg norm h
    exact ⟨(hN L hL.le).1.integral_prod_right.norm.congr (Filter.EventuallyEq.symm hEq),
      (integral_congr_ae hEq).trans_le ((hN L hL.le).2.trans hu.le)⟩
  · have hEq := (ae_integral_Ioi_sub_window ν (hV 0 le_rfl).1 hL.le).mono fun _ h ↦ by
      simpa only [norm_sub_rev] using congrArg norm h
    exact ⟨(hV L hL.le).1.integral_prod_right.norm.congr (Filter.EventuallyEq.symm hEq),
      (integral_congr_ae hEq).trans_le ((hV L hL.le).2.trans hv.le)⟩


private theorem eventually_terminal_in_rectangle {t y : ℝ} (ht : 0 < t)
    (q : ℕ → EvenSite) (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 (y,t))) :
    ∀ᶠ N in atTop, 0 ≤ (q N : Site).1 ∧ 0 < (q N : Site).2 := by
  have htime := ((continuous_snd.tendsto (y,t)).comp hq : Tendsto
    (fun N ↦ (time (q N) : ℝ) / (N : ℝ)) atTop (𝓝 t))
  have hrow := tendsto_scaled_stored_row q hq
  filter_upwards [htime.eventually_const_le (show 7*t/8 < t by linarith),
    hrow.eventually_const_le (show t/4 < t/2 by linarith),
    hrow.eventually_le_const (show t/2 < 3*t/4 by linarith),
    eventually_gt_atTop (0 : ℕ),
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop)
      |>.eventually_ge_atTop (8/t)]
    with N htN hlo hhi hN hbig
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have htq := (le_div_iff₀ hN').mp (show 7*t/8 ≤ (time (q N) : ℝ) / (N : ℝ) from htN)
  have hl := (le_div_iff₀ hN').mp hlo
  have hu := (div_le_iff₀ hN').mp hhi
  have hgap : 1 ≤ (t/8) * (N : ℝ) := by
    have h := (div_le_iff₀ ht).mp hbig
    nlinarith
  have he : (time (q N) : ℝ) = ((q N : Site).1 : ℝ) + ((q N : Site).2 : ℝ) := by
    unfold time
    push_cast
    rfl
  rw [he] at htq
  constructor
  · exact_mod_cast (show 0 ≤ ((q N : Site).1 : ℝ) by linarith)
  · exact_mod_cast (show 0 < ((q N : Site).2 : ℝ) by linarith [mul_pos ht hN'])

private theorem ae_exceptionalRowLaw_pos (α : ℝ) (N : ℕ) :
    ∀ᵐ w ∂exceptionalRowLaw α N, ∀ i, 0 < w i := by
  let a := max 1 (sqrt (N : ℝ) + (α + 1/2))
  let _ := isProbabilityMeasure_inverseGammaMeasure
    (zero_lt_one.trans_le (le_max_left 1 (sqrt (N : ℝ) + (α + 1/2))) : 0 < a)
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ inverseGammaMeasure a) i).quasiMeasurePreserving.ae
    (inverseGammaMeasure_ae_pos a)

/-- The full-space rectangle with a single independent exceptional bottom
row, normalized by the exact mesh width, converges to the full-space
Brownian-initial-data integral. -/
theorem tendstoInDistribution_exceptionalRow_partition (α : ℝ) {t y : ℝ} (ht : 0 < t)
    (q : ℕ → EvenSite) (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 (y,t)))
    (R : ContinuousSHEVersion fullSHEKernelBound (univ : Set ℝ))
    (mR : Measurable (Function.uncurry R.kernel))
    (cR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ R.kernel e ω)) :
    TendstoInDistribution
      (fun (N : ℕ) (z : (ℕ → ℝ) × Environment) ↦
        scaledSitePartition (sqrt (N : ℝ))
          (replaceRowWeights (bulkWeight z.2) (fun i ↦ z.1 i.toNat) 0) (0,0) (q N) /
          sqrt (N : ℝ)) atTop
      (fun z ↦ ∫ x in Ioi (0:ℝ), brownianInitialWeight α x.toNNReal z.1 *
        R.kernel ⟨(((x.toNNReal : ℝ),0),(y,t)), trivial, trivial, ht⟩ z.2)
      (fun N ↦ (exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N)))
      (brownianPathLaw.prod whiteNoiseLaw) := by
  let W (z : (ℕ → ℝ) × Environment) : Environment :=
    fun i ↦ match i with
      | .inl p => replaceRowWeights (bulkWeight z.2) (fun j ↦ z.1 j.toNat) 0 p
      | .inr k => z.2 (.inr k)
  have mW : Measurable W := by
    apply Measurable.of_eval
    rintro (p | k)
    · change Measurable (fun z : (ℕ → ℝ) × Environment ↦
        if p.2 = 0 then z.1 p.1.toNat else bulkWeight z.2 p)
      split_ifs
      · exact (measurable_pi_apply p.1.toNat).comp measurable_fst
      · exact (measurable_environment_bulkWeight p).comp measurable_snd
    · exact (measurable_pi_apply (Sum.inr k : Site ⊕ ℤ)).comp measurable_snd
  let μ N := (exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))
  let Z (N : ℕ) (z : (ℕ → ℝ) × Environment) :=
    scaledSitePartition (sqrt (N : ℝ))
      (replaceRowWeights (bulkWeight z.2) (fun i ↦ z.1 i.toNat) 0) (0,0) (q N) / sqrt (N : ℝ)
  let U (N : ℕ) (z : (ℕ → ℝ) × Environment) :=
    ∫ x in Ioi (0:ℝ), exceptionalRowPrefixWeight N x.toNNReal z.1 *
      exceptionalDepartureBulk N (q N) x.toNNReal z.2
  have hZ (N : ℕ) : AEMeasurable (Z N) (μ N) := by
    change AEMeasurable (fun z ↦
      scaledSitePartition (sqrt (N : ℝ)) (bulkWeight (W z)) (0,0) (q N) /
      sqrt (N : ℝ)) (μ N)
    exact (((measurable_scaledSitePartition_full N (0,0) (q N)).comp mW).div_const _).aemeasurable
  have hU := tendstoInDistribution_exceptionalRow_spatial_superposition α ht q hq R mR cR
  refine ⟨hZ,hU.aemeasurable_limit,hU.tendsto.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_terminal_in_rectangle ht q hq] with N hN hqN
  apply (Measure.toProbabilityMeasure_inj _ _).mpr
  apply Measure.map_congr
  have hrows : ∀ᵐ z ∂μ N, ∀ i, 0 < z.1 i :=
    Measure.quasiMeasurePreserving_fst.ae (ae_exceptionalRowLaw_pos α N)
  filter_upwards [hrows] with z hz
  have hq₁ : (↑(q N : Site).1.toNat : ℤ) = (q N : Site).1 :=
    Int.toNat_of_nonneg hqN.1
  have hqEq : ((↑(q N : Site).1.toNat : ℤ),(q N : Site).2) = (q N : Site) :=
    Prod.ext hq₁ rfl
  have hpart := integral_exceptionalDepartureBulk_eq_scaled_partition hN
    (q N : Site).1.toNat (q N : Site).2 hqN.2 z.1 hz z.2
  rw [hqEq] at hpart
  exact hpart


end HalfSpaceKPZ.Polymer
