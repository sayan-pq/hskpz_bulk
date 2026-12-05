module

public import HalfSpaceKPZ.Polymer.RobinMarkReindex
public import HalfSpaceKPZ.Polymer.WalkTerminal
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp

/-! # Uniform second moments for replacing the random Robin wall weights -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The common-mark expansion of the reflected prefix second moment. With the wall
restriction, it is the second moment of subtracting the mean-wall model. -/
@[expose] noncomputable def robinMarkedPrefixMoment (m : ℝ) (p q : Site)
    (vweight : Site → ℝ) (requireWall : Bool) : ℝ :=
  ∑ M ∈ (robinDepartureUniverse p q).powerset.filter
      (fun M ↦ requireWall = true → ∃ v ∈ M, position v = 0),
    (∏ v ∈ M, vweight v) * robinConstrainedPrefix m p q M ^ 2

private theorem filter_wallLabel_eq (k : ℕ) (req : Bool) :
    (Finset.univ : Finset (Fin k → Bool)).filter (fun c ↦ req = true → ∃ e, c e = true) =
      robinWallLabels k req := by
  cases req
  · simp [robinWallLabels]
  · ext c
    simp only [robinWallLabels, Finset.mem_filter, Finset.mem_univ, true_implies, true_and,
      ite_true, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨e, he⟩ rfl
      cases he
    · intro hc
      by_contra! h
      exact hc (funext fun e ↦ Bool.eq_false_of_not_eq_true (h e))

/-- Both the entire second moment and its wall-required part obey the same renewal
bound. The wall-required part has one extra small mass. -/
theorem robinMarkedPrefixMoment_le (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C G : ℝ, 1 ≤ C ∧ 0 ≤ G ∧ ∀ (N : ℕ), 0 < N → 2 * |A| ≤ sqrt N →
      ∀ (p q : Site), time p ≤ time q → 0 < stepCount p q → (stepCount p q : ℝ) ≤ T * N →
      0 ≤ position p → 0 ≤ position q →
      ∀ (a b h : ℝ), 0 < a → 0 ≤ b → 0 ≤ h → ∀ (vweight : Site → ℝ),
      (∀ v, 0 ≤ vweight v) → (∀ v, vweight v ≤ if position v = 0 then h else b) →
      ∀ req : Bool,
      let ℓ := stepCount p q
      let B := b * (1 + C * (1 + sqrt (π / a)))
      let H := h * (1 + C * harmonicSum ℓ)
      B + H ≤ 1 / 2 → robinMarkedPrefixMoment (sqrt N / (sqrt N + A)) p q vweight req ≤
        Real.exp (a * ℓ) * (C * G / ℓ) * (if req then H else 1) := by
  obtain ⟨C, G, hC, hG, horders⟩ := robinOverlapChainSum_orders_le A hT
  refine ⟨C, G, hC, hG, ?_⟩
  intro N hN hNA p q hpq hℓ hshort hpi hqj a b h ha hb hh vweight hv₀ hv req ℓ B H hsmall
  let U := robinDepartureUniverse p q
  let S := robinMarkBand U
  let m := sqrt N / (sqrt N + A)
  let r := U.card + 1
  let D (k : ℕ) := robinFixedLengthGaps k ℓ
  let wallPresent (M : Finset Site) := req = true → ∃ v ∈ M, position v = 0
  let W := U.powerset.filter wallPresent
  let f (M : Finset Site) := (∏ v ∈ M, vweight v) * robinConstrainedPrefix m p q M ^ 2
  have hmaps : ∀ M ∈ W, M.card ∈ Finset.range r := by
    intro M hM
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1)))
  have hcard (k : ℕ) : W.filter (fun M ↦ M.card = k) = (U.powersetCard k).filter wallPresent := by
    ext M
    simp only [W, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    tauto
  have hS := mem_robinMarkBand_of_nonzero_prefix m U (departures_subset_robinDepartureUniverse p q)
  change ∑ M ∈ W, f M ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  calc
    _ ≤ ∑ k ∈ Finset.range r, ∑ wall ∈ robinWallLabels k req,
        robinOverlapChainSum m b h S ⟨position p, hpi⟩ ⟨position q, hqj⟩ (D k) wall := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hcard, ← filter_wallLabel_eq]
      conv_rhs => rw [Finset.sum_filter]
      exact sum_robinConstrainedPrefix_sq_le_overlapChainSum m b h hb hh req hpq hpi hqj S U k vweight
        hv₀ hv hS
    _ ≤ _ := horders N ℓ hN hNA hℓ hshort S ⟨position p, hpi⟩ ⟨position q, hqj⟩ r D
      (fun _ _ hd ↦ sum_eq_of_mem_robinFixedLengthGaps hd) a b h ha hb hh req hsmall

/-- The unrestricted prefix moment is the common-mark sum without a wall restriction. -/
theorem integral_robinPrefix_sq_eq_markedMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : Site → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ v, Measurable (X v))
    (hmean : ∀ v, ∫ ω, X v ω ∂μ = 1) (hint : ∀ v, Integrable (X v) μ)
    (hsq : ∀ v, Integrable (fun ω ↦ X v ω ^ 2) μ) (m : ℝ) (p q : Site) :
    (∫ ω, walkPrefixExpectation .reflected (fun v ↦ (if position v = 0 then m else 1) * X v ω) p q ^ 2 ∂μ) =
      robinMarkedPrefixMoment m p q (fun v ↦ (∫ ω, X v ω ^ 2 ∂μ) - 1) false := by
  rw [integral_walkPrefix_sq_eq_allMarkSets X hind hmeas hmean hint hsq .reflected
    (fun v ↦ if position v = 0 then m else 1) p q (robinDepartureUniverse p q)
    (departures_subset_robinDepartureUniverse p q)]
  simp [robinMarkedPrefixMoment, robinConstrainedPrefix]

/-- Subtracting the mean wall weights keeps precisely the mark sets that hit the wall. -/
theorem integral_robinPrefix_boundary_difference_eq_markedMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : Site → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ v, Measurable (X v))
    (hmean : ∀ v, ∫ ω, X v ω ∂μ = 1) (hint : ∀ v, Integrable (X v) μ)
    (hsq : ∀ v, Integrable (fun ω ↦ X v ω ^ 2) μ) (m : ℝ) (p q : Site) :
    (∫ ω, (walkPrefixExpectation .reflected (fun v ↦ (if position v = 0 then m else 1) * X v ω) p q -
      walkPrefixExpectation .reflected
        (fun v ↦ (if position v = 0 then m else 1) * (if position v ≠ 0 then X v ω else 1)) p q) ^ 2 ∂μ) =
      robinMarkedPrefixMoment m p q (fun v ↦ (∫ ω, X v ω ^ 2 ∂μ) - 1) true := by
  rw [integral_walkPrefix_boundary_difference_sq_eq_markSets X hind hmeas hmean hint hsq .reflected
    (fun v ↦ if position v = 0 then m else 1) (fun v ↦ position v ≠ 0) p q
    (robinDepartureUniverse p q) (departures_subset_robinDepartureUniverse p q)]
  simp only [robinMarkedPrefixMoment, robinConstrainedPrefix, true_implies]
  congr 1
  ext M
  simp [not_forall]

/-- With both variance scales at most `L / √N`, the rescaled prefix second moments
are bounded uniformly on compact positive duration windows. The wall-required
moment has the additional factor `(1 + log N) / √N`. -/
theorem robinMarkedPrefixMoment_uniform (A : ℝ) {τ T L : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ p q : Site, time p ≤ time q → τ * N ≤ (stepCount p q : ℝ) →
      (stepCount p q : ℝ) ≤ T * N → 0 ≤ position p → 0 ≤ position q →
      ∀ (b h : ℝ), 0 ≤ b → 0 ≤ h → b ≤ L / sqrt N → h ≤ L / sqrt N →
      ∀ vweight : Site → ℝ, (∀ v, 0 ≤ vweight v) → (∀ v, vweight v ≤ if position v = 0 then h else b) →
      ∀ req : Bool,
      (N : ℝ) * robinMarkedPrefixMoment (sqrt N / (sqrt N + A)) p q vweight req ≤
        K * (if req then (1 + log (N : ℝ)) / sqrt N else 1) := by
  obtain ⟨C, G, hC, hG, hprefix⟩ := robinMarkedPrefixMoment_le A hT
  obtain ⟨rate, hrate, hdiscount⟩ := exists_diffusive_renewal_discount hC hL hT
  have hC' : 0 ≤ C := zero_le_one.trans hC
  let Q := 1 + C * (1 + log (T + 1))
  have hlogT : 0 ≤ log (T + 1) := log_nonneg (by linarith)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  let K := Real.exp (rate * T) * (C * G / τ) * (1 + L * Q)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  have hsqrt : Tendsto (fun N : ℕ ↦ sqrt N) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hdiscount, hsqrt.eventually (eventually_ge_atTop (2 * |A|))] with N hN hNA
  obtain ⟨hN, hdis⟩ := hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
  intro p q hpq hlower hshort hpi hqj b h hb hh hbN hhN vweight hv₀ hv req
  let ℓ := stepCount p q
  have hℓ' : 0 < (ℓ : ℝ) := (mul_pos hτ hN').trans_le hlower
  have hℓ : 0 < ℓ := by exact_mod_cast hℓ'
  obtain ⟨hsmall, hH⟩ := hdis ℓ hℓ hshort b h hbN hhN
  let H := h * (1 + C * harmonicSum ℓ)
  have hsum : 0 ≤ harmonicSum ℓ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hH₀ : 0 ≤ H := by unfold H; positivity
  have hH' : H ≤ (L * Q) * ((1 + log (N : ℝ)) / sqrt N) := by
    calc
      _ ≤ L * (1 + C * (1 + log (T + 1) + log N)) / sqrt N := hH
      _ ≤ (L * (Q * (1 + log N))) / sqrt N := by
        apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hL
        dsimp [Q]
        nlinarith only [mul_nonneg hlogN (add_nonneg zero_le_one (mul_nonneg hC' hlogT))]
      _ = _ := by ring
  have hwall : (if req then H else 1 : ℝ) ≤
      (1 + L * Q) * (if req then (1 + log (N : ℝ)) / sqrt N else 1) := by
    cases req
    · simp only [Bool.false_eq_true, ite_false, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg hL hQ)
    · simp only [ite_true]
      exact hH'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
  have hterm := hprefix N hN hNA p q hpq hℓ hshort hpi hqj (rate / (N : ℝ)) b h
    (div_pos hrate hN') hb hh vweight hv₀ hv req hsmall
  have hexp : Real.exp (rate / (N : ℝ) * ℓ) ≤ Real.exp (rate * T) := by
    apply Real.exp_le_exp.mpr
    have heq : rate / (N : ℝ) * (T * N) = rate * T := by field_simp [hN'.ne']
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hshort (div_nonneg hrate.le hN'.le)
  have hlen : (N : ℝ) * (C * G / ℓ) ≤ C * G / τ := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hℓ' hτ).2
    have hh' := mul_le_mul_of_nonneg_left hlower (mul_nonneg hC' hG)
    nlinarith only [hh']
  have hbase : 0 ≤ (if req then H else 1 : ℝ) := by split_ifs <;> positivity
  have hpref : (N : ℝ) * robinMarkedPrefixMoment (sqrt N / (sqrt N + A)) p q vweight req ≤
      Real.exp (rate / (N : ℝ) * ℓ) * (N * (C * G / ℓ)) * (if req then H else 1) := by
    convert mul_le_mul_of_nonneg_left hterm hN'.le using 1
    ring
  exact hpref.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul hexp hlen (by positivity) (Real.exp_nonneg _)) hbase).trans
      (by simpa only [K, mul_assoc] using
        mul_le_mul_of_nonneg_left hwall (show 0 ≤ Real.exp (rate * T) * (C * G / τ) by positivity)))

/-- The endpoint factor in (2.13), including the wall normalization. -/
@[expose] noncomputable def robinEndpointFactor (N : ℝ) (q : Site) : ℝ :=
  if position q = 0 then sqrt N else sqrt N / 2

theorem robinEndpointFactor_sq_le {N : ℝ} (hN : 0 ≤ N) (q : Site) :
    robinEndpointFactor N q ^ 2 ≤ N := by
  unfold robinEndpointFactor
  split_ifs
  · rw [sq_sqrt hN]
  · rw [div_pow, sq_sqrt hN]
    linarith

/-- The normalized Robin prefix has bounded second moment. The difference from its
mean-wall version has second moment of order `(1 + log N) / √N`. Restoring the
independent terminal weight costs its mean-square deviation from one. -/
theorem robinPrefix_moments_uniform (A : ℝ) {τ T L : ℝ} (hτ : 0 < τ) (hT : 0 < T) (hL : 0 ≤ L)
    {Ω : Type*} [MeasurableSpace Ω] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ p q : Site, time p ≤ time q → τ * N ≤ (stepCount p q : ℝ) →
      (stepCount p q : ℝ) ≤ T * N → 0 ≤ position p → 0 ≤ position q →
      ∀ (μ : Measure Ω) (X : Site → Ω → ℝ), iIndepFun X μ → (∀ v, Measurable (X v)) →
      (∀ v, ∫ ω, X v ω ∂μ = 1) → (∀ v, Integrable (X v) μ) →
      (∀ v, Integrable (fun ω ↦ X v ω ^ 2) μ) → (∀ v, (∫ ω, X v ω ^ 2 ∂μ) - 1 ≤ L / sqrt N) →
      let m := sqrt N / (sqrt N + A)
      let V v ω := (if position v = 0 then m else 1) * X v ω
      let Vmean v ω := (if position v = 0 then m else 1) * (if position v ≠ 0 then X v ω else 1)
      let P ω := robinEndpointFactor N q * walkPrefixExpectation .reflected (fun v ↦ V v ω) p q
      let Pmean ω := robinEndpointFactor N q * walkPrefixExpectation .reflected (fun v ↦ Vmean v ω) p q
      (∫ ω, P ω ^ 2 ∂μ) ≤ K ∧
      (∫ ω, (P ω - Pmean ω) ^ 2 ∂μ) ≤ K * ((1 + log (N : ℝ)) / sqrt N) ∧
      (∫ ω, (P ω * V q ω - P ω) ^ 2 ∂μ) ≤ K * ∫ ω, (V q ω - 1) ^ 2 ∂μ := by
  obtain ⟨K, hK, hmarked⟩ := robinMarkedPrefixMoment_uniform A hτ hT hL
  refine ⟨K, hK, ?_⟩
  filter_upwards [hmarked] with N hN
  intro p q hpq hlow hhigh hpi hqj μ X hind hmeas hmean hint hsq hv m V Vmean P Pmean
  let : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let vweight (v : Site) := (∫ ω, X v ω ^ 2 ∂μ) - 1
  have hv₀ (v : Site) : 0 ≤ vweight v := by
    have hmem := (memLp_two_iff_integrable_sq (hmeas v).aestronglyMeasurable).mpr (hsq v)
    have hvar := variance_eq_sub hmem
    simp only [Pi.pow_apply, hmean v, one_pow] at hvar
    change 0 ≤ (∫ ω, X v ω ^ 2 ∂μ) - 1
    rw [← hvar]
    exact variance_nonneg _ _
  have hv' (v : Site) : vweight v ≤ if position v = 0 then L / sqrt N else L / sqrt N := by
    simp only [ite_self]
    exact hv v
  have hbound := hN p q hpq hlow hhigh hpi hqj (L / sqrt N) (L / sqrt N)
    (by positivity) (by positivity) le_rfl le_rfl vweight hv₀ hv'
  have hraw := integral_robinPrefix_sq_eq_markedMoment X hind hmeas hmean hint hsq m p q
  have hdiff := integral_robinPrefix_boundary_difference_eq_markedMoment X hind hmeas hmean hint hsq m p q
  let F (ω : Ω) := walkPrefixExpectation .reflected (fun v ↦ V v ω) p q
  let Fmean (ω : Ω) := walkPrefixExpectation .reflected (fun v ↦ Vmean v ω) p q
  have hscaled (g : Ω → ℝ) :
      (∫ ω, (robinEndpointFactor N q * g ω) ^ 2 ∂μ) ≤ N * ∫ ω, g ω ^ 2 ∂μ := by
    simp only [mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_right (robinEndpointFactor_sq_le (Nat.cast_nonneg _) q)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hP : (∫ ω, P ω ^ 2 ∂μ) ≤ K := by
    change (∫ ω, (robinEndpointFactor N q * F ω) ^ 2 ∂μ) ≤ K
    refine (hscaled F).trans ?_
    rw [show (∫ ω, F ω ^ 2 ∂μ) = robinMarkedPrefixMoment m p q vweight false from hraw]
    simpa only [Bool.false_eq_true, ite_false, mul_one] using hbound false
  refine ⟨hP, ?_, ?_⟩
  · change (∫ ω, (robinEndpointFactor N q * F ω - robinEndpointFactor N q * Fmean ω) ^ 2 ∂μ) ≤ _
    simp_rw [← mul_sub]
    refine (hscaled (fun ω ↦ F ω - Fmean ω)).trans ?_
    rw [show (∫ ω, (F ω - Fmean ω) ^ 2 ∂μ) = robinMarkedPrefixMoment m p q vweight true from hdiff]
    simpa only [ite_true] using hbound true
  · have hV (v : Site) : Measurable (V v) := (hmeas v).const_mul _
    have hindV : iIndepFun V μ := hind.comp (fun v (x : ℝ) ↦ (if position v = 0 then m else 1) * x)
      (fun _ ↦ measurable_id.const_mul _)
    have hPmeas : Measurable P := (measurable_walkPrefix V hV .reflected p q).const_mul _
    have hPV : V q ⟂ᵢ[μ] P := (indepFun_terminal_walkPrefix V hindV hV .reflected p q).comp
      measurable_id (measurable_id.const_mul (robinEndpointFactor N q))
    simp_rw [mul_comm (P _) (V q _)]
    rw [integral_independent_terminal_correction_sq hPV (hV q) hPmeas, mul_comm K]
    exact mul_le_mul_of_nonneg_left hP (integral_nonneg fun _ ↦ sq_nonneg _)

end HalfSpaceKPZ.Polymer
