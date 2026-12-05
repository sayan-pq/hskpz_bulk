module

public import HalfSpaceKPZ.Polymer.RobinLogGammaWeights

/-! # Terminal-weight corrections for the full and Dirichlet polymers -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def shiftSite (k : ℤ) (p : Site) : Site := (p.1 + k, p.2)

private theorem shiftSite_step (k : ℤ) (p : Site) (b : Bool) :
    shiftSite k (step p b) = step (shiftSite k p) b := by
  cases b <;> simp [shiftSite, step, add_right_comm]

private theorem time_shiftSite (k : ℤ) (p : Site) :
    time (shiftSite k p) = time p + k := by simp [shiftSite, time]; omega

private theorem position_shiftSite (k : ℤ) (p : Site) :
    position (shiftSite k p) = position p + k := by simp [shiftSite, position]; omega

private theorem stepCount_shiftSite (k : ℤ) (p q : Site) :
    stepCount (shiftSite k p) (shiftSite k q) = stepCount p q := by
  unfold stepCount
  rw [time_shiftSite, time_shiftSite, add_sub_add_right_eq_sub]

private theorem position_ge_start_sub_length {p v : Site} {word : List Bool}
    (hv : v ∈ vertices p word) : position p - (word.length : ℤ) ≤ position v := by
  induction word generalizing p with
  | nil => simp [vertices] at hv; subst v; simp
  | cons b bs ih =>
    rcases List.mem_cons.mp hv with h | h
    · subst v
      omega
    · have hpos := ih h
      rw [position_step] at hpos
      cases b <;> simp at hpos ⊢ <;> omega

private theorem endpoint_shiftSite (k : ℤ) (p : Site) (word : List Bool) :
    endpoint (shiftSite k p) word = shiftSite k (endpoint p word) := by
  induction word generalizing p with
  | nil => rfl
  | cons b bs ih =>
    change endpoint (step (shiftSite k p) b) bs = shiftSite k (endpoint (step p b) bs)
    rw [← shiftSite_step, ih]

private theorem prefixWeight_shiftSite (k : ℤ) (V : Site → ℝ) (p : Site) (word : List Bool) :
    prefixWeight (fun v ↦ V (shiftSite (-k) v)) (shiftSite k p) word = prefixWeight V p word := by
  induction word generalizing p with
  | nil => rfl
  | cons b bs ih =>
    have h : shiftSite (-k) (shiftSite k p) = p := by simp [shiftSite]
    rw [prefixWeight, prefixWeight, ← shiftSite_step, ih, h]

/-- Translate a finite full-space walk high enough that it never visits the wall.
On each word the reflected mass is then the ordinary walk mass. -/
private theorem walkPrefixExpectation_full_shift (k : ℤ) (V : Site → ℝ) (p q : Site)
    (hk : (stepCount p q : ℤ) < position p + k) :
    walkPrefixExpectation .reflected (fun v ↦ V (shiftSite (-k) v)) (shiftSite k p) (shiftSite k q) =
      walkPrefixExpectation .full V p q := by
  unfold walkPrefixExpectation
  rw [stepCount_shiftSite]
  refine Finset.sum_congr rfl fun word _ ↦ ?_
  have hgood (v : Site) (hv : v ∈ vertices (shiftSite k p) (List.ofFn word)) :
      0 < position v := by
    have h := position_ge_start_sub_length hv
    rw [List.length_ofFn, position_shiftSite] at h
    omega
  have hmass := wordMass_of_admissible (kind := .reflected)
    (fun v hv ↦ (hgood v hv).le : ∀ v ∈ vertices (shiftSite k p) (List.ofFn word),
      admissiblePosition .reflected (position v))
  have hconst :
      prefixWeight (fun v ↦ if forcedDeparture .reflected (position v) then 1 else 1 / 2)
          (shiftSite k p) (List.ofFn word) =
        prefixWeight (fun _ ↦ (1 / 2 : ℝ)) (shiftSite k p) (List.ofFn word) := by
    apply prefixWeight_congr
    intro v hv
    exact ite_eq_right (hgood v hv).ne'
  rw [hmass, hconst, prefixWeight_const, wordMass_full, endpoint_shiftSite]
  simp only [position_shiftSite, add_right_cancel_iff, prefixWeight_shiftSite]

private theorem prefixWeight_nonneg (V : Site → ℝ) (hV : ∀ v, 0 ≤ V v) (p : Site)
    (word : List Bool) : 0 ≤ prefixWeight V p word := by
  rw [prefixWeight_eq_prod_departures]
  exact Finset.prod_nonneg fun v _ ↦ hV v

private theorem walkPrefixExpectation_nonneg (kind : WalkKind) (V : Site → ℝ)
    (hV : ∀ v, 0 ≤ V v) (p q : Site) : 0 ≤ walkPrefixExpectation kind V p q := by
  unfold walkPrefixExpectation
  exact Finset.sum_nonneg fun word _ ↦
    ite_nonneg (mul_nonneg (wordMass_nonneg _ _ _) (prefixWeight_nonneg V hV p _)) le_rfl

private theorem walkPrefixExpectation_killed_le_full (V : Site → ℝ) (hV : ∀ v, 0 ≤ V v)
    (p q : Site) : walkPrefixExpectation .killed V p q ≤ walkPrefixExpectation .full V p q := by
  unfold walkPrefixExpectation
  refine Finset.sum_le_sum fun word _ ↦ ?_
  by_cases he : position (endpoint p (List.ofFn word)) = position q
  · simp only [ite_eq_left he]
    apply mul_le_mul_of_nonneg_right _ (prefixWeight_nonneg V hV p _)
    rw [wordMass_full]
    by_cases hgood : ∀ v ∈ vertices p (List.ofFn word), 0 < position v
    · exact (wordMass_killed_of_positive hgood).le
    · push Not at hgood
      obtain ⟨v, hv, hbad⟩ := hgood
      rw [wordMass_eq_zero_of_visits_inadmissible hv
        (show ¬ admissiblePosition .killed (position v) from not_lt.mpr hbad)]
      positivity
  · simp only [ite_eq_right he, le_refl]

/-- The normalized bulk weight used in both the full-space and killed walks. -/
@[expose] noncomputable def bulkLogGammaWalkWeight (N : ℝ) (v : Site) (ω : Environment) : ℝ :=
  (2 * sqrt N) * bulkWeight ω v

theorem measurable_bulkLogGammaWalkWeight (N : ℝ) (v : Site) :
    Measurable (bulkLogGammaWalkWeight N v) :=
  (measurable_environment_bulkWeight v).const_mul _

theorem iIndepFun_bulkLogGammaWalkWeight {N : ℝ} (hθ : 0 < latticeTheta N) :
    iIndepFun (bulkLogGammaWalkWeight N) (environmentLaw (latticeTheta N)) := by
  have h := (iIndepFun_environment_coordinates hθ).precomp
    (Sum.inl_injective : Function.Injective (Sum.inl : Site → Site ⊕ ℤ))
  change iIndepFun (fun v ω ↦ bulkWeight ω v) (environmentLaw (latticeTheta N)) at h
  exact h.comp (fun _ (w : ℝ) ↦ (2 * sqrt N) * w) (fun _ ↦ measurable_id.const_mul _)

theorem bulkLogGammaWalkWeight_moments {N : ℝ} (hN : 1 ≤ sqrt N) (v : Site) :
    let μ := environmentLaw (latticeTheta N)
    let X := bulkLogGammaWalkWeight N v
    Integrable X μ ∧ Integrable (fun ω ↦ X ω ^ 2) μ ∧
      (∫ ω, X ω ∂μ) = 1 ∧ (∫ ω, X ω ^ 2 ∂μ) = 1 + 1 / (2 * sqrt N - 1) := by
  intro μ X
  let f (ω : Environment) := bulkWeight ω v
  let P (w : ℝ) := (2 * sqrt N) * w
  have hf : Measurable f := measurable_environment_bulkWeight v
  have hP : Measurable P := measurable_id.const_mul _
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; linarith
  have ha : 2 < 2 * latticeTheta N := by unfold latticeTheta; linarith
  have hs : 2 * latticeTheta N - 1 = 2 * sqrt N := by unfold latticeTheta; ring
  have hs' : 2 * latticeTheta N - 2 = 2 * sqrt N - 1 := by linarith
  obtain ⟨hi, hsq, hm, hv⟩ := meanOne_inverseGamma_moments ha
  rw [hs] at hi hsq hm hv
  rw [hs'] at hv
  have hmap : μ.map f = inverseGammaMeasure (2 * latticeTheta N) := map_environment_bulkWeight hθ v
  rw [← hmap] at hi hsq hm hv
  refine ⟨(integrable_map_measure hP.aestronglyMeasurable hf.aemeasurable).mp hi,
    (integrable_map_measure (hP.pow_const 2).aestronglyMeasurable hf.aemeasurable).mp hsq, ?_, ?_⟩
  · rw [integral_map hf.aemeasurable hP.aestronglyMeasurable] at hm
    exact hm
  · rw [integral_map hf.aemeasurable (hP.pow_const 2).aestronglyMeasurable] at hv
    exact hv

/-- The common normalization of the full and killed prefixes. On the killed walk
weights are used only at positive sites, so the underlying bulk field can be used
at every site in the finite sum. -/
@[expose] noncomputable def bulkLogGammaPrefix (kind : WalkKind) (N : ℝ) (p q : Site)
    (ω : Environment) : ℝ :=
  (sqrt N / 2) * walkPrefixExpectation kind (fun v ↦ bulkLogGammaWalkWeight N v ω) p q

theorem bulkLogGammaPrefix_moments_uniform {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ p q : Site, time p ≤ time q → τ * N ≤ (stepCount p q : ℝ) →
      (stepCount p q : ℝ) ≤ T * N → ∀ kind : WalkKind, kind ≠ .reflected →
      let μ := environmentLaw (latticeTheta N)
      let P := bulkLogGammaPrefix kind N p q
      (∫ ω, P ω ^ 2 ∂μ) ≤ K ∧
      (∫ ω, (P ω * bulkLogGammaWalkWeight N q ω - P ω) ^ 2 ∂μ) ≤ K / sqrt N := by
  obtain ⟨K, hK, hrobin⟩ := robinPrefix_moments_uniform (Ω := Environment) 0 hτ hT zero_le_one
  have hsqrt : Tendsto (fun N : ℕ ↦ sqrt N) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨K, hK, ?_⟩
  filter_upwards [hrobin, hsqrt.eventually_ge_atTop 1] with N hR hN
  intro p q hpq hlow hhigh kind hkind μ P
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; linarith
  let X := bulkLogGammaWalkWeight N
  have hind : iIndepFun X μ := iIndepFun_bulkLogGammaWalkWeight hθ
  have hmeas : ∀ v, Measurable (X v) := measurable_bulkLogGammaWalkWeight _
  have hdata (v : Site) := bulkLogGammaWalkWeight_moments hN v
  have hinv : 1 / (2 * sqrt N - 1) ≤ 1 / sqrt N :=
    div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
  have hvar (v : Site) : (∫ ω, X v ω ^ 2 ∂μ) - 1 ≤ 1 / sqrt N := by
    change (∫ ω, bulkLogGammaWalkWeight N v ω ^ 2 ∂μ) - 1 ≤ _
    rw [(hdata v).2.2.2, add_sub_cancel_left]
    exact hinv
  let k : ℤ := stepCount p q + |position p| + |position q| + 1
  let p' := shiftSite k p
  let q' := shiftSite k q
  have hk : (stepCount p q : ℤ) < position p + k := by
    dsimp [k]
    linarith [neg_abs_le (position p), abs_nonneg (position q)]
  have hposp : 0 ≤ position p' := by
    rw [position_shiftSite]; omega
  have hposq : 0 < position q' := by
    rw [position_shiftSite]
    dsimp [k]
    linarith [neg_abs_le (position q), abs_nonneg (position p),
      Int.natCast_nonneg (stepCount p q)]
  have htime : time p' ≤ time q' := by
    rw [time_shiftSite, time_shiftSite]
    omega
  have hlen : stepCount p' q' = stepCount p q := stepCount_shiftSite k p q
  have hshift : Function.Injective (shiftSite (-k)) := by
    intro a b h
    apply Prod.ext
    · exact add_right_cancel (congrArg Prod.fst h)
    · have he := congrArg Prod.snd h
      exact he
  have hR' := hR p' q' htime (by simpa only [hlen] using hlow)
    (by simpa only [hlen] using hhigh) hposp hposq.le μ
    (fun v ↦ X (shiftSite (-k) v)) (hind.precomp hshift)
    (fun v ↦ hmeas _) (fun v ↦ (hdata _).2.2.1) (fun v ↦ (hdata _).1)
    (fun v ↦ (hdata _).2.1) (fun v ↦ hvar _)
  have hm : sqrt (N : ℝ) / (sqrt N + 0) = 1 := by
    rw [add_zero, div_self]
    linarith
  have hfull : (∫ ω, bulkLogGammaPrefix .full N p q ω ^ 2 ∂μ) ≤ K := by
    have h := hR'.1
    have hs (ω : Environment) :
        walkPrefixExpectation .reflected (fun v ↦ X (shiftSite (-k) v) ω) p' q' =
          walkPrefixExpectation .full (fun v ↦ X v ω) p q :=
      walkPrefixExpectation_full_shift k (fun v ↦ X v ω) p q hk
    dsimp only at h
    simpa only [hm, ite_self, one_mul, robinEndpointFactor, ite_eq_right hposq.ne',
      hs, bulkLogGammaPrefix, X] using h
  have hP : (∫ ω, P ω ^ 2 ∂μ) ≤ K := by
    cases kind with
    | reflected => exact (hkind rfl).elim
    | full => exact hfull
    | killed =>
      have hpos := ae_bulkWeight_pos hθ
      have hmem (kind : WalkKind) : MemLp (bulkLogGammaPrefix kind N p q) 2 μ :=
        (memLp_walkPrefix_of_independent X hind hmeas (fun v ↦ (hdata v).1)
          (fun v ↦ (hdata v).2.1) kind p q).const_mul _
      have hi (kind : WalkKind) : Integrable (fun ω ↦ bulkLogGammaPrefix kind N p q ω ^ 2) μ :=
        (memLp_two_iff_integrable_sq (hmem kind).aestronglyMeasurable).1 (hmem kind)
      refine (integral_mono_ae (hi .killed) (hi .full) ?_).trans hfull
      filter_upwards [hpos] with ω hω
      have hX (v : Site) : 0 ≤ X v ω := by
        change 0 ≤ (2 * sqrt (N : ℝ)) * bulkWeight ω v
        exact mul_nonneg (by positivity) (hω v).le
      have h₀ := walkPrefixExpectation_nonneg .killed (fun v ↦ X v ω) hX p q
      have hle := walkPrefixExpectation_killed_le_full (fun v ↦ X v ω) hX p q
      have hc : 0 ≤ sqrt (N : ℝ) / 2 := by positivity
      exact pow_le_pow_left₀ (mul_nonneg hc h₀) (mul_le_mul_of_nonneg_left hle hc) 2
  refine ⟨hP, ?_⟩
  let : IsProbabilityMeasure μ := isProbabilityMeasure_environmentLaw hθ
  have hPV : X q ⟂ᵢ[μ] P := (indepFun_terminal_walkPrefix X hind hmeas kind p q).comp
    measurable_id (measurable_id.const_mul (sqrt (N : ℝ) / 2))
  have hPmeas : Measurable P := (measurable_walkPrefix X hmeas kind p q).const_mul _
  obtain ⟨hi, hsq, hm₁, hm₂⟩ := hdata q
  have hq : (∫ ω, (X q ω - 1) ^ 2 ∂μ) = 1 / (2 * sqrt N - 1) := by
    simpa only [one_mul, one_pow, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
      integral_scaled_meanOne_sub_one_sq hi hsq hm₁ hm₂ 1
  change (∫ ω, (P ω * X q ω - P ω) ^ 2 ∂μ) ≤ _
  simp_rw [mul_comm (P _) (X q _)]
  rw [integral_independent_terminal_correction_sq hPV (hmeas q) hPmeas, hq, div_eq_mul_inv K,
    mul_comm K]
  exact (mul_le_mul_of_nonneg_left hP (div_nonneg zero_le_one (by linarith))).trans
    (mul_le_mul_of_nonneg_right (by simpa only [one_div] using hinv) hK)

/-- The full-space partition includes the independent bulk weight at its endpoint. -/
theorem normalized_fullLogGammaPartition_eq (N : ℝ) (hN : 0 ≤ N)
    (p q : EvenSite) (hpq : time p ≤ time q) (ω : Environment) :
    N ^ (stepCount p q / 2 + 1) * partition (bulkWeight ω) p q =
      bulkLogGammaPrefix .full N p q ω * bulkLogGammaWalkWeight N q ω := by
  simpa only [bulkLogGammaPrefix, forcedDeparture, ite_false] using
    normalized_partition_eq_walkPrefixExpectation .full (bulkWeight ω)
      (fun v ↦ bulkLogGammaWalkWeight N v ω) p q N hN hpq
      (fun _ h ↦ (h trivial).elim) (fun _ _ ↦ rfl)

/-- The Dirichlet partition uses the same bulk field at positive sites. Its prefix
and partition are zero if a terminal site fails the strict positivity constraint. -/
theorem normalized_dirichletLogGammaPartition_eq (N : ℝ) (hN : 0 ≤ N)
    (p q : EvenSite) (hpq : time p ≤ time q) (ω : Environment) :
    N ^ (stepCount p q / 2 + 1) * partition (dirichletWeights (bulkWeight ω)) p q =
      bulkLogGammaPrefix .killed N p q ω * bulkLogGammaWalkWeight N q ω := by
  have hz (v : Site) (hv : ¬ admissiblePosition .killed (position v)) :
      dirichletWeights (bulkWeight ω) v = 0 := by
    have h : ¬ v.2 < v.1 := by change ¬ 0 < position v at hv; unfold position at hv; omega
    simp [dirichletWeights, halfWeights, h]
  have hw (v : Site) (hv : admissiblePosition .killed (position v)) :
      bulkLogGammaWalkWeight N v ω =
        (if forcedDeparture .killed (position v) then sqrt N else 2 * sqrt N) *
          dirichletWeights (bulkWeight ω) v := by
    have h : v.2 < v.1 := by change 0 < position v at hv; unfold position at hv; omega
    simp [bulkLogGammaWalkWeight, forcedDeparture, dirichletWeights, halfWeights, h]
  simpa only [bulkLogGammaPrefix, forcedDeparture, ite_false] using
    normalized_partition_eq_walkPrefixExpectation .killed (dirichletWeights (bulkWeight ω))
      (fun v ↦ bulkLogGammaWalkWeight N v ω) p q N hN hpq hz hw

/-- The difference between the rescaled partitions and their prefixes converges
to zero in mean square for both the full-space and Dirichlet polymers. -/
theorem tendsto_bulkLogGamma_terminal_replacement (p q : ℕ → EvenSite) {s t : ℝ} (hst : s < t)
    (hp : Tendsto (fun N : ℕ ↦ (time (p N) : ℝ) / N) atTop (𝓝 s))
    (hq : Tendsto (fun N : ℕ ↦ (time (q N) : ℝ) / N) atTop (𝓝 t)) :
    Tendsto (fun N : ℕ ↦ ∫ ω,
      ((N : ℝ) ^ (stepCount (p N) (q N) / 2 + 1) * partition (bulkWeight ω) (p N) (q N) -
        bulkLogGammaPrefix .full N (p N) (q N) ω) ^ 2 ∂environmentLaw (latticeTheta N)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ ∫ ω,
      ((N : ℝ) ^ (stepCount (p N) (q N) / 2 + 1) *
        partition (dirichletWeights (bulkWeight ω)) (p N) (q N) -
        bulkLogGammaPrefix .killed N (p N) (q N) ω) ^ 2 ∂environmentLaw (latticeTheta N)) atTop (𝓝 0) := by
  have hwindow := eventually_stepCount_diffusive hst hp hq
  obtain ⟨K, _, hbound⟩ := bulkLogGammaPrefix_moments_uniform
    (τ := (t - s) / 2) (T := t - s + 1) (by linarith) (by linarith)
  have hsqrt : Tendsto (fun N : ℕ ↦ sqrt N) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hrate := hsqrt.const_div_atTop K
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hrate
    filter_upwards [hbound, hwindow] with N hN hW
    simp_rw [normalized_fullLogGammaPartition_eq (N : ℝ) (Nat.cast_nonneg N) (p N) (q N) hW.1]
    exact (hN (p N) (q N) hW.1 hW.2.1 hW.2.2 .full (by intro h; cases h)).2
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hrate
    filter_upwards [hbound, hwindow] with N hN hW
    simp_rw [normalized_dirichletLogGammaPartition_eq (N : ℝ) (Nat.cast_nonneg N) (p N) (q N) hW.1]
    exact (hN (p N) (q N) hW.1 hW.2.1 hW.2.2 .killed (by intro h; cases h)).2

end HalfSpaceKPZ.Polymer
