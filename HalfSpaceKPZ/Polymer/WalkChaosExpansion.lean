module

public import HalfSpaceKPZ.Polymer.BulkLogGammaWeights
public import HalfSpaceKPZ.Polymer.BulkNoiseArray
public import HalfSpaceKPZ.Polymer.DiscreteChaos
public import HalfSpaceKPZ.Polymer.RectangleArray

/-! # Finite chaos expansion of the mean-wall walk prefixes -/

public section

open Real

namespace HalfSpaceKPZ.Polymer

/-- The mean-weighted walk mass constrained to depart from all marked sites. -/
@[expose] noncomputable def walkConstrainedPrefix (kind : WalkKind) (mean : Site → ℝ) (p q : Site)
    (M : Finset Site) : ℝ :=
  ∑ word : Fin (stepCount p q) → Bool,
    if M ⊆ (vertices p (List.ofFn word)).dropLast.toFinset then walkPrefixCoefficient kind mean p q word else 0

/-- Expanding each factor around its mean gives the finite discrete chaos with
one coefficient for each subset of possible departure sites. -/
theorem walkPrefixExpectation_mul_one_add_eq_discreteChaos (kind : WalkKind) (mean Z : Site → ℝ)
    (p q : Site) (U : Finset Site)
    (hU : ∀ word : Fin (stepCount p q) → Bool, (vertices p (List.ofFn word)).dropLast.toFinset ⊆ U) :
    walkPrefixExpectation kind (fun v ↦ mean v * (1 + Z v)) p q =
      discreteChaos (fun v (_ : Unit) ↦ Z v) U.powerset (walkConstrainedPrefix kind mean p q) () := by
  let D (word : Fin (stepCount p q) → Bool) := (vertices p (List.ofFn word)).dropLast.toFinset
  let C := walkPrefixCoefficient kind mean p q
  calc
    _ = ∑ word : Fin (stepCount p q) → Bool, C word * ∏ v ∈ D word, (1 + Z v) := by
      unfold walkPrefixExpectation
      refine Finset.sum_congr rfl fun word _ ↦ ?_
      by_cases he : position (endpoint p (List.ofFn word)) = position q
      · simp only [D, C, walkPrefixCoefficient, he, ite_true, prefixWeight_eq_prod_departures,
          Finset.prod_mul_distrib, mul_assoc]
      · simp only [C, walkPrefixCoefficient, he, ite_false, zero_mul]
    _ = ∑ word : Fin (stepCount p q) → Bool, ∑ M ∈ U.powerset,
        (if M ⊆ D word then C word else 0) * ∏ v ∈ M, Z v := by
      simp only [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun word _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.powerset_mono.2 (hU word))]
      · refine Finset.sum_congr rfl fun M hM ↦ ?_
        rw [ite_eq_left (Finset.mem_powerset.1 hM)]
      · intro M _ hM
        rw [ite_eq_right fun h ↦ hM (Finset.mem_powerset.2 h), zero_mul]
    _ = _ := by
      rw [Finset.sum_comm, discreteChaos]
      simp only [walkConstrainedPrefix, C, D, Finset.sum_mul]

/-- The scale that converts the bulk noise of (2.11) back to a centered walk
weight. -/
@[expose] noncomputable def bulkWalkNoiseCoefficient (N : ℕ) : ℝ := (sqrt (2 * sqrt N))⁻¹

theorem bulkLogGammaWalkWeight_eq_one_add_noise {N : ℕ} (hN : 0 < N) (v : Site) (ω : Environment) :
    bulkLogGammaWalkWeight N v ω = 1 + bulkWalkNoiseCoefficient N * bulkNoise N v ω := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hc : 0 < sqrt (2 * sqrt (N : ℝ)) := by positivity
  simp only [bulkLogGammaWalkWeight, bulkWalkNoiseCoefficient, bulkNoise, latticeBulkWeight,
    standardizedBulkWeight, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  ring

/-- In the manuscript's normalization the cell coefficient times a bulk
endpoint factor is the centered walk-weight coefficient. -/
theorem noiseCellCoefficient_mul_bulk_endpoint {N : ℕ} (hN : 0 < N) :
    noiseCellCoefficient N * (sqrt N / 2) = bulkWalkNoiseCoefficient N := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs := sqrt_pos.2 hN'
  have hcoef : 0 ≤ noiseCellCoefficient N := sqrt_nonneg _
  have hleft : 0 ≤ noiseCellCoefficient N * (sqrt N / 2) := mul_nonneg hcoef (by positivity)
  have hright : 0 ≤ bulkWalkNoiseCoefficient N := by unfold bulkWalkNoiseCoefficient; positivity
  apply (sq_eq_sq₀ hleft hright).1
  rw [mul_pow, noiseCellCoefficient, sq_sqrt (by positivity), div_pow, sq_sqrt hN'.le,
    bulkWalkNoiseCoefficient, inv_pow, sq_sqrt (by positivity)]
  field_simp [hN'.ne', hs.ne']

theorem walkPrefixExpectation_congr_on_admissible {kind : WalkKind} {V W : Site → ℝ}
    (h : ∀ v, admissiblePosition kind (position v) → V v = W v) (p q : Site) :
    walkPrefixExpectation kind V p q = walkPrefixExpectation kind W p q := by
  unfold walkPrefixExpectation
  refine Finset.sum_congr rfl fun word _ ↦ ?_
  by_cases hgood : ∀ v ∈ vertices p (List.ofFn word), admissiblePosition kind (position v)
  · rw [prefixWeight_congr (fun v hv ↦ h v (hgood v hv))]
  · push Not at hgood
    obtain ⟨v, hv, hbad⟩ := hgood
    simp only [wordMass_eq_zero_of_visits_inadmissible hv hbad, zero_mul, ite_self]

theorem walkPrefixExpectation_scaledNoise_eq_discreteChaos {Ω : Type*}
    (kind : WalkKind) (mean : Site → ℝ) (Z : Site → Ω → ℝ) (c : ℝ)
    (bulk : Site → Prop) [DecidablePred bulk] (p q : Site) (U : Finset Site)
    (hU : ∀ word : Fin (stepCount p q) → Bool, (vertices p (List.ofFn word)).dropLast.toFinset ⊆ U)
    (ω : Ω) :
    walkPrefixExpectation kind (fun v ↦ mean v * (1 + if bulk v then c * Z v ω else 0)) p q =
      discreteChaos Z (U.powerset.filter (fun M ↦ ∀ v ∈ M, bulk v))
        (fun M ↦ c ^ M.card * walkConstrainedPrefix kind mean p q M) ω := by
  rw [walkPrefixExpectation_mul_one_add_eq_discreteChaos kind mean _ p q U hU]
  simp only [discreteChaos, Finset.sum_filter]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hbulk : ∀ v ∈ M, bulk v
  · have hmul : (∏ v ∈ M, if bulk v then c * Z v ω else 0) = c ^ M.card * ∏ v ∈ M, Z v ω := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v hv ↦ ite_eq_left (hbulk v hv)
    rw [ite_eq_left hbulk, hmul]
    ring
  · rw [ite_eq_right hbulk]
    push Not at hbulk
    obtain ⟨v, hv, hbad⟩ := hbulk
    rw [Finset.prod_eq_zero hv (ite_eq_right hbad), mul_zero]

/-- The full-space and killed log-gamma prefixes have the same centered bulk
noise. The killed expansion uses marks only at strictly positive sites. -/
theorem bulkLogGammaPrefix_eq_discreteChaos (N : ℕ) (hN : 0 < N) (kind : WalkKind)
    (p q : Site) (U : Finset Site)
    (hU : ∀ word : Fin (stepCount p q) → Bool, (vertices p (List.ofFn word)).dropLast.toFinset ⊆ U)
    (ω : Environment) :
    bulkLogGammaPrefix kind N p q ω = (sqrt N / 2) *
      discreteChaos (bulkNoise N) (U.powerset.filter (fun M ↦ ∀ v ∈ M, admissiblePosition kind (position v)))
        (fun M ↦ bulkWalkNoiseCoefficient N ^ M.card * walkConstrainedPrefix kind (fun _ ↦ 1) p q M) ω := by
  classical
  have h := walkPrefixExpectation_scaledNoise_eq_discreteChaos kind (fun _ ↦ 1) (bulkNoise N)
    (bulkWalkNoiseCoefficient N) (fun v ↦ admissiblePosition kind (position v)) p q U hU ω
  unfold bulkLogGammaPrefix
  rw [← h]
  congr 1
  apply walkPrefixExpectation_congr_on_admissible
  intro v hv
  exact (bulkLogGammaWalkWeight_eq_one_add_noise hN v ω).trans (by simp only [hv, ite_true, one_mul])

/-- After replacing the wall weights by their means, a reflected prefix
uses the same bulk field with marks restricted to strictly positive sites. -/
theorem robinLogGammaMeanWallPrefix_eq_discreteChaos (N : ℕ) (hN : 0 < N) (α : ℝ)
    (p q : Site) (U : Finset Site)
    (hU : ∀ word : Fin (stepCount p q) → Bool, (vertices p (List.ofFn word)).dropLast.toFinset ⊆ U)
    (ω : Environment) :
    let m := sqrt N / (sqrt N + (α - 1 / 2))
    robinLogGammaMeanWallPrefix N α p q ω = robinEndpointFactor N q *
      discreteChaos (bulkNoise N) (U.powerset.filter (fun M ↦ ∀ v ∈ M, 0 < position v))
        (fun M ↦ bulkWalkNoiseCoefficient N ^ M.card *
          walkConstrainedPrefix .reflected (fun v ↦ if position v = 0 then m else 1) p q M) ω := by
  classical
  intro m
  have h := walkPrefixExpectation_scaledNoise_eq_discreteChaos .reflected
    (fun v ↦ if position v = 0 then m else 1) (bulkNoise N)
    (bulkWalkNoiseCoefficient N) (fun v ↦ 0 < position v) p q U hU ω
  unfold robinLogGammaMeanWallPrefix
  rw [← h]
  congr 1
  apply walkPrefixExpectation_congr_on_admissible
  intro v hv
  by_cases hz : position v = 0
  · simp only [hz, ite_true, lt_irrefl, ite_false, add_zero, mul_one, m]
  · have hp : 0 < position v := lt_of_le_of_ne hv (Ne.symm hz)
    simp only [hz, hp, ite_false, ite_true, one_mul]
    exact (show robinLogGammaWalkWeight N α v ω = bulkLogGammaWalkWeight N v ω by
      simp only [robinLogGammaWalkWeight, robinRawWeight, bulkLogGammaWalkWeight, ite_eq_right hz]).trans
      (bulkLogGammaWalkWeight_eq_one_add_noise hN v ω)

private theorem walkConstrainedPrefix_toFinset (kind : WalkKind) (mean : Site → ℝ)
    (p q : Site) (marks : List Site) :
    walkConstrainedPrefix kind mean p q marks.toFinset =
      ∑ word : Fin (stepCount p q) → Bool,
        if position (endpoint p (List.ofFn word)) = position q ∧
            (∀ v ∈ marks, v ∈ (vertices p (List.ofFn word)).dropLast) then
          wordMass kind (position p) (List.ofFn word) * prefixWeight mean p (List.ofFn word)
        else 0 := by
  unfold walkConstrainedPrefix walkPrefixCoefficient
  refine Finset.sum_congr rfl fun word _ ↦ ?_
  have hmarks : marks.toFinset ⊆ (vertices p (List.ofFn word)).dropLast.toFinset ↔
      ∀ v ∈ marks, v ∈ (vertices p (List.ofFn word)).dropLast :=
    ⟨fun h v hv ↦ List.mem_toFinset.1 (h (List.mem_toFinset.2 hv)),
      fun h v hv ↦ List.mem_toFinset.2 (h v (List.mem_toFinset.1 hv))⟩
  simp only [hmarks]
  by_cases hd : ∀ v ∈ marks, v ∈ (vertices p (List.ofFn word)).dropLast
  · rw [ite_eq_left hd]
    by_cases he : position (endpoint p (List.ofFn word)) = position q
    · rw [ite_eq_left he, ite_eq_left ⟨he, hd⟩]
    · rw [ite_eq_right he, ite_eq_right (fun h ↦ he h.1)]
  · rw [ite_eq_right hd, ite_eq_right (fun h ↦ hd h.2)]

theorem walkConstrainedPrefix_one_eq_markedTransition (kind : WalkKind) {p q : Site}
    (hpq : time p ≤ time q) {marks : List Site}
    (horder : marks.Pairwise (fun u v ↦ time u < time v))
    (hwindow : ∀ v ∈ marks, time p ≤ time v ∧ time v < time q) :
    walkConstrainedPrefix kind (fun _ ↦ 1) p q marks.toFinset =
      walkMarkedTransition kind (time q - marks.foldl (fun _ v ↦ time v) (time p)).toNat
        (position p) (position q) (relativeMarks (time p) marks) := by
  rw [walkConstrainedPrefix_toFinset, walkMarkedTransition_eq_sum_departureMarks kind hpq horder hwindow]
  simp only [prefixWeight_const, one_pow, mul_one]

theorem walkConstrainedPrefix_wall_eq_markedTransition (m : ℝ) {p q : Site}
    (hpq : time p ≤ time q) {marks : List Site}
    (horder : marks.Pairwise (fun u v ↦ time u < time v))
    (hwindow : ∀ v ∈ marks, time p ≤ time v ∧ time v < time q) :
    walkConstrainedPrefix .reflected (fun v ↦ if position v = 0 then m else 1) p q marks.toFinset =
      reflectedMarkedTransition m (time q - marks.foldl (fun _ v ↦ time v) (time p)).toNat
        (position p) (position q) (relativeMarks (time p) marks) := by
  rw [walkConstrainedPrefix_toFinset, reflectedMarkedTransition_eq_sum_departureMarks m hpq horder hwindow]

/-- Each intermediate mark is at a bulk site with arrival multiplier
`√N / 2`. The terminal multiplier covers both bulk and Robin wall endpoints. -/
@[expose] noncomputable def normalizedWalkLegProduct (N : ℕ) (terminalFactor : ℝ)
    (kernel : ℕ → ℤ → ℤ → ℝ) (n : ℕ) (i j : ℤ) (marks : List (ℕ × ℤ)) : ℝ :=
  terminalFactor * (sqrt N / 2) ^ marks.length * walkLegProduct kernel n j i marks

theorem normalizedWalkLegProduct_cons (N : ℕ) (terminalFactor : ℝ) (kernel : ℕ → ℤ → ℤ → ℝ)
    (n d : ℕ) (i z j : ℤ) (marks : List (ℕ × ℤ)) :
    normalizedWalkLegProduct N terminalFactor kernel n i j ((d, z) :: marks) =
      ((sqrt N / 2) * kernel d i z) * normalizedWalkLegProduct N terminalFactor kernel n z j marks := by
  simp only [normalizedWalkLegProduct, List.length_cons, walkLegProduct, pow_succ]
  ring

theorem scaled_normalizedWalkLegProduct_eq_noise_coefficients {N : ℕ} (hN : 0 < N)
    (terminalFactor : ℝ) (kernel : ℕ → ℤ → ℤ → ℝ) (n : ℕ) (i j : ℤ) (marks : List (ℕ × ℤ)) :
    (noiseCellCoefficient N) ^ marks.length * normalizedWalkLegProduct N terminalFactor kernel n i j marks =
      terminalFactor * (bulkWalkNoiseCoefficient N) ^ marks.length * walkLegProduct kernel n j i marks := by
  rw [normalizedWalkLegProduct, ← noiseCellCoefficient_mul_bulk_endpoint hN, mul_pow]
  ring

/-- Sorting by time recovers an ordered tuple from a site set with distinct
times. -/
theorem exists_ordered_siteTuple_of_injOn_time (M : Finset Site) {k : ℕ} (hcard : M.card = k)
    (hinj : Set.InjOn time M) :
    ∃ p : Fin k → Site, StrictMono (fun j ↦ time (p j)) ∧ Finset.univ.image p = M := by
  classical
  let e := (M.image time).orderIsoOfFin ((Finset.card_image_of_injOn hinj).trans hcard)
  have hex (j : Fin k) : ∃ v ∈ M, time v = (e j : ℤ) := Finset.mem_image.1 (e j).property
  let p (j : Fin k) := Classical.choose (hex j)
  have hp (j : Fin k) : p j ∈ M ∧ time (p j) = (e j : ℤ) := Classical.choose_spec (hex j)
  refine ⟨p, fun j l hjl ↦ ?_, Finset.ext fun v ↦ ⟨?_, ?_⟩⟩
  · change time (p j) < time (p l)
    rw [(hp j).2, (hp l).2]
    exact e.strictMono hjl
  · rintro hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hv
    exact (hp j).1
  · intro hv
    let w : ↥(M.image time) := ⟨time v, Finset.mem_image_of_mem time hv⟩
    refine Finset.mem_image.2 ⟨e.symm w, Finset.mem_univ _, ?_⟩
    apply hinj (hp (e.symm w)).1 hv
    rw [(hp (e.symm w)).2, e.apply_symm_apply]

theorem injOn_time_departures (p : Site) (word : List Bool) :
    Set.InjOn time ((vertices p word).dropLast.toFinset : Set Site) := by
  intro u hu v hv ht
  obtain ⟨d, hd, hdu⟩ := mem_departures_iff_take.mp (List.mem_toFinset.1 hu)
  obtain ⟨e, he, hev⟩ := mem_departures_iff_take.mp (List.mem_toFinset.1 hv)
  have htU := time_endpoint p (word.take d)
  have htV := time_endpoint p (word.take e)
  rw [hdu, List.length_take, min_eq_left hd.le] at htU
  rw [hev, List.length_take, min_eq_left he.le] at htV
  have hde : d = e := by omega
  rw [hde] at hdu
  exact hdu.symm.trans hev

/-- A nonzero constrained coefficient has distinct departure times in the
half-open time window of the prefix. -/
theorem valid_departureMarks_of_walkConstrainedPrefix_ne_zero (kind : WalkKind)
    (mean : Site → ℝ) {p q : Site} (hpq : time p ≤ time q) (M : Finset Site)
    (hM : walkConstrainedPrefix kind mean p q M ≠ 0) :
    Set.InjOn time M ∧ ∀ v ∈ M, time p ≤ time v ∧ time v < time q := by
  have hsome : ∃ word : Fin (stepCount p q) → Bool, M ⊆ (vertices p (List.ofFn word)).dropLast.toFinset := by
    by_contra! h
    apply hM
    simp only [walkConstrainedPrefix, ite_eq_right (h _), Finset.sum_const_zero]
  obtain ⟨word, hword⟩ := hsome
  refine ⟨(injOn_time_departures p (List.ofFn word)).mono hword, fun v hv ↦ ?_⟩
  have hd := List.mem_toFinset.1 (hword hv)
  have ht := time_lt_of_mem_departures hd
  rw [time_endpoint, List.length_ofFn, time_add_stepCount hpq] at ht
  exact ⟨time_le_of_mem_vertices ((List.dropLast_sublist _).subset hd), ht⟩

end HalfSpaceKPZ.Polymer
