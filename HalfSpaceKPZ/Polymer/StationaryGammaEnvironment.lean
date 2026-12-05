module

public import HalfSpaceKPZ.Polymer.StationaryGammaSlice

/-! # Independent fresh draws from the lattice environment -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- The bulk sites at the next time, listed from the wall outwards. -/
@[expose] def stationaryGammaBulkSite (t n : ℕ) : Site :=
  ((t / 2 : ℕ) + (n : ℤ) + 1 + (t % 2 : ℕ), (t / 2 : ℕ) - (n : ℤ))

theorem time_stationaryGammaBulkSite (t n : ℕ) :
    time (stationaryGammaBulkSite t n) = (t : ℤ) + 1 := by
  have ht : (↑(t % 2) : ℤ) + 2 * ↑(t / 2) = t := by
    exact_mod_cast Nat.mod_add_div t 2
  unfold time stationaryGammaBulkSite
  dsimp
  omega

theorem stationaryGammaBulkSite_below_wall (t n : ℕ) :
    (stationaryGammaBulkSite t n).2 < (stationaryGammaBulkSite t n).1 := by
  unfold stationaryGammaBulkSite
  dsimp
  omega

/-- On an odd old slice the new diagonal index is the actual wall site.
On an even old slice, a distinct negative-time diagonal supplies an unused
draw, which makes the two source product laws uniform in time. -/
@[expose] def stationaryGammaDiagonalIndex (t : ℕ) : ℤ :=
  if t % 2 = 1 then (t / 2 : ℕ) + (1 : ℤ) else -((t : ℤ) + 1)

private theorem stationaryGammaDiagonalIndex_injective :
    Function.Injective stationaryGammaDiagonalIndex := by
  intro t u h
  unfold stationaryGammaDiagonalIndex at h
  by_cases ht : t % 2 = 1 <;> by_cases hu : u % 2 = 1 <;> simp only [ht, hu, ite_true, ite_false] at h <;>
    omega

private def stationaryGammaFreshCoordinate (q : ℕ × (ℕ ⊕ Unit)) : Site ⊕ ℤ :=
  match q.2 with
  | .inl n => .inl (stationaryGammaBulkSite q.1 n)
  | .inr _ => .inr (stationaryGammaDiagonalIndex q.1)

private theorem stationaryGammaFreshCoordinate_injective :
    Function.Injective stationaryGammaFreshCoordinate := by
  rintro ⟨t, n | i⟩ ⟨u, m | j⟩ h
  · have hs : stationaryGammaBulkSite t n = stationaryGammaBulkSite u m := Sum.inl.inj h
    have ht := congrArg time hs
    rw [time_stationaryGammaBulkSite, time_stationaryGammaBulkSite] at ht
    have htu : t = u := by omega
    subst u
    have hn := congrArg Prod.fst hs
    change (↑(t / 2) : ℤ) + n + 1 + ↑(t % 2) =
      (↑(t / 2) : ℤ) + m + 1 + ↑(t % 2) at hn
    have hnm : n = m := by omega
    subst m
    rfl
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · have htu : t = u := stationaryGammaDiagonalIndex_injective (Sum.inr.inj h)
    subst u
    cases i
    cases j
    rfl

/-- Read each new reciprocal bulk or wall weight from the actual log-gamma
environment. -/
@[expose] noncomputable def stationaryEnvironmentFresh (θ α : ℝ) (t : ℕ)
    (ω : Environment) : (ℕ ⊕ Unit) → ℝ
  | .inl n => (bulkWeight ω (stationaryGammaBulkSite t n))⁻¹
  | .inr _ => (boundaryWeight θ α ω (stationaryGammaDiagonalIndex t))⁻¹

theorem measurable_stationaryEnvironmentFresh_apply (θ α : ℝ) (t : ℕ) (i : ℕ ⊕ Unit) :
    Measurable (fun ω ↦ stationaryEnvironmentFresh θ α t ω i) := by
  cases i with
  | inl n => exact measurable_inv.comp (measurable_environment_bulkWeight (stationaryGammaBulkSite t n))
  | inr _ =>
    exact measurable_inv.comp (measurable_environment_boundaryWeight θ α (stationaryGammaDiagonalIndex t))

/-- Every bulk and diagonal draw of the stationary update is independent
of the draws at different time-site labels. -/
theorem map_stationaryEnvironmentFresh {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ + α) :
    (environmentLaw θ).map (fun ω (p : ℕ × (ℕ ⊕ Unit)) ↦ stationaryEnvironmentFresh θ α p.1 ω p.2) =
      Measure.infinitePi (fun p : ℕ × (ℕ ⊕ Unit) ↦ stationaryGammaFreshLaw (θ - α) (θ + α) p.2) := by
  let f (p : ℕ × (ℕ ⊕ Unit)) (ω : Environment) :=
    stationaryEnvironmentFresh θ α p.1 ω p.2
  have hin := (iIndepFun_environment_weights hθ α).precomp stationaryGammaFreshCoordinate_injective
  have hrec := hin.comp (fun _ (x : ℝ) ↦ x⁻¹) (fun _ ↦ measurable_inv)
  have heq (p : ℕ × (ℕ ⊕ Unit)) : f p =
      (fun x : ℝ ↦ x⁻¹) ∘ (fun ω ↦ match stationaryGammaFreshCoordinate p with
        | .inl q => bulkWeight ω q
        | .inr j => boundaryWeight θ α ω j) := by
    rcases p with ⟨t, n | i⟩ <;> rfl
  have hindep : iIndepFun f (environmentLaw θ) := by
    rw [show f = _ from funext heq]
    exact hrec
  have hm (p : ℕ × (ℕ ⊕ Unit)) : Measurable (f p) :=
    measurable_stationaryEnvironmentFresh_apply θ α p.1 p.2
  change (environmentLaw θ).map (fun ω p ↦ f p ω) = _
  rw [hindep.map_fun_eq_infinitePi_map hm]
  congr 1
  funext p
  rcases p with ⟨t, n | i⟩
  · exact map_stationary_bulk_reciprocal (α := α) hθ (stationaryGammaBulkSite t n)
  · exact map_stationary_diagonal_reciprocal hθ hα (stationaryGammaDiagonalIndex t)

/-- The initial reciprocal ratios and the fresh draws at all later times. -/
abbrev StationaryGammaProcessInput := StationaryGammaEdge ⊕ (ℕ × (ℕ ⊕ Unit))

@[expose] noncomputable def stationaryGammaProcessInputLaw (a b : ℝ) :
    StationaryGammaProcessInput → Measure ℝ
  | .inl p => stationaryGammaEdgeLaw a b p
  | .inr p => stationaryGammaFreshLaw a b p.2

theorem isProbabilityMeasure_stationaryGammaProcessInputLaw {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (p : StationaryGammaProcessInput) :
    IsProbabilityMeasure (stationaryGammaProcessInputLaw a b p) := by
  rcases p with ⟨flag, n⟩ | ⟨t, n | n⟩
  · cases flag
    · exact isProbabilityMeasure_gammaMeasure ha zero_lt_one
    · exact isProbabilityMeasure_gammaMeasure hb zero_lt_one
  · exact isProbabilityMeasure_gammaMeasure (add_pos ha hb) zero_lt_one
  · exact isProbabilityMeasure_gammaMeasure hb zero_lt_one

/-- The reciprocal edge process started from the independent gamma ratios. -/
@[expose] noncomputable def stationaryGammaProcessSlice (x : StationaryGammaProcessInput → ℝ) :
    ℕ → StationaryGammaEdge → ℝ
  | 0 => fun p ↦ x (.inl p)
  | t + 1 => stationaryGammaSliceStep (decide (Odd t))
      (Sum.elim (stationaryGammaProcessSlice x t) (fun p ↦ x (.inr (t,p))))

theorem measurable_stationaryGammaProcessSlice (t : ℕ) :
    Measurable fun x ↦ stationaryGammaProcessSlice x t := by
  induction t with
  | zero => exact Measurable.of_eval fun _ ↦ measurable_pi_apply _
  | succ t iht =>
    change Measurable ((stationaryGammaSliceStep (decide (Odd t))) ∘ fun x ↦
      Sum.elim (stationaryGammaProcessSlice x t) (fun p ↦ x (.inr (t,p))))
    apply (measurable_stationaryGammaSliceStep _).comp
    apply Measurable.of_eval
    intro p
    cases p with
    | inl p => exact (measurable_pi_apply p).comp iht
    | inr p => exact measurable_pi_apply _

private theorem stationaryGammaProcessSlice_eq_of_past {x y : StationaryGammaProcessInput → ℝ}
    (h₀ : ∀ p, x (.inl p) = y (.inl p)) {t : ℕ}
    (ht : ∀ s < t, ∀ p, x (.inr (s,p)) = y (.inr (s,p))) :
    stationaryGammaProcessSlice x t = stationaryGammaProcessSlice y t := by
  induction t with
  | zero => exact funext h₀
  | succ t iht =>
    rw [stationaryGammaProcessSlice, stationaryGammaProcessSlice]
    have hp := iht (fun s hs p ↦ ht s (Nat.lt_succ_of_lt hs) p)
    rw [hp]
    exact congrArg _ (congrArg _ (funext (ht t (Nat.lt_succ_self _))))

/-- At every time the new draw is independent of the initial ratios and
all draws used to construct that slice. -/
theorem indepFun_stationaryGammaProcessSlice_fresh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℕ) :
    IndepFun (fun x ↦ stationaryGammaProcessSlice x t) (fun x p ↦ x (.inr (t,p)))
      (Measure.infinitePi (stationaryGammaProcessInputLaw a b)) := by
  classical
  let inst (p : StationaryGammaProcessInput) : IsProbabilityMeasure (stationaryGammaProcessInputLaw a b p) :=
    isProbabilityMeasure_stationaryGammaProcessInputLaw ha hb p
  let past : Set StationaryGammaProcessInput :=
    {q | match q with | .inl _ => True | .inr (s,_) => s < t}
  let current := Set.range (fun (p : ℕ ⊕ Unit) ↦ (Sum.inr (t,p) : StationaryGammaProcessInput))
  have hd : Disjoint past current := by
    rw [Set.disjoint_left]
    rintro _ hp ⟨p,rfl⟩
    exact (Nat.lt_irrefl t) hp
  have hi : iIndepFun (fun (p : StationaryGammaProcessInput) (x : StationaryGammaProcessInput → ℝ) ↦ x p)
      (Measure.infinitePi (stationaryGammaProcessInputLaw a b)) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hIndependent := iIndepFun.indepFun_set past current hd hi (fun i ↦ measurable_pi_apply i)
  let extend (x : past → ℝ) (p : StationaryGammaProcessInput) :=
    if hp : p ∈ past then x ⟨p,hp⟩ else 0
  let getCurrent (x : current → ℝ) (p : ℕ ⊕ Unit) := x ⟨.inr (t,p), p, rfl⟩
  have hExtend : Measurable extend := by
    apply Measurable.of_eval
    intro p
    by_cases hp : p ∈ past
    · simpa only [extend, dite_eq_left hp] using
        (measurable_pi_apply (⟨p,hp⟩ : past))
    · simp [extend, hp]
  have hCurrent : Measurable getCurrent := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hPast (x : StationaryGammaProcessInput → ℝ) :
      stationaryGammaProcessSlice x t =
        stationaryGammaProcessSlice (extend (fun q : past ↦ x q.val)) t := by
    apply stationaryGammaProcessSlice_eq_of_past
    · intro p
      simp only [extend, dite_eq_left (show Sum.inl p ∈ past from trivial)]
    · intro s hs p
      simp only [extend, dite_eq_left (show Sum.inr (s,p) ∈ past from hs)]
  rw [show (fun x ↦ stationaryGammaProcessSlice x t) = _ from funext hPast]
  exact hIndependent.comp ((measurable_stationaryGammaProcessSlice t).comp hExtend) hCurrent

/-- The stationary gamma product law holds at each time of the process
constructed from independent initial ratios and subsequent fresh draws. -/
theorem map_stationaryGammaProcessSlice {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℕ) :
    (Measure.infinitePi (stationaryGammaProcessInputLaw a b)).map
      (fun x ↦ stationaryGammaProcessSlice x t) =
        Measure.infinitePi (stationaryGammaEdgeLaw a b) := by
  let inst (p : StationaryGammaProcessInput) : IsProbabilityMeasure (stationaryGammaProcessInputLaw a b p) :=
    isProbabilityMeasure_stationaryGammaProcessInputLaw ha hb p
  apply map_stationaryGammaSlice_evolution ha hb
    (fun t x ↦ stationaryGammaProcessSlice x t) (fun t x p ↦ x (.inr (t,p)))
    measurable_stationaryGammaProcessSlice (fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    (indepFun_stationaryGammaProcessSlice_fresh ha hb)
  · exact Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective
  · intro s
    exact Measure.map_infinitePi_infinitePi_of_inj (fun p q h ↦ (Prod.mk.inj (Sum.inr.inj h)).2)
  · intro s x
    rfl

/-- An independently sampled initial ratio field and lattice environment. -/
abbrev StationaryGammaSample := (StationaryGammaEdge → ℝ) × Environment

@[expose] noncomputable def stationaryGammaSampleLaw (θ α : ℝ) : Measure StationaryGammaSample :=
  (Measure.infinitePi (stationaryGammaEdgeLaw (θ - α) (θ + α))).prod (environmentLaw θ)

@[expose] noncomputable def stationaryGammaSampleInput (θ α : ℝ) (z : StationaryGammaSample) :
    StationaryGammaProcessInput → ℝ :=
  Sum.elim z.1 (fun p ↦ stationaryEnvironmentFresh θ α p.1 z.2 p.2)

theorem measurable_stationaryGammaSampleInput (θ α : ℝ) :
    Measurable (stationaryGammaSampleInput θ α) := by
  apply Measurable.of_eval
  intro p
  cases p with
  | inl p => exact (measurable_pi_apply p).comp measurable_fst
  | inr p => exact (measurable_stationaryEnvironmentFresh_apply θ α p.1 p.2).comp measurable_snd

/-- The actual lattice environment and independent initial field realize all
the independent inputs of the stationary reciprocal ratio process. -/
theorem map_stationaryGammaSampleInput {θ α : ℝ} (ha : 0 < θ - α) (hb : 0 < θ + α) :
    (stationaryGammaSampleLaw θ α).map (stationaryGammaSampleInput θ α) =
      Measure.infinitePi (stationaryGammaProcessInputLaw (θ - α) (θ + α)) := by
  have hθ : 0 < θ := by linarith
  let inst (p : StationaryGammaProcessInput) :
      IsProbabilityMeasure (stationaryGammaProcessInputLaw (θ - α) (θ + α) p) :=
    isProbabilityMeasure_stationaryGammaProcessInputLaw ha hb p
  let _ := isProbabilityMeasure_environmentLaw hθ
  let instEdge (p : StationaryGammaEdge) :
      IsProbabilityMeasure (stationaryGammaEdgeLaw (θ - α) (θ + α) p) := inst (.inl p)
  let _ : IsProbabilityMeasure (stationaryGammaSampleLaw θ α) := by
    unfold stationaryGammaSampleLaw
    infer_instance
  let f (ω : Environment) (p : ℕ × (ℕ ⊕ Unit)) := stationaryEnvironmentFresh θ α p.1 ω p.2
  have hf : Measurable f := Measurable.of_eval fun _ ↦ measurable_stationaryEnvironmentFresh_apply _ _ _ _
  apply map_join_eq_infinitePi_of_indep _ Prod.fst (f ∘ Prod.snd) measurable_fst
    (hf.comp measurable_snd)
  · exact indepFun_prod measurable_id hf
  · simp [stationaryGammaSampleLaw, Measure.map_fst_prod, stationaryGammaProcessInputLaw]
  · rw [← Measure.map_map hf measurable_snd]
    simp only [stationaryGammaSampleLaw, Measure.map_snd_prod, measure_univ, one_smul]
    exact map_stationaryEnvironmentFresh hθ hb

/-- At every discrete time in the actual stationary environment all reciprocal
ratios have their initial independent product laws. -/
theorem map_stationaryGammaSampleSlice {θ α : ℝ} (ha : 0 < θ - α) (hb : 0 < θ + α) (t : ℕ) :
    (stationaryGammaSampleLaw θ α).map (fun z ↦ stationaryGammaProcessSlice
      (stationaryGammaSampleInput θ α z) t) =
        Measure.infinitePi (stationaryGammaEdgeLaw (θ - α) (θ + α)) := by
  change (stationaryGammaSampleLaw θ α).map
    ((fun x ↦ stationaryGammaProcessSlice x t) ∘ stationaryGammaSampleInput θ α) = _
  rw [← Measure.map_map (measurable_stationaryGammaProcessSlice t) (measurable_stationaryGammaSampleInput θ α),
    map_stationaryGammaSampleInput ha hb]
  exact map_stationaryGammaProcessSlice ha hb t

end HalfSpaceKPZ.Polymer
