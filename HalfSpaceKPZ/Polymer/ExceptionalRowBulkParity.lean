module

public import HalfSpaceKPZ.Polymer.ExceptionalRowDeparture
public import HalfSpaceKPZ.Polymer.PolymerWindowMoments
import HalfSpaceKPZ.Polymer.WalkTerminal

/-! # Bulk polymer kernels at both departure parities -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The normalization at arbitrary parity agrees with the manuscript's
`N^(stepCount/2+1)` whenever both endpoints are even. -/
theorem scaledSitePartition_sqrt_eq_normalized_full (N : ℕ) (α : ℝ)
    (p q : EvenSite) (hpq : time p ≤ time q) (ω : Environment) :
    scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) p q =
      normalizedLogGammaPartition N .full α p q ω := by
  obtain ⟨k, hk⟩ := even_stepCount p q hpq
  have hlen : stepCount p q + 2 = 2 * (k + 1) := by omega
  have hhalf : stepCount p q / 2 = k := by omega
  unfold scaledSitePartition normalizedLogGammaPartition
  rw [hlen, hhalf, pow_mul, sq_sqrt (Nat.cast_nonneg N)]

/-- On an odd source site the normalized first-step factor is `√N w(p)`,
one half the mean-one ordinary bulk weight. -/
theorem scaledSitePartition_eq_first_step {R : Type*} [CommSemiring R]
    (a : R) (w : Site → R) {p q : Site} (hpq : 0 < stepCount p q) :
    scaledSitePartition a w p q =
      a * w p * (scaledSitePartition a w (step p true) q +
        scaledSitePartition a w (step p false) q) := by
  unfold scaledSitePartition
  have htrue := stepCount_step_of_pos hpq true
  have hfalse := stepCount_step_of_pos hpq false
  have hcount : stepCount (step p false) q = stepCount (step p true) q := by omega
  have hpow : stepCount p q + 2 = stepCount (step p true) q + 2 + 1 := by omega
  rw [partition_eq_first_step w hpq, hcount, hpow, pow_succ]
  simp only [mul_add]
  ac_rfl

/-- The terminal correction identity for the actual full-space environment
also holds when the source and terminal have different parities. -/
theorem scaledSitePartition_sqrt_eq_bulkPrefix (N : ℕ) {p q : Site}
    (hpq : time p ≤ time q) (ω : Environment) :
    scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) p q =
      bulkLogGammaPrefix .full N p q ω * bulkLogGammaWalkWeight N q ω := by
  unfold scaledSitePartition bulkLogGammaPrefix bulkLogGammaWalkWeight
  rw [walkPrefixExpectation_eq_prefixPartition _ hpq (by trivial)]
  simp only [forcedDeparture, ite_false,
    admissiblePosition, ite_true]
  exact rescaled_partition_eq_walkPrefix_mul_end (bulkWeight ω) (fun _ ↦ 1/2)
    (fun _ ↦ 2 * sqrt (N : ℝ)) p q (sqrt (N : ℝ)) (sqrt (N : ℝ)/2)
    (fun _ ↦ by ring) (by ring)

theorem measurable_scaledSitePartition_full (N : ℕ) (p q : Site) :
    Measurable (fun ω ↦ scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) p q) := by
  unfold scaledSitePartition partition
  refine (Finset.measurable_fun_sum _ fun word _ ↦ ?_).const_mul _
  split_ifs
  · unfold pathWeight
    generalize vertices p (List.ofFn word) = L
    simpa only [List.map_map, Function.comp_def] using
      (List.measurable_fun_prod (L.map (fun v ω ↦ bulkWeight ω v)) fun f hf ↦ by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
        exact measurable_environment_bulkWeight v)
  · exact measurable_const

/-- The full-space inclusive kernel has a uniform second moment throughout a
compact positive duration window for all source and terminal parities. -/
theorem eventually_scaledSitePartition_full_sq_le {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ p q : Site,
      time p ≤ time q → τ * N ≤ (stepCount p q : ℝ) → (stepCount p q : ℝ) ≤ T * N →
      let μ := environmentLaw (latticeTheta N)
      let P (ω : Environment) := scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) p q
      Integrable (fun ω ↦ P ω ^ 2) μ ∧ (∫ ω, P ω ^ 2 ∂μ) ≤ K := by
  obtain ⟨A, hA, hbulk⟩ := bulkLogGammaPrefix_moments_uniform hτ hT
  let s (N : ℕ) := sqrt (N : ℝ)
  have hs : Tendsto s atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨2 * A, by positivity, ?_⟩
  filter_upwards [hbulk, hs.eventually_ge_atTop 1] with N hB hN
  intro p q hpq hlow hhigh μ P
  let X := bulkLogGammaWalkWeight N
  let U := bulkLogGammaPrefix .full N p q
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hXm := measurable_bulkLogGammaWalkWeight N
  have hXi : iIndepFun X μ := iIndepFun_bulkLogGammaWalkWeight hθ
  have hProd := memLp_walkPrefix_mul_terminal X hXi hXm
    (fun v ↦ (bulkLogGammaWalkWeight_moments hN v).1)
    (fun v ↦ (bulkLogGammaWalkWeight_moments hN v).2.1) .full p q
  have he ω : P ω = U ω * X q ω := scaledSitePartition_sqrt_eq_bulkPrefix N hpq ω
  have hP : MemLp P 2 μ := by
    refine (hProd.const_mul (s N / 2)).ae_eq (Eventually.of_forall fun ω ↦ ?_)
    rw [he ω]
    unfold U bulkLogGammaPrefix
    dsimp [s, X]
    ring
  refine ⟨hP.integrable_sq, ?_⟩
  have hUm : Measurable U := (measurable_walkPrefix _ hXm .full p q).const_mul _
  have hInd : U ⟂ᵢ[μ] X q := ((indepFun_terminal_walkPrefix X hXi hXm .full p q).comp
    measurable_id (measurable_id.const_mul (s N / 2))).symm
  simp_rw [he, mul_pow]
  have hbase := (hB p q hpq hlow hhigh .full (by intro h; cases h)).1
  have hprodEq := (hInd.comp ((measurable_id : Measurable (id : ℝ → ℝ)).pow_const 2)
    ((measurable_id : Measurable (id : ℝ → ℝ)).pow_const 2)).integral_mul_eq_mul_integral
    (hUm.pow_const 2).aestronglyMeasurable ((hXm q).pow_const 2).aestronglyMeasurable
  change (∫ ω, U ω^2 * X q ω^2 ∂μ) =
    (∫ ω, U ω^2 ∂μ) * (∫ ω, X q ω^2 ∂μ) at hprodEq
  rw [hprodEq]
  have hq := (bulkLogGammaWalkWeight_moments hN q).2.2.2
  change (∫ ω, X q ω ^ 2 ∂μ) = 1 + 1 / (2 * s N - 1) at hq
  rw [hq, mul_comm 2 A]
  exact mul_le_mul hbase (by have := div_le_self zero_le_one (show 1 ≤ 2 * s N - 1 by linarith); linarith)
    (add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))) hA


private theorem partition_eq_of_eqOn_later {R : Type*} [CommSemiring R]
    {u v : Site → R} {p q : Site} (h : ∀ z, time p ≤ time z → u z = v z) :
    partition u p q = partition v p q := by
  unfold partition
  apply Finset.sum_congr rfl
  intro f _
  split_ifs
  · unfold pathWeight
    congr 1
    exact List.map_congr_left fun z hz ↦ h z (time_le_of_mem_vertices hz)
  · rfl

/-- Both successor kernels use only weights strictly after the source time.
Their average is independent of the site's own normalized weight. -/
theorem indepFun_bulkLogGammaWalkWeight_successorAverage (N : ℕ) (p q : Site) :
    bulkLogGammaWalkWeight N p ⟂ᵢ[environmentLaw (latticeTheta N)]
      (fun ω ↦ (scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) (step p true) q +
          scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) (step p false) q) / 2) := by
  classical
  let μ := environmentLaw (latticeTheta N)
  let S : Set Site := {p}
  let T : Set Site := {v | time p < time v}
  have hST : Disjoint S T := by
    refine Set.disjoint_left.mpr fun v hv h ↦ ?_
    have hEq : v = p := hv
    subst v
    exact (lt_irrefl (time p)) h
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hI : iIndepFun (fun v ω ↦ bulkWeight ω v) μ :=
    (iIndepFun_environment_coordinates hθ).precomp
      (Sum.inl_injective : Function.Injective (Sum.inl : Site → Site ⊕ ℤ))
  have hind := hI.indepFun_set S T hST measurable_environment_bulkWeight
  let X (u : S → ℝ) := (2 * sqrt (N : ℝ)) * u ⟨p, rfl⟩
  let w (u : T → ℝ) (v : Site) := if hv : v ∈ T then u ⟨v, hv⟩ else 0
  let K (u : T → ℝ) (b : Bool) := scaledSitePartition (sqrt (N : ℝ)) (w u) (step p b) q
  have hX : Measurable X := (measurable_pi_apply _).const_mul _
  have hK (b : Bool) : Measurable (fun u ↦ K u b) := by
    unfold K scaledSitePartition partition
    refine (Finset.measurable_fun_sum _ fun word _ ↦ ?_).const_mul _
    split_ifs
    · unfold pathWeight
      let L := vertices (step p b) (List.ofFn word)
      change Measurable (fun u ↦ (L.map (w u)).prod)
      simpa only [List.map_map, Function.comp_def] using
        (List.measurable_fun_prod (L.map (fun v u ↦ w u v)) fun f hf ↦ by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
          unfold w
          split_ifs
          · exact measurable_pi_apply _
          · exact measurable_const)
    · exact measurable_const
  have hEq (ω : Environment) (b : Bool) : K (fun v : T ↦ bulkWeight ω v) b =
      scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) (step p b) q := by
    unfold K scaledSitePartition
    congr 1
    apply partition_eq_of_eqOn_later
    intro z hz
    rw [time_step] at hz
    exact dite_eq_left (show z ∈ T from by change time p < time z; omega)
  have h := hind.comp hX (((hK true).add (hK false)).div_const 2)
  change (fun ω ↦ (2 * sqrt (N : ℝ)) * bulkWeight ω p) ⟂ᵢ[μ] _
  simpa only [Function.comp_def, Pi.add_apply, hEq, X] using h


private def advanceToEven (p : Site) (b : Bool) : EvenSite :=
  if h : Even (position p) then ⟨p, h⟩ else
    ⟨step p b, by
      rw [position_step]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        rw [Int.even_iff] at h ⊢ <;> omega⟩

private theorem tendsto_scaled_advanceToEven {p : ℕ → Site} {a : SpaceTime}
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a)) (b : Bool) :
    Tendsto (fun N ↦ scaledWalkSite N (advanceToEven (p N) b)) atTop (𝓝 a) := by
  have hspace : Tendsto (fun N : ℕ ↦ 1 / sqrt (N : ℝ)) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  have htime : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 1
  have h : Tendsto (fun N ↦ scaledWalkSite N (step (p N) b)) atTop (𝓝 a) := by
    have hp₁ := (continuous_fst.tendsto a).comp hp
    have hp₂ := (continuous_snd.tendsto a).comp hp
    have hstep₁ : Tendsto (fun N ↦ (position (step (p N) b) : ℝ) / sqrt (N : ℝ))
        atTop (𝓝 a.1) := by
      cases b
      · convert hp₁.sub hspace using 1
        · funext N
          simp [scaledWalkSite, position_step, sub_eq_add_neg, add_div, neg_div]
        · simp
      · convert hp₁.add hspace using 1
        · funext N
          simp [scaledWalkSite, position_step, Int.cast_add, add_div]
        · simp
    have hstep₂ : Tendsto (fun N ↦ (time (step (p N) b) : ℝ) / N)
        atTop (𝓝 a.2) := by
      convert hp₂.add htime using 1
      · funext N
        simp [scaledWalkSite, time_step, Int.cast_add, add_div]
      · simp
    exact hstep₁.prodMk_nhds hstep₂
  rw [tendsto_def] at hp h ⊢
  intro U hU
  filter_upwards [hp U hU, h U hU] with N h₀ h₁
  change scaledWalkSite N (advanceToEven (p N) b) ∈ U
  by_cases he : Even (position (p N))
  · simpa only [advanceToEven, dite_eq_left he] using (show scaledWalkSite N (p N) ∈ U from h₀)
  · simpa only [advanceToEven, dite_eq_right he] using (show scaledWalkSite N (step (p N) b) ∈ U from h₁)

private theorem integral_sq_bulkLogGammaWalkWeight_sub_one {N : ℕ}
    (hN : 1 ≤ sqrt (N : ℝ)) (p : Site) :
    Integrable (fun ω ↦ (bulkLogGammaWalkWeight N p ω - 1)^2)
      (environmentLaw (latticeTheta N)) ∧
      (∫ ω, (bulkLogGammaWalkWeight N p ω - 1)^2 ∂environmentLaw (latticeTheta N)) =
        1 / (2 * sqrt (N : ℝ) - 1) := by
  obtain ⟨hi, hsq, h₁, h₂⟩ := bulkLogGammaWalkWeight_moments hN p
  have hLp := (memLp_two_iff_integrable_sq
    (measurable_bulkLogGammaWalkWeight N p).aestronglyMeasurable).mpr hsq
  refine ⟨(hLp.sub (memLp_const 1)).integrable_sq, ?_⟩
  simpa only [one_mul, one_pow, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
    integral_scaled_meanOne_sub_one_sq hi hsq h₁ h₂ 1

/-- All source parities give the same joint full-space continuum limit
at even terminal lattice endpoints. -/
theorem tendstoInDistribution_scaledSitePartition_full {J : Type*} [Fintype J]
    (p : J → ℕ → Site) (q : J → ℕ → EvenSite) (a b : J → SpaceTime)
    (hab : ∀ j, (a j).2 < (b j).2)
    (hp : ∀ j, Tendsto (fun N ↦ scaledWalkSite N (p j N)) atTop (𝓝 (a j)))
    (hq : ∀ j, Tendsto (fun N ↦ scaledWalkSite N (q j N)) atTop (𝓝 (b j))) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ WithLp.toLp 2 (fun j ↦
        scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) (p j N) (q j N))) atTop
      (fun ω ↦ WithLp.toLp 2 (fun j ↦
        fullSHEKernel (a j).2 (a j).1 (b j).2 (b j).1 (hab j) ω))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  let d (z : J × Bool) : WalkLimitInput :=
    ⟨.full, 0, (fun N ↦ advanceToEven (p z.1 N) z.2), q z.1, a z.1, b z.1, hab z.1,
      tendsto_scaled_advanceToEven (hp z.1) z.2, hq z.1, Or.inl rfl, Or.inl rfl,
      Eventually.of_forall fun _ ↦ ⟨Or.inl rfl, Or.inl rfl⟩⟩
  let U (N : ℕ) (j : J) (u : Bool) (ω : Environment) :=
    scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) (advanceToEven (p j N) u) (q j N)
  let A (N : ℕ) (ω : Environment) :=
    WithLp.toLp 2 (fun j ↦ (U N j true ω + U N j false ω) / 2)
  let B (N : ℕ) (ω : Environment) :=
    WithLp.toLp 2 (fun j ↦ scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) (p j N) (q j N))
  let L (ω : NoiseTests → ℝ) := WithLp.toLp 2 (fun j ↦
    fullSHEKernel (a j).2 (a j).1 (b j).2 (b j).1 (hab j) ω)
  let F (w : PiLp 2 (fun _ : J × Bool ↦ ℝ)) :=
    WithLp.toLp 2 (fun j ↦ (w (j,true) + w (j,false)) / 2)
  have hF : Continuous F := (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).comp
    (continuous_pi fun j ↦ ((PiLp.continuous_apply 2 _ (j,true)).add
      (PiLp.continuous_apply 2 _ (j,false))).div_const 2)
  have hJ := (tendstoInDistribution_jointLogGammaPolymer d).continuous_comp (g := F) hF
  have htimes (j : J) (u : Bool) :
      ∀ᶠ N in atTop, time (advanceToEven (p j N) u) ≤ time (q j N) := by
    have ha := (continuous_snd.tendsto (a j)).comp (tendsto_scaled_advanceToEven (hp j) u)
    have hb := (continuous_snd.tendsto (b j)).comp (hq j)
    exact (eventually_stepCount_diffusive (hab j) ha hb).mono fun _ h ↦ h.1
  have hlimit : (F ∘ fun ω ↦ WithLp.toLp 2 (fun i ↦ (d i).she ω)) = L := by
    funext ω
    apply congrArg (WithLp.toLp 2)
    funext j
    change (((d (j,true)).she ω) + ((d (j,false)).she ω)) / 2 = _
    rw [(d (j,true)).she_full rfl, (d (j,false)).she_full rfl]
    ring
  rw [hlimit] at hJ
  have hA : TendstoInDistribution A atTop L
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
    apply tendstoInDistribution_of_eventuallyEq hJ
    · exact fun N ↦ ((MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
        (Measurable.of_eval fun j ↦ ((measurable_scaledSitePartition_full N _ _).add
          (measurable_scaledSitePartition_full N _ _)).div_const _)).aemeasurable
    · filter_upwards [eventually_all.mpr (fun z : J × Bool ↦ htimes z.1 z.2)] with N hN
      funext ω
      apply congrArg (WithLp.toLp 2)
      funext j
      change (_ + _) / 2 = (U N j true ω + U N j false ω) / 2
      dsimp only [U]
      rw [scaledSitePartition_sqrt_eq_normalized_full N 0 _ _ (hN (j,true)),
        scaledSitePartition_sqrt_eq_normalized_full N 0 _ _ (hN (j,false))]
  have hB (N : ℕ) : AEMeasurable (B N) (environmentLaw (latticeTheta N)) :=
    ((MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp (Measurable.of_eval fun j ↦
      measurable_scaledSitePartition_full N (p j N) (q j N))).aemeasurable
  have hdata (j : J) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      let μ := environmentLaw (latticeTheta N)
      let k ω := scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) (p j N) (q j N)
      let m ω := (U N j true ω + U N j false ω) / 2
      Integrable (fun ω ↦ (k ω - m ω)^2) μ ∧
      (∫ ω, (k ω - m ω)^2 ∂μ) ≤ K / (2 * sqrt (N : ℝ) - 1) := by
    let τ := ((b j).2 - (a j).2) / 2
    let T := (b j).2 - (a j).2 + 1
    have hτ : 0 < τ := half_pos (sub_pos.2 (hab j))
    have hT : 0 < T := by have := hab j; dsimp [T]; linarith
    obtain ⟨K, hK, hmom⟩ := eventually_scaledSitePartition_full_sq_le hτ hT
    refine ⟨K, hK, ?_⟩
    have hw (u : Bool) := eventually_stepCount_diffusive (hab j)
      ((continuous_snd.tendsto (a j)).comp (tendsto_scaled_advanceToEven (hp j) u))
      ((continuous_snd.tendsto (b j)).comp (hq j))
    have hw₀ := eventually_stepCount_diffusive (hab j)
      ((continuous_snd.tendsto (a j)).comp (hp j)) ((continuous_snd.tendsto (b j)).comp (hq j))
    have hs : Tendsto (fun N : ℕ ↦ sqrt (N : ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hw true, hw false, hw₀, hmom, hs.eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℕ)] with N ht hf h₀ hmom hN hN₀
    intro μ k m
    by_cases he : Even (position (p j N))
    · have hm : m = k := by
        funext ω
        unfold m U k advanceToEven
        simp only [dite_eq_left he]
        ring
      simp only [hm, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
      exact ⟨integrable_zero _ _ _, div_nonneg hK (by linarith)⟩
    · have hm ω : m ω =
          (scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) (step (p j N) true) (q j N) +
           scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) (step (p j N) false) (q j N)) / 2 := by
        unfold m U advanceToEven
        rw [dite_eq_right he, dite_eq_right he]
      have hcount : 0 < stepCount (p j N) (q j N) := by
        have hpos : 0 < τ * (N : ℝ) := mul_pos hτ (by exact_mod_cast hN₀)
        exact_mod_cast hpos.trans_le h₀.2.1
      have hk ω : k ω = bulkLogGammaWalkWeight N (p j N) ω * m ω := by
        rw [hm ω, bulkLogGammaWalkWeight]
        unfold k
        rw [scaledSitePartition_eq_first_step _ _ hcount]
        ring
      have htest (u : Bool) (hu :
          time (advanceToEven (p j N) u) ≤ time (q j N) ∧
          τ * N ≤ (stepCount (advanceToEven (p j N) u) (q j N) : ℝ) ∧
          (stepCount (advanceToEven (p j N) u) (q j N) : ℝ) ≤ T * N) :=
        hmom _ _ hu.1 hu.2.1 hu.2.2
      obtain ⟨hi₁, h₁⟩ := htest true ht
      obtain ⟨hi₂, h₂⟩ := htest false hf
      have hmeas (u : Bool) : Measurable (U N j u) := measurable_scaledSitePartition_full N _ _
      have hM : Measurable m := ((hmeas true).add (hmeas false)).div_const _
      have hm₁ : MemLp (U N j true) 2 μ :=
        (memLp_two_iff_integrable_sq (hmeas true).aestronglyMeasurable).mpr hi₁
      have hm₂ : MemLp (U N j false) 2 μ :=
        (memLp_two_iff_integrable_sq (hmeas false).aestronglyMeasurable).mpr hi₂
      have hmLp : MemLp m 2 μ := by
        convert (hm₁.add hm₂).const_mul (1/2 : ℝ) using 1
        funext ω
        simp only [m, Pi.add_apply]
        ring
      have hmBound : (∫ ω, m ω ^ 2 ∂μ) ≤ K := by
        have hle : (∫ ω, m ω ^ 2 ∂μ) ≤
            ∫ ω, (U N j true ω ^ 2 + U N j false ω ^ 2) / 2 ∂μ :=
          integral_mono hmLp.integrable_sq ((hi₁.add hi₂).div_const 2) fun ω ↦ by
            unfold m
            nlinarith [sq_nonneg (U N j true ω - U N j false ω)]
        exact hle.trans (by rw [integral_div, integral_add hi₁ hi₂]; linarith)
      have hind : bulkLogGammaWalkWeight N (p j N) ⟂ᵢ[μ] m := by
        rw [funext hm]
        exact indepFun_bulkLogGammaWalkWeight_successorAverage N _ _
      obtain ⟨hi, hval⟩ := integral_sq_bulkLogGammaWalkWeight_sub_one hN (p j N)
      have hXm := measurable_bulkLogGammaWalkWeight N (p j N)
      have hdiff ω : (k ω - m ω)^2 = (bulkLogGammaWalkWeight N (p j N) ω - 1)^2 * m ω^2 := by
        rw [hk ω]
        ring
      refine ⟨?_, ?_⟩
      · simp_rw [hdiff]
        have hIndSq := hind.comp ((measurable_id.sub_const 1).pow_const 2) (measurable_id.pow_const 2)
        exact IndepFun.integrable_mul hIndSq hi hmLp.integrable_sq
      · simp_rw [hk]
        rw [integral_independent_terminal_correction_sq hind hXm hM, hval, div_mul_eq_mul_div,
          one_mul]
        exact div_le_div_of_nonneg_right hmBound (by linarith)
  let K (j : J) := (hdata j).choose
  have hAll (j : J) := (hdata j).choose_spec.2
  have hSq (N : ℕ) (ω : Environment) : ‖B N ω - A N ω‖^2 =
      ∑ j, (scaledSitePartition (sqrt (N : ℝ)) (bulkWeight ω) (p j N) (q j N) -
          (U N j true ω + U N j false ω) / 2)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rfl
  refine tendstoInDistribution_of_integral_sq_norm_sub (X := A) (Y := B) hA hB ?_ ?_
  · filter_upwards [eventually_all.mpr hAll] with N hN
    simp_rw [hSq]
    exact integrable_finsetSum _ fun j _ ↦ (hN j).1
  · have hs : Tendsto (fun N : ℕ ↦ sqrt (N : ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hlarge : Tendsto (fun N : ℕ ↦ 2 * sqrt (N : ℝ) - 1) atTop atTop := by
      apply tendsto_atTop.2
      intro z
      filter_upwards [hs.eventually_ge_atTop ((z + 1)/2)] with N hN
      linarith
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      (hlarge.const_div_atTop (∑ j, K j))
    filter_upwards [eventually_all.mpr hAll] with N hN
    simp_rw [hSq]
    rw [integral_finsetSum _ (fun j _ ↦ (hN j).1), Finset.sum_div]
    exact Finset.sum_le_sum fun j _ ↦ (hN j).2

end HalfSpaceKPZ.Polymer
