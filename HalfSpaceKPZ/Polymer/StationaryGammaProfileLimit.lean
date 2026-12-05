module

public import HalfSpaceKPZ.Polymer.StationaryBrownianRow
public import HalfSpaceKPZ.Polymer.StationaryGammaMoments

/-! # The stationary gamma profile on the diffusive spatial mesh -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The discrete stationary shape, with admissible parameters in every row. -/
@[expose] noncomputable def stationaryDiffusiveTheta (α : ℝ) (N : ℕ) : ℝ :=
  max (|α|+1) (latticeTheta N)

private theorem stationaryDiffusiveTheta_bounds (α : ℝ) (N : ℕ) :
    1 ≤ stationaryDiffusiveTheta α N - α ∧ 1 ≤ stationaryDiffusiveTheta α N + α := by
  have h : |α|+1 ≤ stationaryDiffusiveTheta α N := le_max_left _ _
  exact ⟨by linarith [le_abs_self α], by linarith [neg_abs_le α]⟩

theorem eventually_stationaryDiffusiveTheta (α : ℝ) :
    stationaryDiffusiveTheta α =ᶠ[atTop] fun N ↦ latticeTheta N := by
  have h := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (|α|+1)
  filter_upwards [h] with N hN
  unfold stationaryDiffusiveTheta latticeTheta
  change |α|+1 ≤ sqrt (N : ℝ) at hN
  exact max_eq_right (by linarith)

/-- The initial edge-ratio marginal in a diffusive row. -/
@[expose] noncomputable def stationaryDiffusiveInitialLaw (α : ℝ) (N : ℕ) :
    Measure (StationaryGammaEdge → ℝ) :=
  let θ := stationaryDiffusiveTheta α N
  Measure.infinitePi (stationaryGammaEdgeLaw (θ-α) (θ+α))

instance (α : ℝ) (N : ℕ) : IsProbabilityMeasure (stationaryDiffusiveInitialLaw α N) := by
  let θ := stationaryDiffusiveTheta α N
  obtain ⟨ha,hb⟩ := stationaryDiffusiveTheta_bounds α N
  let instEdge (p : StationaryGammaEdge) : IsProbabilityMeasure (stationaryGammaEdgeLaw (θ-α) (θ+α) p) :=
    isProbabilityMeasure_stationaryGammaProcessInputLaw (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hb) (.inl p)
  change IsProbabilityMeasure (Measure.infinitePi (stationaryGammaEdgeLaw (θ-α) (θ+α)))
  infer_instance

instance (α : ℝ) (N : ℕ) : IsProbabilityMeasure (stationaryGammaSampleLaw (stationaryDiffusiveTheta α N) α) := by
  let θ := stationaryDiffusiveTheta α N
  obtain ⟨ha,hb⟩ := stationaryDiffusiveTheta_bounds α N
  let _ := isProbabilityMeasure_environmentLaw (show 0 < θ by change 0 < stationaryDiffusiveTheta α N; linarith)
  change IsProbabilityMeasure ((stationaryDiffusiveInitialLaw α N).prod (environmentLaw θ))
  infer_instance

theorem measurePreserving_stationaryDiffusiveInitial_fst (α : ℝ) (N : ℕ) :
    MeasurePreserving Prod.fst (stationaryGammaSampleLaw (stationaryDiffusiveTheta α N) α)
      (stationaryDiffusiveInitialLaw α N) := by
  have hθ := stationaryDiffusiveTheta_bounds α N
  let _ := isProbabilityMeasure_environmentLaw (show 0 < stationaryDiffusiveTheta α N by linarith [hθ.1,hθ.2])
  exact measurePreserving_fst (μ := stationaryDiffusiveInitialLaw α N)
    (ν := environmentLaw (stationaryDiffusiveTheta α N))

/-- The stationary log-height difference from the wall, at the spatial
point rounded down to the even-time lattice mesh. -/
@[expose] noncomputable def stationaryRoundedLogProfile (α : ℝ) (N t : ℕ) (x : ℝ≥0)
    (z : StationaryGammaSample) : ℝ :=
  let θ := stationaryDiffusiveTheta α N
  let i := ⌊(x : ℝ)*sqrt (N : ℝ)/2⌋₊
  log (stationaryGammaLatticeProfile θ α z (stationaryGammaProfileSite t i)) -
    log (stationaryGammaLatticeProfile θ α z (stationaryGammaProfileSite t 0))

private theorem measurable_stationaryGammaProfile_apply (t n : ℕ) :
    Measurable (fun z ↦ stationaryGammaProfile z t n) := by
  induction t generalizing n with
  | zero =>
    unfold stationaryGammaProfile
    exact Finset.measurable_fun_prod _ fun j _ ↦ (measurable_pi_apply _).div (measurable_pi_apply _)
  | succ t ih =>
    by_cases ht : Odd t
    · cases n with
      | zero =>
        simp only [stationaryGammaProfile,ite_eq_left ht]
        exact (measurable_pi_apply _).inv.mul (ih _)
      | succ n =>
        simp only [stationaryGammaProfile,ite_eq_left ht]
        exact (measurable_pi_apply _).inv.mul ((ih _).add (ih _))
    · simp only [stationaryGammaProfile,ite_eq_right ht]
      exact (measurable_pi_apply _).inv.mul ((ih _).add (ih _))

private theorem measurable_stationaryLogAtSite (θ α : ℝ) (t n : ℕ) :
    Measurable (fun z ↦ log (stationaryGammaLatticeProfile θ α z (stationaryGammaProfileSite t n))) := by
  simp only [stationaryGammaLatticeProfile_apply_profileSite]
  exact ((measurable_stationaryGammaProfile_apply t n).comp (measurable_stationaryGammaSampleInput θ α)).log

theorem measurable_stationaryRoundedLogProfile (α : ℝ) (N t : ℕ) (x : ℝ≥0) :
    Measurable (stationaryRoundedLogProfile α N t x) :=
  (measurable_stationaryLogAtSite _ _ _ _).sub (measurable_stationaryLogAtSite _ _ _ _)

private theorem sum_range_increment_eq {g : ℕ → ℝ} (n : ℕ) :
    (∑ j ∈ Finset.range n, (g (j+1)-g j)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

/-- The time slices of the actual stationary lattice polymer have the same
Brownian spatial finite-dimensional limit at every even-time sequence. -/
theorem tendstoInDistribution_stationaryRoundedLogProfile {J : Type*} [Fintype J]
    (α : ℝ) (t : ℕ → ℕ) (ht : ∀ N, ¬Odd (t N)) (x : J → ℝ≥0) :
    TendstoInDistribution (fun N z ↦ WithLp.toLp 2 (fun j ↦ stationaryRoundedLogProfile α N (t N) (x j) z))
      atTop (fun p : C(ℝ≥0,ℝ) ↦ WithLp.toLp 2 (fun j ↦ p (x j)+α*(x j : ℝ)))
      (fun N ↦ stationaryGammaSampleLaw (stationaryDiffusiveTheta α N) α) brownianPathLaw := by
  let θ N := stationaryDiffusiveTheta α N
  let μ N := stationaryGammaSampleLaw (θ N) α
  let F (N : ℕ) (u : ℕ → ℝ) := WithLp.toLp 2
    (fun j ↦ ∑ i ∈ Finset.range ⌊(x j : ℝ)*sqrt (N : ℝ)/2⌋₊, u i)
  let G (N : ℕ) (z : StationaryGammaSample) (i : ℕ) :=
    log (stationaryGammaLatticeProfile (θ N) α z (stationaryGammaProfileSite (t N) i))
  let I (N : ℕ) (z : StationaryGammaSample) (i : ℕ) := G N z (i+1) - G N z i
  have hF (N : ℕ) : Measurable (F N) := (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
    (Measurable.of_eval fun _ ↦ Finset.measurable_fun_sum _ (fun i _ ↦ measurable_pi_apply i))
  have hI (N : ℕ) : Measurable (I N) := Measurable.of_eval fun i ↦
    (measurable_stationaryLogAtSite (θ N) α (t N) (i+1)).sub (measurable_stationaryLogAtSite (θ N) α (t N) i)
  have he (N : ℕ) (z : StationaryGammaSample) :
      F N (I N z) = WithLp.toLp 2 (fun j ↦ stationaryRoundedLogProfile α N (t N) (x j) z) :=
    congrArg (WithLp.toLp 2) (funext fun _ ↦ sum_range_increment_eq _)
  have hw := tendstoInDistribution_stationary_logGammaRow α x
  refine ⟨(fun N ↦ ((hF N).comp (hI N)).aemeasurable.congr
    (Eventually.of_forall (he N))),hw.aemeasurable_limit,?_⟩
  refine hw.tendsto.congr' ?_
  filter_upwards [eventually_stationaryDiffusiveTheta α] with N hθ
  have hmap : (μ N).map (I N) = stationaryGammaRowLaw α N := by
    obtain ⟨ha,hb⟩ := stationaryDiffusiveTheta_bounds α N
    have h := map_stationaryGammaLatticeProfile_logIncrements (θ := θ N)
      (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hb) (ht N)
    change (μ N).map (I N) = _ at h
    rw [h,stationaryGammaRowLaw]
    have ha' : max 1 (sqrt (N : ℝ)+(1/2-α)) = θ N-α := by
      have hEq : sqrt (N : ℝ)+(1/2-α) = θ N-α := by unfold θ; rw [hθ]; unfold latticeTheta; ring
      rw [hEq,max_eq_right ha]
    have hb' : max 1 (sqrt (N : ℝ)+(1/2+α)) = θ N+α := by
      have hEq : sqrt (N : ℝ)+(1/2+α) = θ N+α := by unfold θ; rw [hθ]; unfold latticeTheta; ring
      rw [hEq,max_eq_right hb]
    rw [ha',hb']
  apply (Measure.toProbabilityMeasure_inj _ _).mpr
  change (stationaryGammaRowLaw α N).map (F N) = (μ N).map _
  rw [← hmap, Measure.map_map (hF N) (hI N)]
  exact Measure.map_congr (Eventually.of_forall (he N))

private theorem stationaryGammaRatio_second_bound {α s : ℝ} (hs : 2*(|α|+3) ≤ s) :
    let a := s+1/2-α
    let b := s+1/2+α
    b*(b+1)/((a-1)*(a-2)) ≤ exp (16*(|α|+1)/s) := by
  intro a b
  have hs₀ : 0 < s := by linarith [abs_nonneg α]
  have ha₁ : s/2 ≤ a-1 := by dsimp [a]; linarith [le_abs_self α]
  have ha₂ : s/2 ≤ a-2 := by dsimp [a]; linarith [le_abs_self α]
  have hden : 0 < (a-1)*(a-2) := mul_pos (by linarith) (by linarith)
  let q := 16*(|α|+1)/s
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have he : b*(b+1)-(a-1)*(a-2) = 4*s*(α+1) := by dsimp [a,b]; ring
  have hbound : 4*s*(α+1) ≤ q*((a-1)*(a-2)) := by
    calc
      _ ≤ 4*s*(|α|+1) := by gcongr; exact le_abs_self α
      _ = q*(s/2*(s/2)) := by dsimp [q]; field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul ha₁ ha₂ (by positivity) (by linarith)) hq
  have hrat : b*(b+1)/((a-1)*(a-2)) ≤ 1+q := by
    apply (div_le_iff₀ hden).mpr
    linarith [he,hbound]
  exact hrat.trans (by simpa only [add_comm (1:ℝ) q] using Real.add_one_le_exp q)

/-- The exponentiated normalized profile has a uniform second moment on
each spatial window and at every even time. The exponential envelope also
controls the tails beyond a window. -/
theorem eventually_stationaryRoundedLogProfile_second (α : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (t : ℕ), ¬Odd t → ∀ x : ℝ≥0,
      let μ := stationaryGammaSampleLaw (stationaryDiffusiveTheta α N) α
      let f (z : StationaryGammaSample) := exp (stationaryRoundedLogProfile α N t x z)
      Integrable (fun z ↦ (f z)^2) μ ∧
      (∫ z, (f z)^2 ∂μ) ≤ exp (8*(|α|+1)*(x : ℝ)) := by
  have hs := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2*(|α|+3))
  filter_upwards [hs,eventually_stationaryDiffusiveTheta α] with N hN hθ
  intro t ht x μ f
  let s := sqrt (N : ℝ)
  let θ := stationaryDiffusiveTheta α N
  let a := θ-α
  let b := θ+α
  change 2*(|α|+3) ≤ s at hN
  have hs₀ : 0 < s := by linarith [abs_nonneg α]
  have hθ' : θ = s+1/2 := hθ
  have ha : 2 < a := by dsimp [a]; rw [hθ']; linarith [le_abs_self α]
  have hb : 0 < b := by dsimp [b]; rw [hθ']; linarith [neg_abs_le α]
  let n := ⌊(x : ℝ)*s/2⌋₊
  let g (z : StationaryGammaSample) (i : ℕ) :=
    log (stationaryGammaLatticeProfile θ α z (stationaryGammaProfileSite t i))
  let I (z : StationaryGammaSample) (i : ℕ) := g z (i+1)-g z i
  let F (p : ℕ → ℝ) := exp (2*∑ i ∈ Finset.range n, p i)
  have hI : Measurable I := Measurable.of_eval fun i ↦
    (measurable_stationaryLogAtSite θ α t (i+1)).sub (measurable_stationaryLogAtSite θ α t i)
  have hF : Measurable F := ((Finset.measurable_fun_sum _ (fun i _ ↦ measurable_pi_apply i)).const_mul 2).exp
  have hmap : μ.map I = Measure.infinitePi (fun _ : ℕ ↦ stationaryGammaLogIncrementLaw a b) :=
    map_stationaryGammaLatticeProfile_logIncrements (by linarith : 0 < a) hb ht
  have hEq (z : StationaryGammaSample) : f z ^2 = F (I z) := by
    change exp (g z n-g z 0)^2 = exp (2*∑ i ∈ Finset.range n, (g z (i+1)-g z i))
    rw [sum_range_increment_eq, two_mul, Real.exp_add, pow_two]
  obtain ⟨hf,he⟩ := integral_exp_sum_stationaryGammaLogIncrementLaw
    (by linarith : 0 < a) hb (by linarith : 0 < a-2) (by linarith : 0 < b+2) n
  have hm := (integral_exp_stationaryGammaLogIncrementLaw (r := 2)
    (by linarith : 0 < a) hb (by linarith : 0 < a-2) (by linarith : 0 < b+2)).2
  rw [integral_exp_two_stationaryGammaLogIncrementLaw ha hb] at hm
  change Integrable F (Measure.infinitePi (fun _ : ℕ ↦ stationaryGammaLogIncrementLaw a b)) at hf
  rw [← hmap] at hf
  simp_rw [hEq]
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hI.aemeasurable).mp hf,?_⟩
  rw [← integral_map hI.aemeasurable hF.aestronglyMeasurable,hmap]
  change (∫ p, F p ∂Measure.infinitePi (fun _ : ℕ ↦ stationaryGammaLogIncrementLaw a b)) = _ at he
  rw [he,← hm]
  have ht := stationaryGammaRatio_second_bound (α := α) hN
  change (s+1/2+α)*(s+1/2+α+1)/((s+1/2-α-1)*(s+1/2-α-2)) ≤ _ at ht
  have hbase : b*(b+1)/((a-1)*(a-2)) ≤ exp (16*(|α|+1)/s) := by
    dsimp [a,b]
    rw [hθ']
    exact ht
  have hm₀ : 0 ≤ b*(b+1)/((a-1)*(a-2)) := by
    exact div_nonneg (mul_nonneg hb.le (by linarith)) (mul_nonneg (by linarith) (by linarith))
  calc
    _ ≤ (exp (16*(|α|+1)/s))^n := pow_le_pow_left₀ hm₀ hbase _
    _ ≤ _ := by
      rw [← exp_natCast_mul]
      apply exp_le_exp.mpr
      have hn : (n : ℝ) ≤ (x : ℝ)*s/2 := Nat.floor_le (by positivity)
      calc
        _ ≤ ((x : ℝ)*s/2)*(16*(|α|+1)/s) := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = _ := by field_simp; ring

end HalfSpaceKPZ.Polymer
