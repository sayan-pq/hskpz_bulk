module

public import HalfSpaceKPZ.Polymer.PolymerTowerObservation
public import HalfSpaceKPZ.Polymer.PolymerOrder
public import HalfSpaceKPZ.Polymer.PolymerFold

/-! # The intermediate-disorder limit of the finite tower identity -/

public section

open MeasureTheory Filter Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The lattice site with time (2P) and position (2k). -/
@[expose] def towerEvenSite (P : ℤ) (k : ℕ) : EvenSite :=
  ⟨(P+k,P-k), ⟨k, by unfold position; ring⟩⟩

@[simp] theorem position_towerEvenSite (P : ℤ) (k : ℕ) :
    position (towerEvenSite P k) = 2 * k := by
  unfold position
  change P + (k : ℤ) - (P - k) = _
  ring

@[simp] theorem time_towerEvenSite (P : ℤ) (k : ℕ) :
    time (towerEvenSite P k) = 2 * P := by
  change (P + k) + (P - (k : ℤ)) = _
  ring

theorem stepCount_towerEvenSite (P : ℤ) (n k l : ℕ) :
    stepCount (towerEvenSite P k) (towerEvenSite (P+n) l) = 2*n := by
  unfold stepCount
  rw [time_towerEvenSite, time_towerEvenSite]
  rw [show 2 * (P + (n : ℤ)) - 2 * P = (↑(2*n) : ℤ) from by push_cast; ring]
  exact Int.toNat_natCast _

private theorem towerEvenSite_diagonal (P : ℤ) :
    (towerEvenSite P 0).val = (P,P) := by
  change (P + 0, P - (0 : ℤ)) = _
  simp

private theorem normalized_reflected_sub_killed_towerU (N : ℕ) (α : ℝ) (P : ℤ) (n k : ℕ)
    (ω : Environment) :
    normalizedLogGammaPartition N .reflected α (towerEvenSite P k) (towerEvenSite (P+n) k) ω -
      normalizedLogGammaPartition N .killed α (towerEvenSite P k) (towerEvenSite (P+n) k) ω =
      ((N : ℝ) ^ (n+1) * 2) * towerFamilyPartition .U
        (symmetricWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)) P n k := by
  unfold normalizedLogGammaPartition
  rw [stepCount_towerEvenSite, Nat.mul_div_cancel_left _ (by decide : 0 < 2), ← mul_sub]
  change (N : ℝ) ^ (n+1) *
    (partition (halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω))
      (P+k,P-k) (P+n+k,P+n-k) - partition (dirichletWeights (bulkWeight ω))
      (P+k,P-k) (P+n+k,P+n-k)) = _
  rw [partition_fold_shift_endpoints (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω) P (P+n) k]
  change (N : ℝ) ^ (n+1) * (2 * towerFamilyPartition .U _ P n k) = _
  rw [mul_assoc]

private theorem normalized_reflected_towerV (N : ℕ) (α : ℝ) (P : ℤ) (n k : ℕ)
    (ω : Environment) :
    normalizedLogGammaPartition N .reflected α (towerEvenSite P 0) (towerEvenSite (P+n) (2*k)) ω =
      ((N : ℝ) ^ (n+1) * 2) * towerFamilyPartition .V
        (symmetricWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)) P n k := by
  unfold normalizedLogGammaPartition
  rw [stepCount_towerEvenSite, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hq : 0 ≤ position (towerEvenSite (P+n) (2*k)) := by simp
  have he := (partition_half_eq_two_symmetric_of_diagonal
    (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω) P hq).2
  rw [towerEvenSite_diagonal, he]
  change (N : ℝ) ^ (n+1) * (2 * partition _ (P,P)
    (P+n-↑(2*k),P+n+↑(2*k))) = _
  push_cast
  rw [mul_assoc]
  rfl

/-- The folded finite shift (5.5) in the original intermediate-disorder
normalization, conditional on the anchored full-space tower identity. -/
theorem map_normalizedLogGammaPartition_shift {J : Type*} [Fintype J] (N : ℕ) (α : ℝ)
    (P : ℤ) (n : ℕ) (k : J → ℕ) (hk : ∀ j, 2*k j ≤ n) (hα : 0 < latticeTheta N + α)
    (htower : FullTowerAnchoredJoint P n (latticeTheta N) k) :
    (environmentLaw (latticeTheta N)).map
      (fun ω j ↦ normalizedLogGammaPartition N .reflected α (towerEvenSite P (k j))
          (towerEvenSite (P+n) (k j)) ω -
        normalizedLogGammaPartition N .killed α (towerEvenSite P (k j))
          (towerEvenSite (P+n) (k j)) ω) =
    (environmentLaw (latticeTheta N)).map
      (fun ω j ↦ normalizedLogGammaPartition N .reflected α (towerEvenSite P 0)
        (towerEvenSite (P+n) (2*k j)) ω) := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have h := symmetricTower_of_fullTowerAnchoredJoint P n hθ hα k hk htower
  let f (v : J → ℝ) (j : J) := ((N : ℝ) ^ (n+1) * 2) * v j
  have hf : Measurable f := Measurable.of_eval fun j ↦ (measurable_pi_apply j).const_mul _
  have hm (family : TowerFamily) : Measurable (fun (ω : Environment) j ↦
      towerFamilyPartition family (symmetricWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)) P n (k j)) := by
    exact Measurable.of_eval fun j ↦ measurable_towerFamilyPartition
      (fun ω ↦ symmetricWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω))
      (measurable_environment_symmetricWeight _ _) family P n (k j)
  have hscaled := congrArg (Measure.map f) h
  rw [Measure.map_map hf (hm .U), Measure.map_map hf (hm .V)] at hscaled
  simpa only [f, Function.comp_def, normalized_reflected_sub_killed_towerU, normalized_reflected_towerV] using hscaled

/-- Integer time index of an even-lattice approximation. -/
@[expose] noncomputable def shiftTimeIndex (N : ℕ) (s : ℝ) : ℤ := ⌊s * (N : ℝ) / 2⌋

/-- Number of diagonal steps between the rounded times. -/
@[expose] noncomputable def shiftTimeSpan (N : ℕ) (s t : ℝ) : ℕ :=
  (shiftTimeIndex N t - shiftTimeIndex N s).toNat

/-- Nonnegative lattice offset corresponding to the continuum displacement. -/
@[expose] noncomputable def shiftSpaceIndex (N : ℕ) (r : ℝ) : ℕ :=
  (⌊r * Real.sqrt (N : ℝ) / 2⌋ : ℤ).toNat

private theorem towerEvenSite_eq_approximate (N : ℕ) {r : ℝ} (s : ℝ) (hr : 0 ≤ r) :
    towerEvenSite (shiftTimeIndex N s) (shiftSpaceIndex N r) = approximateEvenSite N (r,s) := by
  apply Subtype.ext
  have hfloor : 0 ≤ ⌊r * Real.sqrt (N : ℝ) / 2⌋ :=
    Int.floor_nonneg.mpr (by positivity)
  change (shiftTimeIndex N s + (shiftSpaceIndex N r : ℤ), shiftTimeIndex N s - (shiftSpaceIndex N r : ℤ)) = _
  unfold shiftSpaceIndex shiftTimeIndex approximateEvenSite
  rw [Int.toNat_of_nonneg hfloor]

private theorem tendsto_scaled_towerEvenSite (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun N ↦ scaledWalkSite N (towerEvenSite (shiftTimeIndex N s) (shiftSpaceIndex N r))) atTop
      (𝓝 (r,s)) := by
  simpa only [towerEvenSite_eq_approximate _ s hr] using tendsto_scaled_approximateEvenSite (r,s)

private theorem tendsto_scaled_towerEvenSite_wall (s : ℝ) :
    Tendsto (fun N ↦ scaledWalkSite N (towerEvenSite (shiftTimeIndex N s) 0)) atTop (𝓝 (0,s)) := by
  simpa only [shiftSpaceIndex, zero_mul, zero_div, Int.floor_zero, Int.toNat_zero] using
    tendsto_scaled_towerEvenSite s (le_refl (0 : ℝ))

private theorem tendsto_scaled_towerEvenSite_double (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun N ↦ scaledWalkSite N (towerEvenSite (shiftTimeIndex N s) (2 * shiftSpaceIndex N r))) atTop
      (𝓝 (2*r,s)) := by
  have h := tendsto_scaled_towerEvenSite s hr
  have h₁ : Tendsto (fun N ↦ 2 * (scaledWalkSite N
      (towerEvenSite (shiftTimeIndex N s) (shiftSpaceIndex N r))).1) atTop (𝓝 (2*r)) :=
    tendsto_const_nhds.mul ((continuous_fst.tendsto (r,s)).comp h)
  have h₂ := (continuous_snd.tendsto (r,s)).comp h
  apply (h₁.prodMk_nhds h₂).congr
  intro N
  simp only [scaledWalkSite, position_towerEvenSite, time_towerEvenSite, Function.comp_def]
  push_cast
  congr 1
  ring

theorem eventually_shiftTimeSpan_ge {s t r : ℝ} (hst : s < t) (hr : 0 ≤ r) :
    ∀ᶠ N in atTop, shiftTimeIndex N s + (shiftTimeSpan N s t : ℤ) = shiftTimeIndex N t ∧
      2 * shiftSpaceIndex N r ≤ shiftTimeSpan N s t := by
  have htime (u : ℝ) : Tendsto (fun N : ℕ ↦ (2 * (shiftTimeIndex N u : ℝ)) / N) atTop (𝓝 u) := by
    have h := (continuous_snd.tendsto (0,u)).comp (tendsto_scaled_towerEvenSite_wall u)
    simpa only [scaledWalkSite, time_towerEvenSite, Int.cast_mul, Int.cast_ofNat, Function.comp_def] using h
  have hdiff := (htime t).sub (htime s)
  have hx : Tendsto (fun N : ℕ ↦ (2 * (shiftSpaceIndex N r : ℝ)) / Real.sqrt N) atTop (𝓝 r) := by
    have h := (continuous_fst.tendsto (r,s)).comp (tendsto_scaled_towerEvenSite s hr)
    simpa only [scaledWalkSite, position_towerEvenSite, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Function.comp_def] using h
  have hsmall : Tendsto (fun N : ℕ ↦ 2 / Real.sqrt N) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have hxN := hx.mul hsmall
  have hxN' : Tendsto (fun N : ℕ ↦ 4 * (shiftSpaceIndex N r : ℝ) / N) atTop (𝓝 0) := by
    have he (N : ℕ) :
        (2 * (shiftSpaceIndex N r : ℝ) / Real.sqrt N) * (2 / Real.sqrt N) =
          4 * (shiftSpaceIndex N r : ℝ) / N := by
      rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    simpa only [mul_zero, he] using hxN
  filter_upwards [hxN'.eventually_lt hdiff (sub_pos.mpr hst), eventually_gt_atTop (0 : ℕ)] with N hN hNpos
  have hP : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  rw [← sub_div] at hN
  have he := (div_lt_div_iff_of_pos_right hP).mp hN
  have he' : 2 * (shiftSpaceIndex N r : ℤ) < shiftTimeIndex N t - shiftTimeIndex N s := by
    have hlt : ((2 * (shiftSpaceIndex N r : ℤ) : ℤ) : ℝ) <
        ((shiftTimeIndex N t - shiftTimeIndex N s : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hlt
  have hn : 0 ≤ shiftTimeIndex N t - shiftTimeIndex N s := by omega
  rw [show (shiftTimeSpan N s t : ℤ) = shiftTimeIndex N t - shiftTimeIndex N s from Int.toNat_of_nonneg hn]
  constructor
  · omega
  · change 2 * shiftSpaceIndex N r ≤ (shiftTimeIndex N t - shiftTimeIndex N s).toNat
    omega

private noncomputable def towerShiftLimitInput (kind : WalkKind) (α : ℝ) {s t x y : ℝ}
    (hst : s < t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (k l : ℕ → ℕ) (P Q : ℕ → ℤ)
    (hp : Tendsto (fun N ↦ scaledWalkSite N (towerEvenSite (P N) (k N))) atTop (𝓝 (x,s)))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (towerEvenSite (Q N) (l N))) atTop (𝓝 (y,t))) :
    WalkLimitInput where
  kind := kind
  alpha := α
  p := fun N ↦ towerEvenSite (P N) (k N)
  q := fun N ↦ towerEvenSite (Q N) (l N)
  a := (x,s)
  b := (y,t)
  time_lt := hst
  start_limit := hp
  end_limit := hq
  start_domain := Or.inr hx
  end_domain := Or.inr hy
  lattice_domain := Filter.Eventually.of_forall fun N ↦ ⟨Or.inr (by simp), Or.inr (by simp)⟩

/-- The finite-dimensional intermediate-disorder implication of (5.5).
The full-space anchored finite equality is the only tower hypothesis. -/
theorem map_robin_sub_dirichlet_shift_of_fullTower {J : Type*} [Fintype J] (α : ℝ) {s t : ℝ}
    (hst : s < t) (r : J → Set.Ici (0 : ℝ))
    (htower : ∀ᶠ N : ℕ in atTop, FullTowerAnchoredJoint
      (shiftTimeIndex N s) (shiftTimeSpan N s t) (latticeTheta N) (fun j ↦ shiftSpaceIndex N (r j).val)) :
    whiteNoiseLaw.map (fun ω j ↦
      robinSHEKernel α s t (r j) (r j) hst ω - dirichletSHEKernel s t (r j) (r j) hst ω) =
    whiteNoiseLaw.map (fun ω j ↦
      robinSHEKernel α s t ⟨0, le_rfl⟩ ⟨2 * (r j).val, mul_nonneg two_pos.le (r j).property⟩ hst ω) := by
  let P N := shiftTimeIndex N s
  let Q N := shiftTimeIndex N t
  let k (j : J) N := shiftSpaceIndex N (r j).val
  let a (bj : Bool × J) : WalkLimitInput :=
    towerShiftLimitInput (if bj.1 then .reflected else .killed) α hst (r bj.2).property (r bj.2).property
      (k bj.2) (k bj.2) P Q
      (tendsto_scaled_towerEvenSite s (r bj.2).property) (tendsto_scaled_towerEvenSite t (r bj.2).property)
  let b (j : J) : WalkLimitInput :=
    towerShiftLimitInput .reflected α hst (le_refl (0 : ℝ)) (mul_nonneg two_pos.le (r j).property)
      (fun _ ↦ 0) (fun N ↦ 2 * k j N) P Q
      (tendsto_scaled_towerEvenSite_wall s) (tendsto_scaled_towerEvenSite_double t (r j).property)
  let f (z : PiLp 2 (fun _ : Bool × J ↦ ℝ)) (j : J) :=
    z (true,j) - z (false,j)
  have hf : Continuous f := continuous_pi fun j ↦ (PiLp.continuous_apply 2 (fun _ : Bool × J ↦ ℝ) (true,j)).sub
    (PiLp.continuous_apply 2 (fun _ : Bool × J ↦ ℝ) (false,j))
  let U N (ω : Environment) (j : J) :=
    normalizedLogGammaPartition N .reflected α (towerEvenSite (P N) (k j N)) (towerEvenSite (Q N) (k j N)) ω -
      normalizedLogGammaPartition N .killed α (towerEvenSite (P N) (k j N)) (towerEvenSite (Q N) (k j N)) ω
  let V N (ω : Environment) (j : J) :=
    normalizedLogGammaPartition N .reflected α (towerEvenSite (P N) 0) (towerEvenSite (Q N) (2 * k j N)) ω
  let u (ω : NoiseTests → ℝ) (j : J) := (a (true,j)).she ω - (a (false,j)).she ω
  let v (ω : NoiseTests → ℝ) (j : J) := (b j).she ω
  have hU : TendstoInDistribution U atTop u (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw :=
    (tendstoInDistribution_jointLogGammaPolymer a).continuous_comp hf
  have hV : TendstoInDistribution V atTop v (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw :=
    (tendstoInDistribution_jointLogGammaPolymer b).continuous_comp (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ))
  have hspan : ∀ᶠ N in atTop, P N + (shiftTimeSpan N s t : ℤ) = Q N :=
    (eventually_shiftTimeSpan_ge hst (le_refl (0 : ℝ))).mono fun _ h ↦ h.1
  have hwidth : ∀ᶠ N in atTop, ∀ j, 2 * k j N ≤ shiftTimeSpan N s t :=
    Filter.eventually_all.mpr fun j ↦ (eventually_shiftTimeSpan_ge hst (r j).property).mono fun _ h ↦ h.2
  have hα : ∀ᶠ N : ℕ in atTop, 0 < latticeTheta N + α := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (-α)] with N hN
    change -α < Real.sqrt (N : ℝ) at hN
    unfold latticeTheta
    linarith
  have he : ∀ᶠ N : ℕ in atTop,
      (environmentLaw (latticeTheta N)).map (U N) = (environmentLaw (latticeTheta N)).map (V N) := by
    filter_upwards [hspan, hwidth, hα, htower] with N hPN hW hαN hTN
    have h := map_normalizedLogGammaPartition_shift N α (P N) (shiftTimeSpan N s t)
      (fun j ↦ k j N) hW hαN hTN
    rw [hPN] at h
    exact h
  have he' : (fun N : ℕ ↦ ((environmentLaw (latticeTheta N)).map (U N)).toProbabilityMeasure) =ᶠ[atTop]
      (fun N : ℕ ↦ ((environmentLaw (latticeTheta N)).map (V N)).toProbabilityMeasure) := by
    filter_upwards [he] with N hN
    exact (Measure.toProbabilityMeasure_inj _ _).mpr hN
  have hlim := tendsto_nhds_unique_of_eventuallyEq hU.tendsto hV.tendsto he'
  have hmap : whiteNoiseLaw.map u = whiteNoiseLaw.map v := (Measure.toProbabilityMeasure_inj _ _).mp hlim
  have hu : u = fun ω j ↦ robinSHEKernel α s t (r j) (r j) hst ω -
      dirichletSHEKernel s t (r j) (r j) hst ω := by
    funext ω j
    unfold u
    rw [(a (true,j)).she_reflected (by rfl) (r j).property (r j).property,
      (a (false,j)).she_killed (by rfl) (r j).property (r j).property]
    rfl
  have hv : v = fun ω j ↦ robinSHEKernel α s t ⟨0, le_rfl⟩
      ⟨2 * (r j).val, mul_nonneg two_pos.le (r j).property⟩ hst ω := by
    funext ω j
    unfold v
    rw [(b j).she_reflected rfl (le_refl 0) (mul_nonneg two_pos.le (r j).property)]
    rfl
  rwa [hu, hv] at hmap

end HalfSpaceKPZ.Polymer
