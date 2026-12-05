module

public import HalfSpaceKPZ.Polymer.JointPolymerLimit
import HalfSpaceKPZ.Probability.SHEParameterLimit
public import HalfSpaceKPZ.Probability.SHEContinuousVersions
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Order of the coupled Dirichlet, full-space and Robin polymers -/

public section

open Filter MeasureTheory Real Set TopologicalSpace
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- Round in the space and time coordinates independently on the even lattice. -/
@[expose] noncomputable def approximateEvenSite (N : ℕ) (a : ℝ × ℝ) : EvenSite :=
  let t : ℤ := ⌊a.2 * (N : ℝ) / 2⌋
  let x : ℤ := ⌊a.1 * sqrt (N : ℝ) / 2⌋
  ⟨(t + x, t - x), ⟨x, by unfold position; ring⟩⟩

theorem position_approximateEvenSite (N : ℕ) (a : ℝ × ℝ) :
    position (approximateEvenSite N a) = 2 * ⌊a.1 * sqrt (N : ℝ) / 2⌋ := by
  simp only [approximateEvenSite, position]
  ring

theorem time_approximateEvenSite (N : ℕ) (a : ℝ × ℝ) :
    time (approximateEvenSite N a) = 2 * ⌊a.2 * (N : ℝ) / 2⌋ := by
  simp only [approximateEvenSite, time]
  ring

theorem position_approximateEvenSite_nonneg (N : ℕ) {a : ℝ × ℝ} (ha : 0 ≤ a.1) :
    0 ≤ position (approximateEvenSite N a) := by
  rw [position_approximateEvenSite]
  exact mul_nonneg (by norm_num) (Int.floor_nonneg.mpr (by positivity))

private theorem tendsto_even_rounding (x : ℝ) {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun N ↦ 2 * (⌊x * f N / 2⌋ : ℝ) / f N) atTop (𝓝 x) := by
  have hzero := hf.const_div_atTop (2 : ℝ)
  have hlo : Tendsto (fun N ↦ x - 2 / f N) atTop (𝓝 x) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hf.eventually_gt_atTop 0] with N hN
    have ht := Int.lt_floor_add_one (x * f N / 2)
    apply (le_div_iff₀ hN).2
    rw [sub_mul, div_mul_cancel₀ _ hN.ne']
    linarith
  · filter_upwards [hf.eventually_gt_atTop 0] with N hN
    apply (div_le_iff₀ hN).2
    linarith [Int.floor_le (x * f N / 2)]

theorem tendsto_scaled_approximateEvenSite (a : ℝ × ℝ) :
    Tendsto (fun N ↦ scaledWalkSite N (approximateEvenSite N a)) atTop (𝓝 a) := by
  rcases a with ⟨x, s⟩
  have hx := tendsto_even_rounding x (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hs := tendsto_even_rounding s (f := fun N : ℕ ↦ (N : ℝ)) tendsto_natCast_atTop_atTop
  rw [show (fun N ↦ scaledWalkSite N (approximateEvenSite N (x, s))) =
      fun N : ℕ ↦ (2 * (⌊x * sqrt (N : ℝ) / 2⌋ : ℝ) / sqrt N,
        2 * (⌊s * (N : ℝ) / 2⌋ : ℝ) / N) by
    funext N
    rw [scaledWalkSite, position_approximateEvenSite, time_approximateEvenSite]
    push_cast
    rfl]
  exact hx.prodMk_nhds hs

private theorem partition_mono_nonneg {w W : Site → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hle : ∀ p, w p ≤ W p) (p q : Site) : partition w p q ≤ partition W p q := by
  unfold partition
  refine Finset.sum_le_sum fun word _ ↦ ?_
  split
  · unfold pathWeight
    exact List.prod_map_le_prod_map₀ w W (fun v _ ↦ hw v) (fun v _ ↦ hle v)
  · rfl

private theorem partition_nonneg {w : Site → ℝ} (hw : ∀ p, 0 ≤ w p) (p q : Site) :
    0 ≤ partition w p q := by
  unfold partition
  refine Finset.sum_nonneg fun word _ ↦ ?_
  split
  · unfold pathWeight
    exact List.prod_nonneg (fun a ha ↦ by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
      exact hw v)
  · rfl

/-- The coupled lattice inequalities underlying (2.21). -/
theorem normalizedLogGammaPartition_order {N : ℕ} {α β : ℝ} (hα : 0 < latticeTheta N + α)
    (hαβ : α ≤ β) (p q : EvenSite) :
    ∀ᵐ ω ∂environmentLaw (latticeTheta N),
      0 ≤ normalizedLogGammaPartition N .killed α p q ω ∧
      normalizedLogGammaPartition N .killed α p q ω ≤ normalizedLogGammaPartition N .full α p q ω ∧
      normalizedLogGammaPartition N .killed α p q ω ≤ normalizedLogGammaPartition N .reflected β p q ω ∧
      normalizedLogGammaPartition N .reflected β p q ω ≤ normalizedLogGammaPartition N .reflected α p q ω := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hβ : 0 < latticeTheta N + β := by linarith
  filter_upwards [ae_bulkWeight_pos hθ] with ω hω
  have hB := boundaryWeight_pos hβ ω
  let W := bulkWeight ω
  let D := dirichletWeights W
  let R γ := halfWeights W (boundaryWeight (latticeTheta N) γ ω)
  let c := (N : ℝ) ^ (stepCount p q / 2 + 1)
  have hc : 0 ≤ c := by positivity
  have hD (v : Site) : 0 ≤ D v := by
    unfold D dirichletWeights halfWeights
    split_ifs <;> first | exact (hω v).le | exact le_rfl
  have hRβ (v : Site) : 0 ≤ R β v := by
    unfold R halfWeights
    split_ifs <;> first | exact (hω v).le | exact (hB v.1).le | exact le_rfl
  have hDF (v : Site) : D v ≤ W v := by
    unfold D dirichletWeights halfWeights
    split_ifs <;> first | exact le_rfl | exact (hω v).le
  have hDR (v : Site) : D v ≤ R β v := by
    unfold D dirichletWeights R halfWeights
    split_ifs <;> first | exact le_rfl | exact (hB v.1).le
  have hRR (v : Site) : R β v ≤ R α v := by
    unfold R halfWeights
    split_ifs <;> first | exact le_rfl | exact boundaryWeight_antitone hα hαβ ω v.1
  exact ⟨mul_nonneg hc (partition_nonneg hD _ _),
    mul_le_mul_of_nonneg_left (partition_mono_nonneg hD hDF _ _) hc,
    mul_le_mul_of_nonneg_left (partition_mono_nonneg hD hDR _ _) hc,
    mul_le_mul_of_nonneg_left (partition_mono_nonneg hRβ hRR _ _) hc⟩

/-- An eventual closed constraint passes through a distributional limit. -/
theorem ae_mem_closed_of_tendstoInDistribution {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Z : Ω' → E} (h : TendstoInDistribution X atTop Z μ ν)
    {C : Set E} (hC : IsClosed C) (hX : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ N, X N ω ∈ C) :
    ∀ᵐ ω ∂ν, Z ω ∈ C := by
  have hν := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hC
  have hrow : ∀ᶠ N in atTop, ((μ N).map (X N)) C = 1 := by
    filter_upwards [hX] with N hN
    have : IsProbabilityMeasure ((μ N).map (X N)) :=
      (Measure.isProbabilityMeasure_map_iff (h.forall_aemeasurable N)).2 inferInstance
    exact (mem_ae_iff_prob_eq_one hC.measurableSet).mp
      ((ae_map_iff (h.forall_aemeasurable N) hC.measurableSet).mpr hN)
  have hbound : 1 ≤ (ν.map Z) C := by
    change (limsup (fun N ↦ (μ N).map (X N) C) atTop) ≤ (ν.map Z) C at hν
    rw [limsup_congr hrow, limsup_const] at hν
    exact hν
  have : IsProbabilityMeasure (ν.map Z) := (Measure.isProbabilityMeasure_map_iff h.aemeasurable_limit).2 inferInstance
  have hCν : C ∈ ae (ν.map Z) := (mem_ae_iff_prob_eq_one hC.measurableSet).2
    (le_antisymm prob_le_one hbound)
  exact (ae_map_iff h.aemeasurable_limit hC.measurableSet).mp hCν

/-- The inequalities of (2.21) at fixed deterministic endpoints, under the
joint coupling of all three SHE kernels on one white noise. -/
theorem ae_sheKernel_order (s t : ℝ) (x y : ℝ≥0) (hst : s < t) {α β : ℝ} (hαβ : α ≤ β) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      0 ≤ dirichletSHEKernel s t x y hst ω ∧
      dirichletSHEKernel s t x y hst ω ≤ fullSHEKernel s x t y hst ω ∧
      dirichletSHEKernel s t x y hst ω ≤ robinSHEKernel β s t x y hst ω ∧
      robinSHEKernel β s t x y hst ω ≤ robinSHEKernel α s t x y hst ω := by
  let a : ℝ × ℝ := (x, s)
  let b : ℝ × ℝ := (y, t)
  let kind : Fin 4 → WalkKind := ![.killed, .full, .reflected, .reflected]
  let γ : Fin 4 → ℝ := ![α, α, β, α]
  let d (i : Fin 4) : WalkLimitInput :=
    ⟨kind i, γ i, fun N ↦ approximateEvenSite N a, fun N ↦ approximateEvenSite N b, a, b, hst,
      tendsto_scaled_approximateEvenSite a, tendsto_scaled_approximateEvenSite b,
      Or.inr x.property, Or.inr y.property, Eventually.of_forall fun N ↦
        ⟨Or.inr (position_approximateEvenSite_nonneg N x.property),
          Or.inr (position_approximateEvenSite_nonneg N y.property)⟩⟩
  let C : Set (WithLp 2 (Fin 4 → ℝ)) :=
    {z | 0 ≤ z.ofLp 0 ∧ z.ofLp 0 ≤ z.ofLp 1 ∧ z.ofLp 0 ≤ z.ofLp 2 ∧ z.ofLp 2 ≤ z.ofLp 3}
  have hu (i : Fin 4) : Continuous (fun z : WithLp 2 (Fin 4 → ℝ) ↦ z.ofLp i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i
  have hC : IsClosed C :=
    (isClosed_le continuous_const (hu 0)).inter
      ((isClosed_le (hu 0) (hu 1)).inter ((isClosed_le (hu 0) (hu 2)).inter
        (isClosed_le (hu 2) (hu 3))))
  have hlarge : ∀ᶠ N : ℕ in atTop, 0 < latticeTheta N + α := by
    have h := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (-α)
    exact h.mono fun N hN ↦ by
      change -α ≤ sqrt (N : ℝ) at hN
      unfold latticeTheta
      linarith
  have hX : ∀ᶠ N : ℕ in atTop, ∀ᵐ ω ∂environmentLaw (latticeTheta N),
      WithLp.toLp 2 (fun i ↦ normalizedLogGammaPartition N (d i).kind (d i).alpha ((d i).p N) ((d i).q N) ω) ∈ C := by
    filter_upwards [hlarge] with N hN
    exact normalizedLogGammaPartition_order hN hαβ (approximateEvenSite N a) (approximateEvenSite N b)
  have hZ := ae_mem_closed_of_tendstoInDistribution (tendstoInDistribution_jointLogGammaPolymer d) hC hX
  have h₀ : (d 0).she = dirichletSHEKernel s t x y hst := (d 0).she_killed rfl x.property y.property
  have h₁ : (d 1).she = fullSHEKernel s x t y hst := (d 1).she_full rfl
  have h₂ : (d 2).she = robinSHEKernel β s t x y hst := (d 2).she_reflected rfl x.property y.property
  have h₃ : (d 3).she = robinSHEKernel α s t x y hst := (d 3).she_reflected rfl x.property y.property
  filter_upwards [hZ] with ω hω
  change 0 ≤ (d 0).she ω ∧ (d 0).she ω ≤ (d 1).she ω ∧
    (d 0).she ω ≤ (d 2).she ω ∧ (d 2).she ω ≤ (d 3).she ω at hω
  simpa only [h₀, h₁, h₂, h₃] using hω

/-- A pointwise almost-sure inequality holds simultaneously for continuous fields. -/
theorem ae_forall_le_of_ae_continuous {D Ω : Type*} [TopologicalSpace D] [SeparableSpace D]
    [MeasurableSpace Ω] {μ : Measure Ω} {X Y : D → Ω → ℝ}
    (hX : ∀ᵐ ω ∂μ, Continuous (fun x ↦ X x ω))
    (hY : ∀ᵐ ω ∂μ, Continuous (fun x ↦ Y x ω))
    (h : ∀ x, ∀ᵐ ω ∂μ, X x ω ≤ Y x ω) : ∀ᵐ ω ∂μ, ∀ x, X x ω ≤ Y x ω := by
  obtain ⟨Q, hQc, hQd⟩ := exists_countable_dense D
  let _ : Countable Q := hQc.to_subtype
  have hQ : ∀ᵐ ω ∂μ, ∀ x : Q, X x.val ω ≤ Y x.val ω := ae_all_iff.mpr fun x ↦ h x.val
  filter_upwards [hQ, hX, hY] with ω hq hx hy
  have hc : IsClosed {x | X x ω ≤ Y x ω} := isClosed_le hx hy
  have hsub : closure Q ⊆ {x | X x ω ≤ Y x ω} :=
    closure_minimal (fun x hx ↦ hq ⟨x, hx⟩) hc
  exact fun x ↦ hsub (hQd x)

@[expose] def fullSHEEndpointOfHalfLine (e : SHEEndpointDomain (Ici (0 : ℝ))) : SHEEndpointDomain univ :=
  ⟨e.val, mem_univ _, mem_univ _, e.property.2.2⟩

/-- For each pair of Robin parameters, (2.21) holds at every half-line
endpoint pair on one event for the continuous SHE versions. -/
theorem ae_continuousSHEVersion_order {α β : ℝ} (hαβ : α ≤ β)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (A : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (B : ContinuousSHEVersion (robinSHEKernelBound β) (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ e : SHEEndpointDomain (Ici (0 : ℝ)),
      0 ≤ D.kernel e ω ∧ D.kernel e ω ≤ F.kernel (fullSHEEndpointOfHalfLine e) ω ∧
      D.kernel e ω ≤ B.kernel e ω ∧ B.kernel e ω ≤ A.kernel e ω := by
  have hD := D.ae_continuous_and_holder.mono fun _ h ↦ h.1
  have hA := A.ae_continuous_and_holder.mono fun _ h ↦ h.1
  have hB := B.ae_continuous_and_holder.mono fun _ h ↦ h.1
  have hE : Continuous fullSHEEndpointOfHalfLine := continuous_subtypeVal.subtype_mk _
  have hF := F.ae_continuous_and_holder.mono fun _ h ↦ h.1.comp hE
  have hpoint (e : SHEEndpointDomain (Ici (0 : ℝ))) :
      ∀ᵐ ω ∂whiteNoiseLaw, 0 ≤ D.kernel e ω ∧ D.kernel e ω ≤ F.kernel (fullSHEEndpointOfHalfLine e) ω ∧
        D.kernel e ω ≤ B.kernel e ω ∧ B.kernel e ω ≤ A.kernel e ω := by
    rcases e with ⟨⟨⟨x, s⟩, ⟨y, t⟩⟩, hx, hy, hst⟩
    have h := ae_sheKernel_order s t ⟨x, hx⟩ ⟨y, hy⟩ hst hαβ
    filter_upwards [h, D.ae_eq ⟨_, hx, hy, hst⟩, F.ae_eq (fullSHEEndpointOfHalfLine ⟨_, hx, hy, hst⟩),
      A.ae_eq ⟨_, hx, hy, hst⟩, B.ae_eq ⟨_, hx, hy, hst⟩] with ω ho hd hf ha hb
    change dirichletSHEKernel s t ⟨x, hx⟩ ⟨y, hy⟩ hst ω = _ at hd
    change fullSHEKernel s x t y hst ω = _ at hf
    change robinSHEKernel α s t ⟨x, hx⟩ ⟨y, hy⟩ hst ω = _ at ha
    change robinSHEKernel β s t ⟨x, hx⟩ ⟨y, hy⟩ hst ω = _ at hb
    rw [← hd, ← hf, ← ha, ← hb]
    exact ho
  have h₀ := ae_forall_le_of_ae_continuous (X := fun _ _ ↦ 0)
    (ae_of_all _ fun _ ↦ continuous_const) hD (fun e ↦ (hpoint e).mono fun _ h ↦ h.1)
  have h₁ := ae_forall_le_of_ae_continuous hD hF (fun e ↦ (hpoint e).mono fun _ h ↦ h.2.1)
  have h₂ := ae_forall_le_of_ae_continuous hD hB (fun e ↦ (hpoint e).mono fun _ h ↦ h.2.2.1)
  have h₃ := ae_forall_le_of_ae_continuous hB hA (fun e ↦ (hpoint e).mono fun _ h ↦ h.2.2.2)
  filter_upwards [h₀, h₁, h₂, h₃] with ω h₀ h₁ h₂ h₃ e
  exact ⟨h₀ e, h₁ e, h₂ e, h₃ e⟩

/-- Along any deterministic increasing Robin parameter sequence tending to
infinity, the fixed-endpoint kernels decrease almost surely to Dirichlet. -/
theorem ae_robinSHEKernel_antitone_tendsto_dirichlet (s t : ℝ) (x y : ℝ≥0) (hst : s < t)
    {α : ℕ → ℝ} (hα : Monotone α) (hInf : Tendsto α atTop atTop) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      Antitone (fun n ↦ robinSHEKernel (α n) s t x y hst ω) ∧
      Tendsto (fun n ↦ robinSHEKernel (α n) s t x y hst ω) atTop (𝓝 (dirichletSHEKernel s t x y hst ω)) := by
  let R (n : ℕ) := robinSHEKernel (α n) s t x y hst
  let D := dirichletSHEKernel s t x y hst
  have hlo : ∀ᵐ ω ∂whiteNoiseLaw, ∀ n, D ω ≤ R n ω :=
    ae_all_iff.mpr fun n ↦ (ae_sheKernel_order s t x y hst (le_refl (α n))).mono fun _ h ↦ h.2.2.1
  have hmono : ∀ᵐ ω ∂whiteNoiseLaw, Antitone (fun n ↦ R n ω) := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases h : i ≤ j
    · exact (ae_sheKernel_order s t x y hst (hα h)).mono fun _ hh _ ↦ hh.2.2.2
    · exact ae_of_all _ fun _ hi ↦ (h hi).elim
  have hin := tendstoInMeasure_of_tendsto_Lp ((tendsto_robinSHEKernel_dirichlet s t x y hst).comp hInf)
  obtain ⟨u, hu, hsub⟩ := hin.exists_seq_tendsto_ae
  filter_upwards [hlo, hmono, hsub] with ω hlo hmono hsub
  refine ⟨hmono, ?_⟩
  have ht := tendsto_atTop_ciInf hmono ⟨D ω, forall_mem_range.mpr hlo⟩
  rwa [tendsto_nhds_unique (ht.comp hu.tendsto_atTop) hsub] at ht

end HalfSpaceKPZ.Polymer
