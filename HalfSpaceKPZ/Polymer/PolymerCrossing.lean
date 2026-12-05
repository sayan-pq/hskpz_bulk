module

public import HalfSpaceKPZ.Polymer.LatticeCrossing
public import HalfSpaceKPZ.Polymer.RobinTotalPositivity

/-! # Boundary-touching comparison for the full-space and Robin SHE -/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

private def crossingKind (robin : Bool) : WalkKind := if robin then .reflected else .full

private noncomputable def crossingKernel (robin : Bool) (α s t : ℝ) (x y : ℝ≥0) (hst : s < t) :
    Lp ℝ 2 whiteNoiseLaw :=
  if robin then robinSHEKernel α s t x y hst else fullSHEKernel s x t y hst

private theorem ae_normalizedLogGammaPartition_cross {N : ℕ} {α : ℝ} (hα : 0 < latticeTheta N + α)
    (robin : Bool) {p₁ p₂ q₁ q₂ : EvenSite}
    (hp : time p₁ = time p₂) (hq : time q₁ = time q₂)
    (hpo : position p₁ ≤ position p₂) (hqo : position q₁ ≤ position q₂)
    (h₁ : p₂.val.1 ≤ q₁.val.1) (h₂ : p₂.val.2 ≤ q₁.val.2)
    (hp₂ : 0 < position p₂) (hq₁ : 0 < position q₁) :
    ∀ᵐ ω ∂environmentLaw (latticeTheta N),
      normalizedLogGammaPartition N .killed α p₁ q₁ ω *
        normalizedLogGammaPartition N (crossingKind robin) α p₂ q₂ ω ≤
      normalizedLogGammaPartition N (crossingKind robin) α p₁ q₁ ω *
        normalizedLogGammaPartition N .killed α p₂ q₂ ω := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  filter_upwards [ae_bulkWeight_pos hθ] with ω hω
  let w := if robin then halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω) else bulkWeight ω
  have hw (v : Site) : 0 ≤ w v := by
    cases robin
    · exact (hω v).le
    · change 0 ≤ halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω) v
      unfold halfWeights
      split_ifs <;> first | exact (hω v).le | exact (boundaryWeight_pos hα ω v.1).le | exact le_rfl
  have hwpos (v : Site) (hv : 0 < position v) : 0 < w v := by
    have h := hω v
    have hbelow : v.2 < v.1 := by unfold position at hv; omega
    cases robin <;> simpa [w, halfWeights, hbelow] using h
  have hmask : positiveSiteWeights w = dirichletWeights (bulkWeight ω) := by
    funext v
    by_cases hbelow : v.2 < v.1
    · have hpv : 0 < position v := by unfold position; omega
      cases robin <;> simp [positiveSiteWeights, dirichletWeights, halfWeights, w, hpv, hbelow]
    · have hpv : ¬0 < position v := by unfold position; omega
      simp [positiveSiteWeights, dirichletWeights, halfWeights, hpv, hbelow]
  have hmid := partition_pos_of_positiveSites hw hwpos h₁ h₂ hp₂ hq₁
  have hcross := partition_positiveSite_cross hw hp hq hpo hqo hmid
  rw [hmask] at hcross
  let D := partition (dirichletWeights (bulkWeight ω))
  let O := partition w
  let c := (N : ℝ) ^ (stepCount p₁ q₁ / 2 + 1)
  have hcount : stepCount p₂ q₂ = stepCount p₁ q₁ := by unfold stepCount; rw [hp,hq]
  have hD (p q : EvenSite) : normalizedLogGammaPartition N .killed α p q ω =
      (N : ℝ) ^ (stepCount p q / 2 + 1) * D p q := rfl
  have hO (p q : EvenSite) : normalizedLogGammaPartition N (crossingKind robin) α p q ω =
      (N : ℝ) ^ (stepCount p q / 2 + 1) * O p q := by
    cases robin <;> rfl
  rw [hD, hD, hO, hO, hcount]
  change (c * D p₁ q₁) * (c * O p₂ q₂) ≤ (c * O p₁ q₁) * (c * D p₂ q₂)
  calc
    _ = (c*c) * (D p₁ q₁ * O p₂ q₂) := mul_mul_mul_comm _ _ _ _
    _ ≤ (c*c) * (O p₁ q₁ * D p₂ q₂) := mul_le_mul_of_nonneg_left hcross (mul_self_nonneg _)
    _ = _ := mul_mul_mul_comm _ _ _ _

private theorem tendsto_approximateEvenSite_coordinates (x s : ℝ) :
    Tendsto (fun N : ℕ ↦ ((approximateEvenSite N (x,s)).val.1 : ℝ) / N) atTop (𝓝 (s/2)) ∧
      Tendsto (fun N : ℕ ↦ ((approximateEvenSite N (x,s)).val.2 : ℝ) / N) atTop (𝓝 (s/2)) := by
  let p (N : ℕ) := (approximateEvenSite N (x,s)).val
  have hround := tendsto_scaled_approximateEvenSite (x,s)
  have ht : Tendsto (fun N : ℕ ↦ (time (p N) : ℝ) / N) atTop (𝓝 s) :=
    (continuous_snd.tendsto (x,s)).comp hround
  have hx : Tendsto (fun N : ℕ ↦ (position (p N) : ℝ) / Real.sqrt N) atTop (𝓝 x) :=
    (continuous_fst.tendsto (x,s)).comp hround
  have hroot := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hpos : Tendsto (fun N : ℕ ↦ (position (p N) : ℝ) / N) atTop (𝓝 0) := by
    have h := hx.mul (hroot.const_div_atTop (1 : ℝ))
    apply (by simpa only [mul_zero, Function.comp_apply] using h :
      Tendsto (fun N : ℕ ↦ ((position (p N) : ℝ) / Real.sqrt N) * (1 / Real.sqrt N)) atTop (𝓝 0)).congr'
    exact Eventually.of_forall fun N ↦ by
      change ((position (p N) : ℝ) / Real.sqrt N) * (1 / Real.sqrt N) = (position (p N) : ℝ) / N
      rw [div_mul_div_comm, mul_one, ← pow_two, Real.sq_sqrt (by positivity)]
  constructor
  · apply ((by simpa only [add_zero] using ht.add hpos :
          Tendsto (fun N : ℕ ↦ (time (p N) : ℝ) / N + (position (p N) : ℝ) / N) atTop (𝓝 s)).div_const 2).congr
    intro N
    have he : ((p N).1 : ℝ) = ((time (p N) : ℝ) + (position (p N) : ℝ)) / 2 := by
      simp only [time,position,Int.cast_add,Int.cast_sub]
      ring
    rw [he]
    ring
  · apply ((by simpa only [sub_zero] using ht.sub hpos :
          Tendsto (fun N : ℕ ↦ (time (p N) : ℝ) / N - (position (p N) : ℝ) / N) atTop (𝓝 s)).div_const 2).congr
    intro N
    have he : ((p N).2 : ℝ) = ((time (p N) : ℝ) - (position (p N) : ℝ)) / 2 := by
      simp only [time,position,Int.cast_add,Int.cast_sub]
      ring
    rw [he]
    ring

private theorem eventually_approximateEvenSite_reachable (x y s t : ℝ) (hst : s < t) :
    ∀ᶠ N : ℕ in atTop,
      (approximateEvenSite N (x,s)).val.1 ≤ (approximateEvenSite N (y,t)).val.1 ∧
      (approximateEvenSite N (x,s)).val.2 ≤ (approximateEvenSite N (y,t)).val.2 := by
  have hp := tendsto_approximateEvenSite_coordinates x s
  have hq := tendsto_approximateEvenSite_coordinates y t
  have hst' : s/2 < t/2 := by linarith
  filter_upwards [hp.1.eventually_lt hq.1 hst', hp.2.eventually_lt hq.2 hst',
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with N h₁ h₂ hN
  exact ⟨by exact_mod_cast ((div_lt_div_iff_of_pos_right hN).mp h₁).le,
    by exact_mod_cast ((div_lt_div_iff_of_pos_right hN).mp h₂).le⟩

private theorem eventually_approximateEvenSite_position_pos (x s : ℝ) (hx : 0 < x) :
    ∀ᶠ N : ℕ in atTop, 0 < position (approximateEvenSite N (x,s)) := by
  have hp : Tendsto (fun N : ℕ ↦ (position (approximateEvenSite N (x,s)) : ℝ) / Real.sqrt N)
      atTop (𝓝 x) := (continuous_fst.tendsto (x,s)).comp (tendsto_scaled_approximateEvenSite (x,s))
  filter_upwards [hp (eventually_gt_nhds hx),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with N h₁ hN
  exact_mod_cast (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hN)).mp h₁

private theorem ae_crossingKernel_cross (robin : Bool) (α s t : ℝ) (hst : s < t)
    {x₁ x₂ y₁ y₂ : ℝ≥0} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      dirichletSHEKernel s t x₁ y₁ hst ω * crossingKernel robin α s t x₂ y₂ hst ω ≤
        crossingKernel robin α s t x₁ y₁ hst ω * dirichletSHEKernel s t x₂ y₂ hst ω := by
  let X (i : Bool) := if i then x₂ else x₁
  let Y (i : Bool) := if i then y₂ else y₁
  let a (i : Bool) : ℝ × ℝ := (X i,s)
  let b (i : Bool) : ℝ × ℝ := (Y i,t)
  let kind (j : Bool) := if j then crossingKind robin else .killed
  let d (ij : Bool × Bool) : WalkLimitInput :=
    ⟨kind ij.2, α, fun N ↦ approximateEvenSite N (a ij.1),
      fun N ↦ approximateEvenSite N (b ij.1), a ij.1, b ij.1, hst,
      tendsto_scaled_approximateEvenSite (a ij.1), tendsto_scaled_approximateEvenSite (b ij.1),
      Or.inr (X ij.1).property, Or.inr (Y ij.1).property, Eventually.of_forall fun N ↦
        ⟨Or.inr (position_approximateEvenSite_nonneg N (X ij.1).property),
          Or.inr (position_approximateEvenSite_nonneg N (Y ij.1).property)⟩⟩
  let C : Set (WithLp 2 (Bool × Bool → ℝ)) :=
    {z | z.ofLp (false,false) * z.ofLp (true,true) ≤ z.ofLp (false,true) * z.ofLp (true,false)}
  have hu (i : Bool × Bool) : Continuous (fun z : WithLp 2 (Bool × Bool → ℝ) ↦ z.ofLp i) :=
    PiLp.continuous_apply 2 (fun _ : Bool × Bool ↦ ℝ) i
  have hC : IsClosed C := isClosed_le ((hu _).mul (hu _)) ((hu _).mul (hu _))
  have hα : ∀ᶠ N : ℕ in atTop, 0 < latticeTheta N + α := by
    have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (-α)
    exact h.mono fun N hN ↦ by
      change -α ≤ Real.sqrt (N : ℝ) at hN
      unfold latticeTheta
      linarith
  have hX : ∀ᶠ N : ℕ in atTop, ∀ᵐ ω ∂environmentLaw (latticeTheta N),
      WithLp.toLp 2 (fun i ↦ normalizedLogGammaPartition N (d i).kind (d i).alpha
        ((d i).p N) ((d i).q N) ω) ∈ C := by
    filter_upwards [hα, eventually_approximateEvenSite_reachable x₂ y₁ s t hst,
      eventually_approximateEvenSite_position_pos x₂ s (hx₁.trans_le hx),
      eventually_approximateEvenSite_position_pos y₁ t hy₁] with N hN hreach hxN hyN
    have hpt : time (approximateEvenSite N (x₁,s)) = time (approximateEvenSite N (x₂,s)) := by
      simp only [time_approximateEvenSite]
    have hqt : time (approximateEvenSite N (y₁,t)) = time (approximateEvenSite N (y₂,t)) := by
      simp only [time_approximateEvenSite]
    exact ae_normalizedLogGammaPartition_cross hN robin hpt hqt
      (position_approximateEvenSite_mono N s hx) (position_approximateEvenSite_mono N t hy)
      hreach.1 hreach.2 hxN hyN
  have hZ := ae_mem_closed_of_tendstoInDistribution (tendstoInDistribution_jointLogGammaPolymer d) hC hX
  have hD (i : Bool) : (d (i,false)).she = dirichletSHEKernel s t (X i) (Y i) hst :=
    (d (i,false)).she_killed rfl (X i).property (Y i).property
  have hO (i : Bool) : (d (i,true)).she = crossingKernel robin α s t (X i) (Y i) hst := by
    cases robin
    · exact (d (i,true)).she_full rfl
    · exact (d (i,true)).she_reflected rfl (X i).property (Y i).property
  filter_upwards [hZ] with ω hω
  change (d (false,false)).she ω * (d (true,true)).she ω ≤
    (d (false,true)).she ω * (d (true,false)).she ω at hω
  simpa only [hD, hO, X, Y, ite_false, ite_true, Bool.false_eq_true] using hω

/-- The cross-multiplied Robin boundary-touching comparison at fixed
deterministic endpoints. -/
theorem ae_robinSHEKernel_cross (α s t : ℝ) (hst : s < t)
    {x₁ x₂ y₁ y₂ : ℝ≥0} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      dirichletSHEKernel s t x₁ y₁ hst ω * robinSHEKernel α s t x₂ y₂ hst ω ≤
        robinSHEKernel α s t x₁ y₁ hst ω * dirichletSHEKernel s t x₂ y₂ hst ω :=
  ae_crossingKernel_cross true α s t hst hx₁ hy₁ hx hy

/-- The cross-multiplied full-space boundary-touching comparison at fixed
deterministic endpoints. -/
theorem ae_fullSHEKernel_cross (s t : ℝ) (hst : s < t)
    {x₁ x₂ y₁ y₂ : ℝ≥0} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      dirichletSHEKernel s t x₁ y₁ hst ω * fullSHEKernel s x₂ t y₂ hst ω ≤
        fullSHEKernel s x₁ t y₁ hst ω * dirichletSHEKernel s t x₂ y₂ hst ω :=
  ae_crossingKernel_cross false 0 s t hst hx₁ hy₁ hx hy


private abbrev CrossingSpatialPair := {p : ℝ≥0 × ℝ≥0 // 0 < p.1 ∧ p.1 ≤ p.2}

private abbrev CrossingDomain :=
  {e : (CrossingSpatialPair × ℝ) × (CrossingSpatialPair × ℝ) // e.1.2 < e.2.2}

private def crossingEndpoint (far : Bool) (e : CrossingDomain) : SHEEndpointDomain (Ici (0 : ℝ)) :=
  let x := if far then e.val.1.1.val.2 else e.val.1.1.val.1
  let y := if far then e.val.2.1.val.2 else e.val.2.1.val.1
  ⟨((x,e.val.1.2),(y,e.val.2.2)),x.property,y.property,e.property⟩

private theorem continuous_crossingEndpoint (far : Bool) : Continuous (crossingEndpoint far) := by
  unfold crossingEndpoint
  apply Continuous.subtype_mk
  cases far <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

private theorem ae_continuous_crossingKernel_cross (robin : Bool) (α : ℝ)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (O : SHEEndpointDomain (Ici 0) → (NoiseTests → ℝ) → ℝ)
    (hcont : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ O e ω))
    (hO : ∀ (s t : ℝ) (hst : s < t) (x y : ℝ≥0),
      ⇑(crossingKernel robin α s t x y hst) =ᵐ[whiteNoiseLaw]
        O ⟨((x,s),(y,t)),x.property,y.property,hst⟩) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (s t : ℝ) (hst : s < t) (x₁ x₂ y₁ y₂ : ℝ≥0)
      (_hx₁ : 0 < x₁) (_hy₁ : 0 < y₁) (_hx : x₁ ≤ x₂) (_hy : y₁ ≤ y₂),
      D.kernel ⟨((x₁,s),(y₁,t)),x₁.property,y₁.property,hst⟩ ω *
        O ⟨((x₂,s),(y₂,t)),x₂.property,y₂.property,hst⟩ ω ≤
      O ⟨((x₁,s),(y₁,t)),x₁.property,y₁.property,hst⟩ ω *
        D.kernel ⟨((x₂,s),(y₂,t)),x₂.property,y₂.property,hst⟩ ω := by
  let K (f : Bool) (e : CrossingDomain) := D.kernel (crossingEndpoint f e)
  let J (f : Bool) (e : CrossingDomain) := O (crossingEndpoint f e)
  have hK (f : Bool) : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ K f e ω) :=
    D.ae_continuous_and_holder.mono fun _ h ↦ h.1.comp (continuous_crossingEndpoint f)
  have hJ (f : Bool) : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ J f e ω) :=
    hcont.mono fun _ h ↦ h.comp (continuous_crossingEndpoint f)
  have hL : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ K false e ω * J true e ω) := by
    filter_upwards [hK false, hJ true] with ω h₁ h₂
    exact h₁.mul h₂
  have hR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ J false e ω * K true e ω) := by
    filter_upwards [hJ false, hK true] with ω h₁ h₂
    exact h₁.mul h₂
  have hpoint (e : CrossingDomain) : ∀ᵐ ω ∂whiteNoiseLaw,
      K false e ω * J true e ω ≤ J false e ω * K true e ω := by
    rcases e with ⟨⟨⟨⟨⟨x₁,x₂⟩,hx₁,hx⟩,s⟩,⟨⟨⟨y₁,y₂⟩,hy₁,hy⟩,t⟩⟩,hst⟩
    let near : SHEEndpointDomain (Ici (0 : ℝ)) := ⟨((x₁,s),(y₁,t)),x₁.property,y₁.property,hst⟩
    let far : SHEEndpointDomain (Ici (0 : ℝ)) := ⟨((x₂,s),(y₂,t)),x₂.property,y₂.property,hst⟩
    have ho := ae_crossingKernel_cross robin α s t hst hx₁ hy₁ hx hy
    filter_upwards [ho, D.ae_eq near, D.ae_eq far, hO s t hst x₁ y₁, hO s t hst x₂ y₂]
      with ω ho hd₁ hd₂ ho₁ ho₂
    change dirichletSHEKernel s t x₁ y₁ hst ω = D.kernel near ω at hd₁
    change dirichletSHEKernel s t x₂ y₂ hst ω = D.kernel far ω at hd₂
    change D.kernel near ω * O far ω ≤ O near ω * D.kernel far ω
    rw [← hd₁, ← hd₂, ← ho₁, ← ho₂]
    exact ho
  filter_upwards [ae_forall_le_of_ae_continuous hL hR hpoint] with ω ho s t hst x₁ x₂ y₁ y₂ hx₁ hy₁ hx hy
  exact ho ⟨((⟨(x₁,x₂),hx₁,hx⟩,s),(⟨(y₁,y₂),hy₁,hy⟩,t)),hst⟩

/-- The Robin case of Lemma 4.1 in cross-multiplied form on one event for
all ordered positive endpoints at common start and end times. -/
theorem ae_continuousSHEVersion_robin_cross (α : ℝ)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (s t : ℝ) (hst : s < t) (x₁ x₂ y₁ y₂ : ℝ≥0)
      (_hx₁ : 0 < x₁) (_hy₁ : 0 < y₁) (_hx : x₁ ≤ x₂) (_hy : y₁ ≤ y₂),
      D.kernel ⟨((x₁,s),(y₁,t)),x₁.property,y₁.property,hst⟩ ω *
        R.kernel ⟨((x₂,s),(y₂,t)),x₂.property,y₂.property,hst⟩ ω ≤
      R.kernel ⟨((x₁,s),(y₁,t)),x₁.property,y₁.property,hst⟩ ω *
        D.kernel ⟨((x₂,s),(y₂,t)),x₂.property,y₂.property,hst⟩ ω := by
  apply ae_continuous_crossingKernel_cross true α D R.kernel
    (R.ae_continuous_and_holder.mono fun _ h ↦ h.1)
  intro s t hst x y
  exact R.ae_eq ⟨((x,s),(y,t)),x.property,y.property,hst⟩

/-- The full-space case of Lemma 4.1 in cross-multiplied form on one event for
all ordered positive endpoints at common start and end times. -/
theorem ae_continuousSHEVersion_full_cross
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (s t : ℝ) (hst : s < t) (x₁ x₂ y₁ y₂ : ℝ≥0)
      (_hx₁ : 0 < x₁) (_hy₁ : 0 < y₁) (_hx : x₁ ≤ x₂) (_hy : y₁ ≤ y₂),
      D.kernel ⟨((x₁,s),(y₁,t)),x₁.property,y₁.property,hst⟩ ω *
        F.kernel ⟨((x₂,s),(y₂,t)),mem_univ _,mem_univ _,hst⟩ ω ≤
      F.kernel ⟨((x₁,s),(y₁,t)),mem_univ _,mem_univ _,hst⟩ ω *
        D.kernel ⟨((x₂,s),(y₂,t)),x₂.property,y₂.property,hst⟩ ω := by
  let E (e : SHEEndpointDomain (Ici (0 : ℝ))) : SHEEndpointDomain univ :=
    ⟨e.val, mem_univ _, mem_univ _, e.property.2.2⟩
  let O (e : SHEEndpointDomain (Ici (0 : ℝ))) := F.kernel (E e)
  have hE : Continuous E := continuous_subtypeVal.subtype_mk _
  have hcont : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ O e ω) :=
    F.ae_continuous_and_holder.mono fun _ h ↦ h.1.comp hE
  apply ae_continuous_crossingKernel_cross false 0 D O hcont
  intro s t hst x y
  exact F.ae_eq ⟨((x,s),(y,t)),mem_univ _,mem_univ _,hst⟩

/-- Dividing the comparison by positive full partitions gives the
boundary-touching probability inequality in (4.1). -/
theorem touchingFraction_le_of_cross {D₁ D₂ O₁ O₂ : ℝ}
    (h₁ : 0 < O₁) (h₂ : 0 < O₂) (h : D₁ * O₂ ≤ O₁ * D₂) :
    (O₂ - D₂) / O₂ ≤ (O₁ - D₁) / O₁ := by
  rw [div_le_div_iff₀ h₂ h₁]
  nlinarith only [h]

/-- Dividing the comparison by positive Dirichlet partitions gives the
touching-to-avoiding ratio used in Proposition 4.2. -/
theorem touchingToAvoiding_le_of_cross {D₁ D₂ O₁ O₂ : ℝ}
    (h₁ : 0 < D₁) (h₂ : 0 < D₂) (h : D₁ * O₂ ≤ O₁ * D₂) :
    (O₂ - D₂) / D₂ ≤ (O₁ - D₁) / D₁ := by
  rw [div_le_div_iff₀ h₂ h₁]
  nlinarith only [h]

end HalfSpaceKPZ.Polymer
