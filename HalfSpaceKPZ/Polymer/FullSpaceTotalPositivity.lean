module

public import HalfSpaceKPZ.Polymer.RobinTotalPositivity

/-! # Total positivity of order two for the full-space SHE kernel -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The full-space lattice kernels have nonnegative two-path minors
under the bulk environment. -/
theorem ae_normalizedLogGammaPartition_full_totalPositive₂ {N : ℕ} {α : ℝ}
    {p₁ p₂ q₁ q₂ : EvenSite}
    (hp : time p₁ = time p₂) (hq : time q₁ = time q₂)
    (hpo : position p₁ ≤ position p₂) (hqo : position q₁ ≤ position q₂) :
    ∀ᵐ ω ∂environmentLaw (latticeTheta N),
      normalizedLogGammaPartition N .full α p₁ q₂ ω *
        normalizedLogGammaPartition N .full α p₂ q₁ ω ≤
      normalizedLogGammaPartition N .full α p₁ q₁ ω *
        normalizedLogGammaPartition N .full α p₂ q₂ ω := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  filter_upwards [ae_bulkWeight_pos hθ] with ω hω
  let w := bulkWeight ω
  have h := partition_twoByTwo_totalPositive (fun p => (hω p).le) hp hq hpo hqo
  let c := (N : ℝ) ^ (stepCount p₁ q₁ / 2 + 1)
  have hc : 0 ≤ c * c := mul_self_nonneg c
  have h₁₂ : stepCount p₁ q₂ = stepCount p₁ q₁ := by unfold stepCount; rw [hq]
  have h₂₁ : stepCount p₂ q₁ = stepCount p₁ q₁ := by unfold stepCount; rw [hp]
  have h₂₂ : stepCount p₂ q₂ = stepCount p₁ q₁ := by unfold stepCount; rw [hp, hq]
  unfold normalizedLogGammaPartition
  rw [h₁₂, h₂₁, h₂₂]
  change (c * partition w p₁ q₂) * (c * partition w p₂ q₁) ≤
    (c * partition w p₁ q₁) * (c * partition w p₂ q₂)
  calc
    _ = (c * c) * (partition w p₁ q₂ * partition w p₂ q₁) := mul_mul_mul_comm _ _ _ _
    _ ≤ (c * c) * (partition w p₁ q₁ * partition w p₂ q₂) := mul_le_mul_of_nonneg_left h hc
    _ = _ := mul_mul_mul_comm _ _ _ _

/-- The full-space two-by-two minor at fixed deterministic endpoints, on the
common white-noise coupling. -/
theorem ae_fullSHEKernel_totalPositive₂ (s t : ℝ) (hst : s < t)
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      fullSHEKernel s x₁ t y₂ hst ω * fullSHEKernel s x₂ t y₁ hst ω ≤
        fullSHEKernel s x₁ t y₁ hst ω * fullSHEKernel s x₂ t y₂ hst ω := by
  let X (i : Bool) := if i then x₂ else x₁
  let Y (i : Bool) := if i then y₂ else y₁
  let a (i : Bool) : ℝ × ℝ := (X i,s)
  let b (i : Bool) : ℝ × ℝ := (Y i,t)
  let d (ij : Bool × Bool) : WalkLimitInput :=
    ⟨.full, 0, fun N ↦ approximateEvenSite N (a ij.1),
      fun N ↦ approximateEvenSite N (b ij.2), a ij.1, b ij.2, hst,
      tendsto_scaled_approximateEvenSite (a ij.1), tendsto_scaled_approximateEvenSite (b ij.2),
      Or.inl rfl, Or.inl rfl, Eventually.of_forall fun _ ↦ ⟨Or.inl rfl,Or.inl rfl⟩⟩
  let C : Set (WithLp 2 (Bool × Bool → ℝ)) :=
    {z | z.ofLp (false,true) * z.ofLp (true,false) ≤ z.ofLp (false,false) * z.ofLp (true,true)}
  have hu (i : Bool × Bool) : Continuous (fun z : WithLp 2 (Bool × Bool → ℝ) ↦ z.ofLp i) :=
    PiLp.continuous_apply 2 (fun _ : Bool × Bool ↦ ℝ) i
  have hC : IsClosed C := isClosed_le ((hu _).mul (hu _)) ((hu _).mul (hu _))
  have hX : ∀ᶠ N : ℕ in atTop, ∀ᵐ ω ∂environmentLaw (latticeTheta N),
      WithLp.toLp 2 (fun i ↦ normalizedLogGammaPartition N (d i).kind (d i).alpha
        ((d i).p N) ((d i).q N) ω) ∈ C := by
    refine Eventually.of_forall fun N => ?_
    have hpt : time (approximateEvenSite N (x₁,s)) = time (approximateEvenSite N (x₂,s)) := by
      simp only [time_approximateEvenSite]
    have hqt : time (approximateEvenSite N (y₁,t)) = time (approximateEvenSite N (y₂,t)) := by
      simp only [time_approximateEvenSite]
    exact ae_normalizedLogGammaPartition_full_totalPositive₂ (α := 0) hpt hqt
      (position_approximateEvenSite_mono N s hx) (position_approximateEvenSite_mono N t hy)
  have hZ := ae_mem_closed_of_tendstoInDistribution (tendstoInDistribution_jointLogGammaPolymer d) hC hX
  have hS (i j : Bool) : (d (i,j)).she = fullSHEKernel s (X i) t (Y j) hst :=
    (d (i,j)).she_full rfl
  filter_upwards [hZ] with ω hω
  change (d (false,true)).she ω * (d (true,false)).she ω ≤
    (d (false,false)).she ω * (d (true,true)).she ω at hω
  simpa only [hS, X, Y, ite_false, ite_true, Bool.false_eq_true] using hω

private abbrev OrderedLinePair := {p : ℝ × ℝ // p.1 ≤ p.2}

private abbrev TotalPositiveDomain :=
  {e : (OrderedLinePair × ℝ) × (OrderedLinePair × ℝ) // e.1.2 < e.2.2}

private def pairCoordinate (i : Bool) (p : OrderedLinePair) : ℝ :=
  if i then p.val.2 else p.val.1

private def totalPositiveEndpoint (i j : Bool) (e : TotalPositiveDomain) :
    SHEEndpointDomain univ :=
  ⟨((pairCoordinate i e.val.1.1,e.val.1.2),(pairCoordinate j e.val.2.1,e.val.2.2)),
    mem_univ _, mem_univ _, e.property⟩

private theorem continuous_totalPositiveEndpoint (i j : Bool) : Continuous (totalPositiveEndpoint i j) := by
  unfold totalPositiveEndpoint
  apply Continuous.subtype_mk
  cases i <;> cases j <;> simp only [pairCoordinate, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

/-- On a single full-probability event, a continuous full-space SHE version has
nonnegative two-by-two minors for every ordered pair of real starting points
at a common time and every ordered pair of real endpoints at a later common
time. -/
theorem ae_continuousSHEVersion_full_totalPositive₂
    (R : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (s t : ℝ) (hst : s < t) (x₁ x₂ y₁ y₂ : ℝ)
      (_hx : x₁ ≤ x₂) (_hy : y₁ ≤ y₂),
        R.kernel ⟨((x₁,s),(y₂,t)), mem_univ _,mem_univ _,hst⟩ ω *
          R.kernel ⟨((x₂,s),(y₁,t)), mem_univ _,mem_univ _,hst⟩ ω ≤
        R.kernel ⟨((x₁,s),(y₁,t)), mem_univ _,mem_univ _,hst⟩ ω *
          R.kernel ⟨((x₂,s),(y₂,t)), mem_univ _,mem_univ _,hst⟩ ω := by
  let K (i j : Bool) (e : TotalPositiveDomain) := R.kernel (totalPositiveEndpoint i j e)
  have hK (i j : Bool) :
      ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ K i j e ω) :=
    R.ae_continuous_and_holder.mono fun _ h ↦ h.1.comp (continuous_totalPositiveEndpoint i j)
  have hL : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ K false true e ω * K true false e ω) := by
    filter_upwards [hK false true, hK true false] with ω h₁ h₂
    exact h₁.mul h₂
  have hR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ K false false e ω * K true true e ω) := by
    filter_upwards [hK false false, hK true true] with ω h₁ h₂
    exact h₁.mul h₂
  have hpoint (e : TotalPositiveDomain) : ∀ᵐ ω ∂whiteNoiseLaw,
      K false true e ω * K true false e ω ≤ K false false e ω * K true true e ω := by
    rcases e with ⟨⟨⟨⟨⟨x₁,x₂⟩,hx⟩,s⟩,⟨⟨⟨y₁,y₂⟩,hy⟩,t⟩⟩,hst⟩
    let e : TotalPositiveDomain := ⟨((⟨(x₁,x₂),hx⟩,s),(⟨(y₁,y₂),hy⟩,t)),hst⟩
    have ho := ae_fullSHEKernel_totalPositive₂ s t hst hx hy
    filter_upwards [ho, R.ae_eq (totalPositiveEndpoint false true e),
      R.ae_eq (totalPositiveEndpoint true false e),
      R.ae_eq (totalPositiveEndpoint false false e),
      R.ae_eq (totalPositiveEndpoint true true e)] with ω ho h₁₂ h₂₁ h₁₁ h₂₂
    change fullSHEKernel s x₁ t y₂ hst ω = _ at h₁₂
    change fullSHEKernel s x₂ t y₁ hst ω = _ at h₂₁
    change fullSHEKernel s x₁ t y₁ hst ω = _ at h₁₁
    change fullSHEKernel s x₂ t y₂ hst ω = _ at h₂₂
    unfold K
    rw [← h₁₂, ← h₂₁, ← h₁₁, ← h₂₂]
    exact ho
  filter_upwards [ae_forall_le_of_ae_continuous hL hR hpoint] with ω ho s t hst x₁ x₂ y₁ y₂ hx hy
  exact ho ⟨((⟨(x₁,x₂),hx⟩,s),(⟨(y₁,y₂),hy⟩,t)),hst⟩


end HalfSpaceKPZ.Polymer
