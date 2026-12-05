module

public import HalfSpaceKPZ.Polymer.LatticeTotalPositivity
public import HalfSpaceKPZ.Polymer.PolymerOrder

/-! # Total positivity of order two for the Robin SHE kernel -/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- Rounding in the even lattice preserves spatial order without changing
the rounded time when the continuum times coincide. -/
theorem position_approximateEvenSite_mono (N : ℕ) (s : ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    position (approximateEvenSite N (x₁,s)) ≤ position (approximateEvenSite N (x₂,s)) := by
  rw [position_approximateEvenSite, position_approximateEvenSite]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Int.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg _)) (by norm_num))

/-- The model's Robin lattice kernels have nonnegative two-path minors
once the diagonal shape is positive. -/
theorem ae_normalizedLogGammaPartition_robin_totalPositive₂ {N : ℕ} {α : ℝ}
    (hα : 0 < latticeTheta N + α) {p₁ p₂ q₁ q₂ : EvenSite}
    (hp : time p₁ = time p₂) (hq : time q₁ = time q₂)
    (hpo : position p₁ ≤ position p₂) (hqo : position q₁ ≤ position q₂) :
    ∀ᵐ ω ∂environmentLaw (latticeTheta N),
      normalizedLogGammaPartition N .reflected α p₁ q₂ ω *
        normalizedLogGammaPartition N .reflected α p₂ q₁ ω ≤
      normalizedLogGammaPartition N .reflected α p₁ q₁ ω *
        normalizedLogGammaPartition N .reflected α p₂ q₂ ω := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  filter_upwards [ae_bulkWeight_pos hθ] with ω hω
  let w := halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)
  have hw (p : Site) : 0 ≤ w p := by
    unfold w halfWeights
    split_ifs <;> first
    | exact (hω p).le
    | exact (boundaryWeight_pos hα ω p.1).le
    | exact le_rfl
  have h := partition_twoByTwo_totalPositive hw hp hq hpo hqo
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

/-- The Robin two-by-two minor at fixed deterministic endpoints, on the
common white-noise coupling. -/
theorem ae_robinSHEKernel_totalPositive₂ (α s t : ℝ) (hst : s < t)
    {x₁ x₂ y₁ y₂ : ℝ≥0} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      robinSHEKernel α s t x₁ y₂ hst ω * robinSHEKernel α s t x₂ y₁ hst ω ≤
        robinSHEKernel α s t x₁ y₁ hst ω * robinSHEKernel α s t x₂ y₂ hst ω := by
  let X (i : Bool) := if i then x₂ else x₁
  let Y (i : Bool) := if i then y₂ else y₁
  let a (i : Bool) : ℝ × ℝ := (X i,s)
  let b (i : Bool) : ℝ × ℝ := (Y i,t)
  let d (ij : Bool × Bool) : WalkLimitInput :=
    ⟨.reflected, α, fun N ↦ approximateEvenSite N (a ij.1),
      fun N ↦ approximateEvenSite N (b ij.2), a ij.1, b ij.2, hst,
      tendsto_scaled_approximateEvenSite (a ij.1), tendsto_scaled_approximateEvenSite (b ij.2),
      Or.inr (X ij.1).property, Or.inr (Y ij.2).property, Eventually.of_forall fun N ↦
        ⟨Or.inr (position_approximateEvenSite_nonneg N (X ij.1).property),
          Or.inr (position_approximateEvenSite_nonneg N (Y ij.2).property)⟩⟩
  let C : Set (WithLp 2 (Bool × Bool → ℝ)) :=
    {z | z.ofLp (false,true) * z.ofLp (true,false) ≤ z.ofLp (false,false) * z.ofLp (true,true)}
  have hu (i : Bool × Bool) : Continuous (fun z : WithLp 2 (Bool × Bool → ℝ) ↦ z.ofLp i) :=
    PiLp.continuous_apply 2 (fun _ : Bool × Bool ↦ ℝ) i
  have hC : IsClosed C := isClosed_le ((hu _).mul (hu _)) ((hu _).mul (hu _))
  have hlarge : ∀ᶠ N : ℕ in atTop, 0 < latticeTheta N + α := by
    have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (-α)
    exact h.mono fun N hN ↦ by
      change -α ≤ Real.sqrt (N : ℝ) at hN
      unfold latticeTheta
      linarith
  have hX : ∀ᶠ N : ℕ in atTop, ∀ᵐ ω ∂environmentLaw (latticeTheta N),
      WithLp.toLp 2 (fun i ↦ normalizedLogGammaPartition N (d i).kind (d i).alpha
        ((d i).p N) ((d i).q N) ω) ∈ C := by
    filter_upwards [hlarge] with N hN
    have hpt : time (approximateEvenSite N (x₁,s)) = time (approximateEvenSite N (x₂,s)) := by
      simp only [time_approximateEvenSite]
    have hqt : time (approximateEvenSite N (y₁,t)) = time (approximateEvenSite N (y₂,t)) := by
      simp only [time_approximateEvenSite]
    exact ae_normalizedLogGammaPartition_robin_totalPositive₂ hN hpt hqt
      (position_approximateEvenSite_mono N s hx) (position_approximateEvenSite_mono N t hy)
  have hZ := ae_mem_closed_of_tendstoInDistribution (tendstoInDistribution_jointLogGammaPolymer d) hC hX
  have hS (i j : Bool) : (d (i,j)).she = robinSHEKernel α s t (X i) (Y j) hst :=
    (d (i,j)).she_reflected rfl (X i).property (Y j).property
  filter_upwards [hZ] with ω hω
  change (d (false,true)).she ω * (d (true,false)).she ω ≤
    (d (false,false)).she ω * (d (true,true)).she ω at hω
  simpa only [hS, X, Y, ite_false, ite_true, Bool.false_eq_true] using hω

private abbrev OrderedHalfLinePair := {p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2}

private abbrev TotalPositiveDomain :=
  {e : (OrderedHalfLinePair × ℝ) × (OrderedHalfLinePair × ℝ) // e.1.2 < e.2.2}

private def pairCoordinate (i : Bool) (p : OrderedHalfLinePair) : ℝ≥0 :=
  if i then p.val.2 else p.val.1

private def totalPositiveEndpoint (i j : Bool) (e : TotalPositiveDomain) :
    SHEEndpointDomain (Ici (0 : ℝ)) :=
  ⟨((pairCoordinate i e.val.1.1,e.val.1.2),(pairCoordinate j e.val.2.1,e.val.2.2)),
    (pairCoordinate i e.val.1.1).property, (pairCoordinate j e.val.2.1).property, e.property⟩

private theorem continuous_totalPositiveEndpoint (i j : Bool) : Continuous (totalPositiveEndpoint i j) := by
  unfold totalPositiveEndpoint
  apply Continuous.subtype_mk
  cases i <;> cases j <;> simp only [pairCoordinate, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

/-- On a single full-probability event, a continuous Robin SHE version has
nonnegative two-by-two minors for every ordered pair of half-line starts
at a common time and every ordered pair of half-line ends at a later common
time. -/
theorem ae_continuousSHEVersion_robin_totalPositive₂ (α : ℝ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (s t : ℝ) (hst : s < t) (x₁ x₂ y₁ y₂ : ℝ≥0)
      (_hx : x₁ ≤ x₂) (_hy : y₁ ≤ y₂),
        R.kernel ⟨((x₁,s),(y₂,t)), x₁.property,y₂.property,hst⟩ ω *
          R.kernel ⟨((x₂,s),(y₁,t)), x₂.property,y₁.property,hst⟩ ω ≤
        R.kernel ⟨((x₁,s),(y₁,t)), x₁.property,y₁.property,hst⟩ ω *
          R.kernel ⟨((x₂,s),(y₂,t)), x₂.property,y₂.property,hst⟩ ω := by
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
    have ho := ae_robinSHEKernel_totalPositive₂ α s t hst hx hy
    filter_upwards [ho, R.ae_eq (totalPositiveEndpoint false true e),
      R.ae_eq (totalPositiveEndpoint true false e),
      R.ae_eq (totalPositiveEndpoint false false e),
      R.ae_eq (totalPositiveEndpoint true true e)] with ω ho h₁₂ h₂₁ h₁₁ h₂₂
    change robinSHEKernel α s t x₁ y₂ hst ω = _ at h₁₂
    change robinSHEKernel α s t x₂ y₁ hst ω = _ at h₂₁
    change robinSHEKernel α s t x₁ y₁ hst ω = _ at h₁₁
    change robinSHEKernel α s t x₂ y₂ hst ω = _ at h₂₂
    unfold K
    rw [← h₁₂, ← h₂₁, ← h₁₁, ← h₂₂]
    exact ho
  filter_upwards [ae_forall_le_of_ae_continuous hL hR hpoint] with ω ho s t hst x₁ x₂ y₁ y₂ hx hy
  exact ho ⟨((⟨(x₁,x₂),hx⟩,s),(⟨(y₁,y₂),hy⟩,t)),hst⟩


/-- Integrating the first-coordinate comparison against a nonnegative
initial profile preserves the product inequality. -/
theorem initialIntegral_product_le_of_totalPositive (K : ℝ≥0 → ℝ≥0 → ℝ)
    (ρ : ℝ≥0 → ℝ) (μ : Measure ℝ≥0) (hρ : ∀ u, 0 ≤ ρ u) {x y : ℝ≥0}
    (hx : Integrable (fun u ↦ ρ u * K u x) μ) (hy : Integrable (fun u ↦ ρ u * K u y) μ)
    (h : ∀ u, K u x * K 0 y ≤ K 0 x * K u y) :
    K 0 y * (∫ u, ρ u * K u x ∂μ) ≤ K 0 x * (∫ u, ρ u * K u y ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono (hx.const_mul _) (hy.const_mul _)
  intro u
  calc
    _ = ρ u * (K u x * K 0 y) := by ring
    _ ≤ ρ u * (K 0 x * K u y) := mul_le_mul_of_nonneg_left (h u) (hρ u)
    _ = _ := by ring

/-- The right-hand comparison bounds the point kernel by the stationary
profile ratio. The left-hand comparison reverses that bound. -/
theorem initialIntegral_ratio_of_totalPositive (K : ℝ≥0 → ℝ≥0 → ℝ)
    (ρ : ℝ≥0 → ℝ) (μ : Measure ℝ≥0) (hρ : ∀ u, 0 ≤ ρ u) {x y : ℝ≥0}
    (hx : Integrable (fun u ↦ ρ u * K u x) μ) (hy : Integrable (fun u ↦ ρ u * K u y) μ)
    (h : ∀ u a b, a ≤ b → K u a * K 0 b ≤ K 0 a * K u b)
    (hP : 0 < ∫ u, ρ u * K u x ∂μ) :
    let Px := ∫ u, ρ u * K u x ∂μ
    let Py := ∫ u, ρ u * K u y ∂μ
    (x ≤ y → K 0 y ≤ K 0 x * (Py / Px)) ∧
      (y ≤ x → K 0 x * (Py / Px) ≤ K 0 y) := by
  dsimp only
  constructor
  · intro hxy
    rw [← mul_div_assoc, le_div_iff₀ hP]
    exact initialIntegral_product_le_of_totalPositive K ρ μ hρ hx hy (fun u ↦ h u x y hxy)
  · intro hyx
    rw [← mul_div_assoc, div_le_iff₀ hP]
    exact initialIntegral_product_le_of_totalPositive K ρ μ hρ hy hx (fun u ↦ h u y x hyx)

end HalfSpaceKPZ.Polymer
